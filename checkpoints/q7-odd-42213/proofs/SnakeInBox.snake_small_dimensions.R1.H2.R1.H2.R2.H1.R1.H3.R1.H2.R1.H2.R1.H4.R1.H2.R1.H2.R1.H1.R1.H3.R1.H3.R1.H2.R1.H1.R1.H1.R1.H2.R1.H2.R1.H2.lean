import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2601304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 57349) (lf 57349)) (node (lf 56628540137479) (lf 15033983072) (lf 56628540137479) (lf 56628540137479)) (lf 7047094345) (lf 1958123)) (node (node (lf 24740957888517) (lf 3457383) (lf 24740957888517) (lf 24740957888517)) (node (lf 16040468655) (lf 139654620758136) (lf 16040468655) (lf 16040468655)) (lf 123709085556881) (lf 958563)) (node (node (lf 47830836371463) (lf 10469269532) (lf 47830836371463) (lf 47830836371463)) (lf 16711688375) (lf 68725987057741) (lf 1153058410315284712)) (node (node (lf 17044242358287) (lf 100066832859176) (lf 17044242358287) (lf 17044242358287)) (lf 69823350956063) (lf 141302345375905) (lf 141303956250817))) (node (node (node (lf 4630585349) (lf 3359035) (lf 4630585349) (lf 4630585349)) (node (lf 10920688686960707141640) (lf 876616) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 7315497029) (lf 16980484269)) (node (node (lf 113809185431687) (lf 3457393) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446953) (lf 6376054807) (lf 2056439)) (node (node (lf 118209782145159) (lf 138548935098396) (lf 118209782145159) (lf 118209782145159)) (lf 94905178124558541550665754) (lf 1008927827197264028) (lf 14020088513050675347548)) (node (node (lf 53330676293663) (lf 105565196386356) (lf 53330676293663) (lf 53330676293663)) (lf 140200551833775) (lf 1099008067021340836) (lf 3416479))) (node (node (node (lf 1543577607) (lf 3457353) (lf 1543577607) (lf 1543577607)) (node (lf 1532079) (lf 126458199326806) (lf 1532079) (lf 1532079)) (lf 7449747535) (lf 140203907735759)) (node (node (lf 7674638256168252833928) (lf 3375485) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497320616) (lf 6510272585) (lf 16980582645)) (node (node (lf 120407194837147) (lf 136350046027806) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311925) (lf 140202833862875) (lf 14093884496544902529118)) (node (node (lf 15100813469) (lf 13087719478) (lf 15100813469) (lf 15100813469)) (lf 12953575613) (lf 8781695141208057757862) (lf 3211543))) (node (node (node (lf 1122313) (lf 3178841) (lf 1122313) (lf 1122313)) (node (lf 15906218149) (lf 131956831289446) (lf 15906218149) (lf 15906218149)) (lf 1712209) (lf 13577312605488510992432)) (node (node (lf 46731190509573) (lf 9663963152) (lf 46731190509573) (lf 46731190509573)) (lf 11363716799950764785700) (lf 14832853147) (lf 17114800375)) (node (node (lf 85837127663780156267462668) (lf 1335380) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 103915996946589) (lf 9371950412022486253726) (lf 141304359002361)) (node (node (lf 29139809902597) (lf 117660629778496) (lf 29139809902597) (lf 29139809902597)) (lf 13758931077) (lf 13282196226605859799080) (lf 3260709)))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 16107044931) (lf 127005875314855) (lf 127005875314855)) (lf 1695949) (lf 68727060930637)) (node (node (lf 95117487743109) (lf 3309929) (lf 95117487743109) (lf 95117487743109)) (lf 12819226767) (lf 1080978823360118928) (lf 974899)) (node (node (lf 10256777044238822162438) (lf 100066027552796) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 16711688373) (lf 51132995575837) (lf 8389615675)) (node (node (lf 86441664369572614550798350) (lf 11274879016) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 34638307647519) (lf 9445746397716005126304) (lf 9482770506746634698944))) (node (node (node (lf 78582687194285503361908741) (lf 3350935) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10920940892388331913224) (lf 16912449608) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 14832771277) (lf 1957999)) (node (node (lf 783713206245908614) (lf 3391859) (lf 783713206245908614) (lf 783713206245908614)) (lf 132503030849705) (lf 122609976631495) (lf 2056403)) (node (node (lf 1237129) (lf 92369580261406) (lf 1237129) (lf 1237129)) (lf 12819325083) (lf 69825498701911) (lf 114852565098911132447113276)) (node (node (lf 10625756950164884652048) (lf 12080283700) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 9371810785588751548590) (lf 61029808136231) (lf 3547567))) (node (node (node (lf 2617434119) (lf 3195211) (lf 2617434119) (lf 2617434119)) (node (lf 1053944579064430754) (lf 136353804124246) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 100949364644900102929432590) (lf 131407143362735)) (node (node (lf 82814444134824463330082835) (lf 3473789) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557187603) (lf 8120868937) (lf 16980549813)) (node (node (lf 981871590655615122) (lf 11275624488) (lf 981871590655615122) (lf 981871590655615122)) (lf 33538661785629) (lf 123710025162911) (lf 14093884494345342271550)) (node (node (lf 15101075617) (lf 123157516910646) (lf 15101075617) (lf 15101075617)) (lf 1597507) (lf 1908841) (lf 3162395))) (node (node (node (lf 9740205138888510980100) (lf 3342681) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719399) (lf 16107044971) (lf 3288719399) (lf 3288719399)) (lf 62127843418185) (lf 13577312604388730732592)) (node (node (lf 10537312403) (lf 105562780467216) (lf 10537312403) (lf 10537312403)) (lf 12685058227) (lf 14698569883) (lf 17114783959)) (node (node (lf 103914386186389) (lf 15033720928) (lf 103914386186389) (lf 103914386186389)) (lf 7084401006900703232156) (lf 6510338081) (lf 141304358969569)) (node (node (lf 11342749829) (lf 15772155968) (lf 11342749829) (lf 11342749829)) (lf 56630687899719) (lf 136905372803303) (lf 3309863)))) (node (node (node (node (lf 1335431) (lf 3506485) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 16912449603) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1695939) (lf 13429788191944845393964)) (node (node (lf 112710479093893) (lf 3162479) (lf 112710479093893) (lf 112710479093893)) (lf 1450033) (lf 14698602707) (lf 811059)) (node (node (lf 12282224791) (lf 10469572636) (lf 12282224791) (lf 12282224791)) (lf 1581225) (lf 105181121531399715726917660) (lf 16980599003)) (node (node (lf 7010483411371519295630) (lf 126455112319016) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 140200686117051) (lf 13060772241828601151522) (lf 3227907))) (node (node (node (lf 13221568645) (lf 3473729) (lf 13221568645) (lf 13221568645)) (node (lf 15637815465) (lf 15435874388) (lf 15637815465) (lf 15637815465)) (lf 15906480325) (lf 69826572574799)) (node (node (lf 82209907429036952849072136) (lf 3408249) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318390276241) (lf 999917328870719638) (lf 9224480056518695862450)) (node (node (lf 87970997764232) (lf 10603749406) (lf 87970997764232) (lf 87970997764232)) (lf 35738222026805) (lf 69825498701855) (lf 141304224653501)) (node (node (lf 123705863954589) (lf 12080472116) (lf 123705863954589) (lf 123705863954589)) (lf 1581121) (lf 108203214782563847118569510) (lf 3178765))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (node (lf 7315234853) (lf 15033262176) (lf 7315234853) (lf 7315234853)) (lf 14027448463) (lf 9372022478413690945710)) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 1794139) (lf 8121147495)) (node (node (lf 1286173) (lf 12215148598) (lf 1286173) (lf 1286173)) (lf 95509714830349899919622172) (lf 140202699612375) (lf 141304358953199)) (node (node (lf 811043) (lf 131953610063926) (lf 811043) (lf 811043)) (lf 811075) (lf 66527500755017) (lf 3326235))) (node (node (node (lf 9731907717) (lf 3318163) (lf 9731907717) (lf 9731907717)) (node (lf 3154436111) (lf 16912449643) (lf 3154436111) (lf 3154436111)) (lf 62128917192777) (lf 9445818464107210014928)) (node (node (lf 12147990677) (lf 117657408552976) (lf 12147990677) (lf 12147990677)) (lf 11437260579116744491030) (lf 53332555817045) (lf 16577650871)) (node (node (lf 6936696433977169445004) (lf 16107462768) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9298023808193998979228) (lf 123710025212113) (lf 141304358772929)) (node (node (lf 6641602578041397330052) (lf 139650862661696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 127008023109831) (lf 16712016041) (lf 3457321)))) (node (node (node (node (lf 873787397950718084) (lf 3424567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 688200) (lf 26940786663461) (lf 26940786663461)) (lf 1679437) (lf 139104396091597)) (node (node (lf 9961593105863934074886) (lf 3342703) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416605737) (lf 51132995624981) (lf 2056437)) (node (node (lf 118208171532435) (lf 126454307012636) (lf 118208171532435) (lf 118208171532435)) (lf 1116998272919437480) (lf 139103322218701) (lf 16846119099)) (node (node (lf 1318945) (lf 136350717116456) (lf 1318945) (lf 1318945)) (lf 105015911309471) (lf 1099008067021586596) (lf 3318163))) (node (node (node (lf 11074183301) (lf 3293511) (lf 11074183301) (lf 11074183301)) (node (lf 1433773) (lf 16643981396) (lf 1433773) (lf 1433773)) (lf 15906480269) (lf 110620845065368920025317422)) (node (node (lf 7674566190327676371080) (lf 3506553) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030833297) (lf 9076798001593970114710) (lf 8121131061)) (node (node (lf 10404369013426366930962) (lf 117658348077086) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 68723570860085) (lf 69825364353055) (lf 9445872513899808129212)) (node (node (lf 123705863954577) (lf 138550545711156) (lf 123705863954577) (lf 123705863954577)) (lf 1441187619047702576) (lf 127008828350631) (lf 3457297))) (node (node (node (lf 13355835527) (lf 3359063) (lf 13355835527) (lf 13355835527)) (node (lf 11879686285) (lf 138553498501216) (lf 11879686285) (lf 11879686285)) (lf 16040845519) (lf 62129856913457)) (node (node (lf 29139004465171) (lf 3506559) (lf 29139004465171) (lf 29139004465171)) (lf 12550824083) (lf 8255135771) (lf 8523800631)) (node (node (lf 51129505521685) (lf 1597603) (lf 51129505521685) (lf 51129505521685)) (lf 139100906021021) (lf 122609976598687) (lf 9445881521099733975230)) (node (node (lf 1859747) (lf 12885450816) (lf 1859747) (lf 1859747)) (lf 1859779) (lf 66528037642281) (lf 3293473))) (node (node (node (lf 756683911430455428) (lf 3342691) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 91277957943850287122137102) (lf 136355548954736) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 132506252353743) (lf 9445818464106941382832)) (node (node (lf 1237015) (lf 136349106503696) (lf 1237015) (lf 1237015)) (lf 11437512784544503480342) (lf 68725718605853) (lf 16712130793)) (node (node (lf 8117414157133615890572) (lf 16912769148) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738356211759) (lf 123710025113761) (lf 141304224686305)) (node (node (lf 30239321546759) (lf 1597524) (lf 30239321546759) (lf 30239321546759)) (lf 1035941177349128326) (lf 909419) (lf 3195179))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 15435874371) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5436416009) (lf 1925347)) (node (node (lf 9887797121270329483268) (lf 3539303) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12819226791) (lf 139654889193596) (lf 12819226791) (lf 12819226791)) (lf 132505178579089) (lf 958515)) (node (node (lf 47832447049751) (lf 10940022812) (lf 47832447049751) (lf 47832447049751)) (lf 1499305) (lf 53332555702301) (lf 2056315)) (node (node (lf 52228882915351) (lf 105564391079976) (lf 52228882915351) (lf 52228882915351)) (lf 34638576148511) (lf 1153045214564942032) (lf 141303956119745))) (node (node (node (lf 4630618117) (lf 3391803) (lf 4630618117) (lf 4630618117)) (node (lf 10920940892388331929636) (lf 1925192) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 5167947789) (lf 15906480301)) (node (node (lf 96217938927759) (lf 3482023) (lf 96217938927759) (lf 96217938927759)) (lf 62125695639569) (lf 5839052823) (lf 2023651)) (node (node (lf 7896026205551422750854) (lf 139648446742556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12819341499) (lf 1135028616763637916) (lf 14020088513050675347516)) (node (node (lf 35736342732817) (lf 12080144436) (lf 35736342732817) (lf 35736342732817)) (lf 140200551833759) (lf 1892455) (lf 3449251))) (node (node (node (lf 1543626759) (lf 3490121) (lf 1543626759) (lf 1543626759)) (node (lf 1925295) (lf 14362173526) (lf 1925295) (lf 1925295)) (lf 6375989319) (lf 140203907735727)) (node (node (lf 1204243) (lf 3391869) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 8120885321) (lf 2040053)) (node (node (lf 102814874558611) (lf 138549069316126) (lf 102814874558611) (lf 102814874558611)) (lf 35738221912093) (lf 123710025195679) (lf 14093884496544902529086)) (node (node (lf 123705863938193) (lf 12214403126) (lf 123705863938193) (lf 123705863938193)) (lf 17248559295) (lf 9076843046387410583718) (lf 3227927))) (node (node (node (lf 40134925950983) (lf 3211609) (lf 40134925950983) (lf 40134925950983)) (node (lf 15906349229) (lf 136354877866086) (lf 15906349229) (lf 15906349229)) (lf 62127843434569) (lf 111225344864161882050265136)) (node (node (lf 46732801187861) (lf 92368640737296) (lf 46732801187861) (lf 46732801187861)) (lf 11363716799950764785684) (lf 14967070931) (lf 16712130791)) (node (node (lf 85837127663781805736230924) (lf 14362001443) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 139100905971885) (lf 1843297) (lf 141304359002353)) (node (node (lf 10773096719422698307588) (lf 123158187999296) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 112163408068740) (lf 16175145191) (lf 3309861)))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 1335429) (lf 1335429)) (node (lf 127005875364007) (lf 16107724912) (lf 127005875364007) (lf 127005875364007)) (lf 1679555) (lf 68727060930605)) (node (node (lf 112709673787525) (lf 3178861) (lf 112709673787525) (lf 112709673787525)) (lf 16040583343) (lf 1728595) (lf 1007715)) (node (node (lf 10671546515) (lf 105563585773596) (lf 10671546515) (lf 10671546515)) (lf 1482921) (lf 68725718556701) (lf 8523833435)) (node (node (lf 86441664369572614550765582) (lf 11274977320) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 69823216672815) (lf 1153045214564843680) (lf 3162371))) (node (node (node (lf 9463472261) (lf 3375425) (lf 9463472261) (lf 9463472261)) (node (lf 11879653543) (lf 17046683720) (lf 11879653543) (lf 11879653543)) (lf 15906513101) (lf 69826572574823)) (node (node (lf 927837190414786694) (lf 3539315) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751783057) (lf 122609976533143) (lf 2056371)) (node (node (lf 1319061) (lf 98966650126366) (lf 1319061) (lf 1319061)) (lf 12550824091) (lf 53332690001951) (lf 14020088509751603462204)) (node (node (lf 10805829789) (lf 117659824472116) (lf 10805829789) (lf 10805829789)) (lf 9371810785588751548574) (lf 108203214782563847118798918) (lf 3383707))) (node (node (node (lf 4764917767) (lf 3244363) (lf 4764917767) (lf 4764917767)) (node (lf 3288703013) (lf 138552827412566) (lf 3288703013) (lf 3288703013)) (lf 14027448519) (lf 140203773255855)) (node (node (lf 10134659219) (lf 3506557) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 8120967241) (lf 2007221)) (node (node (lf 981886983952629915) (lf 12080021539) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570810925) (lf 140202833862863) (lf 115457101795695841518534718)) (node (node (lf 303139) (lf 126456051843126) (lf 303139) (lf 303139)) (lf 565315) (lf 66528037642343) (lf 3244315))) (node (node (node (lf 9731907719) (lf 3178845) (lf 9731907719) (lf 9731907719)) (node (lf 4228259887) (lf 16108052592) (lf 4228259887) (lf 4228259887)) (lf 62128917192781) (lf 141303419363565)) (node (node (lf 12147925139) (lf 9664225296) (lf 12147925139) (lf 12147925139)) (lf 12685058213) (lf 16846119067) (lf 17114783927)) (node (node (lf 121508719730843) (lf 15436374118) (lf 121508719730843) (lf 121508719730843)) (lf 9298023808194401697964) (lf 6510321697) (lf 141304358969537)) (node (node (lf 12148121765) (lf 131954281152576) (lf 12148121765) (lf 12148121765)) (lf 56629748359175) (lf 132506789404841) (lf 3375401)))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 16913031292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1794255) (lf 16980517101)) (node (node (lf 918828892453707908) (lf 3211631) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416622121) (lf 14430134419) (lf 679987)) (node (node (lf 14429708439) (lf 10469670940) (lf 14429708439) (lf 14429708439)) (lf 16711688361) (lf 139103322218715) (lf 16980598971)) (node (node (lf 8191075032088930599054) (lf 11275165736) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 140200686117047) (lf 1892579) (lf 3252619))) (node (node (node (lf 10000375941) (lf 3506497) (lf 10000375941) (lf 10000375941)) (node (lf 8560081976655523119240) (lf 876628) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13758931085) (lf 69826572574767)) (node (node (lf 82209907429036952849055752) (lf 3424633) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030833321) (lf 1108007568553951382) (lf 2007157)) (node (node (lf 1269787) (lf 13087522846) (lf 1269787) (lf 1269787)) (lf 35738222026781) (lf 69825364451415) (lf 9445872513900345131228)) (node (node (lf 10805829777) (lf 15772057652) (lf 10805829777) (lf 10805829777)) (lf 35738356260897) (lf 108203214782563297027211302) (lf 3293453))) (node (node (node (lf 11208302727) (lf 3359055) (lf 11208302727) (lf 11208302727)) (node (lf 7315365933) (lf 15772418144) (lf 7315365933) (lf 7315365933)) (lf 14966972615) (lf 1974385)) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 6376104027) (lf 8121147447)) (node (node (lf 18143888236565) (lf 12885426211) (lf 18143888236565) (lf 18143888236565)) (lf 139101174472891) (lf 122610245099679) (lf 141304358887647)) (node (node (lf 1351843) (lf 136351656640566) (lf 1351843) (lf 1351843)) (lf 1614019) (lf 66527500754985) (lf 3440925))) (node (node (node (lf 92918464454789) (lf 3490145) (lf 92918464454789) (lf 92918464454789)) (node (lf 7449468967) (lf 16913358972) (lf 7449468967) (lf 7449468967)) (lf 53331750363153) (lf 9445818464107210014896)) (node (node (lf 12147925125) (lf 123154966773776) (lf 12147925125) (lf 12147925125)) (lf 11437512784544503578662) (lf 68725987057755) (lf 2039929)) (node (node (lf 8117288054694580748428) (lf 16643981347) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1564735) (lf 141302345490653) (lf 141304224751857)) (node (node (lf 1368103) (lf 589891) (lf 1368103) (lf 1368103)) (lf 118211393151111) (lf 136905372803241) (lf 3506473)))) (node (node (node (node (lf 1089541) (lf 3473719) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 14362001480) (lf 22542605918217) (lf 22542605918217)) (lf 6241787981) (lf 139104396091565)) (node (node (lf 9961593105864873598982) (lf 3375473) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 62125695672361) (lf 6241820693) (lf 2007267)) (node (node (lf 118209782145171) (lf 10469859356) (lf 118209782145171) (lf 118209782145171)) (lf 4228358203) (lf 123709890863261) (lf 9372081034554964132026)) (node (node (lf 18144022470673) (lf 138549740404776) (lf 18144022470673) (lf 18144022470673)) (lf 140200551866551) (lf 1062977070576468132) (lf 3326211))) (node (node (node (lf 13221666949) (lf 3342663) (lf 13221666949) (lf 13221666949)) (node (lf 1417379) (lf 16912449620) (lf 1417379) (lf 1417379)) (lf 8707854109071898083468) (lf 140203907735783)) (node (node (lf 7674638247921714299016) (lf 3539321) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607913) (lf 6510272597) (lf 8389566549)) (node (node (lf 10404369013426501148690) (lf 123155906297886) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723570860061) (lf 105784551419033653416149022) (lf 9335178535360133824700)) (node (node (lf 123708011454623) (lf 139650057355316) (lf 123708011454623) (lf 123708011454623)) (lf 1441187619047702560) (lf 131407143297191) (lf 3490065))) (node (node (node (lf 11208417415) (lf 3424599) (lf 11208417415) (lf 11208417415)) (node (lf 15906250925) (lf 139653010145376) (lf 15906250925) (lf 15906250925)) (lf 14966972559) (lf 62129722695761)) (node (node (lf 46731190509587) (lf 3539327) (lf 46731190509587) (lf 46731190509587)) (lf 6863008549520194945170) (lf 14967087323) (lf 7986798679)) (node (node (lf 51129505521677) (lf 589859) (lf 51129505521677) (lf 51129505521677)) (lf 139101174472885) (lf 140202699579551) (lf 9445881521099197104318)) (node (node (lf 1351717) (lf 13087801408) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 62129453998121) (lf 3178789))) (node (node (node (lf 1155085) (lf 3359079) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 138554572243056) (lf 11879702695) (lf 11879702695)) (lf 123709085573265) (lf 9445818463007429755056)) (node (node (lf 30238650327059) (lf 138548129792016) (lf 30238650327059) (lf 30238650327059)) (lf 9076653868811560468630) (lf 53332555767885) (lf 17249018101)) (node (node (lf 1302559) (lf 17046683683) (lf 1302559) (lf 1302559)) (lf 35738356211743) (lf 141302345474257) (lf 141304224686273)) (node (node (lf 56628540153895) (lf 14362001475) (lf 56628540153895) (lf 56628540153895)) (lf 4899528773) (lf 876643) (lf 3244331))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457327) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 15436636262) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 99135754491495030974873608) (lf 2056427)) (node (node (lf 9887797121271134789636) (lf 3178857) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11745419407) (lf 132506252353681) (lf 1007735)) (node (node (lf 47832446984199) (lf 92369446043676) (lf 47832446984199) (lf 47832446984199)) (lf 2039991) (lf 68725987057693) (lf 8523849851)) (node (node (lf 52228882882575) (lf 11274838056) (lf 52228882882575) (lf 52228882882575)) (lf 69823216705591) (lf 1013431976714698912) (lf 141303419248833))) (node (node (node (lf 2483200005) (lf 3522875) (lf 2483200005) (lf 2483200005)) (node (lf 10920940888539839889416) (lf 16107044936) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 7315628109) (lf 139104127393965)) (node (node (lf 113810124972175) (lf 3539313) (lf 113810124972175) (lf 113810124972175)) (lf 62126769446929) (lf 52232641372183) (lf 2023635)) (node (node (lf 1237141) (lf 10603487262) (lf 1237141) (lf 1237141)) (lf 12685107355) (lf 1826911) (lf 14020088513050675216444)) (node (node (lf 53330676293661) (lf 13087703092) (lf 53330676293661) (lf 53330676293661)) (lf 140200551768223) (lf 61029942616103) (lf 3482023))) (node (node (node (lf 2617368583) (lf 3539273) (lf 2617368583) (lf 2617368583)) (node (lf 1532067) (lf 15772336214) (lf 1532067) (lf 1532067)) (lf 7449862223) (lf 140203773452495)) (node (node (lf 1543675923) (lf 3416479) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 6510256201) (lf 16712114357)) (node (node (lf 120407060603027) (lf 139648580960286) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311917) (lf 123710025162959) (lf 14093884496544902398014)) (node (node (lf 12953329809) (lf 12214501430) (lf 12953329809) (lf 12953329809)) (lf 17248559293) (lf 9076870068535266164902) (lf 3277079))) (node (node (node (lf 40134925950981) (lf 3227993) (lf 40134925950981) (lf 40134925950981)) (node (lf 15906218125) (lf 138553901154406) (lf 15906218125) (lf 15906218125)) (lf 62128917192783) (lf 13577312605488510795824)) (node (node (lf 46732801122309) (lf 98965710602256) (lf 46732801122309) (lf 46732801122309)) (lf 11363716796102272647188) (lf 16846151899) (lf 16712130775)) (node (node (lf 103914654638235) (lf 14362632278) (lf 103914654638235) (lf 103914654638235)) (lf 139100905971869) (lf 53332690051153) (lf 141304359002337)) (node (node (lf 10773132750418740527108) (lf 126456722931776) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1630279) (lf 16712016103) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 1597573) (lf 1597573)) (node (lf 127005338427527) (lf 16643981379) (lf 127005338427527) (lf 127005338427527)) (lf 1794253) (lf 62129722466349)) (node (node (lf 95118293082253) (lf 3309933) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 5704933395) (lf 1007699)) (node (node (lf 14429642899) (lf 10469531676) (lf 14429642899) (lf 14429642899)) (lf 16711590057) (lf 68725718491165) (lf 8523833403)) (node (node (lf 122606352326807) (lf 117659019165736) (lf 122606352326807) (lf 122606352326807)) (lf 69823216672799) (lf 1153045214430625952) (lf 3187075))) (node (node (node (lf 10000343173) (lf 3408193) (lf 10000343173) (lf 10000343173)) (node (lf 15637749927) (lf 14362001492) (lf 15637749927) (lf 15637749927)) (lf 14027432077) (lf 62129856897103)) (node (node (lf 927837191354310790) (lf 3252619) (lf 927837191354310790) (lf 927837191354310790)) (lf 132504104607919) (lf 135804653068439) (lf 1859795)) (node (node (lf 1220745) (lf 100066161770526) (lf 1220745) (lf 1220745)) (lf 16845856923) (lf 69825498701903) (lf 141304224768189)) (node (node (lf 88521357631633) (lf 123157382692916) (lf 88521357631633) (lf 88521357631633)) (lf 9371810785588751483038) (lf 108203214782563847118798886) (lf 3178761))) (node (node (node (lf 4765048839) (lf 3260747) (lf 4765048839) (lf 4765048839)) (node (lf 7315267629) (lf 139652339056726) (lf 7315267629) (lf 7315267629)) (lf 14966989007) (lf 8855513644349823500462)) (node (node (lf 10403094675) (lf 3539325) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 1549291054145634376) (lf 2023543)) (node (node (lf 981886983818403986) (lf 12080930868) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570810909) (lf 123710025097375) (lf 141304358985967)) (node (node (lf 319523) (lf 12214689846) (lf 319523) (lf 319523)) (lf 581699) (lf 62129454243913) (lf 3277083))) (node (node (node (lf 92918464454791) (lf 3277149) (lf 92918464454791) (lf 92918464454791)) (node (lf 7449485359) (lf 16643981419) (lf 7449485359) (lf 7449485359)) (lf 53331750395921) (lf 132507057856721)) (node (node (lf 99516339626131) (lf 9664266256) (lf 99516339626131) (lf 99516339626131)) (lf 9002857884217955877012) (lf 9224371956933029675162) (lf 16577781975)) (node (node (lf 103914654638229) (lf 1925283) (lf 103914654638229) (lf 103914654638229)) (lf 9298023808194401697948) (lf 53332555735073) (lf 141304358904033)) (node (node (lf 11611185285) (lf 136352327729216) (lf 11611185285) (lf 11611185285)) (lf 56630687883271) (lf 16712081641) (lf 3408169)))) (node (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 17046683715) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1794243) (lf 16175177933)) (node (node (lf 1171471) (lf 3244399) (lf 1171471) (lf 1171471)) (lf 62125695688745) (lf 14698569875) (lf 111830139851395718072385586)) (node (node (lf 14429642887) (lf 117658213859356) (lf 14429642887) (lf 14429642887)) (lf 2040001) (lf 123709890977949) (lf 17114816731)) (node (node (lf 8191210140627843104918) (lf 15771959336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200686117039) (lf 15906709731) (lf 3260675))) (node (node (node (lf 11074117765) (lf 3522881) (lf 11074117765) (lf 11074117765)) (node (lf 385069) (lf 1925204) (lf 385069) (lf 385069)) (lf 15906611405) (lf 69826438291535)) (node (node (lf 79724190736521) (lf 3449251) (lf 79724190736521) (lf 79724190736521)) (lf 106114751766673) (lf 1108003719927611542) (lf 8389599349)) (node (node (lf 32437673631771) (lf 10603790366) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311931) (lf 69825364451359) (lf 9445872513900345131196)) (node (node (lf 12953329823) (lf 131953475846196) (lf 12953329823) (lf 12953329823)) (lf 35738221944865) (lf 131407277777095) (lf 3211535))) (node (node (node (lf 13355786375) (lf 3391829) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238059478307602444) (lf 131956428636256) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 16040714439) (lf 62129856946281)) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550856883) (lf 6241869851) (lf 8523800679)) (node (node (lf 51129505521691) (lf 12886237248) (lf 51129505521691) (lf 51129505521691)) (lf 103916399665309) (lf 140202699612319) (lf 9445881521099734106334)) (node (node (lf 1368227) (lf 138550679928886) (lf 1368227) (lf 1368227)) (lf 1630403) (lf 57731273269289) (lf 3490077))) (node (node (node (lf 11342520453) (lf 3514795) (lf 11342520453) (lf 11342520453)) (node (lf 4228243471) (lf 17046683755) (lf 4228243471) (lf 4228243471)) (lf 62127843385361) (lf 8892402629997261095088)) (node (node (lf 99516339626117) (lf 126453501706256) (lf 99516339626117) (lf 99516339626117)) (lf 11437512784544503578646) (lf 68725718605909) (lf 1693419988264583272)) (node (node (lf 8117414157133615939732) (lf 16644333688) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356244535) (lf 123710025212065) (lf 141304224751841)) (node (node (lf 30239724216359) (lf 1597512) (lf 30239724216359) (lf 30239724216359)) (lf 127008023044231) (lf 1117024664621465768) (lf 3522857)))) (node (node (node (node (lf 1409359877) (lf 3506487) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 15033172040) (lf 57727112241189) (lf 57727112241189)) (lf 7315529805) (lf 132507057627309)) (node (node (lf 87420906365063) (lf 3408241) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446957) (lf 102762974726246480931749908) (lf 2007251)) (node (node (lf 118208171532423) (lf 131951865233436) (lf 118208171532423) (lf 118208171532423)) (lf 4228341787) (lf 139103322218653) (lf 2072701)) (node (node (lf 35736342749213) (lf 139649252048936) (lf 35736342749213) (lf 35736342749213)) (lf 140200551866527) (lf 1099005867595432100) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3375433) (lf 13221798021) (lf 13221798021)) (node (lf 1532077) (lf 17046683732) (lf 1532077) (lf 1532077)) (lf 1695823) (lf 132507192058063)) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030800529) (lf 5839167561) (lf 8389566517)) (node (node (lf 87421711769747) (lf 126454441230366) (lf 87421711769747) (lf 87421711769747)) (lf 35738221977645) (lf 105785658228184424664186910) (lf 9445872510601273245884)) (node (node (lf 10805813393) (lf 105565330604086) (lf 10805813393) (lf 10805813393)) (lf 1441187619047604256) (lf 9076870068535266394310) (lf 3490067))) (node (node (node (lf 13355901063) (lf 3490135) (lf 13355901063) (lf 13355901063)) (node (lf 12684992677) (lf 15435915366) (lf 12684992677) (lf 12684992677)) (lf 16040714383) (lf 62129722499121)) (node (node (lf 46732801122323) (lf 85771570872336) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 14832853203) (lf 7986798647)) (node (node (lf 51131384569877) (lf 1335368) (lf 51131384569877) (lf 51131384569877)) (lf 139101174472877) (lf 140202699514015) (lf 9445881518900173848766)) (node (node (lf 29140078370853) (lf 12885491776) (lf 29140078370853) (lf 29140078370853)) (lf 46734412161093) (lf 66527500509225) (lf 3195173))) (node (node (node (lf 24740957921293) (lf 3408231) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819243183) (lf 139654083887216) (lf 12819243183) (lf 12819243183)) (lf 132505178595473) (lf 974965)) (node (node (lf 47832446984211) (lf 139647641436176) (lf 47832446984211) (lf 47832446984211)) (lf 1499317) (lf 68725987057749) (lf 16712114409)) (node (node (lf 52229017165851) (lf 17046986878) (lf 52229017165851) (lf 52229017165851)) (lf 69823350956087) (lf 123709890896033) (lf 141304224555201)) (node (node (lf 56627600613383) (lf 14362894422) (lf 56627600613383) (lf 56627600613383)) (lf 5436416071) (lf 1007723) (lf 3260715))))) (node (node (node (node (node (lf 1106053) (lf 3522863) (lf 1106053) (lf 1106053)) (node (lf 100617059377319) (lf 1925187) (lf 100617059377319) (lf 100617059377319)) (lf 12175328519692063703106) (lf 1941613)) (node (node (lf 86321394720901) (lf 3260777) (lf 86321394720901) (lf 86321394720901)) (lf 16040452263) (lf 1080987069898670284) (lf 974931)) (node (node (lf 10256777031044682629126) (lf 98966515908636) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1581237) (lf 68725718556749) (lf 8389615707)) (node (node (lf 86441664369572614550798358) (lf 13087604776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216705567) (lf 1153045214564941984) (lf 9482770506747171700928))) (node (node (node (lf 4630814725) (lf 3277117) (lf 4630814725) (lf 4630814725)) (node (lf 10920940892388331929608) (lf 16643981384) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 14027432133) (lf 9298240007368015970476)) (node (node (lf 113811198713999) (lf 3359091) (lf 113811198713999) (lf 113811198713999)) (lf 97318524493969) (lf 103367511432038389123694614) (lf 2056419)) (node (node (lf 1319063) (lf 10940039198) (lf 1319063) (lf 1319063)) (lf 16845873339) (lf 69825498701915) (lf 14020088513050138345532)) (node (node (lf 53330676293649) (lf 12080185396) (lf 53330676293649) (lf 53330676293649)) (lf 7084410014100092207262) (lf 61029808365639) (lf 3514795))) (node (node (node (lf 4764852231) (lf 3162443) (lf 4764852231) (lf 4764852231)) (node (lf 1925307) (lf 131955757547606) (lf 1925307) (lf 1925307)) (lf 7449731087) (lf 140203773452463)) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (lf 3959857203) (lf 8120967253) (lf 2072821)) (node (node (lf 120409073885339) (lf 11274616867) (lf 120409073885339) (lf 120409073885339)) (lf 68723839311901) (lf 140202833862871) (lf 14093884496544365527102)) (node (node (lf 15100813457) (lf 117659958689846) (lf 15100813457) (lf 15100813457)) (lf 9445602264933595480224) (lf 9076870067985174806694) (lf 3293463))) (node (node (node (lf 40134926016521) (lf 3277145) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 139653412798566) (lf 1433647) (lf 1433647)) (lf 53331750395977) (lf 13577312605488242360368)) (node (node (lf 10182981046450943836164) (lf 100065222246416) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11363716799950764670996) (lf 14967070875) (lf 17114783975)) (node (node (lf 86322065875085) (lf 15033172003) (lf 86322065875085) (lf 86322065875085)) (lf 139100905906333) (lf 53332690051105) (lf 141304358969585)) (node (node (lf 12148088997) (lf 12885778496) (lf 12148088997) (lf 12148088997)) (lf 56630151028807) (lf 15638257833) (lf 3227943)))) (node (node (node (node (lf 1204359) (lf 3473717) (lf 1204359) (lf 1204359)) (node (lf 127005875298439) (lf 16644595832) (lf 127005875298439) (lf 127005875298439)) (lf 1925325) (lf 13429734148749316948012)) (node (node (lf 112710479126669) (lf 3342701) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715618958) (lf 5839151123) (lf 1007667)) (node (node (lf 10671546503) (lf 13087506460) (lf 10671546503) (lf 10671546503)) (lf 2039989) (lf 105180088500219139439820828) (lf 17114833147)) (node (node (lf 122606218076311) (lf 123156577386536) (lf 122606218076311) (lf 122606218076311)) (lf 69823216607263) (lf 1859683) (lf 3195139))) (node (node (node (lf 11074084997) (lf 3440961) (lf 11074084997) (lf 11074084997)) (node (lf 11342749833) (lf 15033172052) (lf 11342749833) (lf 11342749833)) (lf 14832738501) (lf 62129856897071)) (node (node (lf 82209907429028706310520840) (lf 3375481) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 132503030849681) (lf 1108007568553951430) (lf 1728691)) (node (node (lf 1319049) (lf 105563719991326) (lf 1319049) (lf 1319049)) (lf 1548349) (lf 53332689936415) (lf 141304224653533)) (node (node (lf 106113677910173) (lf 126455917625396) (lf 106113677910173) (lf 106113677910173)) (lf 9371810785588483047582) (lf 108203214755541699262988326) (lf 3211529))) (node (node (node (lf 9597689991) (lf 3293515) (lf 9597689991) (lf 9597689991)) (node (lf 4094009381) (lf 126458870415456) (lf 4094009381) (lf 4094009381)) (lf 16040730831) (lf 9372026984762365821102)) (node (node (lf 10403111059) (lf 3359103) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 1549304248285167688) (lf 8523817079)) (node (node (lf 981886983952621714) (lf 12214255651) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570745373) (lf 140202833862815) (lf 141304358985951)) (node (node (lf 417827) (lf 15772074038) (lf 417827) (lf 417827)) (lf 680003) (lf 62129454243881) (lf 3293467))) (node (node (node (lf 11342520455) (lf 3211615) (lf 11342520455) (lf 11342520455)) (node (lf 4228243495) (lf 16644923512) (lf 4228243495) (lf 4228243495)) (lf 62127843418129) (lf 141303419347153)) (node (node (lf 10537312389) (lf 9664364560) (lf 10537312389) (lf 10537312389)) (lf 1499191) (lf 1810525) (lf 16577781943)) (node (node (lf 121506572181645) (lf 16107044899) (lf 121506572181645) (lf 121506572181645)) (lf 9298023808194401632412) (lf 12986944728738600452128) (lf 141304358904001)) (node (node (lf 12148056197) (lf 138551351017536) (lf 12148056197) (lf 12148056197)) (lf 98531217821735768159698950) (lf 16175145129) (lf 3424553)))) (node (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 17047249022) (lf 1384489) (lf 1384489)) (lf 1053962173398220994) (lf 16175177901)) (node (node (lf 43433863667727) (lf 3285391) (lf 43433863667727) (lf 43433863667727)) (lf 62126769446959) (lf 981902380672499858) (lf 2023669)) (node (node (lf 14429905047) (lf 123155772080156) (lf 14429905047) (lf 14429905047)) (lf 2039977) (lf 139103053766813) (lf 17114816699)) (node (node (lf 8191210140627843072142) (lf 131952670539816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 140200686117023) (lf 1099008067021586628) (lf 3293443))) (node (node (node (lf 13221601413) (lf 3547567) (lf 13221601413) (lf 13221601413)) (node (lf 10994736881380318609442) (lf 16107044948) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 14832738445) (lf 69826438291503)) (node (node (lf 6493974569610265067656) (lf 3473785) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607917) (lf 1108007568553853078) (lf 8121131093)) (node (node (lf 50029859676187) (lf 10603888670) (lf 50029859676187) (lf 50029859676187)) (lf 33539064504349) (lf 69825364418591) (lf 9445872513900345000124)) (node (node (lf 15100813471) (lf 136351522422836) (lf 15100813471) (lf 15100813471)) (lf 11806208975238779502624) (lf 128108608413863) (lf 3244303))) (node (node (node (lf 11208351879) (lf 3490133) (lf 11208351879) (lf 11208351879)) (node (lf 12685025453) (lf 136354475212896) (lf 12685025453) (lf 12685025453)) (lf 13893165199) (lf 62129856946225)) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (lf 12282388627) (lf 6376087635) (lf 8523800663)) (node (node (lf 51129237069845) (lf 1335363) (lf 51129237069845) (lf 51129237069845)) (lf 139100906021045) (lf 140202699579599) (lf 9445881521099734106302)) (node (node (lf 1466531) (lf 139650191573046) (lf 1466531) (lf 1466531)) (lf 1728707) (lf 66528037642313) (lf 3359007))) (node (node (node (lf 11342585993) (lf 3228003) (lf 11342585993) (lf 11342585993)) (node (lf 7449468943) (lf 17047576702) (lf 7449468943) (lf 7449468943)) (lf 62128917192721) (lf 9445818464107209818288)) (node (node (lf 810733704834072708) (lf 131951059927056) (lf 810733704834072708) (lf 810733704834072708)) (lf 11437512780695877238806) (lf 51133398294557) (lf 17249018103)) (node (node (lf 8117414157133615939724) (lf 16912449571) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823350956091) (lf 141302345490641) (lf 141304224751809)) (node (node (lf 56628003282983) (lf 688195) (lf 56628003282983) (lf 56628003282983)) (lf 963883583311200390) (lf 893035) (lf 3162411)))) (node (node (node (node (lf 2483101701) (lf 3522871) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 15435874376) (lf 57727649128487) (lf 57727649128487)) (lf 6241755205) (lf 16980484301)) (node (node (lf 96216999387271) (lf 3441009) (lf 96216999387271) (lf 96216999387271)) (lf 35737416572945) (lf 1761367) (lf 2007219)) (node (node (lf 118209782210711) (lf 136349911810076) (lf 118209782210711) (lf 118209782210711)) (lf 8254873627) (lf 139103053652125) (lf 68726792364093)) (node (node (lf 35736342749201) (lf 100067638165556) (lf 35736342749201) (lf 35736342749201)) (lf 105015642808479) (lf 1099008066618687652) (lf 3391749))) (node (node (node (lf 1105927) (lf 3424585) (lf 1105927) (lf 1105927)) (node (lf 1433763) (lf 123159664394326) (lf 1433763) (lf 1433763)) (lf 6376005711) (lf 132507192058031)) (node (node (lf 7674638256168252850312) (lf 3219847) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7084346957107568115856) (lf 8120885333) (lf 7852433461)) (node (node (lf 102815008792731) (lf 131951999451166) (lf 102815008792731) (lf 102815008792731)) (lf 35738221977629) (lf 123710025195735) (lf 2089087)) (node (node (lf 12953329821) (lf 12214362166) (lf 12953329821) (lf 12953329821)) (lf 1441187618913386528) (lf 9076870068535266394278) (lf 3178773))) (node (node (node (lf 13356032135) (lf 3539287) (lf 13356032135) (lf 13356032135)) (node (lf 11611185293) (lf 15772467302) (lf 11611185293) (lf 11611185293)) (lf 8781650092566125265038) (lf 13577312605488510992464)) (node (node (lf 29139004465157) (lf 86871082516496) (lf 29139004465157) (lf 29139004465157)) (lf 11363464594523139899412) (lf 16846135515) (lf 7986667575)) (node (node (lf 85837127663781805736280084) (lf 688163) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139101174472861) (lf 9371954918371161129118) (lf 9408965512754617893054)) (node (node (lf 24741763391493) (lf 12885590080) (lf 24741763391493) (lf 24741763391493)) (lf 46734143692805) (lf 13282196226605860044872) (lf 3227941))) (node (node (node (lf 42333143965709) (lf 3424615) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702671) (lf 138555109113976) (lf 11879702671) (lf 11879702671)) (lf 132506252353741) (lf 1007733)) (node (node (lf 30238650327047) (lf 86871887822876) (lf 30238650327047) (lf 30238650327047)) (lf 1581239) (lf 53332555767837) (lf 17249018089)) (node (node (lf 52229017165847) (lf 98967321215016) (lf 52229017165847) (lf 52229017165847)) (lf 69823350956079) (lf 141302345474209) (lf 141303956250849)) (node (node (lf 56628540203047) (lf 15033172035) (lf 56628540203047) (lf 56628540203047)) (lf 44535120453641) (lf 1941739) (lf 3309867))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2a160ce837b0775 0x2a1e26584c71431 0x2a2603580710031 0xe34545c7050e89) (w 0x97c0b84a8d8db2 0xe541244a8f84ba 0x1a343a243918722 0x1a6439c46878d0e)) (q (w 0x155c25747398e7a 0x234442c473d8dd2 0x2a46468881490b3 0x230a549c5311519) (w 0x1a6c2d04a95918a 0x7d4179459b8b36 0x78c11b838b0b43 0x1e343c987db0ff6))) (q (q (w 0x1b64002878b0f22 0x2a6614680aa952f 0x1d5254dc62b0e85 0x53a54ec6a50d52) (w 0x2a7e0b98179064a 0x20743a2868f05e9 0x21743d187a711aa 0x150c20b485b90b6)) (q (w 0xb1417a4aa18a9a 0x1cca552c1031547 0x1ba42594aa78e1e 0x233a555c1131553) (w 0x2abe4608aad91a2 0x42e085810f0031 0x12c625886a5096d 0x260a25bca951139)))) (q (q (q (w 0x2a9a558c9ed062e 0x26ec553c6c10ec2 0x278a559c9b71372 0x27ba55ac7770eea) (w 0x2ade55a8a590f06 0x22ba55cc6a10e65 0x1f4a55dc8cf11a2 0x20b23e9c80d116a)) (q (w 0xc545584abd918a 0x2b0645f8848957f 0x2ac455f83111331 0x2afe38787369563) (w 0x229e3d588a70d29 0x161a561c6c10e01 0xc3c4cc4ac58ee2 0x6dc0984ac78616))) (q (q (w 0x2b2e3b087009593 0x2022406c8b51019 0x231442a4acd9522 0x2b463d58808959f) (w 0x202a439c87510e5 0x2b561db8ad3957a 0xc7c09d4ad785be 0x1524259413b89b2)) (q (w 0x25fc18b89b6863f 0x1c3c39a44d9958e 0x2b661be8744958f 0x127256dc8d11055) (w 0x2a444154add8d6e 0x20bc40682e695bf 0x2b5e56b83b70d06 0x2b8648f83171209))))) (q (q (q (q (w 0xbca571c7c1020d 0xb92138c27504e2 0x1a0c16f4ae5858a 0x1b9452642df85ce) (w 0x234444d42e78dc2 0x1ce2574c87b15cf 0x1e643e34aeb8c26 0x1e9e3d387d48f33)) (q (w 0x101c3ff8871109d 0x1e7440047c7846e 0x231445847d5846e 0x156c55548019016) (w 0x1f0e45687c29557 0x2bb648980f11351 0x62577c8c51015 0x1ce2507c975141e))) (q (q (w 0x2bce28f8af18c32 0x2bd64c48317144d 0x2bde42b88751021 0x233a57cc39b0491) (w 0x2bee1de8adb95b6 0x215a57ecad3077d 0x6fc4f1485790ea 0x6ac49d41bf8382)) (q (w 0x181c39c4aff8382 0x2c0e45a88b29603 0x2c1e37a8b05905e 0x15242584b09877a) (w 0x2c36468887a9617 0x13b2587c70b0e89 0x14642c14b118e22 0x8da58ac47f1627)))) (q (q (q (w 0x153c2c547ff8ffe 0xc5c52b4b17836e 0x2b9c4674b19931e 0x1a7e34f873295cf) (w 0x51624a814509d9 0x125636a8adb1535 0x24ce49389330031 0x2c6e0898115021a)) (q (w 0x25944fe810b1271 0xfc450d410b9636 0x84412082da9637 0x2c760ea83130612) (w 0x231a58fcadf0775 0x22d4463480d901a 0x2c864068724918f 0x2b4c1714b2385be))) (q (q (w 0x2c9e3038598964b 0x13145164b2983b6 0x1d7c51e4b2b9436 0x1c8c27e87030e0a) (w 0xb840ed8b270e56 0x2cb635e880b1186 0x2cbe08981b3032d 0x2512598c93f11ee)) (q (w 0x2cc43b388fd165e 0xa7c150837b06fa 0x1e8441683bf0776 0x2cb637d8341165a) (w 0x2cbe51484c51475 0x13144d44b2d965a 0xc3c5968b31934e 0x13943a7871a965b)))))) (q (q (q (q (q (w 0x19a23a7c2430482 0x20c43d288a1164e 0x176c150837b077a 0x286451b893708e2) (w 0xbcc34287248f4b 0x1eac3d088151186 0xdec1de882b105a 0x13f451289350542)) (q (w 0x1d9c2ad87a5098a 0x2c9e1a086bd0df6 0x1c1436c8aaf15b1 0x131427e8a2b0e56) (w 0x2b6455787229667 0x2ccc51e87050db2 0x2c9c3c486750c0e 0x7c459886bd0682))) (q (q (w 0x1d3c35882db0012 0x2cb429284a9165e 0x1bec1d882170ac6 0xc3c120823905de) (w 0x64409e8a88955f 0x24dc544c0bf0226 0x24d2593c8ef1226 0x2a2647689111512)) (q (w 0x68454484c5164d 0x2abc0cc81a7034a 0x2a444604aaf87aa 0x1d9c0ed87a4964f) (w 0x1bec5988a3d05c2 0x1e84467880b1526 0xeec415882d0f56 0x1af449b81a106f6)))) (q (q (q (w 0x1d7a3d2cb310682 0x2cb62ad8aab0d52 0x23041dd856b0e49 0xbcc40a88d11056) (w 0x15ae382837d0db2 0xd043d28b2d147a 0xc3c5978b310d7a 0x1c9459382f28f4b)) (q (w 0x2c9e382837d0db2 0x2cce213842b0b2d 0x28ac3b38b35890e 0xc3c5988341164e) (w 0x131459786bb09fa 0x1bec2b18aaf0f4a 0x2abe1878b308f4b 0x2aba59bc30f1351))) (q (q (w 0xa0c13d87a5058a 0x7541778211050a 0x1e9610b805f03e6 0x2abe182830f133d) (w 0x270a59cc3051389 0x2cf62628b3b860a 0x27123d2c7a51672 0x1cea59fc9c3098a)) (q (w 0x121c381851f0856 0xcbc4888a890e8a 0x69c0d281a10ad2 0x23541de83b90332) (w 0x20643d587a31056 0x1b6415082f3102a 0x158c5158a2506fa 0x19a2243c1f303aa))))) (q (q (q (q (w 0x1fac44d82231652 0xa8417988150f56 0xdf436c84710bb6 0x121c2628a3d146e) (w 0x9ec5988b3f058a 0xc3c10882850506 0x85c0f981d5060a 0x1e943b987610df6)) (q (w 0xbca243c05f07aa 0x20ac1dd456986fa 0x1e9626289de8f47 0x2d0618a8a8993ba) (w 0x16e459583f1090e 0x121e37185b70b76 0x1b641be8b1f05e5 0x2d0e262898a9657))) (q (q (w 0x2d16379831715ea 0x230a5a3cb431311 0x2d2e1dd8b49957a 0x15aa243c4871689) (w 0xb144ef8a3d0682 0x28ac1a08b26969b 0x2d3426284fd13ba 0x2cfc14182c50eae)) (q (w 0xc5418283170422 0x1b043628b2f1662 0x121c38086990d66 0x17c0f981d50dc6) (w 0x1fb2243c5bb0b6e 0x20ba359c80b118a 0x2862362c7ef116a 0x121c5a6c4c10976)))) (q (q (q (w 0x129c3d4885e890f 0x1af42b54b4f903e 0x1c64358456b8682 0x2d4659082e08e33) (w 0x2d4e2038ac11125 0x76c1114b558c72 0x2d660ed859896af 0x1d5241fc8b5107d)) (q (w 0x22d440c4b5b8e1e 0x1d14179881991aa 0x1fec456879096bb 0x9843134b5f800a) (w 0x9225b0c5970b3a 0x22d43f7436386c6 0xd8a5b1c89f0fdf 0x230c392436386ae))) (q (q (w 0x205417b4b658f42 0xb1417047ab8f56 0x50428b84ec96cf 0x2dae36c856896d3) (w 0xbca5b6c61f0b31 0x2dc636c8b6f858a 0x2dce1ac83670491 0x65c0c983290751)) (q (w 0x1e6e3ce879a8753 0x1c823cec87510b9 0xdf45b8485d8e0a 0x2dd638886b096e3) (w 0x1c925bbc7050e49 0x1b0c3804b799182 0x2df619783c696f7 0xeea5bfcb4b0e49))))))) (q (q (q (q (q (q (w 0x2e0e1718b8195a6 0x96e33c825b0ce1 0x922552c6df1549 0x2d243914b858e2e) (w 0xd0435e83bf170f 0x2e2e30587229713 0x1c8a421c8751085 0x1e440024b8d8cae)) (q (w 0x1b0c2cb47918f26 0xa0c13d83c68f27 0x1c662488718971f 0x1c825c8c03d03e1) (w 0x222c30744218842 0x2e4e20388470f1a 0x207a3fac7a90fe9 0x2e56179881f8f52))) (q (q (w 0x8da3d4c7a91025 0x1fec11b481396be 0x2d7e34882f28ff7 0x922425c84b080d) (w 0x1caa5cbc36106aa 0x228c4504b999692 0x1d843b38a7a9143 0x2a0c3b98a7c9737)) (q (w 0xc0458e4b9b9736 0x2b342b44b1d8d62 0x1cb435845698db2 0x210645188408e5b) (w 0x23b2068c0d105b5 0x166223bc47108ee 0x1a3c3a24b9d8c42 0x1e343c58004973f)))) (q (q (q (w 0x1e3645187f08f17 0x105a3f8c6051709 0xdec17c4b858282 0x2d5c2ce4ba18dbe) (w 0x2e8e387875696af 0xbc242acabd10a9 0xbda178c2f90d12 0xe3449f42f9858a)) (q (w 0x2e961508b88957b 0x1c8a5d3cb1f16dd 0x23405e4b299652 0xb8c34787249753) (w 0x1e8440588c31757 0x1f2645e87c88f43 0x2eaa5d6c2b90179 0x232e35e88cb1022))) (q (q (w 0x1faa5d7c0710171 0x2ece40a8bb191a2 0x2c9635f80e31649 0xb825dac37b16dd) (w 0xcac3584b819702 0xd2c3914bb7865a 0x1d3c3584bb98c16 0x6440cb80d10952)) (q (w 0x21ba254c2410226 0x2eba3a7c4071582 0xc941b54ac1810e 0x2ef614280aa9777) (w 0xefa5dfc13d0325 0x68458f4bc1853e 0xdb411e8370963f 0x1d04573866086db))))) (q (q (q (q (w 0xb8a1b8c633052a 0x2b7c1784ae7959a 0x16dc5bd4bc3877a 0x1b8c5bd4bc58dc6) (w 0x65422b8b84978f 0x2e161ea8aa1032e 0xdec0cc84a91289 0x12a64eb83b9077e)) (q (w 0x76c2ce84310b31 0x20b4462880b05c2 0xf5420483f70952 0x2a0c1a086bd05ba) (w 0xc144eb82c50eea 0x29f418b899d0542 0x12a63c189f10efe 0x189c5b08b910b31))) (q (q (w 0xa1414184a91723 0xc1418b82110472 0x1dd453b805f03aa 0x1b8c36182dd0efe) (w 0x121c52d85b90b6e 0x112c2c244a9978a 0x12a418789ba9793 0xb843428b288953)) (q (w 0x205440588c316de 0x20ac41688d1118a 0x2cb449d837b0772 0x1b0c5c8840907ee) (w 0x26b435e8341058a 0x17c1ea81d503e6 0xa8410b8a5914a6 0x8e4141830f14aa)))) (q (q (q (w 0x75418289c90422 0x16e42db805f0dc6 0x1d9c10b87610b76 0x1da4243876b13c6) (w 0x2c62405cbc50952 0x12a43b484870de6 0xeea254c80b178a 0xe043a2480b8332)) (q (w 0x10ac33948158a6e 0xa1405648c38cf2 0x2cb631587409653 0x4de09a81370f8d) (w 0xeb25c8c8b511a9 0x170a1d6c239047a 0x2f1637185e50b26 0x12ba5e5c545095d))) (q (q (w 0x12d25e6c4910a7e 0x2f3e378811b0926 0x1bc41c985470eb1 0x2f4e2a7875897a3) (w 0x193a5eac5230b05 0x97c0bc4bd788aa 0x18d431b87c697b3 0x198445a889e97b7)) (q (w 0x14cc3e3489f90fe 0x107430583850716 0x19843a18741087e 0x22d444d88d50cce) (w 0x16c443d887f11a2 0x18ac36a870503f6 0x14ce44d8666883b 0x16aa44fc89f0b59)))))) (q (q (q (q (q (w 0x142c3924bdd8d16 0xffe1ff866697bf 0x21fa467cad1119d 0x2a844954ad19722) (w 0x2202550c9a51366 0x15242c548819146 0x11e42a2858a9723 0x2f8e28a858697c3)) (q (w 0x2ec443d4be58a7e 0x2a0c29b894290f7 0x2bdc24e4bb19496 0x22ce46388b295ef) (w 0x1dc45e848c78e4a 0x17742e98a1e97a3 0x1ad435b8a3a97cf 0x2fae309873497d3))) (q (q (w 0x28c2539c73514e5 0x170a5f6ca370c56 0x14940cb4bef80aa 0x1c8425b866897e3) (w 0x2fce3538756896f 0x125fac42b0b19 0x1f409b479b8f36 0x1f60cd815f02c6)) (q (w 0x23f25fbc5470961 0x2be25fcca7d0546 0x151c55443a18742 0x2400381229553) (w 0x2be631586608247 0x2fee150829f11ed 0x30241ac8371069 0xa7c47c4bfd890a)))) (q (q (q (w 0x30063f8875697ff 0x300e47d82a314f5 0x301647782a3146d 0x161a43fc8b510fd) (w 0xd4c12448b58a4a 0x164c2de435386ba 0x302631485c6980f 0x23a647482a313d5)) (q (w 0x1d0a605c4ef1169 0xd1c5e04c0d8e0a 0x2052607c8ff11be 0x303c4a148158e0a) (w 0x1d6432187f0981f 0xd1c48c4c118eba 0xd1c4884c1394ca 0xdcc3ac4c159452))) (q (q (w 0x17742ec8a24982f 0x306e353859e9833 0xe743ac4c1d8e66 0x1d7260fc7f10492) (w 0x2a623adc75b0d42 0x15c594475d88ba 0x2ca602b8bbc9533 0xb6a10ac1d50429)) (q (w 0x181438d42db83ae 0x194630086508e37 0xfe2326c6010c99 0xf541fb43f987aa) (w 0x125e1eb849687ef 0x8421f1c3d307c5 0x754109421183aa 0x193e300864e8427))))) (q (q (q (q (w 0x7c2313c5ff0c4d 0xcac06841f183a6 0xcae3008bd681a3 0x183a308c5f70c21) (w 0x734101460f8bee 0x8160e682048407 0x18e21f7c3cd07dd 0x17ec2c846398bf2)) (q (w 0x78e0e581e28b23 0x2b920f2c1cb03c9 0x1b1c5b64ae58d72 0x2e763638b9c96db) (w 0x2a6a560c1bd1581 0x1b3c3a24bbd8daa 0x2b6636c8ad897af 0x30725d0c1031741))) (q (q (w 0x1b5c40a4c1d8d8e 0x205636c885a8daf 0x2d7242dc1b11709 0x17e45ed4b5d8db2) (w 0x10762e7841c970b 0x1254bc1cb152d 0x1e3c00247978f2e 0x163ca80048f1f)) (q (w 0x322014c79f0051 0x1fdc11b40c98f7a 0x1e7e3fc82368f2b 0x95211bc7fd046d) (w 0x201413c42559006 0x9e640382788f7b 0xc823fbc8210641 0x209419047f99046)))) (q (q (q (w 0x1ff642384068643 0x101a401c849080d 0x213c2034805909a 0x101e4288406900f) (w 0x1642224c8530891 0x21e42c8482190ee 0x208e45486948b23 0x1f5a34ac8ab0d29)) (q (w 0x23443fb47d791a2 0x112646884488fef 0x1fe2014c8c50051 0x231441147f9918a) (w 0x1ee645187b89047 0x1ef212ac8a304a9 0x21d43dd47bd9146 0x32643a80c88f77))) (q (q (w 0xc8213cc83704f1 0x22f44484321906e 0x1e5645e8794904b 0x1f723fec8bd0ff9) (w 0x22fc3c747dd917e 0x1e7e45f879e8f1f 0x1f7a401c8bf1005 0x22b43f347df915a)) (q (w 0x20de45688648fcf 0x1f82410c8ad1041 0x225c44347e1912e 0x1644b8004908f) (w 0x201211bc897046d 0x21c43d94805912e 0x1f3e43887ce8f67 0x20e23ecc8710fb1)))))))) (q (q (q (q (q (q (q (w 0x21c43cb483990e2 0x201e43888068f2f 0x623e8c8290fa1 0xf5c00c44118822) (w 0xf4e1e9801887af 0x621e4c3c90031 0xf6400c43d587aa 0x102e205801887b3)) (q (w 0x6220ac4150031 0x27d400c4829930e 0x21364fc80189093 0x62427c9db0031) (w 0x285c00c48519426 0x2196505801890a7 0x62438c9fd0031 0x281400c48759382))) (q (q (w 0x21e6500801890ef 0x62443c9a50031 0x5c20b4019921e 0x22464ac8416802f) (w 0x105a006c00d082d 0x25b444840138026 0x3460eb80d0882f 0xf620ebc9570791)) (q (w 0x7442c843c983b2 0x16460e8882087b3 0x2122410c9491051 0x2584426482992ba) (w 0x21364aa884e9093 0x214a427c97910a1 0x25c4432485192fa 0x21964b2887090a7)))) (q (q (q (w 0x21da438c95110e9 0x25a443c487592d6 0x21e64a6888690ef 0xeda00cc9030031) (w 0x221e1bd8aa515be 0x2482448c3811611 0x204a44bc33f0682 0x784451c2c9058e)) (q (w 0x283a454c2df05c6 0x29bc0068013002e 0xefc3d0882c9157 0x38c35f833f0a16) (w 0xdec08182f4915b 0x185423f8670917b 0x23161c68aa4917f 0xb1437a880105c5))) (q (q (w 0x1bd458283ba9003 0x2862481c38111a3 0x255625f890f8986 0x2d6c3ac828b074d) (w 0xdec4eb49598e1e 0xa94584495d8702 0x261e5838a8492db 0x26961a08347120d)) (q (w 0x152c4e0c4790b05 0x24d41bd89c293b7 0x221e19f888693eb 0xdec1628ae71549) (w 0x27f619f8a8493f3 0x2da500c4610181 0x204a502c27d0512 0x1d620fec1f703fa))))) (q (q (q (q (w 0xaac12448138e1e 0x149c58742ab856a 0x119423584068a4f 0x282e35484b488cb) (w 0x1982509c2a1077d 0x88a50bc5f70bf2 0x2da2573c1cd0396 0x2c1e38885530922)) (q (w 0xb4c249811901a9 0x1842584c0ed027a 0xbd2446c807111a 0x1ba44094b0f859a) (w 0x2f6e0fd85ae96d3 0x2132610c4350e6d 0x308e0068013002e 0x2142612c1f905ed))) (q (q (w 0x309e53b800d0026 0x1d12614c62b0b55 0x22c0604c2b870e 0x17f43918a708117) (w 0x15642584c2d8bee 0x30c63848724985f 0x1ba43af433b8676 0x9ac13687429867)) (q (w 0x30de08f84b4986b 0x16ba61cc76316b5 0x9ac1794c3b8d22 0x30fe19a8c30987b) (w 0x3106024804b0b5d 0x310e541855b1285 0x19e2622c37305e5 0x1c345eb46798c76)))) (q (q (q (w 0xf41e94c4786ee 0x89601282249893 0x3122625c6c91475 0x3e42584c4983a6) (w 0x313e08f82fa989b 0x308a628c5250961 0xf946284c2393d2 0x1d0a629c0f918a3)) (q (w 0x19045ad4c558e1a 0x316644088b698af 0x18e262dc61b158d 0x4c43248999132) (w 0x31765228017001a 0x317e1de86c5044d 0x1d1a630c8350775 0x2b6c3a3c7490d0a))) (q (q (w 0x1c4c39d4749877a 0x3196568874698c7 0x2ab417a868f15b1 0xe446084c679522) (w 0x21ec1134c698ede 0xab41c88c0090f7 0x1d12600c76f056e 0xf942584c6b955a)) (q (w 0x2d2c5bb4c6d81f2 0x1cd2637c37d1697 0x207c4414c718e26 0x14141a38b7e98e7) (w 0x2e1e5c383ba96ff 0x89c362c6c5076d 0x29dc00b8c2698eb 0x31de36c8742984f)))))) (q (q (q (q (q (w 0x31e651e855b126d 0x31ee515855b1269 0x24c263ec8db0e8d 0x2b1a63fca150ab6) (w 0xab41244c818ec2 0x1d5453b42b7856e 0x170a641c6010c0a 0x2752642c4b90d5a)) (q (w 0x1b745ed4c8789fa 0x5c00988529913 0x2a4417a4c8b94d6 0x1b646334c8d9056) (w 0x182c5cc83be98cf 0xdf46334b99868a 0x16f4143821098cf 0x20ac1de4c8f8b86))) (q (q (w 0x317a648c37d18ce 0xa2c3264c9383f6 0x325e5b48b5b192b 0xbc2610cc211901) (w 0x326e2588c9981f2 0x125638284950779 0x1d0264ec49307ad 0x23c0bc4c9f8e0a)) (q (w 0x14c41c087489943 0x1b843b387009947 0xde40ff82f2994b 0xac05e4ca78dba) (w 0x15442574ca9817e 0x16f425485be9957 0x32b6370873f0953 0xfe2657c3410e45)))) (q (q (q (w 0x16d62da8cb188aa 0x17422984ab07ed 0x32ce067814e8957 0x6540c982890155) (w 0x32d641188d28513 0xeae1d58241075d 0xcc21b816f0125 0x5be05c80bf04b2)) (q (w 0x1cca12cc52517ad 0x18ec60043af8ef2 0x1541fc44378dce 0x12cc25a85451803) (w 0x32e6089831e996f 0x166a5f7c05317dd 0x185433d4cbb8c2a 0x30266048746997b))) (q (q (w 0x234a65fc1170965 0x84a5b2c70516ca 0x330602f82870b76 0x12d4259845307f1) (w 0x16aa661c6e50926 0x1d1a1f3c62d07ce 0x17444c84cc58c56 0x2ac0cb4cc79312)) (q (w 0x332638687448157 0x1662665cb0d0b61 0x265a666c61703d6 0x3bc4104ccf8bae) (w 0x121c2df4cd181d2 0x164c2cc44878b7a 0x17942c9879299a7 0x17942c9848699ab))))) (q (q (q (q (w 0x33664c88cd78dc6 0x204a596c6d51659 0x63c0b94cdb8dc2 0x164c358418d831a) (w 0x12bc1fc8cdd8d86 0x13a427584130dca 0x337e16e80d109ce 0x2762670c7830b0d)) (q (w 0x164c1fc4ce3862a 0x339e3ba858699cb 0x337c674c30f1345 0x33860e48ce099bf) (w 0x27fc675c4c513e5 0x14dc40a84a699db 0x205626089f28a6f 0x221a677ccdf13f6))) (q (q (w 0x24c448688eb053e 0x6640db81c1038e 0x161c4ec89a3130a 0x27fc18a830f062e) (w 0x27ec27084e719de 0x1d0a443c9bf19be 0x234c46083b9171a 0xd0441188a7105a)) (q (w 0x1c141e883cf058a 0x1aec6748b8d86fa 0x276450a8a091422 0x33843b4877f0eea) (w 0x12ec4ff4cef8dbe 0x1384273888719de 0x26fc66f89f713f6 0x1dd40db8586910f)))) (q (q (q (w 0x339e67389fe99bf 0x33be3ad828d032d 0x27dc678c4c913e5 0x221c67aca0d19e7) (w 0x21c0778178910f 0x33e6242858899ef 0x1c141be88a70f45 0x160c0cc876d142a)) (q (w 0xb141e883cf0b0a 0x142c5a547a38682 0x6640e0890d068e 0x1b9c31d875499f7) (w 0xd044538b7899fb 0x2de61e883cf058a 0x2a7a5e4c5451791 0x6dc0a44cff8122))) (q (q (w 0xf3429b4d018382 0x1cca29bc103079e 0x1d6a681c6130d8e 0x75a682c6410a96) (w 0x11e4683c017001a 0x342e22881969a13 0x38c1714d0d8b16 0x344637684b49a1f)) (q (w 0x2f6a689c13d1219 0x34225edc3d1079a 0x153c3ad4d0988fe 0x345e3ef81e29a2b) (w 0x32689cd131261 0xc9460f8c210aba 0x5340a4823d0482 0x1b843608a0712ae))))))) (q (q (q (q (q (q (w 0x1cea60fc70f0ec2 0x21541dd4d198c3e 0x38c19f86bf093a 0x215667483cb079e) (w 0x3bc0bc802b0261 0x33ae67589f69a37 0x16342a6842b0019 0x347e3ba8cdf1a3b)) (q (w 0x4c4213802f1839 0x16342a6818f001a 0x14740b48cdf1a3e 0xc940a7814d0362) (w 0x161a0c7c775140e 0x1c4c0a781b11a3a 0x281c28e87390e6e 0x337e0c787750d82))) (q (q (w 0x11ec47581a310a9 0x13bc2a6837d0b16 0x1cdc28c800d036e 0x52460f832d142a) (w 0x63c66f890d029a 0x27dc67589ff0eea 0x1b0444389bf140e 0x27640eb8cf3141a)) (q (w 0x63e6798a0d062a 0x12d20ebc47b0b15 0x5c196c4b308a6 0x1b9406780d3140e) (w 0x337e3608d18983f 0x69450a837d10a9 0x27fc4fb890d1902 0x13bc28c851f086a)))) (q (q (q (w 0x276460f86c119be 0x33ae0cc8178983f 0x146468cc81513fd 0x6946894cdf99be) (w 0x15340eb4d138342 0x6740d1893111d6 0x1f4c0af4d1d8332 0xcfc35f80e305c6)) (q (w 0x347418789a3058a 0x1dd428e890d13ee 0x4cc277881513fe 0x1cdc3ba8d189a3b) (w 0x337c00b86c11a3a 0xc544ec8c1f13f6 0x20241714c1f940e 0xcfc35f80e3114e))) (q (q (w 0x337e1e883cf058a 0x24c268cc9f719d2 0x3464486813d0a6e 0x1ce268cc37d0db2) (w 0x151400b85190c3e 0x1dd468c89fb0966 0x346606780d3140e 0x12cc25a84530abd)) (q (w 0x1b64498853713f6 0x120c33d4537942a 0x282430f87730bda 0x261414f82a111d6) (w 0xcfc14889a3061a 0x236c41a83bb077a 0x14942ac8745002e 0x27ec25989fb140e))))) (q (q (q (q (w 0x243440a837d0db2 0x27fc6898537027a 0x33c069837d1a32 0x1c0c3878ce3142a) (w 0x261229bcc1f0d42 0x1d8466d48158be2 0x336e3718700983f 0x1ccc42b84ef0939)) (q (w 0xb8c38187751022 0x1afc0718cdf13fe 0xf2c1e789f70976 0xb1436f832f0d82) (w 0xb8a66fc30f1346 0xf3c35f80e315ee 0x34664fb8af78796 0xc3c1b4826319bd))) (q (q (w 0x2764192813d121a 0x14942958ce699bf 0x22f440e879d094e 0x5940b589a3058a) (w 0x24c40a5810306ca 0xf3c1e686df19be 0x330a0b2c9d9064a 0x1d842af452b8bca)) (q (w 0x4f429587010eea 0x12cc25a84530d82 0x114e06780d30dca 0xdf468984ff10a9) (w 0x5ec18f8c7f13fe 0x1b94259890d0296 0x114c4fb80cf01a6 0xc544ec816513f6)))) (q (q (q (w 0x26fc0c78537064a 0x5966798a0d110e 0x2f6a0c7cbc51405 0x27da229c6dd0baa) (w 0x32341dd452b99da 0x243407189a28a6f 0x35c09881ab061e 0x207614f83bc8f3b)) (q (w 0x27644d181fb1769 0xc5c18a830f130a 0x281c68448558dba 0x8f41948c1099bf) (w 0x162c58b81c10296 0x2b62673c95719be 0x337c3d14d098e0a 0x2e345bc8a0909de))) (q (q (w 0x1b6418789a30d7a 0x1b7c5a747a38e0a 0x27ec1bd8103154a 0xf342a785471262) (w 0x3422552c525079e 0x285436c8705196a 0xf441e78525154a 0x305a552c6bd058a)) (q (w 0x20d441183b90e06 0x114c36e888310fa 0x1c042f289f31406 0x339c50482a10d86) (w 0x1e8c50a86e10ed2 0xb1435e8341154a 0xc5c18789851346 0x16aa3d1c3d1079e)))))) (q (q (q (q (q (w 0xf343158bbd15a2 0x1e8c4df4ad187a2 0x14ac0b28a11110e 0x28346718cf3141a) (w 0x1af4411416599e6 0x276418489a3058a 0x21f444088d71a12 0x1c1436c83d1079e)) (q (w 0x268c55289d88f47 0x2f6c4c2830d0626 0xc3629286d90f46 0xc4e37185e916f5) (w 0x1e8e37185e90e01 0x280a443c5e50e01 0x1b843804b798bca 0x1742594c178ed2))) (q (q (w 0x146c2c34cb5895e 0x4c418786ff01ee 0x4c26289ff1a02 0x124402a83f313e6) (w 0x3c5038cb50962 0x27dc08a86e5000e 0x151c1868a1499cf 0xc3426289fe861b)) (q (w 0x339c2f28a0313e6 0x26fc50885c913ee 0xfcc258430d82ca 0x4c689c11d19cf) (w 0x3c28e85190292 0x52468085868293 0x32d4248800f140e 0x27cc26289ff0eea)))) (q (q (q (w 0x6841de41498dca 0x2dc44ec4d0186f6 0x31fc18783151346 0x207c0a481fb10aa) (w 0x17244c28bdb1106 0x27dc2f28a030be2 0x5260b289bf061a 0x1c044fb877519d9)) (q (w 0x2b42186c6e50d82 0x1e744984ad18b9e 0x207c3d4885505c6 0xd044f984531106) (w 0x26144ec8055058a 0xc5c18a84b11346 0x284435d8115061e 0x2c7a186c9f7061a))) (q (q (w 0x2c9c63f885506f6 0x2a941a089ff09fa 0x7ec18789a3058a 0x26123cec9f70d76) (w 0xc343ce8855862e 0x31942d5479d99c6 0x276450a862b06fa 0x1dcc3bb87611412)) (q (w 0x28242e789848eef 0xf441e68776954b 0x1ddc18b8aa48eef 0x284436087010ee6) (w 0x26fc18685250f3a 0xc360a486e502ca 0x16f410684590c9d 0x1dfc38047778b86))))) (q (q (q (q (w 0x1a743bb879d8dca 0x16c5fb84b50962 0x2a9637283f50b86 0x166258fc4c513ed) (w 0x2c7c4ff4c7f8c26 0x280c2c989f3154a 0x5260b28149061a 0x16f402d87530961)) (q (w 0x1b9438085930b86 0x16c25a430d87ea 0xc3434d869d0b86 0x28542f283f50dca) (w 0x52436e86d91406 0x221a0a4c165137e 0x7c20b2c6e30d86 0x125a186c59d0c46))) (q (q (w 0x1af45c6488789d2 0x2e360d88586963f 0x27da175c2eb0b31 0x1d62676c9fb097a) (w 0x1b8464ac755192a 0x220c40f8b6a9a3b 0x18ac56885b30d1e 0xdf40fd83d1079a)) (q (w 0x2b4667689f28b67 0x7ec5ae41498292 0xb1435e82e299db 0x348619f82e29a3f) (w 0x348e35086a91969 0x1bd25facbf50e71 0x1b4c1be8bbd0cfe 0x5260a48cf49a4b)))) (q (q (q (w 0xb8a67ac2c51045 0x4c66f4d27858a 0xb4c24980d499bf 0x160a694c10d01d6) (w 0x4c6834d2b8a8e 0x31c63098c709a0f 0x337e23c8a0719bd 0x1bd2503ca071a0d)) (q (w 0x9f433b4d07915e 0x339e08a8ce69a5b 0x9943134d2f8a8a 0x2c4629f8b109a63) (w 0x281a5f5c6c717d5 0xee2699c53f0a8a 0x1c542764d3586fa 0x113c3ad4d378a82))) (q (q (w 0xd3457b4d39889a 0x40c5a788c495ef 0x2d3e1c682f4918b 0xc3c4d182c515ed) (w 0x27dc57bca11121a 0x34ee27785190a36 0x2c7a69ec4bd13f5 0x28244ec8b1f8db2)) (q (w 0x1dfc3c18a151422 0xeda69fc7690eea 0x261414f89f7164a 0x24341bd833f062e) (w 0x7044ec893111d6 0x6640e481b7038e 0x268c1628d3f0b1a 0x3242592cd3b061e))))))))) (q (q (q (q (q (q (q (q (w 0xd145c54c918542 0x146c0d885849717 0x283459289be9a77 0xdf417a4b2599e6) (w 0x2f1c5064d41858a 0x16cc6714bc799e6 0x1b7418b85b3930a 0x280c6798a0d137e)) (q (w 0x1b8450a4bc7978e 0x28343618701178e 0x2c5c4984bc799e6 0x268c4df89d9176a) (w 0x2f6c441881f062a 0x172418786dd03f6 0x26fc6798a0d178e 0x28345e38a15102a))) (q (q (w 0x17c4506481599e6 0x28342d98bc719e6 0x26fc36e881519e6 0xa9423a86668b67) (w 0x2f1c2d98b78902b 0x24c22d9ccf3141a 0x150c441ca15118a 0x14941e783cd0a82)) (q (w 0x15342a58882918b 0xf3c1e688c5140e 0x33a469989fb0a4a 0xcfc68c48838dba) (w 0xc540e089d9121a 0xb142778cf3141a 0x162c18789bf1346 0xc4c50188830b06)))) (q (q (q (w 0x283459285b31412 0x189a189c9bf19e6 0x34fc67445b384c6 0x283418989bf1107) (w 0x124465a431399e6 0x13bc28a8af6918b 0x33ec4418586921b 0x26fc69b8a1506fa)) (q (w 0x33844ec86bb0292 0x34f2441ccf3141a 0x27dc48688830922 0x33cc50689bf13e6) (w 0x171c50148838e3a 0x2c34113845303e6 0x1014422883d0fea 0x23ac2ed82a300ce))) (q (q (w 0x113c2258a0913e6 0x220c5038cdf08f6 0x11844df83cb079a 0x7cc0c748838626) (w 0x1fd4586822708a6 0x19c2028845107a 0x23ac2ed818f8546 0x11ec2258a0913e6)) (q (w 0xf2c1e68a0719be 0x24344fb484588c2 0x220c35386ad09da 0xc4c422871d0292) (w 0x21164df8cf3141a 0x33cc50686e515a1 0x63c4754845908a 0x11ec2258a0913e6))))) (q (q (q (q (w 0x144c0c7ca0719be 0x172423083cb079a 0x220e3ba86c10e02 0x11841e583cd031d) (w 0x19b40e38488831f 0x63c20987110e66 0x1c042e488830b0e 0x1dd43608313137e)) (q (w 0x33cc50688451422 0x114c5748662831f 0x23ac2ed82a30c56 0x337c23d8a0913e6) (w 0x1ccc2768607140e 0x1b042308149137e 0x5266798a0d0eea 0xa8c229806710f5))) (q (q (w 0x28244f988eb0bb6 0x144c5038cdf08f6 0x285450181fb0292 0x1a8435286e10dc6) (w 0x26fc4228a11031e 0x5261898cf3141a 0x280c0c7c6e319b9 0xbc417a81fb0586)) (q (w 0xe34253885f103e 0x150c50a89310206 0x1b7c271854109ca 0x34cc22689fb140e) (w 0xf3c1e681490a4a 0xc4c6798a0d137e 0x5266798a0d10aa 0x2c342298cd51405)))) (q (q (q (w 0xf340338405107a 0xc5c4c285db0796 0x11846798a0d137e 0x28244f9842b084e) (w 0x52424088eb08fe 0x199a0a4c52b0626 0xd0417043138542 0x138e40f8c7c88a7)) (q (w 0x302272c6e516f5 0x2baa295c483011e 0x1aec5a5466d86ca 0x20f60d283ba8d4b) (w 0x12ca422c3f9095d 0x33c450648558922 0x217e4fb8149060a 0x2baa43dc4610b11))) (q (q (w 0x1bc417d48838ef2 0x184c3b1873291d7 0x1ce2486c6c70e1e 0x10342af49318646) (w 0x26fe2a58c568abf 0xf361e883cd1851 0xbea4ecc25f03e1 0x28ea4fbc6eb0746)) (q (w 0x280e5148a4b097a 0x4c00680171091 0xfd464e4a07946a 0x285637684b10966) (w 0x2b4628d808f02e5 0x16f2574c2810c9d 0x134c2034af78dce 0xf40f84b25884a)))))) (q (q (q (q (q (w 0x16643c9825d16f3 0x184c57587330d4e 0x9cc1014b7b8ee6 0xf9a5e3c5ab0b5e) (w 0x68446f43e78b9a 0x19f417a4bdb834e 0x2dcc631467d8d06 0x3943cd4c298492)) (q (w 0x12445884c5781ba 0xca40a64b118a26 0x17442eb8a6098c7 0x98c191824898fb) (w 0x322a64ec7370e66 0x2c92645ca6b001a 0xb8c39180250f36 0xb8a66ec2e10e4a))) (q (q (w 0x124465548a39146 0x318c0c94cab8dd2 0x338608b84b099bf 0x1f7c0828c2503c5) (w 0x338e3ff87fb0f2e 0x1932674c2510e55 0xb82678c28d08ba 0x2a54577834b19d2)) (q (w 0x8e4120836a99d3 0x72c0e7845299e7 0x33ee260895a88a7 0x122c41186bb12bd) (w 0x14a44b186e50966 0xdf440b8b5d0a4a 0xc144a786d916d6 0x254c0e881cf039a)))) (q (q (q (w 0x66409841d18e0a 0x20ac11083bd00c2 0xdf440d8a910f1a 0x251c4a782a116d6) (w 0x73c0e68317060a 0x1dc4a34d198396 0x238615282a111c2 0x1dcc4b780d71a31)) (q (w 0xc544a981d112ee 0xd0457e845283a3 0x884359845295fb 0xc5c4a589470d7a) (w 0x23840e581cd061e 0x25bc18a895300c2 0x25ec3b089770ece 0x1af457e422183a2))) (q (q (w 0x4c40cc830f1296 0x251a470c31512a6 0x23841508afd862e 0x1d844b789770442) (w 0x254c0e8897b0ece 0x25ea0e8c0d7062a 0x1dfc3b4896f1a32 0xc544a981d112ce)) (q (w 0x20ac1dc41d181ae 0x114e35e84528443 0x114c470c30f1295 0x33ec4b3877512ee) (w 0x1b7c17b881715de 0x444089894f12c6 0xc544a981cf039a 0x684648411181f2))))) (q (q (q (q (w 0x25ec4b3896f0a62 0x25dc3b087750ee6 0xbc440b8aef08a6 0xc144a3894f06f6) (w 0x44449281cd062e 0x238418a895301f2 0xfa42d7411183a2 0xd1c0ce88d083a3)) (q (w 0x24962a38ce091c3 0x32463c688b70de9 0x316637a8c590b59 0x2fa67dc19d0775) (w 0x257a68cc485038e 0x25cc4ad8d338992 0x34fe1508ae69a7b 0x16b2683ca911a0d))) (q (q (w 0x20643a14c6598ca 0x3516238895a9a87 0x12e26a3c43107c5 0x16b26a4c75f0d52) (w 0xc3c69e4d4b961a 0x353622a83f69a7b 0x1bd23d5c7ab0fd5 0x18ec6564d4f8bb2)) (q (w 0x257c25e895a9aa3 0x35563bc8d029aa7 0x2faa580c32f1601 0x1e3469f4d578ec6) (w 0x4441724d3f9036 0x252c35f81cb039e 0x147439b41119a7a 0x38c19789011ab3)))) (q (q (q (w 0x72c0e782e505c2 0x240669e894b0d7e 0xeea6adc44d0b19 0x17a46a84d5d8702) (w 0x1b942f687009aa3 0x357e3618d5312c6 0x358638288cd0e49 0x25ec3d4834109fa)) (q (w 0x1d9c088897712ce 0x1afc6af87730efe 0x357e4af8d3d1296 0x1e046a984e512c5) (w 0x13962f68d5f12a6 0xa8457385db12b5 0x203c3c684e512de 0xc544a94afd95fa))) (q (q (w 0x257a57ecafd1abf 0x2dc2088cafd0222 0xc5c4a789471a7e 0x34f44a581cd060a) (w 0x7362e484e512de 0x22944b38d450cd1 0x32043fa89010c0e 0x25ec573832f0e1e)) (q (w 0x251c0e682a105c2 0x72c0e786c1062e 0x257c35f84e512de 0x172457e8d3d1296) (w 0x114c4bb41cb8222 0x34f44a581cb039b 0x7320e5cd5f15fa 0x254c08887010d82))))))) (q (q (q (q (q (q (w 0x1b9457e81cb062a 0x354c4b18d3d1296 0x72e2a385868223 0x256c0888d3312e5) (w 0x7366838b6e8223 0x19ea0e7c03d07c5 0x2fd2229c61908fe 0x12142c544e58a32)) (q (w 0xd7c5794901838e 0x252e2e586f4928f 0x3440a0871b0d61 0xf442c8494f976e) (w 0xf661e883d88b23 0x32024a9c4391a61 0x1dec4a3495b8d82 0x257e3b689da928f))) (q (q (w 0xc7a243c6e3090d 0x1b1c638431f8dca 0x259e0e18ad092c7 0x2c921e6c6d50799) (w 0x1b7c45e496f8bee 0x25ce0078cc2917b 0x20024bbc70f1841 0x17dc44648018da6)) (q (w 0x25ee0d28b7e911b 0x328a4edc6e9192d 0x172c6924ad18342 0x2bce3618b7a95cf) (w 0x261a481c6cf1205 0x1b3c44849878da6 0x2bf614e8b989123 0x17062e086a30b89)))) (q (q (q (w 0x20022e2c76112ed 0x17b457948018d72 0x2bce36a8c6492ef 0x2c9627884fb080d) (w 0x331a336c51d0cd9 0x1d945ad4b7b97ce 0x2e663b68cf896ff 0x73a5fac4310e71)) (q (w 0x2d7c2d64c21885e 0x9ae136826b16bf 0x2142632c5471201 0x3da638c115021a) (w 0xbda640c00f000e 0x275a64bc0fd059a 0x1ac2651c6cf0da6 0x1d7a3a8c7510e9a))) (q (q (w 0xb142b54cc38c8e 0x331e6ad85868ad7 0x1cea67cc76116b5 0x151c25c4d258a3a) (w 0x146c2c44d318dd2 0x9cc3334d3388fe 0x32341dc4d3d84d2 0xdf436c82c51a7f)) (q (w 0xbcc02481069a8b 0x1542584d5385ea 0x2aec37a405180a2 0x356e3678a8d1577) (w 0x242a481191429 0x40c1784d5f802a 0x11ec0064d63871a 0x1dcc5614d658902))))) (q (q (q (q (w 0x44409b4ac38dca 0x1f6088807c826f 0x2e1220ec1110839 0x4444544b858222) (w 0x7f608881fc9153 0x123c5c1110f15 0x4443c740058222 0x1e6e088879a8f1f)) (q (w 0x1e5a3c8c1110f21 0x4443ff47978222 0x1f5608887d48fff 0x1e523fdc1110ff5) (w 0x4443cf47958222 0x8de08882368f3f 0x228a3e3c1110f8d 0x44466e48a38222))) (q (q (w 0x315e0888c5699bb 0x2e7a088c11119c5 0x13145134b9f8d12 0x140c2b74ce39472) (w 0x3a40778a0e9acf 0x2e7c0d08b829ad3 0xe0429887450cfe 0x1e5c3f482049ad7)) (q (w 0x35be5438ce29adb 0x61c0c480430f35 0x35c606f815701b2 0x35ce0c380430311) (w 0x262a6bacc570272 0x35e64cc8d77898e 0x359a6bdc7970ffd 0x26409c84cf08e6)))) (q (q (q (w 0x1edc3e5884b10d2 0x219a239c7910f36 0x1f2e26785e1108e 0x11ac26788371095) (w 0xc5c66c486988e2 0x314063818699b3 0x4e43e487be818f 0x7745a247c981ce)) (q (w 0x1c342fc8795168b 0x6840c582770e8a 0x359e29883810e8e 0x4dc2d781dd19b1) (w 0x100423383fd008a 0x17e431484cf08e6 0x11622382770de6 0x1edc425846d0131))) (q (q (w 0x11425380470f22 0x55c2b78d6710c2 0x62c13b84470f92 0x1a2c2fc8687030e) (w 0x31c5868859004a 0x1d1c29387d70342 0xe0429887450e1a 0x7742f08bc6808b)) (q (w 0x22542fc87fb0c72 0x78c2ef8226808f 0x9cc44287db0133 0x11c11a863704da) (w 0x1194425846d00d2 0x22143d685f90882 0x4de2238188808f 0x15bc28181571096)))))) (q (q (q (q (q (w 0x1e5c3cd87e9008e 0x130425181010f22 0x1d1c2fc8b9f117a 0x1d14386868b0a4e) (w 0x68406387bf01ce 0x11e01283810a62 0x55c6b88137080d 0x336209bc5f90a06)) (q (w 0x12431c826d18be 0x200c3c888931882 0x100423384031096 0x4dc2b7844110d2) (w 0x21840738047099e 0x1a2c2fc86290f7e 0x149c3a280250de6 0x14c40d080c70e8e))) (q (q (w 0x9b404c40478702 0x310204cc2350c6e 0x1fec31c81dd0f96 0x20dc3ee88470132) (w 0x119c267886310ce 0x15bc22088690ffa 0x10c0c487c902ae 0x1e2c08080490082)) (q (w 0x17e40228047104a 0x2c3401286f30d16 0x1f5c54881a1018e 0x1d1438687470a4e) (w 0x62a022c3810a62 0x9cc13b80990082 0x1f343f08847046e 0x11e2fc8d730272)))) (q (q (q (w 0x1ebc13980690131 0x1e3c3fd87e31112 0x2d1402387910f2e 0x17e4298846b08da) (w 0x1f446ba40478de6 0x15bc2208047080e 0x114262849b01c6 0x1d1438680250bf2)) (q (w 0x1f5c06387470a4e 0x217c1c085310342 0x20bc41987ef10e6 0xe040d083bb1056) (w 0x6845c08d6f1ad6 0x14c43a2867f173e 0xfac2d740458702 0x28c42628a1e808f))) (q (q (w 0x2662628a3080d3 0x1b3c6718cd700d1 0x1d1c31480450daa 0x236a022c5310702) (w 0x6841c0804518c2 0x78c3cb87e2808b 0x1fec3f3820280d3 0x4063708cf8818f)) (q (w 0x299a09bc4710ccd 0x21da09cc6e10dc6 0x294c00b800d0026 0x80e3cd84068317) (w 0x2dba139c6910b59 0x7fc31b838b1a86 0x1bc408d84b284ef 0x10bc5fa43eb8926))))) (q (q (q (q (w 0x1006355869e87fb 0x110636786d114cd 0x5e2223c1c90b19 0x532233c26504c6) (w 0x4c20a6c0d309d2 0x143a235c11500a2 0x12c2236c7fd10d6 0x1a2239ca1507f2)) (q (w 0x1a617082e3004a 0x1c41558089016d 0x8e412083688557 0x129e13686388947) (w 0x2bbc28580e31755 0x10ac2c244cf952a 0x2b7c54244e9886a 0x343a281c37b05ea))) (q (q (w 0x28b2287c6bf067e 0x149e4aa8a1b0992 0x80a2efc4c91445 0x2d8c114420387ba) (w 0x165c0e785988bc3 0x103e30185ff081e 0x16fa301c1f30b8d 0x17c2de46878bc6)) (q (w 0x177c51a469f8b7e 0x1eb65d982268bbf 0x7ec5b747af96de 0x1f263828a9a8f6f) (w 0x2e123e5cb030de9 0x1f363a18a8b0a6a 0x1bd23e8c4c70315 0x8a23eec705118e)))) (q (q (q (w 0x177c53747e19922 0x1f8e16d86b08bbf 0x162a207c6c3081d 0x182c3e347e788c2) (w 0x1ff60fd82268fd3 0x297a359c6b305c1 0x2de42cb48258bca 0x148c2c348378b32)) (q (w 0x216602d8210908f 0xbca430c19d1121 0x22bc40f8aad173e 0x129417848679176) (w 0x1b843608aca894b 0xcc419e87d490d3 0x221656983b890d7 0x18d4444cc5712dd))) (q (q (w 0xb8c3918b770402 0x2a545b7874315b2 0x20b45488aad15de 0xdf416283b91056) (w 0xd0438286bf0daa 0xb1c16481fc912b 0x7ec61d8b6a918f 0x2c3445d881f0daa)) (q (w 0x1e3c571496f915e 0x1f7e3ef87fa9447 0x28d638384f50e41 0x2d72529c1130961) (w 0x219c37a86830cfe 0x29ca537c52514bf 0x17fc302832f0682 0x12d460081308bff)))))))) (q (q (q (q (q (q (q (w 0x129640f84a494e7 0x1b5445d896f10ce 0xfe254dc1fb06fa 0x18bc3e34acb80be) (w 0x2a44150822095c7 0x2d1638287228443 0xb8c17a80c500d1 0x2e2c10082c50f6e)) (q (w 0x1c1435e834116e2 0x2a5446d87a9103e 0x2d8e1be87c911a6 0x2e2e20785ed14d5) (w 0xee25d5c1db0451 0x1edc4124bb3865e 0x1b7c412c82b1522 0xa842ff8a450772))) (q (q (w 0xe9c4ca89b30ab6 0xc1418b830f139e 0xdcc5c5831513d2 0x181453b8c830eae) (w 0x1bfc12382430c02 0x90e20786f90dfa 0x2d8a123c37d1925 0x2b6c1dc46018daa)) (q (w 0x1be636a87c90c0b 0x103a522c05907f1 0x20941dc4a778bda 0x17fc53b8a6b0542) (w 0x26544d986d906fa 0xc5c18789e9139e 0x1bfc1218315060a 0x167a121c40f0dfa)))) (q (q (q (w 0xb1c170440f83b6 0x14b431a87408bff 0x1d063ca888a8dfb 0x3152412c1fd0b5d) (w 0x7e43c8499586ee 0xee24e7c7fb1367 0xce439149e98542 0x18cc3fd4a6b8e12)) (q (w 0x2d8e3828b2c94ef 0x1ad43678abb1515 0x2f1e14e83b89717 0x93432f4bf5868a) (w 0x1e7c3f24c018cce 0x30ee20d86688fcb 0x197a620c3730775 0x2a5430487210836))) (q (q (w 0x106e45b88a11162 0x1ffa102c7e50409 0x65a3f2c37f06ee 0x2f745de4c619652) (w 0x90e12185de9907 0x16c22efc29f0771 0x1a2c2d64c9183e6 0x33663158b2d1927)) (q (w 0x1fea67cc1050f21 0x8641704d179a2e 0x207c3d483b916de 0x143e24d43906a) (w 0x3943c84d539aa6 0x111421f86669acf 0x35ae3b28812887f 0x1446402886d0a21))))) (q (q (q (q (w 0x201628a851b1845 0x89a336c7790cd9 0x8dc413486d8542 0x184c244423786a2) (w 0xa8450b435189ca 0x35c610785c2904f 0x237a00ec01d0449 0xb7a112c1b7038e)) (q (w 0x30aa46fc1dd067a 0x18cc3a34c2b8e1a 0x33261c28cc89aeb 0x2a5e16281dd152d) (w 0x178c31d859315ed 0x35fe37582fa9afb 0xa5614d82950ff5 0x212a14dc4250c21))) (q (q (w 0x2afa6c0c50709ea 0x14744884d838d8e 0x14744844d85943a 0x17fe19c85fe9b0f) (w 0x1c8213ac2750135 0x6dc47f47218d1e 0x14442128c3a9b13 0x276601a89d89877)) (q (w 0x30ee21f84d31875 0xb7a6c5c33d0771 0x229a6c6c1dd0692 0x3f40644d8f858e) (w 0x164c31d86868193 0xe4c3ac46878dce 0x7ec2d84d918dd6 0x27243bc89d09b27)))) (q (q (q (w 0x365e2f185969b2b 0x7c2587c0fd161d 0xa843344d998c42 0x5740ac83ba9b37) (w 0x365e2c98d9682bb 0x9221c8c2430721 0x90c5b942498486 0x2e5e1218b9696e7)) (q (w 0x216a5b0c24316c1 0x90c1d0485b8486 0xd4e12183528743 0x321b1c24306c5) (w 0x90c009400d8486 0x5e12180168027 0xada634c24318d1 0x90c21b42b78486))) (q (q (w 0x32761218c9c886f 0x3592614c2431851 0x90c1554d658486 0xaae00688788487) (w 0x21c26cec3790ffd 0x213a6cfc00d002e 0x4c43a4da1802e 0xaaa6d1c00d002e)) (q (w 0x2082155c0170026 0x9226d2c00d002e 0x337c0cb4da7874a 0x36ae1a0872a9b53) (w 0xf626d6c68f05c1 0x4c6d04daf8faa 0x92c1dc4da1801a 0x1ffa6d8c2e100d2)))))) (q (q (q (q (q (w 0x24126d9c331067a 0x36b43924db5868e 0x33be1d28cee9b5b 0x330e37383a51985) (w 0x245a6dbc6290eb5 0x360a6c4caff1b12 0x21da6c1c76516e6 0x78a6dcc0e901de)) (q (w 0x7044854dbb8fb6 0xe641244dbd8392 0x11543aa4399873e 0x5c00980189b7f) (w 0x97439c4019801a 0x370e31786609b83 0x33be28e8cef1b05 0x360e0e081c711b9))) (q (q (w 0x33be3b2854f19dd 0x367a6d2c0131b49 0x13fc4914d9f8026 0x80e1ef82029b8b) (w 0xaaa1efc6330e85 0xb826e3c5430a9a 0x129c1dc4dc984a2 0x11e42c444a78e86)) (q (w 0x1de44f74dcb8ef2 0x30d41dc4dcd8f0a 0xf1e15b83c69b9f 0x25026e8c32b0b7d) (w 0x1d8455f4dd38702 0x35663ba8d58957f 0x22aa6eac63f0b7d 0xa0c0cb4dd78a2a)))) (q (q (q (w 0x12044554dd9850a 0x12142c64ddb88f6 0x2f726efc7791bbb 0x9f40cb4bdd8c56) (w 0x378e25e8a269bc3 0x10c43134de5897e 0x37a62ce85991bcf 0x16fa6f5c8351149)) (q (w 0xec6a34ded8c52 0x16b26a3c59d0b32 0x1fa26f7c62f03fe 0x146c00b47e98c12) (w 0x37ac1de4df18a2a 0x192e325875e9bd7 0x2f4a6f9c3e316c1 0x14745c64df58e1e))) (q (q (w 0x19143738b7e9bef 0x375e28d8dd69bf3 0x37ee28985190555 0x1c926e7c37f1b9d) (w 0x1d7a6fec2e30936 0x36c26ffc19719e2 0x1a52700c8350f52 0x36aa34acc5707b2)) (q (w 0x1afc285850f101a 0x141c27a87c698af 0x1d063a0860e9c07 0x1632702c39f05f5) (w 0x2bbc2874e0788fe 0x22f616288bc9c13 0x382e36d86df1395 0x205a5c6c54f1719))))) (q (q (q (q (w 0x14644554e099c12 0xde46bd4e0d8a26 0xdd46ce4e0f86ea 0x38461c08cc49b3b) (w 0x8de18d824f046d 0x272a18dc32b19ad 0x22843314e13860a 0x2a5e0f08a969c2b)) (q (w 0x192422c845d0751 0x1d5c22c88129c2f 0x353464748138e1e 0x38660f98bc49a9b) (w 0x22a2101c3cb0405 0x1afc67a43cb9b1a 0x363654b82e499eb 0x2de41f1835d07f9))) (q (q (w 0x178c2cb8599007a 0x2de62c986c70c26 0x1b1c2cb8d990b39 0x386e02d85c29b33) (w 0x31fa15bc963056d 0x74c0ec8c7f8d8e 0x30644c44e1d8b92 0x26442ec8a609c3f)) (q (w 0x2c345568cd89c43 0x58c03f807c99b3 0x1fe6e885c280fb 0x25c26e8c61f158d) (w 0x20a270ec5d91c3a 0x388e00b800d0026 0xd4a686c54d1a19 0x922339c6730c7e)))) (q (q (q (w 0xfb42d74e258c36 0x389e56d8b9e87db 0x2fac41b825d0b31 0x184c36386a10d46) (w 0x2092351c5ed0ee6 0x209634882c9058e 0x31021cec39d1b4d 0xe640cb4c418332)) (q (w 0x334e2f18cd28733 0x2e8a132c26502e1 0x9fc1604ba38c9a 0x36ca6d3c0c10172) (w 0x147c3994e298f2e 0x20646624e2b8c3e 0x2a5c1704e2d8f6e 0xc4017859c9c5f))) (q (q (w 0xdec5e9892a9c63 0x7042c64e3386e6 0x5c24b87e29c6b 0x331c4ac85950a82) (w 0xc140e08c17171a 0xd6428e87330dc2 0x1b043878e2b1ab2 0x125e4098ba286b3)) (q (w 0x2ef22cac32306d1 0x82c70246058c0a 0x1f8e1f18d988417 0x243f14ba3800e) (w 0x18846e08b9c9b33 0x3816162850e9b83 0x371a71bc2971b65 0x1dd42c6858b0a32))))))) (q (q (q (q (q (q (w 0x18b45714dc7836e 0x38e60ee82e095c7 0x2e0a71dcd690261 0x1bbc1054e279c4e) (w 0x139e273814e8417 0xb8a069c0d3110d 0x20b45568aef173e 0x89a443c3b91056)) (q (w 0x22141714e3d80c6 0x283a442c2c506fa 0x1b042e24e3f80d6 0x26fe3b289be8b8b) (w 0x114a632c76d18c9 0x1b7c64b44538ef2 0x327e3678c9e992f 0x2c3a42ec6b510b9))) (q (q (w 0x17644134b0f8dbe 0x35663608d58904f 0x349a6a0c6d91a81 0x1b1c7154e418d72) (w 0x353e35a8d4e9c57 0x1ff2721c5cb15f1 0x1b543e447fd8ba6 0x32163768c848f93)) (q (w 0x364a3dbc6dd0f6d 0x1af45dc4d938dba 0x32616680c89773 0x32ba37ec6d50df9) (w 0x1af46d54caf8d7a 0x37be36e8dee9b57 0x90a674c6bd19d1 0x1af426742438016)))) (q (q (q (w 0x9de36c8276899f 0x33ba433c6d910cd 0x191470b4cef8362 0x1fa62fb87e89c2f) (w 0x2b8a66cc6d519b1 0x1ae46ad4ae38bf2 0x9ae0ff826a9ab7 0x30ea716c6d91c59)) (q (w 0x1b7c0884c3b942e 0x337635e8cdc8223 0x90a064c48f0191 0xd342674243838a) (w 0x9ae36e826a891f 0x2e52267c1991169 0x331457988db0d22 0x1a0444f48b58c56))) (q (q (w 0x112c2de4af38c0e 0x176c2ea8a60972b 0x391e23d8da49c8b 0x1cdc39c87131c49) (w 0xdcc3db4e2596e6 0x202449a8a9117a6 0x287c19f850f13f2 0xb141ac81651222)) (q (w 0x1c3c4c489a70d7e 0xc144e18a2b0dc2 0x12f424f8a1d0eea 0x28724fcc3b10976) (w 0x1eda724c4bb097a 0xcfc4424e4b959a 0x13943888e229c9b 0xcbc0e08cc71ab2))))) (q (q (q (q (w 0x143c17189111b0a 0x287c3db881715de 0x1afc162837d02ca 0xc144c489a71386) (w 0x12f44fc8e490eea 0xc544ee49f98976 0xc3c4fc84bd1c9f 0x1aac17d49f9862e)) (q (w 0x18fc1b14e518d42 0xf8c23f83fd0ce2 0x164c669859703de 0x184c3bc86c90bc6) (w 0xbcc63985ae87fb 0x394e2e782228b5f 0x395605987b91061 0xeea72bc1410329))) (q (q (w 0x27e46f14e279c4e 0x15741d2864a93f3 0x396603881308c97 0x164c2f286451959) (w 0x397607189089cb7 0x38c4d34e5f933e 0x38c48c4e619222 0x125c19183a69cc7)) (q (w 0xdf47164e658946 0x287c5128e4f1ccf 0x28ac4c489c3134e 0xc140e085870a4a) (w 0x1dd40b2851d12ee 0x39244fc84bd1cc2 0xc541ac8e609c9f 0x1dd44fc849f1c9e)))) (q (q (q (w 0xd6618784bd1c92 0xea24fcc6330e91 0xd646f14de19bc2 0x393e450881a86b3) (w 0xdf431b84e3194d 0x39a63b987a289c7 0xd666f1831706b1 0x39ae2e585d3132d)) (q (w 0x333e60c8ccf1c3d 0xf8a70ece1d1291 0x12fc1ac4e1f884e 0x39b607c8d4086b3) (w 0x39be51285cb143d 0xcf43f289f90ffd 0x1ffa4fcce370662 0x146450347b38f66))) (q (q (w 0x9f41244e378a26 0x9d613a80b084fb 0x1ffa738c51d1225 0xb8a1a4c3370692) (w 0xa744424e73858e 0x1dd40b24e75867a 0xb140ee81109cef 0x5a73cc2ef0292)) (q (w 0x7743fd4145828a 0x1e2c3df80e69cf7 0x183453b40e790be 0xa5423486690cce) (w 0x7d45b742959096 0xa94471460d8716 0x18c3cb47bf8542 0xa8c033822680c7)))))) (q (q (q (q (q (w 0x39f6244858494ef 0x367a082c1051849 0x1f5444c4c2588fe 0x36406f87969133) (w 0x1b1c66943498692 0x39c46638a069cff 0x3a06197833f09ca 0x3292741c31513e1)) (q (w 0xc3c4d04e858bda 0x95c33b4e87862a 0xcfc4844e898c36 0x35444b54e8b937a) (w 0x150467e4e8d83b2 0x31f663e8e6e9d1f 0xbaa737c44f0b79 0x340c57589770d4e))) (q (q (w 0xeda175c5ed0c26 0x287a748c29f105a 0x39167228a250b9e 0x265c4c485cd1321) (w 0x152c6fc4e939c8a 0xff61fe8b789bf3 0x2de61bf82930779 0x1a9c1ae835b106d)) (q (w 0xd6e3098d0315d6 0x3362157c2af0491 0x209c534435d83f6 0xd0c14c83be904f) (w 0x3f607e8cf88687 0x270a67cc5d71455 0x29f274ac9d10bae 0x175c48e4cf999f2)))) (q (q (q (w 0x17444ee4e979222 0x17445154e9993ca 0x2a6c37a4e9b94ce 0x24144fe89289d3b) (w 0x71c2c249fd92fe 0x33ee19f8cfa9d3f 0x390a1e6c3cd1411 0x282614e833d1b92)) (q (w 0x4c2721c37f0771 0x3140734ea197de 0x6940d388dc9d47 0x26741be89809d4b) (w 0x29c45d28a689d4f 0x17f42fb87610ece 0x28cc2648a20974b 0x3aae3b481649d53))) (q (q (w 0x2734754830514d9 0x22ce45986f49d53 0x3ab64d88caf13cd 0x17ec2fc85d318b1) (w 0x31662f68ac28bf7 0x12ba603c63d180d 0x225c0224eaf8d3a 0x2e6e4f78b9b1286)) (q (w 0xefc1bd82a11301 0x1c8a758c1a10776 0xbcc34182cb0fd2 0x18a42c985bf03e6) (w 0xf7c29c8535135e 0x342436c8bbd0e86 0x1dfc4dd89b50e0a 0x15ba759c37b0ed2))))) (q (q (q (q (w 0x1f543f484650a5e 0x1a1438382f303ea 0x1cac61f8afd0d1e 0x2a441bd819d12f6) (w 0x21cc4168a951056 0x14141a38a851066 0x25ee35d89a88a5f 0x26ec3b389b50a5e)) (q (w 0x2a5475989ad1526 0x20ac4168a91155a 0x2a4e1a389b1150a 0x269a4bdc30f12f5) (w 0x11942b7843f0bb6 0x26c442f87d50fd2 0x11941bc85a088cb 0x30fc34786850e0e))) (q (q (w 0x228443987250e56 0x20c44198a91152a 0x2bf41df882b105a 0x26ec3b389b50542) (w 0x694282897b18de 0xc5c4bf8aaf068e 0x119618783151342 0xbc410880f91bb1)) (q (w 0x16f42df81f300be 0x1d0c29286290b26 0x20ac5488aad1a12 0xa8437c83b9135e) (w 0x26d4382837d0db2 0x1da43bf81b71376 0x2a4c4958465135a 0x26e44bf8aaf068e)))) (q (q (q (w 0x1bdc42f89071342 0xc1437f8317062a 0x7d44e74465861e 0x195432d84488b43) (w 0x10c025853d044e 0x1fa43c8886f0082 0x1ef2224c7fb0f3e 0x10402182270caa)) (q (w 0xbc436f84491446 0x1fdc2d082f316e2 0x32bc39284f902ae 0x20ac548883110be) (w 0x77441787ef152a 0xb8c06c82e103c2 0x20b457782c50d7a 0x2dba020c2a10772))) (q (q (w 0x112634287090b42 0x2a4442f80d90082 0x7840ee82e31056 0x2bbc16286bd05c2) (w 0x10615083b9105a 0x16643828607195d 0x24643b485931246 0x30b40ed8041122e)) (q (w 0x1bfc37d86bd05c2 0x20b454a8aef058a 0xee44158a910f6e 0x2fc2020c8970542) (w 0xcac3a3828b051a 0x7cc5e285bf0c52 0x2a0c6a08b7101f2 0x29942c98769036e)))))))))) (q (q (q (q (q (w 0x1bdc0208a591286 0x1edc55686530dfe 0xa841dc882b1522 0x1d22020c465112e) (w 0x143c51d453d8c52 0x20b457782c51242 0x337232dc8970772 0x342407f80fb0a72)) (q (w 0x20ce16287051a82 0x11142d087bd0ff5 0x1e440ee8cdd0fee 0xb1435e82e103c2) (w 0x112407f81850306 0xb840ee81e101f6 0x60e54882c50d7a 0x212c6c084f901cd))) (q (q (w 0x1ffa4bdc85f0f22 0x25e04b81810fee 0x60648b87691245 0x25ec04b81570311) (w 0x32bc39286090306 0x3fc07d87970892 0x2a443eb883110be 0x7741718a951056)) (q (w 0xb1435e82e103c2 0xa841dc882d15de 0x4d43fc4097833a 0xbc422485a10307) (w 0x20cc0c0809701b2 0xb8c61681dd03c2 0x10432d86bd05c2 0x2a445568aef152a)))) (q (q (q (w 0xa841dc882b105a 0x1194162889710be 0x245c3bf891c8083 0x1e2c07f82f0812f) (w 0x183c3fb888b0b42 0x32bc392842502ae 0x2a4406c80df0892 0x2e040ee8cfb1056)) (q (w 0x30b416286bd033a 0x67416286bd1706 0x62667d882d152a 0x196e52c877f14f5) (w 0x2cac3fb81dd0b41 0x5740ac882b1702 0x37c06c82c502ae 0x1ea41908e2e82af))) (q (q (w 0x23340a981f9103e 0x55c5bb8c6f164e 0x1c1435e82c501b2 0x5543fb87c682a7) (w 0x32bc2698445084a 0x2334684874316ee 0x1ea41498299155a 0x2e0c17188851012)) (q (w 0x54e38286d902a6 0x1da43bf8a6914fa 0x296a0abc6bd058a 0x294452a876702a6) (w 0x25c32d86bd02ae 0xb1444b885f0082 0x195c657404188ca 0x1ea455688cd0e86))))) (q (q (w 0xb1417188851012 0x25e36c87050d7a 0x181c5c0859316b1 0x1af45bb8caf02b2) (w 0x1246b641538e0a 0x2ab46a08b7107be 0x54c46688c1103e 0x264404b80d901be)) (q (w 0x265c38286010db2 0x263c3b4877f133a 0x217c020899b120a 0x225c37f86fb062e) (w 0x20c465058a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,981897982155915292),(14,10920940888539839766533),(20,126033025614159698469126149),(32,636377351706502345966303559735),(34,4685909879624235917343),(35,886400735277397600362601693191),(40,122060220211335),(49,122406432757876082136391684),(52,51177630760659505729110241412768743430),(62,3166850113202627106908418604445470220431294481),(63,628947897750361596845895303334),(69,62871706577752443080212613),(75,2576175538828136249009048058765332),(76,126450683093065),(85,4503205020737253030085446568378502),(99,262460819745340580137078677510),(100,15827698258648691277843),(104,100067639189659),(105,14363025563),(115,3099179116718851145732),(126,14647106643980540108804),(128,1148557009912447198),(130,93696104843578564000686087),(133,83021986971678),(136,3456759799952514301659015063176339587286056964),(145,963870386419851397),(155,111225344864159682557190192),(156,136905774579814),(157,1270082716897075218),(162,75566055071188231870718099),(164,1491011),(166,116010960257179),(178,17181909223),(183,66800826099900788803485832),(192,9482747935964288253980),(193,1032478867289171909012273487901),(196,2810064054808849726038841091719167249924481053),(197,1008926177124515936),(198,67405731727066671241920652),(199,1126036811544150194),(223,88521222914112),(229,9445881507354093740192),(230,299617157098853691636656283686),(231,13691822245),(232,886400735277397600363541504038),(235,9445746397715132317841),(241,1315075283132653572),(242,1315079681447600132),(248,810742502202318980),(254,2150190453584585897409895756611588),(257,262470492295739760873408970758),(258,262474118076930293647676858374),(261,8523220018653901873302),(264,819750800968704134),(265,1035923583082487942),(266,1035927981128999046),(272,11474383756343523115049),(274,123705862897680),(283,307041168638461097597651427356),(289,7121280977100065587333),(291,2576123542324171682469133957726216),(292,102266259734690),(298,128452353101016640017170444),(300,14094316844858177691710),(301,9445818464106941382829),(306,71635791567149200395419796),(309,108210298305266000844955695),(312,11437512780695877312527),(313,108203214782563847118413862),(314,370272078277624695139476920105880151719942),(315,4686022490505305563183),(316,130870278536229392593764366),(318,860289795288826018),(324,549707643026093256057979797638),(330,4416048466056957611287766147088211074752135209),(333,1639378441399410732),(341,981897982156111924),(343,8892168410377017901201),(347,77380587593311189900599458),(365,837769598330101906),(367,1387141674136010772),(371,136905774579798),(373,77380587629368028023193768),(376,1396149973036613654),(380,11437512780696078565398),(390,4949494796995665243008928180404356),(393,111225344864159681416273961),(397,76775977105068577468563553),(399,9187491976835109216406),(400,130870721258093759498174490),(405,1144046262788087982),(406,1108003719927685270),(413,14020088509750529450013),(417,11806208965891655467037),(420,262463237855265752723526688774),(424,5192923327831862819315127621517456),(425,1139516821281816738),(428,16979255381),(429,633901773675301929082223599784),(430,1022576860013929463193736241193),(433,1139514621721690274),(438,1135012671898681500),(440,2576168112700828905866535981408297),(456,1148524020670759074),(460,549700692145365843807275499662),(462,1148522919883980959),(464,1148522920622260386),(468,5152281742740121736583994464714894),(469,1144019871287656606),(470,1144019871287582878),(471,76473782561672966145056988),(483,633898145016045481903791554720),(484,124804368744580),(485,419247152002633912475140212972383449022470),(486,13208949690512576405571),(489,887298196832829572),(490,896305396087570564),(491,950348591616016516),(492,27381252195),(495,115457101795695841719599151),(497,13691822212),(499,108203214796074095909396553),(501,122060220588179),(502,886400735277397600363541217287),(503,12027736550504854511622),(507,117661570228358),(508,126457663250566),(510,633901773564576424793589743778),(511,911158025127196106314228301833),(512,1153060608667254963),(515,15053020595190753755202),(517,923326993851793540),(519,1099008066618687525),(520,932334193106534532),(522,986377388634980484),(523,119860593524899),(525,933444573054567718107344601165),(526,172884213875445638383925584918761343156265),(528,114852565098911131373248581),(539,9408924972108614082722),(543,13577312602189103489072),(544,139653412757623),(547,1153045214430625985),(548,3456785667394737590207662207779969997180387332),(553,9335137996365679403184),(562,1157563659410702388),(563,8744747577974843482260),(565,999917325514866823),(566,2150173130585465956269840052797468),(569,67103316016394208050987140),(571,79172421296209),(579,9187550532977523703905),(583,1878069769794920477),(586,314474553079777614144353992736),(587,633902378470275652120437309614),(593,864795044384989340),(594,130869725246509817381969958),(595,4259940559476217273453168278638742062718500924),(596,75264709141079201391853694),(597,14966907031),(600,122060220711062),(603,2535603292889062655211326757535792),(615,1153045214429700129),(620,8053489704),(625,38387195225417763256680495),(626,9445872500153832145056),(627,1004404982089474194),(628,1067476821644779680),(641,292173496529775496914805170198),(647,11363577191111095369757),(648,2515281263158786803703400460992540),(659,1753209),(661,72845344589573134576918664),(663,170160459558582870831698056079278428381213),(665,15200626083974682902576),(667,292173496603584993957834391574),(670,72238003618342918676676640),(687,9371954918370355814558),(692,11400659830442998251558),(693,38388006895667805359087654),(712,26643054691),(714,7084410015749225414812),(717,129757942939812),(720,2150098843603716459575852614696964),(727,2393581855892524201324165458182182),(729,1135039063399170237),(730,131407277514886),(736,1071984270166769830),(738,1148557009912176828),(751,11806208975238779445265),(752,13614165527149926449160),(765,36574359997420315548655654),(767,11363757363134139375652),(768,314474553079777614694311190581),(769,9076870067985174806567),(770,314473646385412903172473061424),(774,93696437024583479422476329),(775,1639371844329504812),(776,1639378441399271468),(787,1135039063399170220),(796,13503521126143398363182),(805,9408965512752537133215),(806,1080995317645164718),(807,1144046262788145326),(808,1144045712428351662),(813,9482761497890326970464),(822,1139543211976859805),(825,42540427911505465924779328036943560866),(828,77380661380308928101482672),(830,1396180210076278806),(835,140203907670182),(842,4817127040286137966448878706248486562033737734),(847,9076870068535266394247),(849,9335174033410109112488),(850,314474552304933298255260254240),(857,10957888430329154650148),(866,10957658747848140128288),(875,14093884498192089227295),(892,314474553079777614144354091056),(894,14093884496543895789647),(908,74357940935341591244529842),(909,1144052860663316666),(912,14020088509751603462195),(918,636377653827673173426536161458),(924,1153060608667254972),(926,1148536116574019782),(928,33853944816841031409844268),(931,1720444884026638398),(932,38387453479834795660148768),(935,12950091770787864870978),(936,77682892848727232232439986),(941,1153061708313116862),(942,131401304367238),(955,5152341178370962201361577613508743),(966,3481897),(967,1769950938648330244),(968,1787965337157812228),(969,1121526065158439108),(970,1751958533056086060),(971,1823994134176776196),(972,3318039),(973,1842008532686258180),(974,9187577559523157352663),(975,1769972931565568044),(976,126035128903311657187844116),(977,1153058410181042407),(978,105559626424384),(979,3514653),(980,3547445),(981,10957897434779428896790),(982,11474343214599618478088),(983,2393581843499448053714986209689608),(985,1211526577771626540),(987,11437445230550093045801),(988,3481873),(989,3514641),(990,128452426897000134244352014),(991,756683909819277361),(993,3252503),(995,262470492037476332793191841836),(996,14093884498193834369086),(997,1896081971496255592),(998,4259615217133407037068699517697311712884391967),(999,3318043),(1000,8265123243004034752597),(1001,2531613),(1002,1842030525603495980),(1003,3383583),(1004,3318049),(1006,314474553374993101358482817084),(1007,1319612968828518444),(1008,299617157098853683939135225864),(1009,76473118397801174584852612),(1010,14905541226988472623148),(1011,1153045214564450385),(1012,309519165997544756919495245870),(1015,3449129),(1016,1148555905367113890),(1018,3547433),(1020,126035017979635242799349786),(1021,1783483730447679532),(1022,89464975227449398050234376),(1023,1819512527466643500),(1024,4464580473187998277652),(1025,14499618272979467206722),(1026,8302030241949530955840),(1027,14942340130748496445506),(1029,1441240395807178812),(1030,3121461),(1033,9445881522749001294014),(1034,111225344864159680946511889),(1036,3137847),(1038,11806208975237504303121),(1039,3547447),(1040,756685010740740136),(1041,126035018231867610875183154),(1042,3991994021428548795075370103158827757202644996),(1043,13577884568688433569833),(1044,80273342496840),(1050,3547457),(1051,73753182904654541010337960),(1052,3318087),(1054,11806353092076257116189),(1055,3449161),(1056,3481929),(1057,3514697),(1058,74357424408490929508958342),(1059,633901470742785174533391515804),(1060,80273342496852),(1061,14610298737421724516418),(1062,864771401797632064),(1063,1134987379439861884),(1064,1143994578694602878),(1065,1080944183911415920),(1066,1108007568822427798),(1067,3514709),(1068,819750800968704151),(1069,68009604521225754697244822),(1070,14020097521899533074524),(1071,67),(1072,314473344264642967556124303389),(1074,963850593599782998),(1075,13909417040410885677094),(1076,140204713124072),(1077,15089914069593136472110),(1078,89464680084053315413131272),(1080,819735405523927094),(1081,3514721),(1082,1035908187637710950),(1083,1008886589873487968),(1084,810728206269186100),(1085,9445746397716004733009),(1087,3449191),(1088,3481959),(1089,1139543211977179324),(1090,314471831225602389870454898708),(1091,2576153250165031468994611160416276),(1092,2211017883516157902312198535028742),(1094,37480722203628425615786028),(1096,314473344264642967556124311583),(1098,2576175535806559587752570792615984),(1099,1134992872366907445),(1100,277332120402588641210264829996),(1103,2393604140929220610521119093817382),(1104,3481969),(1105,419247152002633912475140212974032112369668),(1107,124826092412252981700476978),(1108,419247152002633912475140212974033521770502),(1109,1117012568181407864),(1110,37782068102212808392048669),(1113,1715937986401435752),(1114,2576158207669025284389225705693222),(1118,11437373174605322559519),(1119,9445818464106941522125),(1121,9445818464106941358256),(1122,1108007568822427783),(1123,2150190453584401461496005454520324),(1125,15790975927630359339028),(1127,3137845),(1128,299617157098853693286393544736),(1135,11363487112520941248532),(1136,2535600817613557656686692804059165),(1140,8855301925678172479529),(1141,7932955736241568268438),(1152,1153054010859307153),(1153,314473344264642967556929617951),(1158,140204713058524),(1159,8120885332),(1170,1148541614467629239),(1176,9445872506202152755387),(1177,711649014467035166),(1187,1139543210634780829),(1189,13872496543863466238055),(1191,345768760463617649278324521429855204778139),(1193,138554573168781),(1194,991319),(1196,5192928284428498061084938158391454),(1197,1148557009912430780),(1198,1144014365272825887),(1199,1148550411231920335),(1201,1153060609002537147),(1203,8301958157414907936913),(1206,2454463750954141672437497559515153),(1207,933445176853336168330711982121),(1209,1121522765482082451),(1211,9335174030110164943016),(1213,2535563671855190644012429787316228),(1219,299616552193046385068060434461),(1226,14093884494345342033979),(1234,810733703222796349),(1241,119988322814690197361541124),(1247,9408979023553701355727),(1248,9445818456959444811983),(1260,98967322140813),(1261,633902378470248625024578281678),(1268,11806425149670295044137),(1274,819741998432395327),(1275,9408663734191356371094),(1276,8194407950801318875095517702299680),(1278,792336033003343697522104655912),(1280,6493974569610130817105),(1281,16913186940),(1282,7047444454062500708488),(1283,119860593524820),(1284,500946821961624773695481621470613831303213),(1285,1130538760830238870),(1287,1116972980930379896),(1289,11806425149670160670752),(1290,8523395679379461947524),(1291,1657386792460812336),(1306,14020088509751603454037),(1314,126457663250575),(1321,122060220711071),(1327,314473344338429959794820833318),(1333,14020088509751603191861),(1335,552159645380695914853813379110),(1337,609136020496080757305206030484),(1339,89464680084057713459642385),(1346,11806208974138932191261),(1347,991329),(1348,12885696576),(1349,14093884498194169839678),(1350,14093884498192558907423),(1351,6383316631413488566420),(1352,3383607),(1354,3416445),(1355,421971238626495623837783361260723659489286),(1356,113260906135695),(1357,933445176853336177676560818217),(1358,1153061708313116883),(1359,544759509646406076895413289100),(1360,8302039248048467902494),(1361,11437512784544503603222),(1362,75264192600716641195188359),(1363,1148557009912430812),(1364,1148541614467727510),(1365,140202162667679),(1366,3383679),(1367,16710549556),(1368,8053588008),(1369,71334740735372763992096820),(1370,1157564209166024768),(1371,1157562001754161216),(1372,9445872512251077689564),(1373,1724945185656176744),(1374,8855148793948214386743),(1375,9408979025203170083004),(1376,936835043887792261),(1377,1139547611097530583),(1378,9408852909568585900192),(1379,9445881522748867313852),(1380,1013397337400311944),(1381,126457663250599),(1382,2548021),(1383,3416405),(1384,4685968444011913281567),(1385,2629941),(1386,11400380605617169367072),(1387,160950945671151468505186172948),(1388,14093884496543291547703),(1389,3137857),(1390,102763159193687218027266068),(1391,2629943),(1392,85769960357916),(1393,279808000370424893023302664236),(1394,11363739315200122454036),(1395,945899833727092297571810943031),(1396,1144046262788145329),(1397,1153060609002799292),(1398,81919253839900),(1399,3416373),(1400,9445872508950931939516),(1401,4807223265279966923562076994928678),(1402,8053653544),(1403,9408911461862038323398),(1404,111225861386506744800010288),(1405,1724914395571945504),(1406,37783212016539602115731488),(1407,88521222914078),(1408,1153060607592603709),(1409,3449209),(1410,3088705),(1411,1139531116677685405),(1412,968373436358566035),(1413,1013428126947205270),(1414,3383655),(1415,1396163717401862163),(1416,1139534415481462938),(1417,9445872500154973159629),(1418,9445872508951267623117),(1419,1153061707440586911),(1420,123153356161064),(1421,1040445326731427912),(1422,41543425797410182436457304481902772358),(1423,38388006967726499579748405),(1424,11400650854583918886972),(1425,309521886338902304169849552916),(1426,123314344747336099095494722),(1427,2576175539735826751410799137669158),(1428,113260906021007),(1429,38385793119740276106379296),(1430,14093884496544566927454),(1431,16912449633),(1432,12080390196),(1433,1099005867595538637),(1434,73753330478607133639844046),(1435,16710795316),(1436,16710795318),(1437,16710697014),(1438,136895707914294),(1439,12214607926),(1440,16710901824),(1441,92365486891048),(1442,14020097521899197530172),(1443,11275083816),(1444,3121473),(1445,314474553190408538990710325280),(1446,794711),(1447,93696437024583479221018646),(1448,309521886338902304169849667620),(1449,13540387581146570522690),(1450,2271904730338006202848682145497134),(1451,6004197427546102059795050794393638),(1453,9445881522749001547998),(1454,38387896201690914952200230),(1455,7261870196599025378302320429162534),(1456,76171329727821077353693380),(1457,14093884498193834369118),(1458,14130777986341454708796),(1459,11363716799950899028004),(1460,9445881522747390746814),(1461,11437553318590417354790),(1462,1139538264241840292),(1463,11437512784544503603238),(1464,11437553318590417379366),(1465,1139514621251829917),(1466,76473634987712128990462130),(1467,14020097521899197399100),(1468,11806488200064071442464),(1469,126455112474729),(1470,9445602264932790042685),(1471,9408979023553500029150),(1472,287221736446443471758726299680),(1473,287221736446443471758726266900),(1474,314470321470415540720478142508),(1475,309521886338974364513270726688),(1476,37783433354935644281241632),(1477,4686036011203080994878),(1478,9445881507354093281437),(1479,9445602263833211363488),(1480,9445746393866908729503),(1481,277331515939624790701357154348),(1482,74357719601440902302277839),(1483,851279847053607069),(1484,77077913344508114605703313),(1485,42706561148362716471316272630305923125),(1486,1139538264241578148),(1487,1720444882952634419),(1488,11437373174605322436639),(1489,76473118397801174584852615),(1490,636378258400646363513207726112),(1491,292173496603584993958035767328),(1492,62870636653085369849487502),(1493,10921215642752396894216),(1494,72845455256526777146785932),(1495,7674566190327676371077),(1496,9372081014208897974367),(1497,1441255788969967664),(1498,93696104744499372399837215),(1499,9076897086833086128283),(1500,14020088513050473570349),(1501,9298023808193998979227),(1502,14093884496544566927422),(1503,67101286662874168734933134),(1504,11806208974137992675345),(1505,19647332212727234408218646),(1506,136904701427878),(1507,11806425149670295044141),(1508,8302025743298712887456),(1509,9076811512392852299974),(1510,1108009218089869510),(1511,118210789040275),(1512,9408965501208202059959),(1513,77380661420849020926410911),(1514,633901470742785174533660311708),(1515,14093884496545103724606),(1516,66497856833789775383339156),(1517,711647912471830561),(1518,886403456061535570322036416582),(1519,114852565098911130903347229),(1520,9445818456958974943392),(1521,9445746397715937624221),(1522,9445746396066401747101),(1523,126451958226985),(1524,16912425077),(1525,1153060609606951100),(1526,1080990362929848404),(1527,9076843046387410083975),(1529,9445881518900173889726),(1530,11806479219254303899693),(1531,1148541614467629206),(1532,9372026932528314458153),(1533,1080943079768596521),(1534,72846082459336082153635976),(1535,9150233644881339097129),(1536,13577312605488242360365),(1537,9298239956233342033961),(1538,1080943081043664937),(1539,9076883579334148350150),(1540,7748489604918071411913246125047870),(1541,1153045210403168349),(1542,14093884498194169970750),(1543,6490995042706660274804602572111902),(1544,633902378211998707192077582498),(1545,9298194926832661831741),(1546,1134992872836702269),(1547,1148554810553598177),(1548,131949516365865),(1549,1130537662727880868),(1550,9445872506202152796324),(1551,1148557009912316094),(1552,14832672933),(1553,981897982156210240),(1554,72846082648514208632062006),(1555,1144034165945630846),(1556,626471413061253001856599474333),(1557,14093884494344268242975),(1558,1711506404651393084),(1559,968387732626989206),(1560,14020088509750529458235),(1561,9408965508355497582782),(1562,14093884496544902029359),(1563,9076766473646994022559),(1564,9408979023553701462238),(1565,61147003104702867452716371966354128924),(1566,93696104699460627078701094),(1567,14020088509750529499195),(1568,1441256894924070972),(1569,9298163434072474353694),(1570,11437841578103627202598),(1571,14093884495993535733819),(1572,108312969494662),(1573,134702322122836),(1574,122060220710935),(1575,74356870862035935812698271),(1576,118207567093831),(1577,118203875909655),(1578,14093884494345342009403),(1579,37782916742518788984291357),(1580,139104932995287),(1581,77380661434358721370620077),(1582,981902380337037398),(1583,257511175503540295367743766536),(1584,549707644132933932576710770832),(1585,981889732597473426),(1586,1148550411231879313),(1587,15237582613718174720022),(1588,77078097884006443927306402),(1589,15237582629114894598206),(1590,122060219670551),(1591,314474553190408538990576066592),(1592,1144032512986611838),(1593,2941239),(1594,2109531549725444853037173026586632),(1595,14093884496544365264951),(1596,1004420922860011550),(1597,1004420922859913246),(1598,131956831363177),(1599,1139543212446990500),(1600,98966516703367),(1601,63477898215840277688793395428265082942),(1602,70126220933327874010955926),(1603,9297978721614351212598),(1604,108202698242201285109932073),(1605,1080983771162443888),(1606,11843341154166113714198),(1607,609136625549358428175966994566),(1608,108205022599515166275854406),(1609,108203399286036679835312166),(1610,633902378359595187678180262094),(1611,1396163716931960851),(1612,1396198901773951014),(1613,93699942342885263777652774),(1614,633901773896676362166604251298),(1615,14093884498194371297374),(1616,66498484090639526938181777),(1617,139650191532151),(1618,1148554810553671912),(1619,11437445232199360462895),(1620,7674638256168252850309),(1621,140202431144134),(1622,9408961004756541432034),(1623,14020088513050138124341),(1624,131407076188294),(1625,981886983952621719),(1626,1108007568553951367),(1627,74357424422001728390611081),(1628,1108009217821393055),(1629,1085495067304034468),(1630,9445818460806795862192),(1631,1108007568553951415),(1632,131404995559591),(1633,9408965504507206557855),(1634,14093884491596093440062),(1635,1153045214430617760),(1636,14093884494344268242999),(1637,124825944802264998270779430),(1638,9003096603038974386349),(1639,131952670613609),(1640,756691059061342248),(1641,1099010816069132452),(1642,136905037242564),(1643,136905171460193),(1644,124826276857169123925016614),(1645,1153058410180968679),(1646,34714098371530974360876913147404806476809793323014),(1647,4503234731599910820776388678795406),(1648,122060220711095),(1649,16643981409),(1650,124808395808902),(1651,122060220784775),(1652,15385147558008279416877),(1653,8117414155483744403489),(1654,314473646016437487651898409001),(1655,77078356066332894192443542),(1656,131957436235919),(1657,1135012671898681519),(1658,1032478869355378396349382189109),(1659,8117414157133615865989),(1660,1144046255204147305),(1661,11806208975238309601309),(1662,9445881521099398504670),(1663,4462669916623847844076646281920645),(1664,11806353092075787255839),(1665,1153060609606951132),(1666,9445881516150522241214),(1667,1400686012485501032),(1668,14093884498192558989367),(1669,67103094659984316997820566),(1670,77379554422519023688474774),(1671,93091568137790504300855325),(1672,1040449725517054102),(1673,999917328669073543),(1674,9445881514501254660255),(1675,32038674249289998237212676),(1676,8892344050210917433480),(1677,8117414157133615906949),(1678,633902378359608698477062373582),(1679,11363757332347545362452),(1680,93091568047714663261249556),(1681,138003609215111),(1682,76473782561670216627486877),(1683,11363716799950899027988),(1684,118209647952019),(1685,9445881507354093740240),(1686,77380144857966262831538351),(1687,123709488226439),(1688,9408852905719624155286),(1689,77380144799411770892746909),(1690,11806488200064943972400),(1691,9408852908469007302810),(1692,1153061706366836926),(1693,8302034746649542385821),(1694,13577312602188096593959),(1695,292173496603584993957834522646),(1696,11437553318590417379350),(1697,71946858883413538964472055771764768809),(1698,38385793119740276307787798),(1699,1099005867595169941),(1700,631423777755100336306609701014),(1701,124825944802264998271008806),(1702,4990064567963310287404147288637574),(1703,13872514559911377379369),(1704,1148554810352263394),(1705,421969742839352174943318742096617521856516),(1706,1139548160853287132),(1707,1148557009979580604),(1708,9335178538108174434461),(1709,314474553374930038865783070751),(1710,11806488200064943783967),(1711,1040455223410417811),(1712,15938558905564990767164),(1713,11437553330685045162015),(1714,1013429776952729733),(1715,119989023840511190087385094),(1716,1116979029250982008),(1717,9408979023552627589310),(1718,252559716987521837668862312452),(1719,2031713),(1720,74357498236005667501957255),(1721,86441664369572614550798343),(1722,14093884491595489198127),(1723,92367097700392),(1724,136350716928040),(1725,262463237744553761983627837444),(1726,140203907670214),(1727,9408695262138332397718),(1729,123705862881296),(1730,1139532208202645532),(1731,9335065932721440604188),(1732,88517128732700),(1733,11806208975238309740589),(1734,231997675199934759797019889317968914386248728664227846),(1735,1022575349041176426090307477557),(1736,9445881521098123124919),(1737,108202919607636518030991401),(1738,9482765964655509372982),(1739,1099010816069132484),(1740,76473118397801174584852627),(1741,111225344855152482161532969),(1742,14905446628856175190060),(1743,981897982156128310),(1744,1135026966690889852),(1745,1035947774888738918),(1746,981897982156013608),(1747,4868293345967529398097962876371080),(1748,549711269803552101045015560334),(1749,14020088505352482988085),(1750,940927521757207821935511511076),(1751,3911169165218134999084),(1752,3568538478916091037698768639644746277009375238),(1753,14905446628856040955950),(1754,6198808639032118452264),(1755,1153061707239112815),(1756,1008892638194090080),(1757,1747420847360221188),(1758,123705863176220),(1759,77380661420849020725223623),(1760,9445872504003532390573),(1761,111225344855152483704897583),(1762,9371648620262064889941),(1763,76473745582598280105418804),(1764,93091568245876895357747245),(1765,76473450434700800018735264),(1766,1157557610485874752),(1767,945882908765622199109221318703),(1768,9445881522748867059900),(1769,9150296699128104099903),(1770,74357830281905344559308966),(1771,9150598491985956544632),(1773,9150598490336890331256),(1774,9445818456959310102673),(1775,9335137992517052792977),(1776,5152281742740121750094793346826382),(1777,136347495620693),(1778,16643711061),(1779,1135039063399112876),(1780,76171329727821077353431204),(1781,1661864000788758560),(1782,9076843046387410321519),(1783,108203030288100962167349295),(1784,1013431426018943123),(1785,76171329727821077353693316),(1786,77380661434359819808522399),(1787,9445872500154972758173),(1788,1148557008704381135),(1789,9335065932723052249140),(1790,7708078258235267946324730235494450),(1791,42374213577184149730500987348122329238),(1792,589388334651804284785403324724320158236678),(1793,2535563671855448907461402672087084),(1794,11363577191111229612061),(1795,9445818456959310471328),(1796,11474257655553352679453),(1797,126456051982423),(1798,9335169517714511872120),(1799,2150098845719631841347876782391300),(1800,115457101755155197461012511),(1801,136904633532470),(1802,128452537793670347789828144),(1803,591805161882311353947127013526),(1804,136904701427751),(1805,74357498236005667501695111),(1806,1139503075641204841),(1807,14027366532),(1808,8855473075661977755750),(1809,119860593524808),(1810,633901773675301922482066571421),(1811,2576153250165031468994611160285204),(1812,2150098845719558045365482201071620),(1813,1153060609606656157),(1814,314470925933343354736255344681),(1816,1099005867594948741),(1817,42540468498610615991321886462436630580),(1818,1153045214430625949),(1819,1139534415615606868),(1820,93091568025196665124528169),(1821,74959304481358209885454456),(1822,89464347903039054343880711),(1823,9150242665829321703544),(1824,11363739317949035880468),(1825,11806488200064943915055),(1826,131956831232041),(1827,68010121075103512023670824),(1828,15033098325),(1829,11400551742402673942569),(1830,314471831225579870772470718484),(1831,3023159),(1832,1130507972356915350),(1833,89464680079540369936924708),(1834,97019248719316160239206408),(1835,67103463518288104782012566),(1836,720658413684662405),(1837,140204444541135),(1838,6715317451105015078933),(1839,6715425576530815139861),(1840,810733700538499093),(1841,8486204891529061244949),(1842,2854842515468004553090506548517137812328530076),(1843,314470925933343356385522786345),(1844,1139547611298930919),(1845,1080956277666685031),(1846,11437661439067005837365),(1847,74357498236005668240351430),(1848,1139534415614607388),(1849,11363716799951167463444),(1850,314471832996512338944708681748),(1851,139104932913377),(1852,421967749017621098016838501415330152333316),(1853,119687567112829833253822501),(1854,594279229125681128751108456592),(1855,1139543212715466916),(1856,5192923324204826885310747958026293),(1857,139654687866944),(1858,140204444647665),(1859,16710631476),(1860,77380587593335930254500013),(1861,7084369465202650300469),(1862,1148554810351706214),(1863,77380661420846272550281435),(1864,125730683595907181408682001),(1865,131956831748201),(1866,1080963974248079414),(1867,1080949680596918300),(1868,1035933475532513344),(1869,1144040757646008425),(1870,21103948896836493291974489747940106281),(1871,1013431976714698897),(1872,609136625549358407283098419335),(1873,3099179117818564100100),(1874,702640713217089569),(1875,9371765736939972976680),(1876,876598),(1877,140204444541153),(1878,114855037223830736656498795),(1879,1108020213407473862),(1880,792336637466050810417867358239)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601304,get4 s2601304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54e7538c17131d 0x207c3d48e7905c1 0x5643954157858a 0x3674416860b0686) (w 0x414170879715de 0x233436f82c51cf2 0x1af406c80df02ae 0x28ba0abc37906ea)) (q (w 0x10c40c5415d81c6 0x1ab422b85990b3a 0x2aac42a84b1032e 0x44451f855b0226) (w 0xb1442f81db03ba 0x1c4045411194a2 0x8f41608b350316 0x28c02c845710ee))) (q (q (w 0x65c3568493029a 0x2aac42a84b1032a 0x22e60b855b0226 0x182c12a815b0e55) (w 0x217c08887971b3a 0x29441ba837906e6 0x2a44407837b1276 0x6643d488cd1012)) (q (w 0xb8c577882d077e 0xa8435e82c502ba 0x182c04082548223 0x9562858a2e82b7) (w 0x584011849d145d 0x954392868d0276 0x7840ad8d9d0f9e 0x203c1bd8a510222)))) (q (q (q (w 0x233440888570f4e 0xb140ae82e30f52 0x44660b82a10d7a 0x1d4c624810f0329) (w 0x164c66a8cad0b32 0x7ec3958a4f0c0e 0x32464b813302aa 0x1b7c08281110186)) (q (w 0x68c479808b147e 0x20b446683bf0332 0x204457787a91522 0xa840ae82e31012) (w 0x296449d8a550d7a 0xc5437b8767182e 0xdcc23282c5112e 0x54c1be818106f6))) (q (q (w 0x1bec37f83050082 0x127451e408b862e 0xf6c35e88cb10ae 0x3240718a3c8193) (w 0x352c40440c98d1a 0xb840fd85cf15c6 0x166c66a81db14ce 0x1a2c38380c9058a)) (q (w 0x1af442f87250d0a 0x29f4304860b0c0e 0x4462858a3c8193 0x166452686ad1971) (w 0xb8417181db02ae 0x324466881f0f52 0xb1442f86070222 0xdec4a28a7506ea))))) (q (q (q (q (w 0x3261be8a7d0d7a 0xb143d4850f1479 0x444395413b86fa 0x1af4064813b119a) (w 0x22c52d8a830efe 0x1041be818102a6 0x1bfc37d83170dee 0x1062328897060a)) (q (w 0x22e2a68d0b0b09 0x271c46385cf07d9 0x1ab42c98cb91396 0x78424e83db0b3a) (w 0x1a24348869303b6 0x143c16f83cb11be 0xee442b87a906fe 0x20b443e88cb119a))) (q (q (w 0x142c2478e5f16ee 0x1af448489cd10be 0x274444b89c50542 0x2712064c98113aa) (w 0x24b40ce8111915a 0x275c4e882a10192 0x27544e487690efe 0x1bdc02089811212)) (q (w 0xc1437f86fb062e 0x442020c465061e 0x275c3b389d10542 0x275449681a5008a) (w 0x32644b89811212 0x2474088c37b0311 0x4da09dc997127e 0x225c09d41538bb6)))) (q (q (q (w 0x22b429789368277 0x69435e82a1174a 0x262c247882c82ab 0x1c920aac15513fa) (w 0x3945488a950892 0x2bf4415882d01ba 0x68475884fd1706 0x23fc570891306f6)) (q (w 0x1af409d81551236 0xb1444b830f0de6 0x217c18b83050192 0x1042b1878908ca) (w 0x38c5c1413b862a 0x6941bd86bf02ab 0x4ec49089431476 0x10406482c5112e))) (q (q (w 0x4ee2328317060a 0x31bc4a281111339 0x44635e81a50a0a 0x44447f80451245) (w 0x4ec32987671736 0xc5c18a885f0192 0x1042328897060a 0x76c2c785988193)) (q (w 0x1e3444082230b5a 0x4ee08b82fa8223 0x16fc2de805f0421 0xb8c406872882af) (w 0xd3435e80e30a16 0x5763b289da82b7 0xfe20b0cd550911 0x71c0b04181996a)))))) (q (q (q (q (q (w 0x160c388840d0826 0x35020b0c5130b0e 0x6264e982c51c12 0x20a12ac33f1205) (w 0x17c17d40838f66 0x58629f81608687 0xf2e4d483591355 0x1f21f6c5411b21)) (q (w 0x1126197835304ce 0xd6c53c85db144d 0x17244cc877d0d8e 0x333c1fe8b7a86b7) (w 0x281a1fec77d1c3a 0x171a297cc5d06b2 0x153637684af0d5a 0x287c1c681fb0399))) (q (q (w 0x269c5158989126a 0x1adc22084c91386 0x1ba45bf41cd9d26 0x112c00983f88b1f) (w 0x38342648e228def 0x1e2e28985190e53 0x73453c8a7711f1 0x73451347b39d26)) (q (w 0xbdc40d878d0f66 0x1ece16286dd03f6 0x1ece3d981cd14c5 0x1ece3d981cd1561) (w 0x1ece3d981cd13a5 0x2f843d981cd136d 0xc5417f83b10f16 0x1bdc258811301f2)))) (q (q (q (w 0x144c0e4877d0b16 0x316c32641cd8a32 0xe541e0844f0d3a 0x2da42c784af0722) (w 0x1ff21cac77d0dd2 0x7ec1628c050f56 0x27142208be100ce 0x262c47789a91462)) (q (w 0x73451c8e371432 0x1bdc25880f9072a 0x72417f877d0b16 0xe5618a85130a32) (w 0x15141e0c78b1c6d 0xf021cac315072a 0x132473043c1862a 0xbdc40b8aef1c82))) (q (q (w 0x1122326c2c50da6 0x38c0cd82e30fa6 0x29b448f88f91282 0x1afc19782c50c9a) (w 0x193626489c28893 0x13244d347ab93a6 0x1eac22487b3936e 0x19c3d744498292)) (q (w 0x24dc60286d3071a 0x262c47789a9138a 0x112451c8a3d1432 0x7cc42c85c9171e) (w 0x44c08a854d191e 0x12c422786ad01f2 0xfc46fc858b095e 0xf0421e8be10a8a))))) (q (q (q (q (w 0x147418a83950dda 0x72417f877d09de 0x8a435c86b2872b 0x307418a81db1472) (w 0xcbc51b8c050bb6 0x10ac2138067058a 0x26a44e284e508fe 0x2864503898b11de)) (q (w 0x14fc663844705fe 0xf063be81c90b0e 0x6421584271839 0x390417080e303b6) (w 0x1bd200cc2c50d7e 0x62224c6d30d7e 0x1ce200cc32f06be 0x22ec3d4801906a2))) (q (q (w 0xff43be8cc70892 0xd4618a835a8033 0x203c60e878d1755 0x247c15180e305c6) (w 0x19c197835f14f2 0x139423f842b084e 0x266445588f9144e 0xc54162801906a2)) (q (w 0x161c29f8cc7088e 0xf0435f877d0392 0xf0418a82ff0f56 0xe541e087b30033) (w 0xaac2408351862a 0x14fc6638447129a 0xd6e3be81c90b0e 0x7cc55686ed1811)))) (q (q (q (w 0x38b443388af1b46 0xf244998449071a 0x367c613841707aa 0x333c00980171b4a) (w 0x376c2408d651916 0x15241ad80191bbe 0x331c292853f0a8e 0x72417f84470b0e)) (q (w 0x1e2a00cc77d062a 0x1514394435b88f6 0x1df418a81c90b16 0x7321cac5130a32) (w 0x112c227858f0a9a 0xd6c1a881d5082e 0x144c28c83150ae2 0x6600c83950032))) (q (q (w 0x25842a281d706a1 0x640e4877d1c6e 0xd462408a06839b 0x161c663853f0782) (w 0x1df400c81cd088e 0x15140eb40198392 0x661838018839b 0x3aba0ebc6971571)) (q (w 0x13244d4435b8d2e 0xc4400c4395934e 0x24cc07c8b4e8033 0x282a1e0ccb9096a) (w 0x1a0c39043fd8d42 0x1c9c33f872a8893 0x19141f88af68d67 0x1c9e6ce8d3e8e43))))))) (q (q (q (q (q (q (w 0x35aa394ca1714d1 0x26da395c6e90a8e 0x17c343477d9d0e 0xd2c71c478b9afa) (w 0x1c0c12c84b28f57 0xdba12cc6a10d52 0x101a0b5c16b064a 0x46c06a436f89e6)) (q (w 0x388a279c49305ae 0x12ba3d7c161162a 0xf5c25747b38d5e 0x1d0c42847cf87aa) (w 0x5923e9c6290c76 0x131c42447f78efe 0x271c1ac89c49067 0x219e25f89e090b3))) (q (q (w 0x2a44581867d0de9 0x184233ec82b105e 0x2862308c7d5111e 0x31ac415487d8982) (w 0x231e19f80449117 0x11248dc5e50b39 0x1b1411449cf8682 0xee2114c29f00ce)) (q (w 0xa8437c46c58682 0x27f61ac8a2e93b7 0x1e8a505c40f05bd 0x145420b4a178efe) (w 0x1b0c2f28de8882f 0x7640e9823b0e3a 0x25e42f288689447 0x29de4b58e8d1446)))) (q (q (q (w 0x404549c5b50961 0x2ae6434855b0226 0x2ae41d385ed092d 0x91411f88690ec2) (w 0x168c00883050dca 0x27a44b8424594ee 0x2ed4548882b0bda 0x1d521d3c34106f6)) (q (w 0x2aac2ad86a91526 0x1bfc1d389270216 0xc5c41086e5093e 0xc14438830f10f2) (w 0xe9e00a80110016 0x16742cc8ca51bcd 0x9144bc83a70d86 0x21c453b81fb0dba))) (q (q (w 0x8ec18b83051042 0x5442681d903a6 0x1e720e9c0110016 0x255c30088530d86) (w 0x2c008830f10f2 0x946b6423b802a 0x9a4122c049018a 0x35045b382e30432)) (q (w 0x20d440f87a90772 0xb142b587d311b6 0x2c00a86d906fa 0x1af438289570022) (w 0x21c210cc96b0682 0x440058015060a 0x1fdc10c896884d3 0x25ac2e185bf0656))))) (q (q (q (q (w 0x1b9411f81d903aa 0xc5c4a441d992fa 0x8ec4b4856b03f6 0xc3c43c826903b2) (w 0x440058015109a 0x214a0ecc1d312fa 0x2c00a86010bda 0x288a10cc9570022)) (q (w 0x86610c896b0bd2 0x76410c830f1299 0x440058015109a 0x76613481d312fa) (w 0x8fc0ea831b1789 0x1edc727831283ab 0x11c40ea88750c56 0xdf4008800b002a))) (q (q (w 0x7564b885db12fa 0x228411383ff0b61 0x1edc40d878d1102 0x59443a862b03f6) (w 0xa840ea89690eea 0xdf436c89710bb6 0x9a4187887912fa 0x4400583171042)) (q (w 0x7644bc8c59002a 0x54426882903a6 0x125a0e9c0110016 0x20a20eac6e10ec2) (w 0x2c00a8961097a 0x25d40e989650022 0x7663098e7e83a7 0x2c41484c912c1)))) (q (q (q (w 0x105a00ac0150022 0x2aec3a142198a36 0x8ee35a87050d9e 0x14ea11fc42508d9) (w 0x151c2c742698e9e 0xe9e24085848637 0x167a0e9c01503a5 0x1c3c6ab43ff8c3e)) (q (w 0x11b631a8268882f 0x354a2c7c4c91051 0x16c616280dd01ca 0x1ba422b845d1a91) (w 0x3746b3474f832e 0xa2422b81928fa7 0xfe425c42898962 0x255e22583f8924f))) (q (q (w 0x74c00a831512e9 0x25a625e8848802b 0x25ae3b885470b15 0x31524b8cdeb026d) (w 0x2a8c43c4975870a 0x25f64198a0e92f3 0x2f142df8c170655 0x288e37186c30bca)) (q (w 0x347253bc4290b0d 0x1adc4244a938e2a 0x2bde2c78a0e9573 0x2c2a58ac6e5095d) (w 0x2c5457b4b0b8226 0x5442483d707aa 0x1bd42eb8e2295ef 0x1b6435b8c67115e)))))) (q (q (q (q (q (w 0x399c2f28874969f 0xc3c18b88791042 0x22ac36087750e02 0x45c2568871169e) (w 0x102c208841501f2 0x12b629280151092 0x1adc2e58abb1c21 0x1b943768a0f10ea)) (q (w 0x149425684b50d9a 0xf54585893315ee 0x12b600a884907ae 0x1ba455dc5470f9d) (w 0x12b600a84ad10a2 0x8ea57bc6ed10e9 0x2da62e58b598c56 0x1bb4374887510a2))) (q (q (w 0xf5458a8a0f095e 0x12b4427801507ae 0x1ad42e587ca96ff 0x2a2c507887511aa) (w 0x1f2e36686e50dda 0x21245a7830f1155 0x236c40f8d4110f2 0x3e408b88711a12)) (q (w 0x151c42887cb096a 0x12b44278b7f0a4a 0x102c20883d5082a 0x12d2256c01507ae) (w 0x1f2e00a83d707aa 0x42c3e586e512f9 0x1054256818b0342 0x127c00a840b0822)))) (q (q (q (w 0x21c41be8850895b 0x24ca3e5c6f10dd2 0xdf41c08871186e 0x541eb83d510a2) (w 0x12e24bec4ad0f96 0x684499810b0ab6 0x13d43924b7f893e 0x2dfc55d818a971f)) (q (w 0x105425687cb12fa 0xf5c205841107aa 0x5455d44ad802a 0x13140c5497d8dd2) (w 0x1054205841112fa 0x102c2088e23002a 0x25f64248015082a 0x14da55dc5c916c1))) (q (q (w 0x62a5bfc2c50682 0x32341de48339066 0x2e9629287ce9737 0x104420a8b4f1091) (w 0x25f442880150816 0xa8418b8820969f 0x22ac633882b077a 0x3e408b8871169e)) (q (w 0x12b41eb83d5096a 0x1044205897d10a2 0x12b62928015082a 0x2c0c55ccab90de9) (w 0x172c6628b4f91aa 0x1b943768a0f10ea 0x214429284ad0d9a 0x313417a44ad92fa))))) (q (q (q (q (w 0x22ec347881f1757 0x172c5a78ae7177a 0x1b3c256801507aa 0x22aa573c97d10a2) (w 0x21c443a8ae70dca 0x12b43e786f10dda 0x5420a84110816 0xe0408584b4895b)) (q (w 0x25f442884ad0f96 0x127c00a83d707aa 0xf9e1f387c6895b 0x45c085838d10e1) (w 0x2c2c41947cb893e 0x21c4507838d1266 0xf5425a86f10dca 0x102c20a841107ae))) (q (q (w 0x193a3e5c7cb002a 0x24ce2e185bd050e 0x308a1aec5cf06b9 0x105420884ad0602) (w 0x2c72180c0150816 0x213c38185c70d82 0x2a2c3a288750c52 0xf541e48cc50e8e)) (q (w 0x25e24bec01507ae 0x25f446d881f0612 0xf5c1ea84b501f2 0x1b943e584ad1846) (w 0x104418088710db2 0x2e9400a84150816 0x2aea180c0150dca 0x2d6443a49798ca6)))) (q (q (q (w 0x2e2c29284af0dda 0xf4c1e486cb12f2 0x5420583d707aa 0x213c1808a0f0f96) (w 0x12b400c8c2292f3 0x5420584150822 0xc04507883312f2 0x5420a84110816)) (q (w 0x172c49988749067 0xf541e486530b92 0x172c57b80150822 0x25e61808a0f0e7e) (w 0x1d0c292868f1755 0x22bc40f8aad198a 0x21d43158ab91176 0xf5437886ed10e2))) (q (q (w 0x283c36787cb002a 0xf023e5c9790602 0xbfc43843c1858a 0x308c1eb83d50782) (w 0x102c20a8411095a 0x22ec40f87cb002a 0x1adc37a883310f2 0xc0450786cf12f2)) (q (w 0x105420584110fa2 0x21241808a0f002a 0x12b418a8c228783 0x5420584150822) (w 0x21442a387d08f97 0x105420584110782 0x21243e58a0f002a 0x541eb83d5095e)))))))) (q (q (q (q (q (q (q (w 0x1f2e1e088510dd2 0x10443e5896918b9 0x20a400a84150816 0x167c12e8bd88823) (w 0x14fc65a441588ce 0x1f460e48ac48f97 0x20a621f8631193d 0x20ce3f28d750ffd)) (q (w 0x3ae07580f310c9 0x2146038806b10c9 0x1042432c7691719 0x284a43acc8b001a) (w 0x2f024b4c6b31692 0x2a546d641a7834e 0x67c1df497995de 0x12f4515497d853e))) (q (q (w 0x2aee1f88c069573 0x2da17cc1fb05f1 0x2b9e0608ac588a2 0x215257bc2a11ca5) (w 0xd045c04b1d8aa6 0x176c4b84b4f8d7a 0xa8436249718542 0x2e9611c864e96b3)) (q (w 0x2eae22a84590961 0x2f2a5e0ce1b191d 0x5c25e5c6ed07e2 0x53a065c0cb019e) (w 0xce42d044e189c2 0xd3c30586b297b3 0x5cc5dd8178869f 0xd1c0d183be9777)))) (q (q (q (w 0x301629f885497e3 0x301e23c877f0b05 0x246e36185931235 0x28aa604c4c91455) (w 0x30de51e8c1d898a 0x4e62c981390951 0x25ec68484450e85 0x9406c8049155a)) (q (w 0x2e0c29b850d1056 0x2cac63783bb169e 0xdf436c8705058a 0x7c2254c3470d7a) (w 0x38c443497b951e 0x313635f8921112e 0x207262dc0ad1581 0x1db433c4c67833e))) (q (q (w 0x322e08684b498d7 0x136c22684290555 0x32361be86f8889b 0x161c2c6847f1541) (w 0x7ec665882a994b 0xedc31483e90baa 0x1d544d589af1c16 0x1b845558cfd1c66)) (q (w 0xa7c4d28c6f1376 0xc147438aaf0346 0x137428a86bb120e 0x23944d389b909be) (w 0x11e42428dfb0556 0xc5c4bf847f089a 0x6dc65284ef1352 0x2d94684444d82f6))))) (q (q (q (q (w 0x146c7438aaf134a 0x149455089bb0d76 0x371c2c58b171372 0x32944d484ef089a) (w 0x792226c1b702f6 0x93c65383350fbe 0x88c22486b3003e 0x207c3fa8a95044e)) (q (w 0xa846cd88a5113a 0x329a127c5cf03f6 0x1f6c3ca8def0d22 0x89c111801f03ca) (w 0x226c40f87f5161a 0x173c0fd82a1114a 0x120423d82aa8893 0x26c02182f089bb))) (q (q (w 0x2cc057819f0766 0x1fac3f98a910f76 0x10e0f280850446 0x319c34881d1020d) (w 0x7ec36e82f305e2 0xdec1d98274810b 0x2c343dd8831010a 0x1fac3f9878d1522)) (q (w 0x10c11380030002 0x269c26e88e500ce 0x1ed43e087b10fb6 0x18bc268879f0f2a) (w 0x11241898ae30c5a 0xa844d889a3066a 0x10e23085cf03f6 0xdcc49586291a29)))) (q (q (q (w 0x22941dc897d0626 0x89c3c687f51062 0x2f8a042c2a100ce 0x21447284dd0a82) (w 0x10c64689bb134e 0x118412786090c16 0x7ec15081511362 0x10e0b289af0b9e)) (q (w 0xdec2a588b51375 0x14542928aa10556 0x10c71a858b0a36 0x26bc36e81fb0b9e) (w 0x704182899f02ca 0x1b5c40c8d628087 0x305c3ce89bb1356 0x7ec22685ed1256))) (q (q (w 0xc144cf831712fe 0x2160b289af0d86 0x1f6c38f8dc30f29 0xcd44d281e50086) (w 0x88c1dc8bf5003e 0x1e34450882b044e 0x7ec4d8881b1522 0x5944d78305133e)) (q (w 0xc5c4bf82a10b92 0x325200fc5ed136a 0x1aa454e85b507e6 0x3e42a384b30962) (w 0x7c5d082f11356 0xc5c4bf81fb06f6 0x5944d78305133e 0x2a4a00fc6e10bda)))))) (q (q (q (q (q (w 0x10a402185230826 0x153c58b858709de 0x59400f892b036e 0x17b44da831712fe) (w 0x13bc021401f8e3a 0x6644d285250b0e 0xdf424a8c8d116a 0x1b74150801f1376)) (q (w 0x267c18b897f03f6 0x17240b289af060a 0x1bcc3be85ed136a 0x10e18a89a0803f) (w 0x7c04dc3cb1371 0x162c4ab84b0815f 0x1812059c54519ce 0x2acc197870306fa))) (q (q (w 0xaac30f87390e66 0x12c20e8c9b91bf6 0x331c2c181270896 0x19c12341e58a8a) (w 0x6640e389bb11ca 0x26bc5d580b30636 0x2ce4da82a1134e 0x239417880670f59)) (q (w 0x49c49581cd06f6 0x74405980f90226 0x10c15080af02c2 0x26d44d3801f1372) (w 0x7ec37985c90bda 0xc144cf831712fe 0x7e0b289af0d86 0x22d420e84a511b5)))) (q (q (q (w 0x26d42e782a10f92 0x1b744d889a3010a 0x26bc18b897f03f6 0x1c0437289ab02ca) (w 0x267c60b89bb06fa 0xc544d086c3060a 0x1c04372809b003e 0x2daa00fc6c3003e)) (q (w 0x1b540fd85cf04e6 0x1bcc26c40438c56 0x207c46a887f0086 0x26e41be87c911b6) (w 0x26ec3c189a10eea 0x7c3bf89b50ed2 0x2163578cb88087 0x5e2021c043155d))) (q (q (w 0x236c04788351766 0x14940988d0900f2 0xdf41e08a1501d2 0xf8420a8bba8137) (w 0x26c07780918122 0x253460282ab0a36 0x25fc15085931372 0x33fa04dc1c11342)) (q (w 0x5e2057c40d0a36 0x312401b85990b66 0x2bc1558b610a2a 0x44c08681250602) (w 0x2a9464783f10136 0x26ec3bf89b50f06 0x164c18b86e30ed2 0x2abc36185e5060a))))) (q (q (q (q (w 0x10c4d784650382 0x55a04dc01f0eea 0x166422a86270472 0x1745b08c4907ee) (w 0x2ce00485931782 0x164c059851b0121 0x254c2d980ca8123 0x25ec48d85990862)) (q (w 0x1740488879019e 0x1e0c3bf8bc1024a 0xc142c983170dc6 0x11940e086c30bca) (w 0x7c3ba8043135e 0x1dfc6f940918136 0x26bc36185e50b26 0x2ce00f87750086))) (q (q (w 0x20dc02f82391445 0x1794361843107ee 0x335202fc4090b26 0x1024499805f061a) (w 0x7c3b4877f0166 0x179436183170dc6 0x26c02189af0b26 0x3bc718813080bf)) (q (w 0x11940e0809100be 0x10c4d785e50b26 0x7e361801f0eea 0x2b2021c0ef0261) (w 0xcc060405f851a 0x26e1c08b4a8123 0x3772059c6311c05 0x7c4d641d1838e)))) (q (q (q (w 0xdf40fd88b4803f 0x1f3a127c5cf0daa 0x46650a811d0232 0x47640f887f16bd) (w 0x354200fcb31003d 0x305a139c7a30d36 0x13bc43d42758bda 0x364c1f28b0a8557)) (q (w 0xc3603387fc8603 0xece3708bf3090d 0x3a121e0c2cb0b41 0x181c41b43cb8d86) (w 0x236c08e88d487e7 0x26da08ec6d90e86 0x34c4a7441d803e 0x1ac4275871a8893))) (q (q (w 0xd4c15b444d976e 0x67c44842ad855a 0x35616c80d4856f 0x365a16cc6ed1575) (w 0x23141fc43538c2a 0x22cc42e44659956 0x47c37884b8892b 0x17e22e805e894b)) (q (w 0x1cf226ec6f1197d 0x137e227844b153a 0x59438085ed1a39 0x31da275c6e10d86) (w 0x44c42a45b386fa 0xe5420e45b58dca 0x2c345568c82872b 0x1b3c3ee441d8c56))))))) (q (q (q (q (q (q (w 0x2b8c2d546058d6a 0xab63bd82ac8daf 0x157a0aec54702b9 0x1ba461c455f8812) (w 0xb62320c6410aae 0x1ba463442d98bc6 0x1e8e1fa8d108efb 0x32523d6c6b51689)) (q (w 0xa2c5ad47b18e2a 0x1ed63878759193a 0x9f23ddc1c30b09 0x1a2c44f427d8652) (w 0x1b741be862b023a 0x2fc0de80928f83 0xa2c32740938176 0x2407780ae8f9f))) (q (q (w 0x10cc1f147dd8382 0x3c448847df806e 0xc5c4cd47f3934e 0x19840f98dec8ffb) (w 0x18a4301485d844e 0x180e1508313044e 0x1abc1f28c91189d 0x21e608f84b30962)) (q (w 0x21ee4ef83471225 0x214a448c6cb1999 0xfd46b844118822 0x132451248538dde) (w 0x22ce2488b74913f 0x7bc00683e107fd 0xf842cf43ff8d96 0x291a462c6cb03de)))) (q (q (q (w 0x284a436c98d10da 0x13244c448e5865e 0x24ae26489dc920f 0x3b607680f50821) (w 0x3d64c583591319 0x24ea474cbfb11d1 0x29224a6c8f3033e 0x33524a7ca3906b2)) (q (w 0x363a4bdc4390866 0x200c3cf83cf07a2 0x109412686391126 0x1114269826d0cb2) (w 0x1bd45bb8caf185a 0x23345eb87430772 0x1ea4556882d1162 0x1c74367880915de))) (q (q (w 0xf3e1a087050d6a 0x195c22284d316a9 0xee45eb874304da 0x2ab445d88350d9e) (w 0x109438e8c2d115e 0xd045bb8705195e 0xf464588a950d6a 0x76231cc29f17e1)) (q (w 0x195e3098d971842 0x1a3c33f8d0716d5 0x10945a948038d9e 0x1ad43028723094e) (w 0x1c9426987050d9e 0x2a5445d88350e0a 0x1bd44578aad1162 0x2e2c22286b50d9e))))) (q (q (q (q (w 0x179409c44a78476 0x224e0e18b988273 0x1c8a4bfcc051ac9 0x267e1a283b9049a) (w 0x2dda4d0c53f0b15 0xdf41a383b91692 0xb141c68b5c9347 0x26a67358e20934b)) (q (w 0x4e24d5c6c11cd1 0x1d9c13941398b46 0x16d62a985b484e7 0x33da121c23d0485) (w 0x7244b549ad837a 0xfb638a83ec92d7 0x4ea4d8c6bd14d5 0x1b64664413b8de2))) (q (q (w 0x1f2e24887ca936b 0x25d24dbc4931915 0x155c26f49758db2 0x26ee3788c4e89bf) (w 0x180251ac6bb1469 0x1b7c0824601963e 0xbae36182ea820b 0xd422aec55d0e9d)) (q (w 0x17dc308435188f6 0x1d3e35e87aa8c23 0x462057c009015d 0x17e444c41198dda) (w 0x17ee36885fa8f57 0x288a33ec6d30cf9 0x1af44bc48998b26 0x107636a841c92f3)))) (q (q (q (w 0x29ca3d7c7790f5d 0x1b7445a4a23865a 0xdb6732836c916b 0xa5203ec19b00f9) (w 0x217c2d842958bb6 0x2e413f80ac8b63 0x17444e5427f8182 0x9740bc4a6b9386)) (q (w 0x2eea12ec9d91776 0x3ab2233c95308ce 0x9ec0ab49d98bee 0x3a3a33ac6750b7e) (w 0x3042539c76d0e2a 0x16fa549c6eb0742 0x1b9c35387f104f6 0x117e23c845e84f7))) (q (q (w 0x1fc648885d11231 0x2a8649a85d7127d 0x1c92559ca871439 0x1ed255dc70709a6) (w 0x2c7e2a3876506b6 0x1bc4007811b124d 0x14741b28178924f 0x27b443389de9663)) (q (w 0x88e61e822290cf 0x21da5a2c4c91439 0x388a43bc10d022a 0x269a5a9c47b0902) (w 0x1d942c349a7861e 0x151c65a4b658a8e 0x387c33a4b758dd2 0x164c37681ef03ce)))))) (q (q (q (q (q (w 0x1b2c2f18d9719a6 0x19d62f6879c83cf 0x2e4240ec1a31039 0x368a53bc54914ee) (w 0xd645184b998902 0x2f5e2648a1e9767 0x2f945f1c77514c6 0x2fce0e183591482)) (q (w 0x16325ccc47b1731 0x14745f98b9917c6 0x184432f4b998386 0x11ec2a2858497c7) (w 0x2e665cc8a3097e7 0x2c525d9cbb31481 0x368c2a285830dee 0x356439c86a90c3e))) (q (q (w 0x2ecc0b0851d02da 0x1afc443416d8eea 0x27944d782a50702 0xcbc1af836514c2) (w 0x299c272847f127a 0x2d946d185250a92 0x5b42c68cc70b0e 0x2e6447a851d01ae)) (q (w 0x28c45d9877502c2 0x5cc067897282db 0x33e2a48579153e 0x5ce69183f91629) (w 0x10b439986a9019e 0x584360851d0856 0x38d2067c4090eea 0x368a4d7c7750a3a)))) (q (q (q (w 0x14744d780cf03ca 0x5b45d9877502c2 0x10246918844819f 0x28c20b6c6a90d42) (w 0x298c422ca1f0992 0x90416040cf819e 0xa946a249af847a 0x2adc32d8a83067e)) (q (w 0x7a58ac5630ed2 0x3354532401f861e 0x368438a84ea9733 0x161c2c5842909be) (w 0x1ff2275c5470ed2 0x2bbc41683b7053e 0x23ec44b837b0a1e 0x71c49089ef1286))) (q (q (w 0x6640e081c9036e 0x13ae1628a3b09d6 0x5ca608c4df0b15 0xc144ea41738d52) (w 0x13ae00f84eb1843 0x30e62c384290b15 0x2e0a61ec16514c9 0xb1407186bf112e)) (q (w 0x13ac541837d003e 0x27542c581991242 0x31240e489ee9893 0x225c0aa4c498b16) (w 0x7240e089ef1242 0x389a0aac2c50332 0x313e1c6819d112e 0x20aa0c0c18106b5))))) (q (q (q (q (w 0xb145c14c69883a 0x16fc31485b298ef 0x322e25e8a289907 0x28ec2758c919496) (w 0x2e442258da089d7 0x6dc58585b514ee 0x15d46244c9d9406 0x28ec50183050382)) (q (w 0x24840718c4e8aeb 0x14942a28da10a36 0x27bc2ba858b1342 0x250c2758a83062a) (w 0x280c18289d5193a 0xc3c4dc8a3b0d7e 0x23ec5778e908aeb 0x225c0cc81c70a1e))) (q (q (w 0x15d471a858d1242 0xe3418a89ef0ffa 0x32744a184eb1506 0x26e418289d5058a) (w 0x5522baca3b061e 0x93c61e49a18d7e 0x14fc6d0847f14f6 0x7944d085870a4a)) (q (w 0x26e418a89ef0ffa 0xc144ea838d061e 0x32744a184eb1506 0x26862ba8a3b1406) (w 0x3e44908e0905e9 0x30f6162885517ca 0x12c40cf80f91735 0x11ec2258c0311f6)))) (q (q (q (w 0x15f461e8da108f2 0x15d44d085710852 0xb1450186e51476 0x27bc4dc86d9071a) (w 0xc1418a830f13aa 0x13ac5418c9d1286 0x2b7c6a044eb8ffa 0x250c07c89d518ce)) (q (w 0x23ec58584b119c2 0x23ea2b8c47b0896 0x225c4d6882b18ce 0x35144278a91065e) (w 0x3e408a810d1a82 0x67c1238b988aeb 0x109c2ed88fb00ce 0x368451484e90902))) (q (q (w 0x196c1508575180a 0x15c437285810af6 0x2adc3b48a830aee 0x15ee3fe84eb0ac6) (w 0x13a421386ff0b2d 0xc7c6d0869d0d5a 0x16042bb81130b6a 0x15ec610457d89d6)) (q (w 0x1ff42b8857d1286 0x1da45418563156e 0x15c650184eb0aee 0x158c55b837d1841) (w 0x15ee27587691506 0x15c62bd8571003d 0x275462681171761 0x250c47d8b150702))))))))) (q (q (q (q (q (q (q (q (w 0x7040db81c71242 0x196c15087691506 0x1ff42b184eb156e 0x32422bdc01f01f2) (w 0x8f40a7457d822e 0x1c40438da702e2 0x15d407788fb0a2a 0x4344a1884f18ce)) (q (w 0x20ac5018113022a 0x3514548832f112e 0x15f44ea837d1a82 0x85c07c801f0af6) (w 0x1da454187830efe 0x13ac55b865b0542 0x15c62b887fd0ac6 0xc94068871b031d))) (q (q (w 0x1e4047896702f2 0x93c6268a6501d2 0x12cc6d085250ae6 0x85c4278493065a) (w 0xbbc16e87fd0542 0x2a0c55b837d02aa 0x158c275865b0ed2 0x1b942b88c050d7e)) (q (w 0x1fbc4508602831f 0x93c417883114ca 0x319c23a86ad0bb6 0x23ec25a8a290a4a) (w 0xdf4035805500a2 0xfc4532405180c2 0x36842b982470962 0x2bc54f819f0bb6)))) (q (q (q (w 0xac02088fb1452 0x63c0048071005a 0x1ff4150806100a2 0x2a0c55b837d02aa) (w 0x158c275865b0ed2 0x1b942b88c050d7e 0x1ab43d140519286 0x181c0884247954a)) (q (w 0x7ec36c82a10f82 0x206c088c5cf0c56 0x213c1238a650f6e 0x10437f80e901de) (w 0x15c43fe81310df6 0x2a0c55b837d02aa 0x158c275865b0ed2 0x1bfc2ce41558d7e))) (q (q (w 0x1ab40c78031005e 0x2c2c18f80550d3a 0x13ac2b8815500a2 0x28ec00f8c211406) (w 0x7ec315811c80a3 0x63e55b816482ab 0x2be2123c3f71265 0x1454276431f8b9e)) (q (w 0x1c6f941418282 0x164c4998c8f0812 0xfde1fb8c8e89d7 0xeca276c29f18bd) (w 0x1d621d9c7670c76 0x1e6a2b8c7150aaa 0x1304514457383c2 0x2d9c1a48ae48aeb))))) (q (q (q (q (w 0x1dbc33c43498d72 0x454086884e8af7 0x1a0c34085ae8afb 0x7ec369896f0dea) (w 0x16be2648a288b03 0x124c55446039476 0x2cbc52c465b821a 0x19e63018a7f00a2)) (q (w 0x1b4c37a8b0518cd 0xa945f8468186f6 0x18bc0fb85ac8d07 0xcd416585368b5b) (w 0xabe15c82ae8c5f 0x60233ac6c30ce9 0x142c4d141818d3a 0x142c63746fb8d76))) (q (q (w 0x1d9e21980b88e37 0x1ac23b7c37d1079 0x28d2069c0d301a2 0x183e44784070c1e) (w 0x33823cdc08d1759 0xfb23e0c3f10a8a 0x3bc72c43ed8ee2 0xf1e3bd83c68fdf)) (q (w 0x165c2cf81e90be9 0xde61bc87948ffb 0x8601080270fc1 0x174c4b78c6d05e1) (w 0x22ec40f837d03f6 0xdec0cf896c804f 0x1d402147e18da6 0x10e08981190632)))) (q (q (q (w 0x35ea3d8c4130f61 0x115c52240db81b6 0x207c3fa8222907b 0xd34720422383ea) (w 0x2b54171484f81c6 0x259e07182c5067e 0x317220fc41f0841 0x472210c5410a96)) (q (w 0x200e1be81fb1006 0x22462c985e31121 0x268637387150eb1 0x1c3416583850ff1) (w 0x26e627f8a3a9347 0x39a51ac7791625 0x39e01280fb01fe 0x1dc18c4a458a6e))) (q (q (w 0xbf41ca4aa58262 0x2b563d1841085fb 0x301257ccbdd1659 0x4543d14b05821a) (w 0x2c5626489de9627 0x1ec21e0c2cd0781 0x18ec09c4b998aa2 0x5062a181409737)) (q (w 0x18dc0ff826b0f79 0x2152135c38b04e2 0x2c82138c6e90aa2 0x1ae4427834d0a16) (w 0x65422d81908f7b 0x48408d84108323 0x213e2a38a928237 0x2a4e52684bf1479)))))) (q (q (q (q (q (w 0x2c865c989b10f8d 0xd2c3d6825105bd 0xe1c1c787c684a3 0x13f42828912871f) (w 0x2eb64fe8a3e8f5b 0x1dae3c0876b0c9d 0x193c3ce84c51391 0x10240928a150ea6)) (q (w 0x9840ab879307c6 0x351c01c81f10472 0x164c36186e31386 0x27140b289510bca) (w 0x166413182648f03 0x12ec4e24263951e 0x13aa132c9c9138e 0x1b0c37181570656))) (q (q (w 0x1da43bf85e50b26 0x11240bb44bb82ca 0x103421a84e90ac2 0x20dc4a986270812) (w 0x70425d823919e6 0x1e0c3b489bd0082 0x1b8c13285630efe 0x5942f285930d86)) (q (w 0xb745574265862e 0x2722132c2650893 0x164c3bf866b090e 0xb6c3a845618bca) (w 0x8e411e81570c9e 0x12442b086270892 0x246c2cc84311b3e 0xfc400481650d86)))) (q (q (q (w 0x164c2f28007191e 0x1d4613283170dc6 0x13f409b89791139 0x26f44e482a10682) (w 0x27144ea876b1132 0x176c1ca81db07e2 0x7b441b856113a2 0x5943a881ef0d86)) (q (w 0x18a413289c31302 0x17940038c8f1982 0x1dae18b86e30b26 0xa8c03385e10cc1) (w 0xa0414680bb11ce 0xbc0ed86290ed6 0x27442ed8607006a 0x189c21589c31302))) (q (q (w 0x7b441b81650ac2 0x164c2f283170d86 0x1022f0c75103de 0x33cc1508b8919d6) (w 0x27243828783137a 0x178424381570272 0x15844e88627086a 0xd41ca88370c0e)) (q (w 0x1d440f781ed0072 0x17942c986c30dc6 0x275418b898102ca 0x1b145a48cae8ac3) (w 0x2abc16e83f30bc3 0x357c150892d12ba 0x1e0c43889d1137a 0x8e410687050efe))))) (q (q (q (q (w 0x16fc65681391392 0x1b0c371848702ae 0x26040b285e50b26 0x158418b826513aa) (w 0x7046f8846682af 0x21c411c8041106e 0xfc41fa832b0ac6 0x1b0c37184eb0f12)) (q (w 0x15840b285e50b26 0xc5c132878102ae 0x2cfc4e441578762 0x17943618c17041b) (w 0x994224815684cb 0xc544de41578ca6 0x1dfc106415782ae 0x55e0b2815713a2))) (q (q (w 0x55c0b287750419 0x83616d88b282af 0x9963278239106d 0x65a1f9c65705d5) (w 0x1b0c1f9444980ba 0x119e313883687e7 0x395a0abc30502ad 0x1c12344878aaa)) (q (w 0x2d8413081f10812 0x1b0c3718cd51236 0x582123c5e50b26 0xf8400645558eea) (w 0x1d4611c832a8ac3 0x119a3b5c05114b1 0x26823c0c8370862 0x12042c647838a82)))) (q (q (q (w 0x22661a287d490e3 0x221a44ec19d1159 0x25fc2c249518702 0x37da4bcc549023e) (w 0x12046d2497f8a92 0x46e08d8ad4951f 0x32557c4e102e1 0x2dda56ac51b0a2a)) (q (w 0xfc42e04b61901a 0x1e041234bb18c7a 0xbbc25d87f70472 0x17942c986c302ae) (w 0x1e0655c8a4c848f 0x19ac27587510c4d 0x76c48d85990862 0x594741834105c2))) (q (q (w 0x1afc16282ef0dc6 0x1b0c38e8157042e 0x189e09c85e50b26 0x1e0433a84c514b5) (w 0x11d433147519456 0xbc05d8bf911fa 0x10c4215891b03e2 0x119c41b897b0c0e)) (q (w 0x176c11c8281051a 0x1d4453e84eb0656 0x18a4313880f1142 0x1b0c2c985e50272) (w 0x55c17786e30e3a 0xa0610b82dd1456 0x1f8c61380090419 0x90432488370c3e))))))) (q (q (q (q (q (q (w 0x2e8a106c5930472 0xcac3278c8f0812 0x1dcc1f9432b8b26 0x179409c820d0656) (w 0x1e040ab82ef0dc6 0x85c1408a830d82 0xc5c4ce420d85ba 0x19d452d420d841a)) (q (w 0x28f4106801e8503 0x1fbc03583d6841b 0xd0468f432b8262 0x13ae1ba862e87e7) (w 0x320a313c55b0231 0x2c9c46081f3155a 0x25a317c70516ee 0x1242d8464986fa))) (q (q (w 0x35045b882e50b63 0xdf436c881f0f52 0x198e46d86bf058a 0x233440f85b11a81) (w 0xdf42b5804516ee 0x1161a086bf0db2 0xb1417a85b105e5 0x207c1dd81a10b63)) (q (w 0x7cc6424751906a 0x1e066a08b7101f2 0x2e4a4bdc1150821 0xbc211acb55046a) (w 0xbbc0a482f50782 0x2ad655a81648783 0x3352123c30f048d 0x213461184e90ac2)))) (q (q (q (w 0x357c2a483f507e2 0x2ad412385b51616 0xe344f1892f036e 0x91e0ab820d06fa) (w 0xfdc08780d30329 0x1c3f7875c81a7 0x34c0898627032e 0x1043a9874d15fe)) (q (w 0x164c2f28e5b0272 0xbbc37182dd0d86 0x24ec0ab89e30e7e 0xdec0b2801f0ec2) (w 0xdcc1238eab13c6 0xc540e9831702ae 0x181c2ed866081a7 0xb840ed8599143a))) (q (q (w 0x20b44188aef1142 0x1dac36283410d7a 0x179409c88690c52 0xe5416286c30b26) (w 0x9cc52a82a1061e 0x1cfc0ab898f13c6 0x4e618b831501a6 0x194c123c78902c9)) (q (w 0x1d3609c83150e3a 0x8d23aec2c51a85 0x1d0c2698425088a 0x2ddc39182359a12) (w 0x1af43ae88cd11b6 0x5242d1830f072a 0x263c52880d305de 0x1c140ab86d9062e))))) (q (q (q (q (w 0x4e4106831513c6 0xd0400f474d8e9a 0x1d3618a89e30e9a 0x164c2cc860710b9) (w 0xb940ed821d0436 0x1fec51786bf0fa6 0x35045b8860d0092 0xe541628331067a)) (q (w 0xbbc0a486e3061e 0x207c36086d914a2 0x235c45087a90fea 0x17940ab88db0542) (w 0x2b146d3421b931e 0x62c270823d135e 0x21c28b851f02e2 0x24ec63388f3135a))) (q (q (w 0x4a40898877021a 0xa841de8199024a 0x4964c789e314aa 0x4c4397803119a9) (w 0x1012094c0ef1a36 0xf7401f821d87de 0x11bc50e80790bb6 0x29544c785a311e6)) (q (w 0xf94202446f80c2 0x176c1ee8469136e 0x11bc0358a1d095a 0x29544c786e300c2) (w 0x1ab43bb446f947e 0x4c46dc87a307ea 0x18c441c87c708de 0x1d1c419870b0c66)))) (q (q (q (w 0x4a450a85250e8a 0xcf448b8a2f024a 0x336c1ca833f0662 0xbbc0a486e3061e) (w 0xcbc36086d914a2 0x8344fe8a3f0436 0xef40cc881b1082 0x29541508a911056)) (q (w 0x55c4c789e31356 0x350400f41258bca 0x3450a412981f2 0x20dc292861f10aa) (w 0xfc431482390e8e 0x164c5e285bf00fe 0xc3c1ca8b7103e6 0x28fc09281290bca))) (q (q (w 0x834371821b13fa 0x26ac52a86c102ae 0x187c66a412593c6 0x215450a85610316) (w 0xe543c0812907e2 0x55c4f186e3061e 0x37b43a341298bca 0x2dc4250821b83e6)) (q (w 0x1b8c18783951a8a 0x17942c9820d02ae 0x149410d8b7088df 0x28fc1878129072a) (w 0x1b8c2c985e508de 0x20ac5568a91041a 0x26ac52a82a10772 0x55c4c789e3024a)))))) (q (q (q (q (q (w 0xc5c09c874d0ed6 0x496069831503a6 0x6640e38bfb076d 0x24a453b8da48253) (w 0x15543df819d039a 0x38c07a88851706 0x4e619f82c50eea 0x4c00b84ad0a5d)) (q (w 0x32ba10dc519001a 0x236c5bb8c2d046a 0x1b64382875d119a 0x1af41a082ef0292) (w 0x11be755820c846b 0x1dac0ab85a3046a 0x128606981251cee 0x2634494881f1179))) (q (q (w 0x342429f854311b6 0x161c23f85251b4a 0x2b840e08e35198e 0x262c317850b09de) (w 0x9cc50b820d0d36 0x12844cb85e90efe 0x1bcc16283410d7a 0x39dc3b581570dc6)) (q (w 0x2852139c317024a 0x9cc00f44a192f6 0x18c40fc8cdc84e7 0x2bbc68485b316e2) (w 0x236c06285f71522 0x1784415882d119a 0xa845ac875d1a8a 0x1c1436c82ef0292)))) (q (q (q (w 0xd0404b86bd058a 0x1040e0825c895b 0x164c2f281650b32 0x1c9430384ef0d86) (w 0x1af41a08705195e 0x1a6e3b5830f072a 0x2dc417083df0489 0x207c3d48aad1a82)) (q (w 0x12b434d88cd1182 0xd0435e809701ae 0x1c141878395058a 0xbbc0a485a30db2) (w 0x39dc3b5827302ae 0xc5c18a80d3024a 0xbd406285a081a7 0x524342870916de))) (q (q (w 0x11ba062c2c505de 0x161a069c12501a6 0x9164858dbd100a 0x36f40f8803904b9) (w 0x10d40ad891b1216 0x20dc23386070862 0x1c7417784bb0472 0x1b0c0ab82c505ba)) (q (w 0x277c3fb85e50b26 0xc54092831701a6 0x56c382846e82b7 0x63c0698e87024a) (w 0xd2c5ec40d381a6 0x2852092c2ef0292 0x34a0adc4a1021a 0x44c617418f9512))))) (q (q (q (q (w 0x63e18a818e84bb 0x492139c00d0fc5 0x8d2092c0dd01ca 0xf8c48d443186fa) (w 0x1d740828e0e87c7 0x1b7c1778149103e 0x76c5b34105858a 0x181c416859915de)) (q (w 0x1efc23b8665077e 0x119e5a680d2886b 0x246c1f18b350ecd 0x23c40ed8e17013a) (w 0x284c0d38b670332 0x43c45288350f52 0x35340a9800717de 0x158c17786e31436))) (q (q (w 0x164c36181570762 0x34c66b86290bca 0xc3c1ca86bd0682 0x26340c78a470542) (w 0x119c49c831708ce 0x3544218820c821f 0x1c740ab85a30ca6 0x31430385e0834f)) (q (w 0x7840ee8a910b32 0x2d3c5c1882b03b6 0xa841bd81a116b2 0x1af40d38a47021e) (w 0xc3c1ca82c50682 0x290c36185930bca 0xc5c0ab8467131a 0x832062c18f01a6)))) (q (q (q (w 0x55c1b9837d0766 0x43e2f4818f01a6 0x2cd40ad800718b5 0x1e2472d86470ea6) (w 0x164c2f28cd702ca 0x158c47f8bdb0d86 0x31438e83b103a6 0x69e069818f034a)) (q (w 0x34c2b18627048d 0x63c38e83b103a6 0xe448d43b3818a 0x66403881310076) (w 0xc4017891a8077 0xec75280ef0262 0x66406281130766 0xc60d3818f01a6))) (q (q (w 0x28da01dc71d0861 0x289406981a7898a 0x6cc450843487c7 0xbc1708131101e) (w 0x18a448d81db0072 0xfc42f28cd70ac2 0x156c34e86ad0962 0x16d406983171556)) (q (w 0x55c16280c50226 0xe5435e818f0682 0xc3c1f183b3048e 0x34c38e83b10ac6) (w 0x54c49a4039831e 0x20c466b88a10c52 0xa8406983411426 0x7c0c783171252)))))))) (q (q (q (q (q (q (w 0xc60188039127e 0x56c560800700bd 0x1d4c0648b35086a 0x335c72d81650c52) (w 0x158c36185930bca 0x5ec38e83b103a6 0x22844e7820d0d7a 0xe541a083bb1062)) (q (w 0xdec06981a1062e 0x3140ab818f0062 0x13f43594039861e 0x166451b8a950c0e) (w 0x2d3c1dd81db105a 0xc3c1ca82c50682 0xdec36185930bca 0x63c01881a102ae))) (q (q (w 0x262a018c03901a6 0x8d42c9862f09fa 0xe5416283410d7a 0xc5c37185a3061e) (w 0x63c069871d02ae 0xc408785e90ca6 0xe45cd820c8073 0x21a459740318062)) (q (w 0xe601880d30bca 0x1d0c3478e1905e5 0x229444d881f155a 0xdf436c85db026e) (w 0x83406982a108aa 0x18a40ab818f0072 0x14a408c8a1a818b 0x385c00381990e92)))) (q (q (q (w 0x164c2f28bc1191e 0xa8456880c5126a 0xec40e982ef0dc6 0x8340ab837d062e) (w 0x18a4069818f0072 0x2632062c45508b2 0x17945e084c10962 0x1b8c06289890b26)) (q (w 0x34c0ab831705de 0x2e72062c45508b2 0x2fec05d809304be 0x97452340938522) (w 0x385c0cc87490a52 0x1c0498ad1127e 0x2f145e08c8f00a6 0x29ec4cb85930bca))) (q (q (w 0x117422a844f018a 0xbbc37186290c7a 0xdf401883170762 0x63c01c820d02ae) (w 0x34c66b840901a6 0x24e4d5826480a7 0xc3c5038a3b0c3e 0x14c01c8031062e)) (q (w 0x335c2f285930d86 0xc3c04940bb81a6 0x24e2f285930d86 0x1b0c41b89771749) (w 0x187c66a842f061e 0xc418b8a030a5e 0x17942c980530072 0x24a062c0d319ae))))) (q (q (q (q (w 0x5ec33140938c3e 0x2854292855f0e8e 0xf842cc857d03b6 0x24c3c483530cd6) (w 0xec40e98563062e 0x8340ab837d0062 0x164c361818f0072 0x127c0698cd70c52)) (q (w 0x1794187839502ca 0x24c1398da08127 0x179405d80c5061e 0xc418b80530b26) (w 0x164c20687e280a7 0x15d452540938bca 0x34c018830f0126 0x164c2f283f7000e))) (q (q (w 0xbbc18b80530826 0xb6a018c6e302ae 0x22cc32782411b32 0x104c01c86e31356) (w 0x164c3618053081a 0x55c17780d319ae 0xc42f2830f062e 0x16640e78cd48063)) (q (w 0x59401887890cd6 0x1b0c2c985e519ae 0x158c01c8053081a 0xc60c783b101a6) (w 0x1ed201cc51f153d 0x37c41ea40538ec2 0xa3405e409395aa 0x266a05dcae90c9e)))) (q (q (q (w 0x21d2062c9831b6a 0x37c428a80c98026 0x5c06440d38a36 0x43e0e188708193) (w 0x43c5f281cd0191 0x12043dd41538386 0x59628e815282af 0x2d6a0c7c8190b65)) (q (w 0x1fa20e9c6450aae 0x136c064420d8c62 0x1d8436085c50e6e 0x187c21042358e1e) (w 0x25943608aa70f6a 0x147c06442478eea 0xcc45c142658a2e 0x814133807e84e7))) (q (q (w 0x29da03fc5a303e6 0x63c6a041bb8376 0xd04324418f8e0a 0xd2c6e48722851b) (w 0x36fc0c042db8d7a 0x151c187c69906b6 0x10242278bd486b7 0xece3d88c950eaa)) (q (w 0xb8a1eac50b13bd 0xb142548b7702b2 0x148a0acc3470d7a 0x10242c1858b0382) (w 0xdf45bf43e38826 0x1b043ba870087ef 0xb141be8b828843 0x10d60fd8af68863)))))) (q (q (q (q (w 0x199a1bcc37506f1 0x18a474987250556 0x1da45e9875b0e06 0xaae37086530a9e) (w 0x43a22cc6e51799 0x131c4c7410f8a36 0x11be25e898a88cf 0x11de37983b11561)) (q (w 0xc437085410f61 0x12b65a3898e8943 0x266225dc0d31719 0x145e23b84c1920e) (w 0x241c4c5451f9316 0x21e449445299332 0x2414062871a8a5f 0x262a2a0c71d1306))) (q (q (w 0x6742a0455f8992 0x15d635d8983120a 0x2f846d285191c0d 0x16662a28c068afb) (w 0x1d5a2f0c47f1469 0x1e822f2c6431a5a 0x3c41ca45e98d7a 0x6ce0d98e5881e3)) (q (w 0x1196209855108c9 0x2622169c2d30729 0xc144c04627897a 0x192634c8c1a8c5f) (w 0x193e3198c350ccd 0x137a183c3070729 0xe52331c96b0ee2 0xbb41ca436186c2)))) (q (q (q (w 0x19ae365839485db 0xe5207bc2dd01ed 0x1b241ca40f381e6 0xc2e18583948d37) (w 0xda2167c2cf0729 0xba41ca436985ba 0xb46168839485d3 0xe521aac3550729)) (q (w 0x7ac1ca435786ae 0x7be0f7839483d7 0x7c218cc2dd0631 0xb741b541f185ba) (w 0xd961b2839486d7 0x342364cb970729 0xd8c1ca40d185ba 0x1b2e584839486c7))) (q (q (w 0xe52371cc4b0729 0xb7467947019a52 0x19b633683948e13 0x128a38dc2dd1901) (w 0xc241ca44a385ba 0x1cbe16e8e608613 0xdb2351c2dd0d45 0xb742ca436d85ba)) (w 0x1d1616e8bba8b2b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(10,163),(11,119860593524883),(12,139103322169537),(14,10920940888539839766533),(15,2039860),(16,299617157098853695484477120517),(19,7647018130938571280943393435738153),(20,126033025614159698469126149),(24,2040039),(28,5131989433544352968066905574359180),(29,314474553042879622396837797929),(32,9482761497892474323009),(33,337598493947176549464216022717710839570589),(34,21104029974474172029588662673998258197),(35,886400735277397600362601693191),(40,138555177050236),(41,631425893781221133864861925538),(47,131402243891334),(49,122406432757876082136391684),(52,51177630760659505729110241412768743430),(62,386578382959305066761281567924922548912145),(63,2832529517943985306995213925517512490407485446),(65,262466260059102798556430442500),(66,1108009217821139103),(69,68010194853064910488985750),(72,62870636594532526574338181),(73,68010231742054406217244806),(75,2576175538828136249009048058765332),(76,126450683093065),(77,314474553190408538990575878175),(85,4503205020737253030085446568378502),(87,68009641239055924328562821),(89,172884213875458018691234231915361341915180),(93,628946084324630586615332479116),(98,9298023796647515365416),(99,262460819745340580137078677510),(100,131956026753228),(101,6936696433976968110220),(103,1139537164662710374),(104,100067571884085),(105,1080987620459790493),(106,7748474768760792842387),(109,17613995112392062015314716584002502660),(115,25389471520405551241682965),(117,963869836059918422),(118,1080963426908545158),(120,10537312308),(121,10000310324),(122,139102583586856),(123,702643465285042229),(126,14647106643980540108804),(128,1148557009912447198),(130,4828269244114166900325524046922763820886802436),(133,83021986971678),(135,1153045213423575185),(136,8620628266413514715358334032470057),(140,8523395679379462021252),(141,72544072541029185182908548),(142,314473646274736963220564008998),(145,963870386419851397),(146,2535563669436711720926666868187157),(148,792354168993580202133515894825),(155,111225344864159682557190192),(156,1551071831831259822174200679304289508305790920747083169821),(157,968378385771675814),(160,9224385467181551575197),(162,75566055071188231870718099),(164,1491011),(166,116010960257179),(169,77380107905922524633079953),(170,314473646385417427662821318697),(171,8302034753246612136081),(172,7708078258839841491549495354630173),(173,8855477608954727776388),(174,77078356133924276428005582),(176,1153060607929049303),(178,77380587588825184271048849),(181,9298154414233064145051),(182,1130529965207118029),(183,66800826099900788803485832),(185,9261387047768147288270),(192,9076901592632542290126),(193,1032478867289171909012273487901),(196,5030488230267736517742854200860694),(197,1008926177124515936),(198,67405731727066671241920652),(199,38388006954214600514904086),(200,7637807818416556556438),(211,131948912320585),(217,716154814057291909),(221,9445746393866707673247),(223,88521222914112),(229,9445881507354093740192),(230,9445746393866841620625),(231,13691822245),(232,1153054010859290769),(233,77380661434359820211380431),(234,77078356174462170967818414),(235,1153060609405583580),(236,139104396042404),(241,1315075283132653572),(242,1153045214430683343),(243,72846562344937013604958389),(245,11611185204),(247,11074052148),(248,774711505958502453),(254,2150190453584585897409895756611588),(257,262470492295739760873408970758),(258,262474118076930293647676858374),(261,8523220018653901873302),(262,2576175538829833561149505236582446),(264,819750800968704134),(265,1035923583082487942),(266,1035927981128999046),(268,1013431426018992285),(269,76472860120873842840051777),(270,446504633550722663928413208842008329781254),(272,11474383756343523115049),(273,1072091741169988442425332670500),(274,123705862897680),(276,2109551357672841624852033526038545),(282,77078356174462170498187452),(283,307041168638461097597651427356),(285,4686036011203483729982),(287,2211045119104011747347490360803356),(289,869289845570257029),(290,77379554490081816338759708),(291,631425893781221123419367194710),(292,102266259734690),(295,38387564200847577683779625),(296,940927521831035346569444827156),(298,2576165636215955190222519139557405),(300,115461677007078480159907902),(301,9445818464106941382829),(302,118211393142943),(305,604184865207510754666625581204),(306,1139542661952815261),(308,2150173131189928875084353894891550),(309,70622499146272975151635090492348579887),(312,140202431144086),(313,287221736446438968159098896404),(314,1148554810553671905),(315,4686022490505305563183),(316,130870278536229392593764366),(317,631425288912419899384035377314),(318,860284847150874779),(319,515045321926098099812703469702),(320,9372067518257248059488),(324,549710363109187388973622886534),(326,38388006967725399397015572),(330,539068416266718458408634578121970246172713),(333,1639378441399410732),(341,2329668615704109504944572026920917303769359252159306629168),(342,1139543209829343394),(343,1085469776657268881),(347,314473344264642967556124303377),(359,12282388532),(360,12550823988),(361,12013690932),(364,132506655056079),(365,114859316620756203868667949),(367,1387141674136010772),(371,136905774579798),(372,12685041716),(373,9445872513350387859624),(374,9002857882567748780084),(376,1396149973036613654),(380,93696104915636158239940630),(382,1499188),(384,7261659776110605797251718872227881),(387,1581108),(388,16711688244),(389,1384500),(390,732897077063346537469573406737),(391,77380661402834072996921559),(393,111225344864159681416273961),(396,1116998272919339061),(397,1148557009174143191),(399,111225861386506744732450857),(400,130870721258093759498174490),(405,522459663977790119690865098897),(406,1108003719927685270),(413,14020088509750529450013),(417,74356280566225577106915463),(420,51177732271744540592822693277680771078),(423,14020088508101261893661),(424,1013429776952729684),(425,1099010815733375172),(426,103916399468596),(427,139100906020916),(428,16979255381),(429,77380661402834072996946135),(430,124826276857168573564903465),(432,103915459944500),(433,1139514621251829812),(434,139100905775156),(436,7084401006900166230069),(437,9298023808194401632309),(438,348491517859473674017431342529030229557301),(439,1010196854899879905402200621122),(440,2576168112700828905866535981408297),(444,14352044306644888641580),(455,2576128490155799620174094440693791),(456,1148524020670759074),(458,1474612),(460,549700692145365843807275499662),(462,1148522919883980959),(464,1148522920622260386),(467,8302034753246612160657),(468,5152281742740121736583994464714894),(469,1144019871287656606),(470,1144019871287582878),(471,76473782561672966145056988),(473,42540468503563585849316579985233526940),(480,6287839163020111044943508718927876),(483,626470504780333200254396809376),(484,124804368744580),(485,17114800369),(486,13208949690512576405571),(487,765085332285368784425711026229),(488,7646782895130054670844387771531317),(489,887298196832829572),(490,864759854173519901),(491,950348591616016516),(492,27381252195),(495,115457101795695841719599151),(497,9445867996555345789135),(499,32702415033070910310111986987623380248706257633324),(501,122060220588179),(502,1148541614736023735),(503,12027736550504854511622),(505,11363757335096324431892),(507,314474553264073912597447180310),(508,126457663250566),(510,138003139313814),(511,9335070434673412186245),(512,1153060608667254963),(515,15053020595190753755202),(517,923326993851793540),(519,1099008066618687525),(520,131951194325124),(522,604183051597523993776805355668),(523,140204713058492),(525,933444573054567718107344601165),(526,124826276857169123924820030),(527,14020088513050675093573),(528,1139547611433074913),(536,314471831225602389870454767636),(538,89464680079549716725309476),(539,9408924972108614082722),(543,13577312602189103489072),(544,139653412757623),(547,1153045214430625985),(548,67102725648525156399825031),(550,628949711360505988119847649435),(553,9335137996365679403184),(556,1121520016971980998),(559,72846562295392469364818062),(562,1148553160346525911),(563,1008898683628593192),(565,999917325514866823),(566,172881887584468717800025651669693069017118),(567,92364815802408),(569,67103316016394208050987140),(571,16711688232),(579,77077101530108795473338518),(583,1878069769794920477),(586,314474553374993101358751350876),(587,633902378470275652120437309614),(592,9445881520549575532763),(593,864795044049289269),(594,8191322758108935544991),(595,172884214037719771400932070998304895778876),(596,314474552821352054828417941533),(597,14966907031),(598,15033761832),(600,122060220711062),(603,2535603292889062655211326757535792),(605,77380661375801478505291933),(608,136350716829736),(615,1153045214429700129),(620,8053489704),(622,122060220809399),(623,1153061706769506511),(624,995397782834733202),(625,38387195225417763256680495),(626,9445872500153832145056),(627,1004404982089474194),(628,1067476821644779680),(629,37783285587324972227100694),(630,257511175503508768520681955336),(633,968374535534575763),(641,292173496529775496914805170198),(647,11363577191111095369757),(648,2515281263158786803703400460992540),(651,106114147065896),(655,12953387048),(659,1753209),(660,16644374568),(661,72845344589573134576918664),(663,32703842429144840743744893722369490126974075863070),(665,15200626083974682902576),(667,292173496603584993957834391574),(670,72238003618342918676676640),(672,31904879729927074694342485546866376736),(678,8781690632659889864870),(682,1139547610023682263),(686,77076954032733892203765910),(687,92367097503784),(688,119860593467525),(692,11400659830442998251558),(693,38388006895667805359087654),(696,9445881518898898518175),(697,123615100264526885496700934),(698,3894638638907113610132184749113375),(701,77077913376038258994585776),(702,5192923329040788679467099902705704),(704,2576165632589140860415081416417321),(711,657599221734514773),(712,26643054691),(714,7084410015748688412725),(716,9187564039927376830671),(717,129757942939812),(720,2150098843603716459575852614696964),(726,886400735609443500039457857577),(727,138546787590229),(728,6287839156976330528628998995689493),(729,14093884496544365289527),(730,136903896260767),(736,1071984270166769830),(738,1148557009912176828),(751,11806208975238779445265),(752,1139543211977195725),(754,633902378359595188228338614447),(756,15385147558008749203476),(765,4464634542225271103526),(767,11363757363134139375652),(768,38388006967746290789048373),(769,16912449657),(770,4686036011203080978492),(774,93696437024583479422476329),(775,67798335410198960808242130852264820780),(776,4575283464424686731308),(787,92364815900712),(791,136900472389672),(796,11806479192864413949969),(800,1148557009375387855),(804,138004548583588),(805,9408965512752537133215),(806,100063678996534),(807,7748791630851748451635522590867503),(808,1144045712428351662),(811,1139544862318452957),(813,140202833797267),(817,1148541614467702977),(821,2007092),(822,1139543211976663092),(825,42540427911505465924779328036943560866),(826,136905372737751),(828,2064508),(830,11843354688055209811990),(832,299616552193046382318341840913),(833,11806479219254303629329),(835,140203907670182),(842,4817127040286137966448878706248486562033737734),(845,16980549684),(847,9076870068535266394247),(849,9335174033410109014069),(850,314474552304933298255260254240),(857,1711436585126035516),(866,11806479192865823432752),(868,851275997957562420),(869,968361341596360756),(875,3991994022591623291395634858234270115495886892),(881,134698496589876),(891,1035947775090065607),(892,314474553079777614144354091056),(893,38388006841624609830600733),(894,14093884496543895789647),(896,118207835955252),(900,1135012671898640437),(908,74357940935341591244529842),(909,85771907293237),(912,9408884439714182652111),(915,67128407373934418065678652638176313366),(916,1657456611449176112),(917,1148557008301646014),(918,636377653827673173426536161458),(919,702608275946250261),(924,1153060608667254972),(926,1148536116574019782),(928,33853944816841031409844268),(930,5111711971772292256281481385705525),(931,1720444884026638398),(932,38387453479834795660148768),(935,11363757328498919055401),(936,589388667587609929160731290552745842876437),(941,1153061708313116862),(942,8782575547291691768124030245576745),(949,138555176222816),(951,96718751479049958212427805),(958,77077913330993465621053602),(961,9445881510652964200638),(965,140203907670151),(966,3481897),(967,1769950938648330244),(968,1787965337157812228),(969,1121526065158439108),(970,1751958533056086060),(971,1823994134176776196),(972,3318039),(973,72845455256526777952116878),(974,9187577559523157352663),(975,1769972931565568044),(978,105559626424384),(979,3514653),(980,3547445),(981,33854018585804027250196524),(982,85770296369245),(983,76473450434700799683182664),(984,77380661402831324217852123),(985,1108007568553853107),(986,633902378470275654318923940002),(987,11437445230550093045801),(988,3481873),(990,37783433413493434687594525),(991,756683909819277361),(992,1040455223410811063),(993,3252503),(995,262470492037476332793191841836),(996,14093884498193834369086),(997,1108009218089869447),(998,4259615217133407037068699517697311712884391967),(999,1144046262788145343),(1000,1148541614937571521),(1001,14647097636781151133702),(1002,1842030525603495980),(1003,3383583),(1004,3318049),(1006,1013422626704695429),(1007,1613965),(1008,299616552525263421529078882321),(1010,14905541226988472623148),(1011,1153045214564450385),(1012,309519165997544756919495245870),(1015,720662262109577349),(1016,1035913684323213340),(1017,81918448533532),(1018,3547433),(1020,126035017979635242799349786),(1021,1783483730447679532),(1022,614092012816045240081272307845),(1023,1819512527466643500),(1024,4464580473187998277652),(1025,314473344043282059563471659049),(1027,14942340130748496445506),(1029,1441240395807178812),(1030,3121461),(1033,9445881522749001294014),(1034,111225344864159680946511889),(1038,11806208975237504278545),(1039,3547447),(1040,756685010740740136),(1041,126035018231867610875183154),(1042,3991994021428548795075370103158827757202644996),(1043,13577884568688433569833),(1044,7748791630851859145610763730280496),(1050,3547457),(1052,3318087),(1054,15436669071),(1055,3449161),(1057,3514697),(1058,15436030054),(1059,633901470742785174533391515804),(1060,80273342496852),(1061,14610298737421724516418),(1063,633902378027459205012183679138),(1064,963850594338021462),(1065,8560329705974398378119),(1067,3514709),(1068,139102583701558),(1069,68009604521225754697244822),(1071,67),(1072,314473344264642967556124303389),(1074,9408960997608909955229),(1075,136353804714048),(1077,15089914069593136472110),(1078,6004187518583481351833409825325064),(1081,3514721),(1083,1008924524165496928),(1084,487325227694881569500936433706974923522151),(1085,864776898751397949),(1086,6510272596),(1087,3449191),(1088,3481959),(1089,1139543211977179324),(1090,314471831225602389870454898708),(1091,2576153250165031468994611160416276),(1092,2211017883516157902312198535028742),(1093,11843381719552337100862),(1094,37480722203628425615786028),(1096,132506654777517),(1097,77077913344508114605678737),(1098,2576175535806559587752570792615984),(1099,1134992872366907445),(1100,123617277219031559224901678),(1102,37782068102212808392040477),(1103,131949516423253),(1104,3481969),(1105,419247152002633912475140212974032112369668),(1107,124826092412252981700476978),(1108,419247152002633912475140212974033521770502),(1109,1117012568181407864),(1110,37782068102212808392048669),(1113,76473634987712128990503090),(1114,314470925970277392872976605222),(1119,9445818464106941522125),(1121,9445818464106941358256),(1122,1062973770632175749),(1123,4685909879623765975069),(1125,15790975927630359339028),(1127,3137845),(1128,299617157098853693286393544736),(1135,11363487112520941248532),(1136,2535600817613557656686692804059165),(1138,11806767449630455439392),(1140,1080969473349263401),(1141,7932955736241568268438),(1152,1153054010859307153),(1153,314473344264642967556929617951),(1158,140204713058524),(1159,8120885332),(1170,1148541614467629239),(1171,69521425950599287018021011),(1173,105561237135424),(1176,9445872506202152755387),(1177,628947897750361596845895565510),(1187,1139543210634780829),(1189,13872496543863466238055),(1190,8264852992934283845665),(1191,139104865665144),(1192,2576153250165031459983563279294484),(1193,138554573168781),(1194,991319),(1195,126457864577158),(1196,5192928284428498061084938158391454),(1197,1148557009912430780),(1198,1144014365272825887),(1199,1148550411231920335),(1201,1153060609002537147),(1203,2352969983477604496554597858672669),(1204,309519165960660268824102510624),(1205,1148541614467711169),(1206,2454463750954141672437497559515153),(1207,933445176853336168330711982121),(1208,279807697917532493240246542368),(1209,1121522765482082451),(1210,1720444884026351671),(1212,4990029902014842348417731548815493),(1214,11806208974137992667153),(1215,9445872500154502996125),(1219,299616552193046385068060434461),(1226,14093884494345342033979),(1231,940931148534693700615275003949),(1232,9445881510652762874046),(1233,15385156547615750807578),(1234,38387896201687066527186975),(1235,16710697012),(1236,1080990365681393769),(1238,990895282651799685),(1240,1711436585125765173),(1241,119988322814690197361541124),(1242,1720444882952609847),(1244,1134975282328608797),(1245,7932955736241568268447),(1247,9408979023553701355727),(1248,9445818456959444811983),(1260,14020390286112150470763),(1261,314474553079777614144354091049),(1268,11806425149670295044137),(1274,819741998432395327),(1275,9408663734191356371094),(1276,8194407950801318875095517702299680),(1280,6493974569610130817105),(1281,16913186940),(1282,7047444454062500708488),(1284,500946821961624773695481621470613831303213),(1285,762644817382671865780378181652),(1287,1116972980930379896),(1289,11806425149670160670752),(1290,8523395679379461947524),(1297,74357424376962979982393492),(1314,1315858312389827324391628231970459787811061781),(1321,122060220711071),(1327,314473344338429959794820833318),(1333,1035927977974374454),(1335,552159645380695914853813379110),(1337,1148550411634614491),(1339,9445746393866707402911),(1346,11806208974138932191261),(1347,991329),(1349,14093884498194169839678),(1350,14093884498192558907423),(1351,68010121075104611535298600),(1352,3383607),(1353,139652339056761),(1354,3416445),(1355,421971238626495623837783361260723659489286),(1356,113260906135695),(1357,933445176853336177676560818217),(1358,1153061708313116883),(1359,544759509646406076895413289100),(1360,1080950780108546078),(1361,11437512784544503603222),(1362,614076294640315697284552753297),(1363,1148557009912430812),(1364,1148541614467727510),(1365,140202162667679),(1366,3383679),(1367,4482878044082744748514611005898892),(1368,8053588008),(1369,15033376840),(1371,1157562001754161216),(1373,14020088509750731038780),(1374,8855148793948214386743),(1375,9408979025203170083004),(1376,936835043887792261),(1377,1139547611097530583),(1379,9445881522748867313852),(1380,1013397337400311944),(1381,126457663250599),(1382,2548021),(1383,3416405),(1385,2629941),(1386,1013431426018943109),(1387,160950945671151468505186172948),(1388,14093884496543291547703),(1389,3137857),(1390,102763159193687218027266068),(1391,2629943),(1393,279808000370424893023302664236),(1394,11363739315200122454036),(1395,7637744768020833730696),(1397,1153060609002799292),(1398,81919253839900),(1399,3416373),(1400,9445872508950931939516),(1401,4807223265279966923562076994928678),(1402,8053653544),(1404,7748766872050815147554488925798470),(1405,1724914395571945504),(1406,37783212016539602115731488),(1408,1153060607592603709),(1409,3449209),(1410,1108009218089869459),(1411,1139531116677685405),(1413,123709488152735),(1414,3383655),(1415,1396163717401862163),(1416,1139534415481462938),(1417,127008023134343),(1418,105561237037120),(1419,1153061707440586911),(1420,123153356161064),(1421,1040445326731427912),(1422,1108005919286091926),(1423,631425893670446080635820359842),(1424,517249969179152949875868089096489562128428),(1425,309521886338902304169849552916),(1426,123314344747336099095494722),(1427,2576175539735826751410799137669158),(1428,113260906021007),(1429,38385793119740276106379296),(1430,14093884496544566927454),(1431,16912449633),(1432,76472859940697968619978892),(1433,1099005867595538637),(1435,16710795316),(1436,16710795318),(1437,16710697014),(1438,136895707914294),(1439,12214607926),(1440,16710901824),(1441,92365486891048),(1442,123153423269973),(1443,11275083816),(1444,3121473),(1445,314474553190408538990710325280),(1447,37781330218939061262123040),(1448,309521886338902304169849667620),(1449,1013429776952729672),(1451,6004197427546102059795050794393638),(1452,96718677764131257546350633),(1454,38387896201690914952200230),(1455,7261870196599025378302320429162534),(1456,11400659863432441069628),(1457,14093884498193834369118),(1458,9408979012007419895968),(1459,11363716799950899028004),(1460,4686036011203685048382),(1461,11437553318590417354790),(1462,1139538264241840292),(1463,11437512784544503603238),(1464,11437553318590417379366),(1465,1139514621251829917),(1466,1148541614467727495),(1467,14020097521899197399100),(1468,11806488200064071442464),(1469,126455112474729),(1470,9445602264932790042685),(1471,309520675531379683284700364822),(1472,287221736446443471758726299680),(1473,287221736446443471758726266900),(1474,314470321470415540720478142508),(1475,309521886338974364513270726688),(1476,37783433354935644281241632),(1477,4686036011203080994878),(1478,9445881507354093281437),(1479,114852565098911131306205244),(1480,9445746393866908729503),(1481,277331515939624790701357154348),(1482,74357719601440902302277839),(1484,77380661402831324217827543),(1487,1720444882952634419),(1488,11437373174605322436639),(1491,292173496603584993958035767328),(1492,62870636653085369849487502),(1493,131406069620886),(1494,139103255052384),(1495,7674566190327676371077),(1496,8892375605649576943782),(1497,139103657705574),(1498,93696104744499372399837215),(1499,9076897086833086128283),(1500,14020088513050473570349),(1502,14093884496544566927422),(1503,67101286662874168734933134),(1505,19647332212727234408218646),(1507,11806425149670295044141),(1508,8302025743298712887456),(1509,1040455223410835663),(1511,118210789040275),(1512,9408965501208202059959),(1515,126451958202453),(1517,711647912471830561),(1519,114852565098911130903347229),(1520,9445818456958974943392),(1521,61147003104704681136526135748672733228),(1522,9445746396066401747101),(1523,126451958226985),(1524,16912425077),(1525,1153060609606951100),(1526,1080990362929848404),(1527,9076843046387410083975),(1529,8302025743298712567953),(1530,11806479219254303899693),(1531,1148541614467629206),(1533,1080943079768596521),(1534,72846082459336082153635976),(1535,9150233644881339097129),(1536,13577312605488242360365),(1538,1108009218089869462),(1539,9187564039927511089359),(1540,139646433435733),(1541,1153045210403168349),(1542,14093884498194169970750),(1543,6490995042706660274804602572111902),(1544,77380661308245835431665824),(1545,9298194926832661831741),(1546,1134992872836702269),(1547,1148554810553598177),(1548,131949516365865),(1550,139646433239125),(1551,1148557009912316094),(1554,72846082648514208632062006),(1556,626471413061253001856599474333),(1557,14093884494344268242975),(1560,14020088509750529458235),(1561,9408965508355497582782),(1563,17046683745),(1564,1153045214564819104),(1565,61147003104702867452716371966354128924),(1567,14020088509750529499195),(1568,1441256894924070972),(1569,9298163434072474353694),(1570,11437841578103627202598),(1571,14093884495993535733819),(1576,118207567093831),(1577,118203875909655),(1578,14093884494345342009403),(1579,37782916742518788984291357),(1580,139104932995287),(1582,981902380337037398),(1584,549707644132933932576710770832),(1585,981889732597473426),(1586,1148550411231879313),(1587,11806208975237504294929),(1588,97020983006032652906577982),(1589,77077913376038260135559344),(1591,314474553190408538990576066592),(1592,1144032512986611838),(1593,2941239),(1594,2109531549725444853037173026586632),(1595,287221736446443472858439221268),(1596,1004420922860011550),(1597,1004420922859913246),(1598,131956831363177),(1599,1139543212446990500),(1603,9297978721614351212598),(1604,108202698242201285109932073),(1605,138546787311701),(1606,314474553079777614144219832368),(1609,108203399286036679835312166),(1610,633902378359595187678180262094),(1611,1396163716931960851),(1612,1396198901773951014),(1613,93699942342885263777652774),(1615,14093884498194371297374),(1616,66498484090639526938181777),(1617,139650191532151),(1619,11437445232199360462895),(1620,7674638256168252850309),(1623,14020088513050138124341),(1624,131407076188294),(1625,981886983952621719),(1627,74357424422001728390611081),(1628,1108009217821393055),(1629,1085495067304034468),(1630,9445818460806795862192),(1633,9408965504507206557855),(1634,14093884491596093440062),(1635,1153045214430617760),(1640,756691059061342248),(1641,1099010816069132452),(1644,124826276857169123925016614),(1647,4503234731599910820776388678795406),(1648,122060220711095),(1649,16643981409),(1650,124808395808902),(1651,122060220784775),(1652,15385147558008279416877),(1653,8117414155483744403489),(1654,314473646016437487651898409001),(1655,77078356066332894192443542),(1656,131957436235919),(1658,1032478869355378396349382189109),(1660,1144046255204147305),(1661,11806208975238309601309),(1662,9445881521099398504670),(1664,11806353092075787255839),(1665,1153060609606951132),(1666,9445881516150522241214),(1668,14093884498192558989367),(1670,77379554422519023688474774),(1671,93091568137790504300855325),(1673,999917328669073543),(1675,32038674249289998237212676),(1676,8892344050210917433480),(1677,8117414157133615906949),(1678,633902378359608698477062373582),(1679,11363757332347545362452),(1680,93091568047714663261249556),(1681,138003609215111),(1682,76473782561670216627486877),(1683,11363716799950899027988),(1685,9445881507354093740240),(1687,123709488226439),(1688,9408852905719624155286),(1689,77380144799411770892746909),(1690,11806488200064943972400),(1691,9408852908469007302810),(1692,1153061706366836926),(1693,8302034746649542385821),(1694,13577312602188096593959),(1696,11437553318590417379350),(1698,38385793119740276307787798),(1703,13872514559911377379369),(1705,421969742839352174943318742096617521856516),(1709,314474553374930038865783070751),(1710,11806488200064943783967),(1711,1040455223410417811),(1712,15938558905564990767164),(1716,1116979029250982008),(1719,2031713),(1721,86441664369572614550798343),(1723,92367097700392),(1724,136350716928040),(1727,9408695262138332397718),(1729,123705862881296),(1730,1139532208202645532),(1731,9335065932721440604188),(1732,88517128732700),(1733,11806208975238309740589),(1734,231997675199934759797019889317968914386248728664227846),(1737,108202919607636518030991401),(1738,9482765964655509372982),(1739,1099010816069132484),(1741,111225344855152482161532969),(1742,14905446628856175190060),(1744,1135026966690889852),(1745,1035947774888738918),(1746,981897982156013608),(1748,549711269803552101045015560334),(1749,14020088505352482988085),(1751,3911169165218134999084),(1752,3568538478916091037698768639644746277009375238),(1753,14905446628856040955950),(1755,1153061707239112815),(1757,1747420847360221188),(1758,123705863176220),(1760,9445872504003532390573),(1762,9371648620262064889941),(1765,76473450434700800018735264),(1766,1157557610485874752),(1767,945882908765622199109221318703),(1768,9445881522748867059900),(1769,9150296699128104099903),(1770,74357830281905344559308966),(1771,9150598491985956544632),(1773,9150598490336890331256),(1775,9335137992517052792977),(1776,5152281742740121750094793346826382),(1777,136347495620693),(1778,16643711061),(1784,1013431426018943123),(1786,77380661434359819808522399),(1788,1148557008704381135),(1790,7708078258235267946324730235494450),(1791,42374213577184149730500987348122329238),(1792,589388334651804284785403324724320158236678),(1793,2535563671855448907461402672087084),(1794,11363577191111229612061),(1798,9335169517714511872120),(1800,115457101755155197461012511),(1801,136904633532470),(1802,128452537793670347789828144),(1810,633901773675301922482066571421),(1811,2576153250165031468994611160285204),(1812,2150098845719558045365482201071620),(1813,1153060609606656157),(1818,1153045214430625949),(1821,74959304481358209885454456),(1822,89464347903039054343880711),(1823,9150242665829321703544),(1825,11806488200064943915055),(1826,131956831232041),(1827,68010121075103512023670824),(1828,15033098325),(1829,11400551742402673942569),(1830,314471831225579870772470718484),(1832,1130507972356915350),(1834,97019248719316160239206408),(1838,6715317451105015078933),(1841,8486204891529061244949),(1846,11437661439067005837365),(1847,74357498236005668240351430),(1848,1139534415614607388),(1849,11363716799951167463444),(1850,314471832996512338944708681748),(1852,421967749017621098016838501415330152333316),(1853,119687567112829833253822501),(1854,594279229125681128751108456592),(1856,5192923324204826885310747958026293),(1860,77380587593335930254500013),(1861,7084369465202650300469),(1865,131956831748201),(1866,1080963974248079414),(1867,1080949680596918300),(1868,1035933475532513344),(1869,1144040757646008425),(1870,21103948896836493291974489747940106281),(1871,1013431976714698897),(1872,609136625549358407283098419335),(1873,3099179117818564100100),(1875,9371765736939972976680),(1876,876598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2601304 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe523a6c2dd13b1 0xffc1ca4753918a 0x3b6076839487ff 0xe520f3c1e70729) (w 0x3ac1ca47579662 0x10e16e804281d7 0xe5216ec2dd1549 0x120c06043959122)) (q (w 0x28e40188a308907 0x1dde43d88d08ecf 0xe3a3c0c2c51a1d 0x9a21c7c5390a6a) (w 0x1c143a18a8b088a 0x22bc556882884d3 0x1ffa3c4c8b71142 0x1f1408383830712))) (q (q (w 0xb7a002c0050f2e 0x1ae412a438383ba 0xe261a3896884ab 0x1e86168835505d9) (w 0x324a3d1c50b1471 0xcd444c47bb8d0a 0x1f8e2ad8a528f8b 0x16862d08e3d0f2d)) (q (w 0x1e5e1a386bb0e49 0x1fde37a85e91161 0x218a3e6c7050f99 0x13e4236478f8f1e) (w 0x11b6302823b1716 0xd1c236850d0c09 0x13e60d88d3288db 0x143635185ed0841)))) (q (q (q (w 0x28e400f8a39062e 0xbcc3488c888d47 0x22ec457881f161a 0x20664878a2c900b) (w 0x1ba438a85510ea9 0x20ce17f89de9053 0x149a41bc3591915 0x2144dd48418032)) (q (w 0x1f3c2e340858de2 0xc42a480428f9f 0xf942d48c9a8087 0x1aec1a68bde8b53) (w 0x21562a38c10909b 0x20160fd86dd1009 0x2c341b98db71b25 0x5e242ec8af100a))) (q (q (w 0x3fc17b4863955e 0x148c663486983f2 0x1f42438c4090826 0x1f462a3896b0852) (w 0x21d65f08e0d0b19 0x2edc25c81131965 0x3bc074840a8973 0x22463608abe8817)) (q (w 0x14de162833f0a6d 0x9d244cc1fb0ad5 0x3e467742758d86 0xbdc48a8a4d1272) (w 0xb147028b71176a 0x1fac5778a91003e 0x7ec36e82270fda 0x25941828a2d138e))))) (q (q (q (q (w 0x24e245ec0311482 0x1edc5da83730556 0x2a44452812f148e 0x1fac3fa8275152a) (w 0x22541138a4d0fda 0x29044fd81fb0dba 0x1af44c680610062 0x7c1a08a2d025f)) (q (w 0x22f45258305138e 0xaae4c68061053e 0xaac3f6c31513c1 0x263450d88f10baa) (w 0x290451f807510a2 0x632004c0090062 0x48c2a18c5d085a 0x4c42c38cc71c6a))) (q (q (w 0xc143ba81c10a3a 0xb9c6fa8938831b 0x2dc45da8373149a 0x143c4048a910f6e) (w 0x7ec36e8775058a 0x7c155c0311482 0x28b44e3818d122a 0xc5c4c687ed060a)) (q (w 0x3e45648938831b 0xbde16282f7176a 0x205c57787811459 0x7ec36e86bd05ee) (w 0xc45208317131a 0x63452587ed068e 0x29340888a468a87 0x290437f87690efe)))) (q (q (q (w 0x2c9a428c6c30062 0x23c245ecd091816 0x11ec50d886d00ce 0x2e3458b85c915aa) (w 0x22f45268c1704ea 0x704098812310a2 0x207c48a878d11b6 0xb1417b85431036)) (q (w 0x29044e386dd03f6 0x1b0c18b898d0062 0x292c00f83410d7a 0x48e18287ed031a) (w 0x12842a78c3918b9 0x2ed4526893904ea 0x142c4388a91164e 0x381452580411012))) (q (q (w 0x1b740fd82c50556 0x29040958305138e 0x245419f85630062 0x3ac095ca2d0d7e) (w 0xc5c4c6812301de 0x158c00480070fda 0x3ae18a8a488013 0x206c08e88810f75)) (q (w 0xdf45b8862b0247 0x28b41558914831b 0x293417382470a3a 0x143452385cf031a) (w 0xc4520898d03f6 0x4ac40b82f6848f 0x7ec36e8151091e 0x4ae51680311482)))))) (q (q (q (q (q (w 0x24e40858d0d0975 0x1b743db8bb506e6 0x3672085c1c103f6 0x745ac80dd00c6) (w 0x20ac68f874f10da 0x206c5488aef0f1a 0x4ac48a810b102e 0x27ec5218a2d025e)) (q (w 0xc452081fb0012 0x305c2e48341058a 0x9d452382a11436 0x7c1238a4b149a) (w 0x1b0c18289c7131a 0x2a1456f8bb48013 0x2600489e080c7 0x2cac5ae84ef099d))) (q (q (w 0x241be8705164e 0x91c52583410d7a 0x271c0fd801f058a 0x26340188a41060a) (w 0xdf408e400993c2 0xc144e3410b83f6 0x1c142e7862b0216 0x1dfc5258a4d148e)) (q (w 0x278400487750ed2 0xc4520898d01d6 0x2652483171492 0xd040228b6105c5) (w 0x36ea022c4fd058a 0x1ea43a88b6706f2 0x131451f411d81ca 0x2dca004ca1b0012)))) (q (q (q (w 0x1ccc39a82650c96 0x24516412b8e1e 0x4be1a08ba68013 0x48e0fd81230f6d) (w 0x41a123c5270011 0x2dac178804b059a 0x1f0c0fd85d3100a 0x22ec40f87fb0f56)) (q (w 0x149c075427586fa 0x16b445140eb93c2 0xb8c0ee81e10d22 0x1741a142ab85be) (w 0xb9e446866880bb 0x60217bc3a31281 0x1db468241818d2e 0x7ae0f582ec8687))) (q (q (w 0x14da1bcc6b91a41 0xbaa081c37b0206 0x1b8402942eb8ee6 0x207c5878e0080a7) (w 0x34245ae88db0402 0x18ba25dc341058a 0x2664286c01f0c02 0x150e4c589890992)) (q (w 0x260a2d6c6d51295 0x252c4cc45438a86 0x2354581854308ee 0x1b544c586bb16c6) (w 0x266400c84668a87 0x18be4c6898b08ee 0x26ec0638a09059d 0xdcc753837d009a))))) (q (q (q (q (w 0x7cc13789290d1e 0x3844596874715f2 0x2ab466c88a1188e 0x22bc45b87a9161a) (w 0x1adc2e585ad1176 0x1b5439f898b1326 0xc14753426f8c56 0x2664315873f0e8e)) (q (w 0x262c41b898d04de 0x31e02680c6859f 0x263413783051331 0x18bc4c1898b106e) (w 0x150c4c588371336 0x198412983b88b5b 0x4dc4c44253853a 0x223c435801e8c97))) (q (q (w 0xed432e856f0536 0x1ce43ba898f0c96 0x94c4cd89930c0e 0x11c44c4429b865e) (w 0x1dd40e3858c876b 0x11843df83b5131e 0x266c14d865f0cc2 0x54c70289048537)) (q (w 0xed64c58775003e 0x7c35f811d1a4d 0xee43df83b5131e 0x266c32989930536) (w 0x1ea44c58837131a 0x22d40ff883504a6 0x21cc2d689811d4e 0x236c46b88d91142)))) (q (q (q (w 0x18ac36a873f059e 0x18bc4c1826f1332 0x150c41b898d1336 0x168c3298e931316) (w 0x260475384ba823b 0x19d4182898d003e 0x2d1c35d8705131e 0x262c4c282eb1336)) (q (w 0x7fe08e89970e7e 0x9be4cc8b7b1715 0x2c2c042808b1595 0xe0408b8929036e) (w 0x263413783731d4e 0x266439f898b097e 0x2164c5899908ce 0x9be1c0888b1ab9))) (q (q (w 0x15f465c81991252 0x75c19786a90e06 0x1de444183af02c2 0x1b1c3098d77131e) (w 0x21441b899b131a 0x168c4c581ff1332 0x21608e89970daa 0x260a08ec6750959)) (q (w 0x2164c580850a2e 0x1d9437485470f69 0x252407a81d78d8e 0x32540b68da481eb) (w 0x19d45cc858309be 0x1e5a0ffc5470dd2 0x7fc260429b8a16 0x3692167c98b0b46))))))) (q (q (q (q (q (q (w 0x1ba40e3846517e6 0x238c0e383a705d7 0x266c4c189050d06 0x255c25743b58a8e) (w 0x17d459986ad16ea 0x151c37481c10b0a 0x1bd445d8835076a 0x1b444c5899b0d76)) (q (w 0x26643b689971352 0x263c07a82cf0ed2 0x2144ce851f168e 0xdc3fe44678b46) (w 0x334441086ad153e 0x1bdc673873d04ba 0x19a430384650912 0xbac2c287bf08c2))) (q (q (w 0xed4233865b0382 0x22ec45b88351142 0x265c4d486d10dea 0xb3c3b4876d1332) (w 0x1aec28f89830b46 0x1ba44c580f51336 0x263c042899d0a8e 0x1b0c2604037968e)) (q (w 0x263201bc98b006e 0x262c01b80858c4e 0x3d61258b66806f 0x2644125c0310a51) (w 0x118c32f4037806e 0xbae2648998859f 0x1f2c1fc43b59316 0x3a9a22cc6e508b2)))) (q (q (q (w 0x2c3420e837310f2 0x119e31586d50e7e 0x205447181b9074d 0x11646d284671136) (w 0x10f422185391252 0x264431585cd0a4a 0xe9e23b89830dca 0x13442c28bf3151d)) (q (w 0x1494494853b0372 0x160a0dcc98f093e 0x10643ba85551c8e 0x14d43f487c71336) (w 0x9343cf886f0372 0x2054333865f11c6 0x263c29289851326 0x202a0dcc4771306))) (q (q (w 0x1dd439b8587065e 0x1f243a1899b0e06 0x11dc4c1862b0daa 0x226c55688a5106a) (w 0xe042978ea6849b 0x226c586824d06e6 0x1b9431586d50e7e 0x3a7a126c4771306)) (q (w 0x20540dc88e308c2 0x1b0c4c183a7049a 0x2d0c4c783b508ee 0x18ac2e680370a4a) (w 0xeea0dcc24b1322 0x6640e18775018a 0x11dc4c185850b06 0x11ec22c8da4874f))))) (q (q (q (q (w 0x205447183a70902 0x13244cc84771306 0x236c46b88351142 0x173436a898b18aa) (w 0x260a1d3c9910c56 0xe141bb898105fe 0x13144c743a7874e 0x14944c583a70887)) (q (w 0x10741f28a52874f 0xdfc14b81371136 0x18ac2e684771306 0x193c69e87ba826f) (w 0x24a409b8d7888cf 0x4de4c885250a62 0x2c3431586d508cd 0x22dc45088af155a))) (q (q (w 0x11d474f88e288cf 0x4dc4c7852508c2 0xdc12583a70372 0x93414b866688e3) (w 0x266423b86c31306 0x4dc4c784710992 0x173431583a70372 0x264401b85251316)) (q (w 0x5b437b40378496 0x4de35484af0b06 0x2e4c3a084451329 0x265c08e82ea82db) (w 0x101a01bc98b006e 0x262208ec5350a72 0x1da40ff4037806e 0x263c01b899d0496)))) (q (q (q (w 0x262c4c482eb168e 0xdc042898a806f 0x124c41e8da8806f 0x16d465c81131616) (w 0x2624237898d0dca 0x1afc09c40858062 0x26042ba899b003e 0xe04482898b060a)) (q (w 0x21449484771306 0x4e625e898c810b 0x7fe4c581b98cea 0x11bc6d288551319) (w 0x1b843b48c390f62 0x7fc4cb8085133a 0x1162042c0311312 0x262a125c0310826))) (q (q (w 0x314352424d8272 0x86c1c0819d1336 0x151c2a28929133a 0x7fc4cb824d0a92) (w 0xdc277898b09b6 0x31623b8983120a 0x21e20b9c03102e5 0x23041b98929161a)) (q (w 0x2ddc5a5809b1302 0x267436a862b0a82 0x148c20481731a3a 0x262c38e86bb068e) (w 0x260c4c8890509de 0xc4749899708ee 0x10c20b9c24b0dca 0x7c4c080e3067e)))))) (q (q (q (q (q (w 0x11dc4c1898b060a 0x7fc35f84d883ff 0x66437989051316 0xc6c0938baa83ff) (w 0x266c10d81ff133a 0x11dc4c1824b02e6 0x4e44cb857f0332 0x2140dc89891316)) (q (w 0x262401b898b018a 0x2164c4898b05d6 0x19d44c8850d132d 0x26242af89990062) (w 0x21401b851d1336 0x21543b483b4818b 0xdc28d85151b4a 0x2634062899d0382))) (q (q (w 0xde4c4808508de 0x2165b780491545 0xdc4c1847705d5 0x262422189891316) (w 0x203442640379316 0x1a4c346850f018b 0x4e64658857093a 0x2bc20b9c4811d3d)) (q (w 0xd6451e41b98a32 0x86e00c81ff949a 0x253a126c311006d 0xbae4208019062a) (w 0x28641ac80191435 0x2c4406888b28623 0x22ac0188da281a3 0xed629f88aa874f)))) (q (q (q (w 0x1ffa204c44f1729 0x110e17781490b42 0x52416286b91b61 0x674081445985de) (w 0x128c39b41038dbe 0x283a237c70f092e 0x2dc01b807300da 0x1222036c2910542)) (q (w 0x2ef2039c413081a 0x18ac5868aad0f76 0x11c63838b8e8827 0x1eec3e9804d0b55) (w 0x1c942f487fb0d16 0x1361a08a95187e 0x13b223bc6b511c1 0x82401b849780ce))) (q (q (w 0x7f4023420983e6 0xb1c16481e10556 0xb8c16f86890d22 0xdf41e840478baa) (w 0xaae64389c483fb 0xb263d689b91241 0xf464e284bf138d 0x12b600685611975)) (q (w 0x28f225dc68311dd 0x28ec4e28937151a 0x32471583688983 0x15c411c8241046a) (w 0xc40ea8813183e 0x7563b086e10e1e 0x4e211ac6f30011 0x26843d8413981c6))))) (q (q (q (q (w 0x295a1b4c6e90efa 0x2d1451744d1968a 0x28f226dca5709b3 0x31cc64444ed9812) (w 0x43408a8a0e8a1b 0xc4c209889a8a2f 0x147e315837d03f6 0x1aec1a7833b01b5)) (q (w 0xcee1828a3881b7 0x28e2294c4bd146d 0x1bc01b452f9bca 0x28c425e8a1e80df) (w 0x114405645318062 0x8e415a82430182 0x111a0e2c071038a 0x25ca121c51b08fe))) (q (q (w 0x2215ac031021a 0x17c401b445190fa 0x150634586d68a77 0x150e2ac85530315) (w 0xefc1bb82990fa9 0xdde5bc886b0776 0x49609280fb1b19 0x3a8a2afc4450f55)) (q (w 0x175c531456f804a 0x32c43145758b9a 0x32e11e8361011a 0x3b60bc889301d9) (w 0x1f9a2becbdb1299 0x1de40dc457f8332 0x15442ab80c88373 0x16ae324873a8b43)))) (q (q (q (w 0xe22d6c1bd0fdd 0x541e94039881a 0x10363b68d2a87a7 0x344a250c7690941) (w 0x15242a145f18ab2 0x189e0188e128a87 0x1d32306c6d90c19 0x1b4c551462f8bfa)) (q (w 0x193e3748b988c97 0x74a2ffc6bd0bfd 0x1ba423241d38dce 0x24e10c809288cb) (w 0x14a0abc51b02ad 0x1aec23840538d82 0x11c60188d1c8433 0x249a32bc6c70cad))) (q (q (w 0x1db4427465d8926 0x19a635f87808ccf 0x2120adc01502b5 0x17dc3a040858da6) (w 0x71600381c48d07 0x2e4a352c6e9163d 0x1b3c24a45f78bee 0xc3e34b830e892b)) (q (w 0x9521adc6e906b5 0x18cc1064255833a 0xda61c88368841b 0x200a04bc341012d) (w 0x1c146e743918ba6 0x1b5e37889788d2f 0x4aa195c1bd0655 0x78473c412b802a)))))))) (q (q (q (q (q (q (q (w 0x9ae36a826a8dbf 0x4da002c85f0009 0xd3409c41378d42 0x1c9e16287268273) (w 0xda18bc317006d 0xac401b45f38be6 0xace15980368563 0xda15dc2bb006d)) (q (w 0x179c01b45ef8bde 0x17ae2f580368bcf 0xda15ec2bd006d 0xa9c01b42a98552) (w 0x8c61188036854f 0xda115c22b006d 0x1d401b407780ee 0xc0e181803680eb))) (q (q (w 0xda116c22d006d 0x7a401b4207840e 0x8be117803683d3 0xda185c30b006d) (w 0x85c10a40378466 0x84610b8210842b 0x7c2109c2170425 0x85c15f41f1842e)) (q (w 0xafe10b82c08467 0x1e2160c2170be9 0x85c18c4079842e 0xc6636a87cc842f) (w 0x7c22c7c58f1091 0x1b0c3c9859d04c2 0x17d600f831704c3 0x283a141c2830421)))) (q (q (q (w 0x7a361c58f062e 0x283c1e483d304c2 0x283c2f686c30b1e 0x2ff2130c4110b1e) (w 0xf2604382bd0386 0x27dc1d1855d18c1 0x16ec67043d3823e 0x120a2c7c6ef0ebe)) (q (w 0x8442f54483857a 0x18ec35385bd0b8e 0xc544f245bb99fa 0xaa412446c38062) (w 0xc0f142a98566 0x1e643ca81070fb6 0xb946d98331067a 0x16c417a820105c6))) (q (q (w 0x207c16286dd05e6 0x12e2001c6bf0f52 0x1a6435386a9107a 0x121c6ff8197032a) (w 0x6ac08986e90ab6 0x1edc56f8d00820f 0xed20f1c37b0542 0x1b6417a42b38a8a)) (q (w 0x152449b43b586fa 0x2741094487945a 0xb3e31682ce813b 0x13e060804f0179) (w 0x97c01ac03503e1 0x244a12fc59f0876 0x2f1a21dc9110992 0x2c544ee44b9867a))))) (q (q (q (q (w 0x1a6673785848c5b 0xf4a06ac14301a9 0x2dfc00f43d38ab6 0x1b741bd857d14b2) (w 0x21dc4e48ac10202 0x112c22b845501f2 0x155c39e832d09ba 0x278c0188a4f0dc2)) (q (w 0x112e555893b062a 0x38aa377c37b18ed 0x2d643b5870f0ec2 0x293c3db8a911056) (w 0xdec00f873d8062 0x62c18b83051392 0x119418a89e30896 0x112e555893b0062))) (q (q (w 0x112e22583cb14a9 0x2ed43a0cadf16b1 0x1d043db474d86f6 0x24ec083874186e6) (w 0x278c0fd801f0e9a 0x1b741e58a55062a 0xc452783051392 0x1d4652b876114b2)) (q (w 0x44c2388bab0ea9 0x23ca3c0c6e10ab6 0x984033845d1582 0x137c67382270eaa) (w 0x206c0c5878d0aae 0x24ec1bd8bb50e7a 0x7ec3a8801f0f02 0x272436e83170542)))) (q (q (q (w 0xf2c52a85cd060a 0xad4232844b0d52 0xc452786e1143a 0x136452b831513c6) (w 0x201c07e87268317 0x1acc38386091096 0x3f61a086bd0e4a 0x2e821bac3750dbd)) (q (w 0x8860fd837b0442 0x62c51f8e49145d 0x112e35c87f68317 0x325c65383750869) (w 0x203c548878d05e6 0x7ec16286dd1012 0x28bc01884d086eb 0x38c285844a886b))) (q (q (w 0x1043ac444b867e 0x2aac2ad81d50d52 0x1edc5da83731276 0x38144048a910796) (w 0xc144e486dd03f6 0x62c48b8e49147e 0x1b8421a8a4f145e 0x136452b831513c6)) (q (w 0x1a446228c328083 0x2c346c98c890c52 0x62e0fd86dd1522 0x136452b8041003d) (w 0x10651784d1062e 0x10d64f1831509b5 0x1176258883d032d 0x2342268c50d0f6d)))))) (q (q (q (q (q (w 0x1ae40cc8d89067e 0x3314628841c89b7 0x3ec714450d955a 0x293c2ea83168aaf) (w 0x136452b8a1d0062 0x1c1e62c8bac8dbf 0x104c20187eb044d 0xa841be81fb0a3e)) (q (w 0x147e18289c88807 0x293c50e8a550806 0x1c1c0208a5b086a 0x295c01886df14b2) (w 0x136452b831709b2 0x1c1e26c8b188807 0x1c9e26c830514ad 0x1cf626c801f14ad))) (q (q (w 0x32bc4cf842502d9 0x233446d8abb1056 0x1d745ae8b271522 0xd0435e82c50f6e) (w 0x42c31b862b0e7a 0x1c9c4e4837d03f6 0x1b7c20187050e0e 0x1b5421a8a5113fe)) (q (w 0x136452b8031149e 0xda0b6c04114b6 0x1d0a01bc1f303b6 0x1434415440395f6) (w 0x1366234888c886b 0x39ca044c0890389 0x15cc20341c58672 0x15ce3f486090bfe)))) (q (q (q (w 0x30320bfc17f11a1 0x6321bfc37f0c6e 0x17920c6c5cf03f6 0x374439983630852) (w 0x10a634d870f0c32 0x184c339865715d5 0x2d7a2f2c2ad0bc6 0x2c3445d881f03f6)) (q (w 0x5c13045ff915e 0x144c00bc00d0026 0x19ce48685138a32 0x114c0e746df8c82) (w 0x1a9c154859718fe 0x545758d03064e 0x73e2f786c70c26 0x2a2154c5451381))) (q (q (w 0x339c585854d050a 0x15141f8845f1202 0x3a2411986768153 0xbac4ef43278ca2) (w 0x256421589308b2f 0x13740b08583001a 0x1cac00c815b1972 0x74c28987b50d3a)) (q (w 0x362a380150dd2 0xe3440285a90bfd 0x7c20e9c8bb103e 0x16a66e0803d807a) (w 0x1c1e30982fd03cd 0x36821f1c47907c5 0x1c9e2f182d9117e 0x9ea39ec5e3117d))))) (q (q (q (q (w 0x96e31d8c6b04b6 0x9ee32787d10191 0x1e0c1b483970111 0x1f440ad80c90912) (w 0x151c00a866312d6 0x7b41f086488113 0x198c13d41ed8c46 0x198c232801684f7)) (q (w 0x5a1cbc7d106d3 0xf861a187590e2a 0x18a407c8a9d1a61 0x21742ff82f107ca) (w 0x22ec40f854703f6 0x230c23c80168c47 0x29cc2f582bb0af6 0x16c69842bb8c76))) (q (q (w 0x2a7437385bb0b8e 0x151c67e86a70c76 0x11fc30e867680b7 0x16c1f880170af7) (w 0x2c008826080b7 0x48402e8d308017 0x2c33381ed04c2 0x2f4432e86a90d56)) (q (w 0xd0c00b86eb0a8e 0x1eda005c3ed0726 0x27544a18011871a 0x19a2090ca8314ca) (w 0x28c04e41ed869a 0x2f941218016813b 0x982051c1c917c2 0x102121c06f00ea)))) (q (q (q (w 0xe8c6ff43ed950e 0x12ba2ddc6eb0ab6 0x1d6c3548d231962 0x29c230ec6e90eb2) (w 0x80422c464f8c5e 0x11663688bb506f6 0xc6c28e844f0b11 0x16262a3876502ba)) (q (w 0x136a32ec0cf1231 0x1a9442a8d8519f6 0x1cac18d837308aa 0x158c514876502ba) (w 0x20d425f8a1b002a 0x1adc4ee86f51176 0x115650f86d118fa 0x33a4026860915c5))) (q (q (w 0x329c24d8c3f1b56 0xc0c4e182c507e6 0x2c3422a83410432 0x22bc40f87a9152a) (w 0x1b4437a88bb1162 0x27745108a1f144a 0xfb463e84c913e6 0x284064404d8d6e)) (q (w 0x28602780bf011e 0x284240847b0191 0x136026830a8143 0x5743958c4110a9) (w 0xdec49b40bf8eca 0x3e4089864b0193 0x6dc06488d088ab 0x35c22a81310332))))))) (q (q (q (q (q (q (w 0x90c18189c51002 0x1bd445d881f0cb6 0x1b4463e80c98d72 0x25b447744559462) (w 0x16241b981990386 0xcfc51d89130e56 0x31f435c84550682 0xc2c51886d1146e)) (q (w 0x11561f6804d13be 0x286422a84c31459 0x26fc289404d809a 0x186400b44558f6a) (w 0x28a44df867289b7 0x134331c6e90992 0x19ce25f824707da 0x190430d85130e71))) (q (q (w 0xca4588461b8eda 0x186c32180170492 0x1cac18d86410372 0x70461c80168c37) (w 0x151c3b6846507c6 0x1aae0d18b828d4b 0x23b4488872f06e6 0xb1463286a50c3a)) (q (w 0x1cbe2a386b70eda 0x132439783031385 0xd0438e83ed009a 0x5a339c5270ce6) (w 0xd0e3b683430ae2 0x1ed22b8c6730615 0x1db422a46738a26 0x234222ac6e90a8e)))) (q (q (q (w 0x1a9443d89130346 0x11541b98be91476 0x2404187861d11de 0xfb4026876d0a8e) (w 0x1b4450c85d112c2 0x18b429385711462 0x9ee3b8827a809b 0x136026839707d9)) (q (w 0x149a22ac6a9095d 0x131c020404d809a 0x12be25f82468083 0x272a263ce2b002d) (w 0x17a2b8c6d10da6 0x2a642df85c307ea 0x1a742b0859c80bf 0x322cecaa904e2))) (q (q (w 0xdec49f400d8eca 0x21c14880b68b87 0x67c41588ed0d8a 0x2dfc21d8a910332) (w 0x27d402f85030c96 0x167407c8113126a 0x164c2f381e90e42 0x196c121804d0dce)) (q (w 0xd044e182c50da6 0x13240ad800d1452 0x24ac1f68547009a 0x5a2cec3030a4e) (w 0x96c390872f88fe 0x1db42a38cfd0d4e 0x1d46293874394e6 0x16742f58041002a))))) (q (q (q (q (w 0xaec044459d809a 0x10429382bb8ee2 0x5a2cec04d0b3a 0x19043b184291052) (w 0x151c3b286728853 0x1a6c6fc86728eab 0x19ce2a386e70eca 0x28ba2cec59d0615)) (q (w 0x1b9e2ce869b950e 0x28641a085d70191 0x167402682bb13be 0x1340068a3b0dce) (w 0xc0c4e286d3146e 0x326293859d0dce 0x1b9c06485eb0ea1 0x2802026c04d002a))) (q (q (w 0x326330865f0522 0x2f8a026c04d0615 0x27459442bb95c6 0x16ec2ae81971ca2) (w 0xf940c5409d823e 0x1ba425984b10d52 0x2761d1809c8317 0x1d7c6bf82870425)) (q (w 0x6c404e405d80ba 0xbe407c818a813b 0x299419f865c850f 0x27941b98b5913d2) (w 0x1aa43578bd100ba 0x1ba449284dd022e 0x9ec10b44b38a8e 0x12ce53086f30966)))) (q (q (q (w 0x572109c2850425 0x28a40aec76510aa 0x18b415083bd0332 0x1aa4357805d06e6) (w 0x270c26e8925022e 0x15762a386e9009a 0x45c35486af00b9 0xdcc4e184dd124a)) (q (w 0x18b42a386e916b2 0x104264804d0aba 0x1b4437a88bb106a 0x9ec02685d90d6e) (w 0x9ee02084c9143e 0x20d440f82870965 0x1b4c37a88bb115e 0x13435b85d904f6))) (q (q (w 0x132451280410a8e 0x35c01c427b8a4e 0x12ce16182d705c6 0x1d720dec1bd1941) (w 0xdec0fa864b0aae 0xb1440f8869176a 0x1dc404445578da6 0x15762c7813a8113)) (q (w 0x5c3ee889d0875 0x270c3e0811704e2 0x16bc0bd82a10992 0x18b22c7c62d009a) (w 0x22c454a864f0aae 0x163c3698d4f1176 0x217c02686b70b5e 0x132449a45578036)))))) (q (q (q (q (q (w 0x1abc2ae83a30b1f 0x85c2a384dd0d52 0x340ad80890aae 0x1042a3827b0de6) (w 0x2c04330427b809a 0x1322abc2a113d2 0x9ec44f459d9832 0xdcc6ff427b8a4e)) (q (w 0x16be50989e90332 0xafa2ddc2fd0c99 0x9ec2dd464d814e 0x1c5c1948c328c9f) (w 0x5c456a84e10c8a 0x21c003854701da 0x1c545e5801681db 0x281461941718d52))) (q (q (w 0x21c07686c90c8e 0x3cc32d854700e2 0x572076c7dd02e2 0xc344ee44e18ce6) (w 0x176434082a313ca 0x12c41f88ad48547 0xf0419780f91a36 0x6c1bd8bf513d2)) (q (w 0x7ec64c818a861b 0x17643168a1f13ea 0x209c5fa83c08c8f 0x191a32ec6d306f6) (w 0x5ec45788bb103e 0xc34316465f8a8e 0x197c07688e90e52 0x3c423584110992)))) (q (q (q (w 0xbf432d83070a8e 0x228445d881f106a 0x193c36986f5116e 0x5ec35b804d0bb2) (w 0x5402084e10cf2 0x30544c3430d84f6 0x197e264862d0876 0x1adc00a84e1061a)) (q (w 0x9ec183804d0bb2 0x23d2186c64f0082 0xa8c31483730bfe 0x54339831b0e56) (w 0x22ec3fa827b060e 0x176432786d30dea 0xc340e386b7009a 0x1adc32f42a38082))) (q (q (w 0xc3415181c10bb2 0x10413d8307009a 0x44c0c542a38c9e 0x132449a8a1f061b) (w 0x1b4c37a88af0a8e 0x13402085d90c9e 0x1b2232fc2a30d6e 0x34c1768a9f1986)) (q (w 0x1abc1f8802f0056 0x12c409886a90d3a 0x11ac2088aa904e2 0xae32d854701e2) (w 0x197c01581130b1d 0x10413d80150546 0x24f435485ae805f 0x1ba40c58aa91826))))) (q (q (q (q (w 0xc34497458f8a8e 0x1324323430d93ca 0x151c186858f0226 0x22ec40f8835115e) (w 0x1adc2ec86d30dea 0x44c0d988ec861b 0x132421d89350c72 0x1b4c37a88bb106a)) (q (w 0x56c07986b70bb2 0x138433c802f061a 0xbf432782a3002a 0x1042a3804d060e) (w 0x330c055458f84f6 0xfc4354849118c6 0x32e408981b30512 0x3cc2c7892f1616))) (q (q (w 0x134186815b000e 0x196c18385470dd2 0x1384151864f05fa 0xbc13d80150082) (w 0x303c1b9872a805f 0x7046c4892f103a 0x6640e381b7044a 0x22ec41a82a3005e)) (q (w 0xc1c32786d30dea 0x158c2ec827b0d6e 0x7aa017c04d0082 0x12c20f5c66b06c2) (w 0xb4438c422587e2 0x2fdc354805c8547 0xb462a386e91552 0x272186c68111ed)))) (q (q (q (w 0x9ec17e409d8a8e 0x44c2e182f086c3 0x7ec2a3818b01f2 0x1bd445d88af103e) (w 0x1b4c35b8a610ba6 0x24fc076830c89c3 0x540e0802b0226 0x151c0ad859d0d6e)) (q (w 0x1041b089d109c2 0x3b6026827b005e 0x24fa0d9c1130365 0x18e447b81b3130e) (w 0x3cc076891d068e 0x19cc53d854702b6 0x1bd445d8835002a 0x1b4c13d84e10b3a))) (q (q (w 0x104017836113a2 0xbc4f586b7009a 0xbe257827b060e 0x3b6166848d114d) (w 0x1d5213dc02f0d35 0xc36374831b1756 0x2d641b9855d05a1 0x1a74357830d1476)) (q (w 0xbfc26e89df0d52 0x28dc00a82fd022e 0x15842cf42d18a8e 0x181c0ed87c1142a) (w 0x1b4439182e11462 0x353c1a086890d0a 0x2bbc54a8b031476 0x1ab4416882f061a))))))))) (q (q (q (q (q (q (q (q (w 0xb4435c82710d3a 0x5417e811709ba 0x13401789c5146e 0x2714419827b0a8e) (w 0x88c1a44271805e 0x1bd445d87a9058a 0x2b92111c6d30d72 0x3ec00281e1003a)) (q (w 0x1fd43db82f903f6 0xb1436988690f52 0x22410b4005903e 0xbbc37982871462) (w 0x207c45783ed0a8e 0x176435c86f51176 0x1b4c026802f146e 0x2bcc563427b84e2))) (q (q (w 0x17fc1b181fb0dea 0x18a41b9828b1462 0xc6c39586730542 0x28ec37187650b2e) (w 0xbc51b85d9002a 0xfb402682710da6 0x12ec489428b84f6 0x56c01580f30366)) (q (w 0x6dc089818b1462 0x277c2a38a37002a 0x3e432e402b860e 0x11ac130801b0b5a) (w 0x11dc0e3891315da 0x24dc340837b11de 0x196c18389df0056 0x9ec1f685470bb2)))) (q (q (q (w 0x207c41a88af0d6a 0x353c45b88a11176 0x28dc13886d30516 0x84a015c04d005e) (w 0xac40c405780ae 0xc1c4de402b805e 0x1c8c2838682805f 0x18ec30e42138e4a)) (q (w 0x9c63b685470eb6 0x9ee1b9802b0082 0x149a145c4dd1395 0x9c4075427b84f6) (w 0x543a18be684e3 0x286c2e4802b009a 0x1d12168c04d0bba 0x1e2c141431b81ae))) (q (q (w 0xb143a743498d0e 0x104331802a86c3 0x37f2246c4bf048e 0x2c0c37a86890d0a) (w 0x20b44178aef152a 0x12ee35b83410772 0x151c374876d07c1 0x1aa431d828a87c3)) (q (w 0x1ba43b687590eb6 0x12ec2dd428b8a8e 0x1c9a25dc27b091a 0x188c532863b14e6) (w 0xee4197861b0eda 0x1b4c37a88bb106a 0x9ec02686b70976 0x1386020802b002a))))) (q (q (q (q (w 0xf8431d8d331231 0xf862a3876d0eb6 0x163e2a38c3902e1 0xf841a486a51231) (w 0x188c30d84e1068e 0xbbc015876d002a 0xee419783bd0332 0x1b4c37a88bb106a)) (q (w 0x13402086b70976 0x9121f0c52704f6 0xba25dc5470fa2 0xf84138402f85fa) (w 0x138602084bf0056 0xf8c25d83690489 0x1d0a1b4c5470eda 0xe4c4f243e38bc6))) (q (q (w 0x277225dc6d10ae2 0x138426489c30726 0x12fc13844e187c2 0x7b41b442718056) (w 0x1b7c4f2830714ca 0xbbc1a445718056 0x22ec3d482710ae2 0x1b4c35b86f50c46)) (q (w 0x3ac13d84e1009a 0x1043b684bf07c2 0x12fc16842718056 0x30c2138c04104e2) (w 0x190c1b1427b8672 0xb4637484170852 0x16a1a4c34116a1 0x8e43b6863b14e6)))) (q (q (q (w 0xac63288ec80b7 0x13414f80410992 0xa2a138c52704e2 0xda2145c6d10976) (w 0xa2c37a88b1091e 0x123438e86b7005e 0x12fc015827101d6 0xdcc30e402f8082)) (q (w 0x287c2a3876d0c46 0x132401786d30dea 0x9c4075804d0d6e 0xbe02084bf0056) (w 0x1d6c1c9805b0ef9 0x16e3b685470c76 0x3ac145c01507c5 0x10425f802b04e2))) (q (q (w 0x1045f3802e8083 0x1cf400b402f809a 0x3ae1a0875c8083 0xac1f686df0a4d) (w 0x149c632802a84e3 0xfb41a0897d11de 0x1bd445d88351476 0x1b44026827117d2)) (q (w 0x9c617e802f1462 0xe8c1a1847f162d 0x1db40178271126e 0x9c6375802b07da) (w 0x1db42a38a9d09b9 0x9c4293802b0c76 0x11543ac427187da 0x188c42e837307ca)))))) (q (q (q (q (q (w 0x151c36f8be90dea 0xac3b6804d0dd2 0xfb41a1c5270da6 0xd8e0178271138a) (w 0xdcc0cc81c10eed 0x1d6c5f48a3b0b1e 0xec42a386df19fa 0x271436983ed0eda)) (q (w 0xd8c518863b04e2 0x9c6293802b005e 0x18ec3b68a730081 0xd8e2ee8a188083) (w 0x9c6017804d04e2 0x1341f685d30685 0x27140058526809b 0x277c0158a31009a))) (q (q (w 0x2e1f6802f04e2 0x2c21b805b0a4d 0xbc13889df07da 0xfe2005c0150056) (w 0x2da015c83d0892 0x23c241402f8562 0x542f58742809b 0x2de2f78cbc80b7)) (q (w 0x352138cdc51479 0x356249810d01d2 0x17f42fc85b31d51 0x65409e82428687) (w 0x7a60f4859a86d3 0x2943cd85590731 0x540d6811f08fa 0x159c1bb8b24823f)))) (q (q (q (w 0xd42d541ad8a5a 0x5e435387df082a 0x23aa01ac6c70e76 0x65c142883d0f66) (w 0xdde08b86f1073e 0xf1c00b813f0321 0x6bc1af8b07128e 0x8dc172413f802a)) (q (w 0xb1c139419185c6 0x1c3c71585a0835f 0x2bd211bc0530ec2 0x300415d4273898a) (w 0xb962628a248577 0x1eaa11bc015046d 0x9cc51c426d84da 0x14c30f85a084e7))) (q (q (w 0xc5c139435f954e 0x14c2a884da84e7 0xe4e00a8641154e 0x168423786250b29) (w 0x2a9c02988910ec2 0x5436086e50062 0x29145a740538726 0xb14377837b0dba)) (q (w 0x230a1c9c6bd0682 0x81c116822b0ca2 0xf2c2d0420791d6 0x6860d083928733) (w 0x20ac1e589e9146d 0x17540cb818b06e6 0x1f8c0188a19107a 0x24dc63c81ab0226))))) (q (q (q (q (w 0xaac44c8a3d0342 0x28e416487670676 0x1c7427e85050682 0x237c17341a184e6) (w 0x20b44188aef1142 0xd9c0f842c98542 0x41e1d2810685cf 0xc450f84c50ecd)) (q (w 0xf43c9439399c6 0x184c68186a718fe 0xf671282390bda 0x2ce21cfc2371479) (w 0x28dc1cf83a3831a 0x63419d89c4873f 0x28dc1cf805304e2 0x9cc1d884ef1476))) (q (q (w 0x9c61c98ce30342 0x29f219dc3a3146d 0xa646c5439f846e 0x6b44da8747170a) (w 0x2a4440f882b11b6 0x6b60fd837d16e2 0xef4571856d0625 0x16bc46f83730662)) (q (w 0x20ac404889b1bfe 0x6ac089818b0d52 0x78c4a18c431556 0x284454183050556) (w 0x13ec27886e50062 0x6ae2e782a10936 0x13bc0d582371839 0x6ac1cf8a7a8357)))) (q (q (q (w 0x63459e41ab89de 0x24420d5c2e50356 0x9c427f81ab098a 0xe4c67181a104e6) (w 0x6ac62c8a3a8357 0xf211bc1a119c6 0x2a0a01ec6c10ee6 0xc141e582ab035a)) (q (w 0x29c442f84fb09e2 0xe4c0d5823718b2 0x68613981a119c6 0x293a01ec0150079) (w 0x1e7451741ab819e 0xf6360803d0be6 0x7040c68b651479 0xc1451b8a2f138a))) (q (q (w 0x10820d6c0310356 0x6b43728a2f0a76 0xf60d084ef007a 0x1cba0d6c675145d) (w 0x1dfc71a82378496 0xd044a842718b32 0xac25842738d7a 0x4dc238408b8116)) (q (w 0x12842a3858309be 0x1da40e542ab8ed2 0x7043008a3d0397 0x1d9c51b8a2f138a) (w 0xf43b581ad060a 0x143201ec1a109de 0x6b61be8a911cda 0x147a172c4250a21))))))) (q (q (q (q (q (q (w 0x6840b64393831a 0x1cdc41a88e4873f 0x11841898137114a 0x4de2c385830332) (w 0x109c27282e70c91 0x5c3ee861f1c56 0x15540e08e3503ca 0x14ec173c77512fe)) (q (w 0x1b94277839f0842 0xe9644583ba8747 0xf1e23d8481002d 0x17d2155c0310555) (w 0x1bdc00384270dfe 0x16143568bc907f2 0x32e458585b50b0e 0x70437280310a92))) (q (q (w 0xb141bd8cec87c3 0x24b21f1c9d1127e 0x276c64683ed8702 0x233459043f98542) (w 0x9dc3ae85390532 0x24fc1f1837b112a 0x1b541fc8a6913a2 0xa6638283410d7e)) (q (w 0x22140fc84990d29 0xb1436c874d0eba 0x24f44e582a10702 0x1c141f0829914c2) (w 0x13d41a086bf0062 0x9c4182885f0a0e 0x7ec3a6429989de 0x29f44eb83e38dba)))) (q (q (q (w 0xf840e58a67128a 0x70418282710532 0x1dac01e803109de 0xc5c1cf81a10746) (w 0x1944157857a807b 0x128c19387130492 0x186423f81b9075e 0x1b040188599002e)) (q (w 0x542aa877500a6 0x160c60382368397 0x8de3b485470556 0xa6648e818d1211) (w 0x2ce451b818d0ecd 0x121a155c3b10396 0x1b54518439f8702 0x14940cc839f074a))) (q (q (w 0x5c23f85830b1a 0x127c2cc877f0496 0x28c4382833b0062 0xc4155876b112e) (w 0x28bc11b8a3d145e 0xe4c52a42ab862e 0x293c52d876b18b2 0x1dac02983170062)) (q (w 0xec427789170a16 0x362436a826e80a7 0x163448c85250332 0x11fc28587050b06) (w 0x72c00b876b112e 0x13bc2cc877f0496 0x72e02980310762 0x9be702837d1c95))))) (q (q (q (q (w 0x14942a483ed110d 0x2744150862b026e 0xa64071833f04de 0x155421083050b92) (w 0x1b9401886c10eea 0xc1414c41378d7e 0x13bc09b876b0a16 0x189a09bc1cb00a6)) (q (w 0x398c150833f110a 0x72c09b8a611232 0x251209bc6bf0062 0x1ccc5da86a91972) (w 0x3814404861f1522 0x5c4eb86dd03f6 0x1dd42aa830503ca 0x299c285876b0d82))) (q (q (w 0x1b9401881371246 0xc5c2778053046e 0x684277803d0556 0x13e46e58016807b) (w 0x14e3bc85490362 0xa842e78c3b1c21 0x2840438260826f 0x3032050c1c315ce)) (q (w 0x1a840a041c3955a 0xdda0a0c491180a 0x1e1c39d8b730416 0x1aa434e86af07a6) (w 0x72e00a811309ba 0x29fc1f98ad30d89 0xdcc06b81691a4a 0x6042358d230326)))) (q (q (q (w 0x274c4ab883d0056 0x29e415281cb0086 0x5c47c847f09d2 0x16145e481411bb6) (w 0x152458581130b0e 0xa6600a81c10762 0x21d42c3847f0565 0x8e43a242ab8ef2)) (q (w 0x13c05e812d015a 0x9ca19dc08f0a56 0xec414882b90636 0x25041d8808f0676) (w 0x2fbc03c431b94fe 0x4c453185e30b26 0xe9406b86cd0daa 0xc6c47c819f1c4e))) (q (q (w 0x11fc38283810a2e 0x151c1598a810fba 0xa644a085250a8a 0x29fc1a08a390d7e) (w 0xea18dc1c10556 0x20ac4e98a910f6e 0xe042488c6709ba 0x121454088ab11f2)) (q (w 0x16143b6847908fe 0xa644a0831b0b0e 0x7041558a7f0ca6 0x13603b804c8637) (w 0x1b6419dc30313a5 0x13447c819f074a 0xacc54087050702 0x25040e085250a8e)))))) (q (q (q (q (q (w 0x14e444443778682 0xfdc5c383a50092 0xb1436c84311656 0x12440cf84dd13a6) (w 0x22ac47c87050702 0x11e423f84851502 0xddc2c385850eda 0xaac53f83410636)) (q (w 0x7045068a390d7e 0x68452b82991282 0x221a1bbc03d09de 0x25041c085250936) (w 0x28e435f82991502 0x68452b854709de 0xf41bb8a790542 0x90415f804e873f))) (q (q (w 0x3342738d69047a 0xe7c197817702f2 0x13bc14c81c10762 0x23c29f8ddb06ee) (w 0xf40d08a570566 0x226c30880c8819b 0x15d431584e3035a 0x17041988a2714c6)) (q (w 0x1644438e75058a 0x274c14882310456 0x30405c827f01ae 0x33403b81310606) (w 0x2ec38e8a390d7e 0x54c6ed808f0f0e 0x151429281c10762 0x25041c084190a7e)))) (q (q (q (w 0xddc53c85471502 0xa6415987dd0a2e 0xf40d08a5709de 0x1fe43e98e7a8177) (w 0x1afc577888705c2 0x8ae3548d24819b 0x1b1c061861f0236 0xcbc4fc87990212)) (q (w 0x61c6b989d3019a 0x28e438584d515b2 0x29b424f871d0a22 0x1f7420c8151141a) (w 0x18c4319882d0566 0x1d243158a630fae 0x2ab45cf819f054a 0x2ec47c8c671056))) (q (q (w 0x13bc14c89410702 0x2a04292837714f2 0xf40d08a570a8e 0x171c02a8078819b) (w 0x289c10481310b26 0x342432a80d713a6 0x29fc3828b8904e6 0x2ab453186ed019a)) (q (w 0x1d2441586290c56 0xe0429281c118ce 0x1f7428b85471502 0xa644a0819f0566) (w 0xa9427781a114ae 0xddc53c80bb11f2 0x2a3428840cd807a 0x18c45568ad90e16))))) (q (q (q (q (w 0x274c1de87491056 0x67c15280cd0606 0x10641c080bb11f2 0x14942a382b31502) (w 0x25040a88a0d14da 0x13bc0d08a570532 0x2ee01e837714f2 0x376c24884dd042d)) (q (w 0x1222084c3b1019b 0x56c3ee82170f82 0x2ab4450813714c6 0x23e4633882b1062) (w 0xe043c3871d0212 0x54450683b10e7e 0xddc53c82991282 0x70405d85870b0a))) (q (q (w 0x13bc0d0803d14ae 0x70406685848213 0x1f740ad82c0819b 0x1a7435684891666) (w 0x161449284dd1792 0x2a0406682170382 0xddc14c83b10212 0x68401e8a570176)) (q (w 0x1b4299410989de 0x16431581ad02ce 0x298c2ba84b105ba 0xec40ad851704c2) (w 0x2d9a036c9d314f2 0xa7457789a31a2e 0x35046a28267102e 0x26b407c832f16e6)))) (q (q (q (w 0x274c036801b0b5a 0x2c4418181450266 0x376c2408a270e22 0x118453c8a6d17e6) (w 0x1e1c51c86bf0b0a 0x7042c383b10e7e 0x14e4172406d802a 0x18ac708866509a6)) (q (w 0x56c3ee8488826f 0x12c45e4813714c6 0x2ab44508d4101f2 0xef441588311522) (w 0x1b447c819f054a 0x1cfc1c087870e3a 0x5445068a6d0762 0xddc53c82991282))) (q (q (w 0x2ec2c284610b0e 0x42418189d309de 0xf40d08a570382 0xdac056802e826f) (w 0x56c4d680870e12 0x34dc23287cb028e 0x16145f98ddb0922 0x90c0e08b650dd2)) (q (w 0x1c84244402f8cb6 0x1b7453185e70b26 0x98407c87dd16fe 0x1bbc06b846b0262) (w 0x1af401788f9033e 0x2d941218a7f0682 0x4dc1bd8a810cb6 0x1614084830313a6)))))))) (q (q (q (q (q (q (w 0xa644a083770176 0x295c1d884ef0382 0x165205dc1a1007a 0xaa400b4109875a) (w 0x4de3bc85e102c2 0x73a0a2c7a314fd 0x76c0ec41478ef2 0xec414f832715ae)) (q (w 0xa444b3416791f2 0x81c32889d30cee 0x259c19d41878d7e 0x61c2f5867b0522) (w 0x61e35f86190802 0x62607c81170311 0x6240c380e302cd 0xe0425181091472))) (q (q (w 0x15e44a086190372 0x15241598199038e 0x4dc15587790a8a 0x1cfc48f833f0762) (w 0x28e435f8e268213 0xe040ce8525067e 0x28e209bc5491282 0x18c440a416781c6)) (q (w 0x176c41882c91142 0x289c47c83031426 0x6dc2c284611bb6 0x7741814187941a) (w 0x201c1ef82df0ffe 0x1a3c29c8aad15de 0x6bc415882d0d12 0xe0467d8b831c4e)))) (q (q (q (w 0x283453681871282 0x301419f843113a6 0xcfc21889d30de2 0x1c6c4ab418794f2) (w 0x301426e86ed05ba 0x161447c8ddb0922 0x12c40c381990346 0x1afc27b85090312)) (q (w 0x4240b381371472 0x247c1d884ef0e3a 0x68401e8a570176 0xf405d891f028a) (w 0x5c539846482cf 0x61e206895f08fe 0x2a040a2801503ad 0x295c05d891f02ce))) (q (q (w 0xf627781a1007a 0x277c4f184fd13dd 0x9ac4ba82ba8177 0x2a445868aad1142) (w 0x59e3158809101e 0xd7a0d0c34b0705 0xbfc4e941af802a 0x27b417581448373)) (q (w 0xdc47014145807a 0x714023871f059e 0x1ea443f88a10342 0x2cb446d88d511ae) (w 0x173c36a87050d7a 0x2ce31980b2808f 0x2ac20d0cce314ad 0x5140d041d7807a))))) (q (q (q (q (w 0x28e3c280a2828b 0x339c258802b1281 0x48c2928373071a 0x298c540862b008e) (w 0x724536885f072e 0xbfc4e9801914fe 0x145c6b480d71472 0x29e451385db01de)) (q (w 0x6840a2891f0146 0x11e0eb803d13da 0x7d41b081c51b5d 0x234c4d287a919ea) (w 0x2a3438286d911b6 0x2c2c2928a811282 0xfd40ad80890916 0x29b402385a31626))) (q (q (w 0x75c00c8a7f0d7a 0x68405182ff13a6 0x35c51c803d13da 0x51448f8d6901de) (w 0x16142358956808f 0xe344a085491616 0xe5c540862b0246 0xbfc4e981c909de)) (q (w 0x75c53185cf008e 0x51448f80a314f2 0x81e01e89ed0342 0x56c2c383c51a35) (w 0x28c0e485490226 0x97c34e8b128413 0xacc0de842d00f2 0x346c4a987df02b6)))) (q (q (q (w 0x75c00c84ef02f2 0x247c05182070b26 0x27b40e48131028a 0x8c60d08047007a) (w 0x10b403c800f153d 0x54c66384890fba 0x301411883c5088e 0x11c0eb81c90262)) (q (w 0x81c27782090dda 0x6840a2891f0146 0x712023c03d13da 0xd8460680b30936) (w 0x205c40f8aef11b6 0x217c02380f905ea 0xb140eb86bd14da 0x29fc53c86d91472))) (q (q (w 0x8244a0838d0032 0x81c0448a8109de 0x247c17f89d30146 0xf44f681a1028a) (w 0x242c27f89de808f 0x11c18a803d13c6 0x51618289bc8167 0x20240b3856519b1)) (q (w 0xc5424d89de82cf 0x7140b38190838b 0xb140fd81230716 0x27c43158305137a) (w 0x217c4f585cf035e 0x1c740a889e70d86 0x277c27d84f10d7e 0x2ec62c831509de)))))) (q (q (q (w 0xc544f181d70166 0x42059c03d008e 0x32e4404892f1522 0x1ccc19786a90cd2) (w 0x277c00b861f0e72 0x155418281e5137a 0xf543b58ab70d82 0x27c42b186c30dca)) (q (w 0xc5c18a84ef046e 0xaa05dc3151216 0x24bc2a48b0b1792 0x18ac0918373071a) (w 0xc144f589bd0b9e 0xc5c05d81bf04e2 0x2cc2b1823713e2 0x11c01883150d86))) (w 0x15c4ef007a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,4828255632321009331477151394882273417061793822),(2,589389166230694606219403856973695744811039),(4,14362280022),(5,2089081),(6,9408979020254495383767),(8,93696436957029485011869727),(9,119860593524871),(10,163),(11,14631420108),(12,139103322169537),(14,10920940888539839766533),(15,2039860),(16,299617157098853695484477120517),(19,7647018130938571280943393435738153),(20,126033025614159698469126149),(21,118205553811509),(23,190836309721697028840348415992218245804782073307111464),(24,2040039),(26,5132034003920272091986988336848937),(27,8560081958505124519973),(28,626459623230327427493937692812),(29,314474553042879622396837797929),(32,1148550411634614478),(33,38386022452822519503342351345656242229),(34,2576175539736011313440872974442549),(38,8892253969423082332200),(39,7674638256168252833927),(40,138555177050236),(41,626470505961059945455249776797),(43,126455045546025),(45,9408924972110761877544),(46,347129557624267793372778191306316808634409),(47,609136625549358437523426361487),(49,292173496529775498564542390301),(52,51177630760659505729110241412768743430),(54,22655951774343839675324222201754086407862361694248),(55,9195020328),(57,131956093886608),(58,9195003944),(59,9731907624),(60,648593671881523241),(62,386578382959305066761281567924922548912145),(63,2832529517943985306995213925517512490407485446),(65,262466260059102798556430442500),(66,11437526295343385714695),(68,9408920468511134507201),(69,4665511348961063143014308028604566),(72,62870636594532526574338181),(73,8302030241950000717958),(75,314474553079606475708776751124),(76,126450683093065),(77,314474553190408538990575878175),(78,5172608729671569571687383371587625),(80,4868335443788174236634706569470088),(81,1085491219684401309),(84,77380144857963515193516239),(85,4503205020737253030085446568378502),(87,68009641239055924328562821),(91,9445818447612454764584),(95,6491002499061983643335618632097852),(98,11400650854581838192669),(99,262464748901864310168371920935),(100,7464322918785112699623181562773608),(101,428375616455404435738861903924),(102,337597497026192097129396492738616602566697),(103,1139537164662710374),(104,5132058769976014962597928430387253),(105,1080987620459790493),(106,118210050629779),(109,4237311747681774469810101278292298413587349508),(115,25389471520405551241682965),(117,8782592879058586254662610188673065),(118,1022575349041176426090508771347),(120,10537312308),(121,10000310324),(122,93091568025197764837515309),(123,702643465285042229),(126,2329486769000774954205589980249645365086154984430896513028),(128,1148557009912447198),(129,3210026233041367851037),(130,4828269244114166900325524046922763820886802436),(131,77077876473534114012848285),(132,344406966280476911413578995422478914297909),(133,314473646274736963220765335593),(135,1153045213423575185),(136,8620628266413514715358334032470057),(140,8523395679379462021252),(141,72544072541029185182908548),(142,123315119551120690450546719),(143,72845713664078841734471825),(144,6288175926842787762340842975961129),(145,314470019275912664308439752745),(146,1044824643581302722643082008311227800829831323131248569674759479156742),(148,792354168993580202133515894825),(149,5192928284428498160190521594863773),(151,309520675531379683284700413984),(155,41210631963679455655960758338575376404),(156,309520072064697645889489379357),(157,968378385771675814),(159,626470505592003451394198839446),(160,8302021239695863947414),(162,136902083084342),(163,1139543211977179176),(164,1491011),(166,116010960257179),(169,77380107905922524633079953),(170,314473646385417427662821318697),(171,1013431975707648145),(172,7708078258839841491549495354630173),(173,1080990919061856388),(174,77078356133924276428005536),(176,1153060607929049303),(178,77380587588825184271048849),(181,9298154414233064145051),(182,1835104),(183,66800826099900788803485832),(184,9408970008107035582668),(185,1013431976714674321),(191,20106967047813608165472453767012278295),(192,1103508367442895054),(193,1032478867289171909012273487901),(195,1148550411231920343),(196,5030569941564142682582787404767261),(197,8377266582831491193191153260748841),(198,38387564200831634094071849),(199,38388006954214600514904086),(208,16644833400),(211,131948912320585),(213,1139537160098857056),(214,8377167518912596803964546518016053),(215,9408979025202901647575),(217,968361340992364677),(220,136352394838070),(221,9445746393866707673247),(222,8117490733720443977873),(225,15237582630764162170942),(229,23478135668742534894132508612464969537397330256016),(230,9445746393866841620625),(231,9445872508951267606568),(232,1153054010859290769),(233,62644372528648775822812339073657937951),(234,631425893781194083677647396917),(236,139104396042404),(241,279805582297312133344009723935),(243,72846562344937013604958260),(244,1062977068562685992),(245,801735851965055028),(246,11363757346091440709661),(247,11074052148),(248,774709854475821097),(254,7646782895130054670844387771473973),(255,139654957023358),(257,262470492295739760873408970758),(258,262474118076930293647676858374),(260,69823768108488132612317341),(261,8523220018653901873302),(262,314474553079813667132507963450),(264,819750800901324841),(265,63140865403076392988588951559687487532),(266,1035927981061619753),(267,1116998272918396969),(268,1711436583985127484),(269,1144053408674095230),(270,446504633550722663928413208842008329781254),(272,279805581928377254618731978783),(273,20106723629176317131498320186482860038),(274,1040453574143369366),(276,2109551357672841624852033526038545),(277,76473561164706486840426653),(278,15637733416),(279,11074084904),(281,7084346957107567919145),(282,16711860310),(283,1148554809278431447),(285,4686036011203483729982),(287,2211045119104011747347490360803356),(289,9799016488),(290,77379554490081816338759708),(291,1753174),(292,102266259734690),(293,136904298946775),(294,1581096),(295,38387564200847577683779625),(296,940927521831035346569444827156),(297,911220587149068666456068571181),(298,38387859353240412939870237),(300,115461677007078480159907902),(301,5192928283823850728894325843427490),(302,118211393142943),(304,9798992004),(305,604184865207510754666625581204),(306,1139542661952815261),(308,4259615217133325877717608864581077478777798686),(310,33854018585804027250221100),(311,314467902954580923272155963421),(314,2311098319362081328184796555477713460535403047150168645662),(315,4686022490505305563183),(316,130870278536229392593764366),(317,14020088509750529450037),(318,860284847150874779),(319,515045321926098099812703469702),(320,9372067518257248059488),(321,860287595594170409),(323,562197982910791166424305245268174619189289),(324,549710363109187388973622886534),(325,1148550411634614487),(326,38388006967725399397015572),(330,539068416266718458408634578121970246172713),(332,5030594721222145581177583109152821),(333,14020088513048594620445),(337,74357940935341591244529716),(339,97318524297256),(340,9445818456959310553295),(341,626472622171562600512659652728),(342,1139543209829343394),(343,1085469776657268881),(344,97318390079528),(345,9150598493086072537208),(346,16711868563),(347,314473344264642967556124303377),(350,132503030603816),(351,8855301943827497320489),(352,1117024664621465641),(360,9408979020803176939572),(361,12013690932),(364,132506655056079),(365,114859316620756203868667949),(366,614076294640225619794312962101),(371,626472923812699173060438564905),(372,12685041716),(373,16980385985),(374,9002857882567748780084),(376,1396149973036613654),(379,9408956475315101564958),(380,93696104915636158239940630),(382,1499188),(384,7261659776110605797251718872227881),(385,1499176),(387,1581108),(388,16711688244),(389,426024),(390,77078356151935925486895254),(391,9445881518349881163991),(392,139103321989192),(393,111225344864159681416273961),(395,2039848),(396,63473212974265539158703144723340951583),(397,41210956487186388643897201277129891881),(399,111225861386506744732450857),(400,130870721258093759498174490),(405,63776814436899185663033489),(406,1108003719927685270),(413,136347495350312),(417,210015244607553),(420,309521886338902306918628737060),(423,14020088508101261893661),(424,1013429776952729684),(425,1099010815733375172),(426,103916399468596),(427,139100906020916),(428,16979255381),(429,9445881518349881188567),(430,124826276857168573564903465),(432,11363757329598632009769),(433,66527500599337),(434,139100905775156),(436,549702807322814799190548357160),(438,348491517859473674017431342529030229557301),(439,1010196854899879905402200621122),(442,6267544374017579297857590547357737),(444,93091752515155400356765716),(447,115457101809206639930646575),(452,309519165960660268822827368477),(455,314468810017930061362114166815),(456,38387859380282902230523945),(457,5050874626834429986774697573261353),(458,132506654711860),(459,1148544363917926593),(460,1148554809144172748),(462,1148522919883980959),(464,1148522920622260386),(466,314473646569839811512922243104),(467,981897982155620454),(468,5152281742740121736583994464714894),(469,1144019871287656606),(473,42540468503563585849316579985233526940),(474,11437553318590417354774),(480,6287839163020111044943508718927876),(483,123709689569425),(484,72846082373759442292351016),(485,17114800369),(486,13208949690512576405571),(487,765085332285368784425711026229),(488,117659958976566),(491,950348591616016516),(492,27381252195),(495,115457101795695841719599151),(497,309519165776071225399040090143),(499,32702415033070910310111986987623380248706257633324),(501,122060220588179),(503,12027736550504854511622),(505,11363757335096324431892),(507,314474553264073912597447180310),(510,138003139313814),(511,9335070434673411792948),(513,314473646569911869106960072736),(515,15053020595190753755202),(516,9076843046387410673871),(517,923326994590113926),(519,1099008066618687525),(520,131951194325124),(521,124826276857169123924754470),(525,933444573054567718107344601165),(526,124826276857169123924820030),(527,14020088513050675093573),(536,314471831225602389870454767636),(538,794822490518613664198306881598),(541,10469974044),(543,13577312602189103489072),(544,139653412757623),(545,3300654586387551407578436753094382396029157380),(549,309521584181288433747623321629),(550,628949711360505988119847649435),(552,117655798030420),(553,9335137996365679403184),(556,3568541233077613930657007818268912989440827410),(558,69521425950588288814538902),(559,72846562295392469364818062),(562,140203169374423),(563,113945944480637461352546351),(565,999917325514866823),(566,11602063207603230047492104238926142863872901759005),(568,77380661420850671200747726),(569,67103316016394208050987140),(571,309521584181288422752305537053),(579,1013432517476909086),(583,1878069769794920477),(586,38388007003782237519675484),(587,257513593465923039463133675537),(592,1148554810285105371),(593,864795044049289269),(594,8191322758108935544991),(595,172884214037719771400932070998304895778876),(596,314474552821352054828417941533),(597,14966907031),(598,8892375598502147031173),(599,14362288213),(600,122060220711062),(601,3434659160394219469698359974767199876209410101),(603,2535603292889062655211326757535792),(604,11806425149670294986797),(608,115461787854193702896123988),(611,9445872513898600054941),(615,1153045214429700129),(616,257522661627091298389806456873),(620,2515298598248234991777954761556012),(622,122060220809399),(623,1153061706769506511),(626,9445872500153832145056),(627,1004404982089474194),(628,1067476821644779680),(629,37783285587324972227100694),(630,17046683769),(633,968374535534575763),(641,292173496529775496914805170198),(646,1022603457747123634779745738814),(647,11363577191111095369757),(649,139103322218702),(651,1117010915222388856),(655,136904230830134),(659,1753209),(660,131948912238665),(663,16643981399),(664,16710942807),(667,292173496603562474858977927190),(670,72238003618342918676676640),(672,3992000829069911751694300647170392525063536684),(673,1004420928095117408),(678,8781690632659889864870),(683,500948818420376137542799143789970252611625),(686,631424986422665533903313756338),(687,33854018585813373099032620),(688,119860593467525),(692,11400659830442998251558),(693,38388006895667805359087654),(695,3099219652964123844614),(697,28135300469020532069232304747031250388287192449030),(698,1117019159009239113),(702,1008893187613794337),(703,1153045214563803169),(704,2576165632589140860415081416417321),(708,631425893449107672498221351069),(712,26643054691),(715,139103321096256),(724,5192923326320742487819635126607913),(726,86321730297989),(727,29232876431954116568680916480593728061306109919273),(728,6287839156976330528628998995689493),(738,1148557009912176828),(751,11806208975238779445265),(754,9445872508951670038690),(755,15638257704),(756,15385147558008749203476),(757,132506789404712),(760,118211392823431),(763,33853944744784538091667500),(765,4464634542225271103526),(768,38388006967746290789048373),(769,16912449657),(770,4686036011203080978492),(774,11437553313092724973609),(775,67798335410198960808242130852264820780),(776,4575283464424686731308),(782,9445881510103007027390),(787,16710942774),(790,12885893184),(791,1711473419906539573),(805,11437526295343385714710),(806,594273787852494545017615015977),(811,139104396042461),(813,140202833797267),(819,77077913344504263832076450),(820,11363577188362450542621),(821,2007092),(822,1139543211976663092),(826,136905372737751),(828,2064508),(830,11843354688055209811990),(832,299616552193046382318341840913),(833,4132561606655657492524),(843,945882908765635709908103430191),(844,40878466961410821040019089664431931552),(847,9076870068535266394247),(849,1139543211976360020),(850,77078319244939728636272797),(853,2352920464969264920647485377118225),(857,1711436585126035516),(866,11806479192865823432752),(868,851275997957562420),(869,968361341596360756),(875,557139516531424126707732455557),(879,1148557009375469783),(887,287221736372633977464543240212),(891,1035947775090065607),(892,314474553079777614144354091056),(893,38388006841624609830600733),(894,14093884496543895789647),(896,118207835955252),(899,9335137999664617021492),(900,1135012671898640437),(909,85771907293237),(912,9408884439714182652111),(918,636377653827673173426536161458),(919,1085491219885859022),(928,472930878108306289330972172329),(930,5111711971772292256281481385705525),(937,1062973770631782452),(939,76472859846120726573711412),(947,8053899348),(949,138555176222816),(951,96718751479049958212427805),(960,77380661420850671200690335),(964,933445177628180507861923258416),(966,3481897),(967,1553778156534546436),(968,1787965337157812228),(976,9002853371271070253108),(978,105559626424384),(979,3514653),(980,3547445),(981,33854018585804027250196524),(983,76473450434700799683182664),(987,11437445230550093045801),(988,3481873),(990,37783433413493434687594525),(992,1040455223410811063),(994,15089999660526313381934),(996,14093884498193834369086),(999,5152341178370925285344435263496358),(1002,1842030525603495980),(1004,3318049),(1006,1013422626704695429),(1007,1613965),(1008,299616552525263421529078882321),(1009,140202162569375),(1010,14905541226988472623148),(1016,1035913684323213340),(1017,81918448533532),(1018,3547433),(1021,1783483730447679532),(1023,1819512527466643500),(1033,9445881522749001294014),(1034,111225344864159680946511889),(1039,3547447),(1041,126035018231867610875183154),(1042,3991994021428548795075370103158827757202644996),(1050,3547457),(1051,8322211925),(1052,3318087),(1054,15436669071),(1055,3449161),(1057,3514697),(1058,15436030054),(1059,633901470742785174533391515804),(1065,8560329705974398378119),(1066,9445881507353758130336),(1068,139102583701558),(1069,68009604521225754697244822),(1071,67),(1072,314473344264642967556124303389),(1074,9408960997608909955229),(1075,136353804714048),(1076,93696104699460626541699079),(1080,9445867996554338762908),(1082,5192923331156999191128259740041336),(1085,864776898751397949),(1086,6510272596),(1089,1139543211977179324),(1090,314471831225602389870454898708),(1091,2576153250165031468994611160416276),(1098,2576175535806559587752570792615984),(1099,1134992872366907445),(1100,314474552710815711071929016361),(1103,131949516423253),(1104,3481969),(1107,124826092412252981700476978),(1108,419247152002633912475140212974033521770502),(1109,1117012568181407864),(1110,37782068102212808392048669),(1123,4685909879623765975069),(1125,15790975927630359339028),(1127,3137845),(1135,11363487112520941248532),(1141,7932955736241568268438),(1152,1153054010859307153),(1153,314473344264642967556929617951),(1173,105561237135424),(1177,628947897750361596845895565510),(1194,991319),(1195,126457864577158),(1196,5192928284428498061084938158391454),(1197,1148557009912430780),(1198,1144014365272825887),(1201,1153060609002537147),(1203,2352969983477604496554597858672669),(1207,933445176853336168330711982121),(1208,279807697917532493240246542368),(1210,1720444884026351671),(1214,11806208974137992667153),(1215,9445872500154502996125),(1219,299616552193046385068060434461),(1226,14093884494345342033979),(1231,940931148534693700615275003949),(1233,15385156547615750807578),(1235,16710697012),(1238,990895282651799685),(1240,1711436585125765173),(1241,119988322814690197361541124),(1245,7932955736241568268447),(1268,11806425149670295044137),(1281,16913186940),(1285,762644817382671865780378181652),(1289,11806425149670160670752),(1290,8523395679379461947524),(1297,74357424376962979982393492),(1327,314473344338429959794820833318),(1333,1035927977974374454),(1335,552159645380695914853813379110),(1339,9445746393866707402911),(1346,11806208974138932191261),(1347,991329),(1349,14093884498194169839678),(1350,14093884498192558907423),(1352,3383607),(1353,139652339056761),(1354,3416445),(1355,421971238626495623837783361260723659489286),(1356,113260906135695),(1357,933445176853336177676560818217),(1360,1080950780108546078),(1364,1148541614467727510),(1365,140202162667679),(1366,3383679),(1368,8053588008),(1369,15033376840),(1373,14020088509750731038780),(1374,8855148793948214386743),(1376,936835043887792261),(1377,1139547611097530583),(1382,2548021),(1383,3416405),(1388,14093884496543291547703),(1389,3137857),(1390,102763159193687218027266068),(1398,81919253839900),(1399,3416373),(1406,37783212016539602115731488),(1410,1108009218089869459),(1411,1139531116677685405),(1413,123709488152735),(1414,3383655),(1419,1153061707440586911),(1421,1040445326731427912),(1422,1108005919286091926),(1425,309521886338902304169849552916),(1427,2576175539735826751410799137669158),(1428,113260906021007),(1429,38385793119740276106379296),(1430,14093884496544566927454),(1431,16912449633),(1433,1099005867595538637),(1435,16710795316),(1436,16710795318),(1437,16710697014),(1439,12214607926),(1440,16710901824),(1444,3121473),(1449,1013429776952729672),(1451,6004197427546102059795050794393638),(1452,96718677764131257546350633),(1454,38387896201690914952200230),(1456,11400659863432441069628),(1459,11363716799950899028004),(1460,4686036011203685048382),(1461,11437553318590417354790),(1462,1139538264241840292),(1463,11437512784544503603238),(1464,11437553318590417379366),(1467,14020097521899197399100),(1470,9445602264932790042685),(1471,309520675531379683284700364822),(1472,287221736446443471758726299680),(1475,309521886338974364513270726688),(1477,4686036011203080994878),(1480,9445746393866908729503),(1492,62870636653085369849487502),(1493,131406069620886),(1495,7674566190327676371077),(1496,8892375605649576943782),(1497,139103657705574),(1498,93696104744499372399837215),(1500,14020088513050473570349),(1502,14093884496544566927422),(1503,67101286662874168734933134),(1505,19647332212727234408218646),(1508,8302025743298712887456),(1509,1040455223410835663),(1511,118210789040275),(1515,126451958202453),(1520,9445818456958974943392),(1522,9445746396066401747101),(1523,126451958226985),(1524,16912425077),(1525,1153060609606951100),(1526,1080990362929848404),(1527,9076843046387410083975),(1529,8302025743298712567953),(1530,11806479219254303899693),(1531,1148541614467629206),(1533,1080943079768596521),(1535,9150233644881339097129),(1538,1108009218089869462),(1542,14093884498194169970750),(1546,1134992872836702269),(1548,131949516365865),(1554,72846082648514208632062006),(1556,626471413061253001856599474333),(1557,14093884494344268242975),(1563,17046683745),(1564,1153045214564819104),(1567,14020088509750529499195),(1577,118203875909655),(1579,37782916742518788984291357),(1580,139104932995287),(1585,981889732597473426),(1586,1148550411231879313),(1587,11806208975237504294929),(1588,97020983006032652906577982),(1591,314474553190408538990576066592),(1592,1144032512986611838),(1594,2109531549725444853037173026586632),(1597,1004420922859913246),(1598,131956831363177),(1604,108202698242201285109932073),(1615,14093884498194371297374),(1617,139650191532151),(1619,11437445232199360462895),(1620,7674638256168252850309),(1623,14020088513050138124341),(1627,74357424422001728390611081),(1628,1108009217821393055),(1629,1085495067304034468),(1634,14093884491596093440062),(1635,1153045214430617760),(1641,1099010816069132452),(1647,4503234731599910820776388678795406),(1648,122060220711095),(1649,16643981409),(1650,124808395808902),(1651,122060220784775),(1653,8117414155483744403489),(1656,131957436235919),(1658,1032478869355378396349382189109),(1660,1144046255204147305),(1661,11806208975238309601309),(1662,9445881521099398504670),(1668,14093884498192558989367),(1676,8892344050210917433480),(1677,8117414157133615906949),(1681,138003609215111),(1682,76473782561670216627486877),(1687,123709488226439),(1690,11806488200064943972400),(1692,1153061706366836926),(1693,8302034746649542385821),(1696,11437553318590417379350),(1703,13872514559911377379369),(1705,421969742839352174943318742096617521856516),(1709,314474553374930038865783070751),(1710,11806488200064943783967),(1711,1040455223410417811),(1712,15938558905564990767164),(1716,1116979029250982008),(1719,2031713),(1729,123705862881296),(1730,1139532208202645532),(1731,9335065932721440604188),(1732,88517128732700),(1737,108202919607636518030991401),(1738,9482765964655509372982),(1739,1099010816069132484),(1741,111225344855152482161532969),(1758,123705863176220),(1766,1157557610485874752),(1769,9150296699128104099903),(1770,74357830281905344559308966),(1771,9150598491985956544632),(1773,9150598490336890331256),(1775,9335137992517052792977),(1776,5152281742740121750094793346826382),(1777,136347495620693),(1784,1013431426018943123),(1792,589388334651804284785403324724320158236678),(1793,2535563671855448907461402672087084),(1794,11363577191111229612061),(1798,9335169517714511872120),(1800,115457101755155197461012511),(1802,128452537793670347789828144),(1813,1153060609606656157),(1821,74959304481358209885454456),(1823,9150242665829321703544),(1825,11806488200064943915055),(1826,131956831232041),(1828,15033098325),(1830,314471831225579870772470718484),(1834,97019248719316160239206408),(1838,6715317451105015078933),(1841,8486204891529061244949),(1848,1139534415614607388),(1850,314471832996512338944708681748),(1854,594279229125681128751108456592),(1856,5192923324204826885310747958026293),(1861,7084369465202650300469),(1866,1080963974248079414),(1867,1080949680596918300),(1868,1035933475532513344),(1869,1144040757646008425),(1870,21103948896836493291974489747940106281),(1871,1013431976714698897),(1872,609136625549358407283098419335),(1876,876598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2601304 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf619c834b0ff5 0x11e1a086bd18dd 0x1294357805711d5 0x541244057907a) (w 0x2ee00a86c88167 0xf5a0b3c0150741 0x5450a4191802a 0x71600a8c28837f)) (q (w 0x4620ebc01508e5 0x541ce4119802a 0x81e00a82ac83cb 0xaba118c01504f9) (w 0x541954249802a 0x9ae00a866684bf 0x10a138c0150815 0x5412d4043802a))) (q (q (w 0x9ce00a85e484b7 0xb4213ec0150619 0x14740a34015802a 0x8c2118082828f) (w 0xeec0af8163063a 0xa9414b882d0f4e 0x22b409c848f1196 0x1afc5368a7915fa)) (q (w 0x65a011ca7f067e 0x381451c405780ae 0x250458683008107 0x48c392838d1182) (w 0xbfc315870513a6 0xac53183971502 0x176c00c8a7f0d7a 0x7b451c415f944e)))) (q (q (q (w 0x1c9446687a90372 0x57c0448a810e0a 0x29fc35e834d1562 0x29e401589ed0032) (w 0x6b4404808282bf 0x1502041ca79123e 0x9ec10c83e507ba 0x2c2c09c834f0536)) (q (w 0x2a1405f894114fe 0x1ea4586882d119a 0x1afc702880915de 0xcfc506802b1472) (w 0x57c53c8a270aea 0x20c5408a630dba 0x298c48f81a102be 0xcec53c8a270aea))) (q (q (w 0x376c048815a8107 0x23e409b807705ba 0x30140cc81a30522 0x38c0c48431110a) (w 0xcfc1d88a390d7e 0x7a2048c9d30dda 0x315c1ed86070bce 0x29fc35e8a390272)) (q (w 0x2a042a3800d02b6 0x274c162802b0122 0x684041830302be 0xec410b4083923e) (w 0x247c0d0815f0106 0x6dc66f80568123 0xfac3788117180a 0xefa02bcce1107a))))) (q (q (q (q (w 0x25040ce838118d2 0x247c67083e500ae 0x298c51385db0542 0x15246e98886817f) (w 0x1afc07180bf0a4a 0x20c150833f1472 0x29e448f81a102be 0x67401140bf8122)) (q (w 0x1a744a080e304fa 0x151c55480571472 0x20c48f815f0056 0x58e04881170342) (w 0x2fe0b180bf1501 0x2bbc30f85611415 0x23e40d183bf105a 0x56c0b9869d0d5a))) (q (q (w 0xcfc09b8e0d09ba 0x1f0400b8a790542 0x38c3788117180a 0x29dc4a041379472) (w 0x1e1c0118199033a 0x1cfc51c80e3026e 0x1f0400b83b10056 0x8e3788117180a)) (q (w 0x22b42ae819d05ed 0x29fc51c86a90d5e 0x2a042a3800d1552 0x24408b80bf0046) (w 0x247c0af80830542 0x19a2011c1a114f2 0x247c1a689d3018a 0xe5c54087051472)))) (q (q (q (w 0x27b40d0801914fe 0x6ec58e88468107 0x72400c85490226 0x1d2c2928c388123) (w 0x16fc6028629002e 0xbcc17a81f301f2 0x1b640488941071a 0x1042f18a810e0a)) (q (w 0x20245488aad0b26 0x20c16286ed0cd2 0xd3451c82ff13a6 0x7243c28a7f17c2) (w 0x247c4f681a10032 0x37c6a940838046 0xfcc05fc2c501b2 0x2334100881f0f52))) (q (q (w 0x12a45bb8b27033a 0x1b74162833f06fa 0x1f44a040c58d7a 0x2f8448081b711f2) (w 0x424706843d0a8a 0xac3bc86df1502 0xcfc0118a0d14da 0xa4405b407d923e)) (q (w 0xdcc0d1847f12ce 0x61c30e88f90a46 0x151c3b68c6508ca 0x1f453f80c51502) (w 0x204454887a7194e 0x1afc0718e051012 0x29b4015849f1472 0xb14011891f141a)))))) (q (q (q (q (q (w 0x298c6718a570106 0x2a442a3828680fb 0x381413788091502 0x295c03e85d51472) (w 0x289c48f86dd19c6 0xcec03eca630106 0x2ec47068108816f 0x2dac5bb81f314fe)) (q (w 0x20243d48a91119a 0xb1451c8e050d7e 0x17ac02d89d31502 0x8c01580b70606) (w 0x68448f8083067e 0x95c2518232816f 0x240433b86a90e6a 0xacc5d58479065a))) (q (q (w 0x2a0408485191c1a 0x1de436f86c70c26 0x45c0d083b10046 0x274c05b80830de2) (w 0x209428740c580fa 0x7843d48b0d07f6 0x2334460813903ba 0x1b543828b771646)) (q (w 0x1afc07185d5067e 0x10bc207822881b3 0x148c1b989410336 0x185c30e805711f2) (w 0x31940c3869d0d5a 0x2aa4135876d0a8e 0x31453f80d91502 0x45c3788c051472)))) (q (q (q (w 0x298c03e85d513a6 0x8c5368a0d0056 0x68448f833f144e 0x2a203ec083016e) (w 0x2a040848e0d0c7a 0x20c01187790dbe 0x32ea054c07d0342 0x2c8c1ed81db0bc6)) (q (w 0x28e445580e30272 0x274c08b87c1180a 0x194c015803b0e0a 0x68448f833f0046) (w 0x1bb42d18083016e 0x2a453f86bd00fa 0x20c1458a808107 0x8e01181a100fa))) (q (q (w 0x97a03ec77b04e5 0x1bc4041ca230926 0x3fc07d87908153 0x181c36381c4816f) (w 0x30406482b1054e 0x54c1598577011e 0x205447c807700da 0x6b453f889b0a3a)) (q (w 0x274c558862b0c02 0x8c0d081c10606 0x289c5318a790b9a 0x4c42f88d6880db) (w 0x70414c81131bae 0x55c47c40c58046 0x1bbc6738013033e 0x274c55880d71ad2))))) (q (q (q (q (w 0x1b12064c0230606 0x23e441580a10522 0x1f740cf8a911156 0x3e428b8b7f05ea) (w 0x25041bd80c90262 0x29fc1a086bd018a 0x196c2a385890486 0xb140368a8108ca)) (q (w 0xc0c4e986dd1562 0x298c01181a10382 0x20f45df824280db 0x44c2a48b0b018a) (w 0x68455880230382 0xd045b083f2818b 0x34bc6eb82ab14fe 0x28e406b8d690d7e))) (q (q (w 0x8c0e0802b0262 0x37e28e82aa8193 0x1dc1e485170191 0xac023819f11f2) (w 0x29fc558830313a6 0x11e01181c101be 0x37c02386a51501 0x70403680c51282)) (q (w 0x1172036c0230342 0xe344a081130a92 0x29e4315812306e6 0xbfc0518a8113a6) (w 0x8c0d081c1072e 0x289c531806d0baa 0x1bdc3c38b90818b 0xa64585851b0a3a)))) (q (q (q (w 0x1bc460280230382 0x2a040c689d3022e 0x27b453c8a6300da 0x9e2064c1a1018a) (w 0x2e446d81f7012a 0x4b40478e110c22 0x2fcc2c288ab0a4a 0x1184234851d0106)) (q (w 0xc4c53f833111f2 0x94c4f48c67063e 0x1434415889b16b2 0x301406489410702) (w 0x6344e981170de2 0x8c0e08a810c56 0x289c53185d50342 0x3144f68a790542))) (q (q (w 0x27410b408380da 0x31401181a10106 0x35c2f4409580da 0x2d640a7882d04c6) (w 0x1741b9839b02ce 0x1aa434e86af0d5a 0x1ba42a38aa917ee 0xf8c4e981170682)) (q (w 0x162453f80951282 0xb0404184650cb6 0x704531802b14f2 0x27b403680230342) (w 0x47c5ff405d818a 0x11741b982170772 0x20d46eb85450226 0xac1a08b77119a))))))) (q (q (q (q (q (q (w 0x1b418d86a51502 0x29fc35e80c513da 0x6840e0805d01be 0x45c05440838046) (w 0x319c3db88f913a6 0x207c04189410702 0x35a45bb88cd106a 0x339c1a086bd1502)) (q (w 0x375c53f86a50a8a 0x27b402e831b01be 0x298c015806d018a 0x17601181a10382) (w 0x375a023c0471501 0x2c2c104806d87e2 0xfc42a286988107 0x8bc71d40958dda))) (q (q (w 0xfd43ee8b6d0a2e 0x34404a89331156 0x1bb436385930bce 0x8c28e81c10606) (w 0xbd204ec05d001a 0x233440f8e0101fe 0xdec16286d916ee 0xbc73e40a98682)) (q (w 0x56c6eb87dd005f 0x2a454085470e42 0x283401585930bce 0x25044e98a390d7e) (w 0x1741d883030086 0x3740d080230382 0x326197822a818b 0x37e1d882ef042d)))) (q (q (q (w 0x3a444380c90235 0x45c0df852501ae 0xa640368b0a8193 0x2d62036c05d0046) (w 0xd041c08b771692 0x16441ef803c81ff 0x2a5467a88db0e4a 0x3e417a8817103e)) (q (w 0xfc42a2848b0962 0x1c1435e85a31796 0x1c9201ec6d9058a 0x2a5417a827b024a) (w 0x234c0fc881f0f52 0x1af45468b5d11b6 0xe3436c82c50e0a 0x12241e289ac8213))) (q (q (w 0x56c2c385850fba 0xf46eb81090a4a 0x274c4a0838d1472 0xbfc0418a7f1502) (w 0x27b455880190112 0x1745368a0d0056 0x29e401181a10382 0xf4036809c807b)) (q (w 0x1cc2c240838342 0x29e4062809680e7 0xc0c4e9837b1472 0x29fc0d0806d1282) (w 0x171a041c03d0106 0xfc435685bd045a 0x2263768bcb0c8a 0x1f740448dd7005d))))) (q (q (q (q (w 0x20c540854702b6 0xec401181c100ba 0xbe0d0803d00da 0x20e02e87c1042d) (w 0x22601e80df005d 0x1abc35687cf0275 0x35a408d83f5041e 0x1cb204bc6ed01d2)) (q (w 0x12cc01c858d0926 0x167c57787df084e 0xd9c4f481f1105a 0x164c30f8035065e) (w 0x1afc53c81c10d8e 0x250454083811472 0x301445587dd012e 0x2244e986ed022e))) (q (q (w 0x1b4017851d0106 0x684006803d0762 0x153201ac02300ba 0x19141f8875f0506) (w 0xe62a386ed0f82 0x375c45580cd00e5 0x1c3ee81710072 0x3fc540854702b6)) (q (w 0x2504017803514fe 0xec451c806d0d7e 0x1740158a79007a 0xbe01181a10382) (w 0x250402e805b008d 0xbc05189ed00da 0x84201ac1a10046 0x339c22f854d050a)))) (q (q (q (w 0x1f0431e83f10a8a 0x27b401a831b1bae 0x8c0d0802f0146 0x18840f2402380ba) (w 0xd61b9845c805f 0xc5c011403d8a92 0x16e18a87a4808f 0x28f202ec0310131)) (q (w 0x16c02e818d098a 0x1762628b3880b7 0xe4c52d405b80b6 0xc5402d8a4f13c6) (w 0x6dc22e405b8062 0x24bc036c1130a92 0x48c1b9838d00e7 0x2794315814513ca))) (q (q (w 0x1bda041c3150062 0x2265858b9114ee 0x391418a808313e1 0x3ac6b040838062) (w 0x25e1be86d90682 0x33c48c8e631c99 0x28c435f809714ca 0x276150803114ce)) (q (w 0xb9a044c1b70111 0x2bbc70289230a3a 0x2244a28bb5102e 0x8c12580310eea) (w 0x31636e804703f6 0x15240db874108b9 0x1441f189450226 0x2740c68a3d018a)))))) (q (q (q (q (q (w 0x8c02380830062 0x10d41de409d8056 0x155a062c199024e 0x20ac44d8cfb1b0e) (w 0x397474586aa819b 0xf1c28e88e71212 0x1a3c292858b0b0e 0x3345568bbd198a)) (q (w 0x2244968381018a 0xc5401883050eea 0x1afc31582a10496 0x6a43ec87e4818b) (w 0x284c18f88150c16 0x233446488351142 0xd0437c80d916ee 0x1afc062805101fe))) (q (q (w 0x391442f862b1672 0x3aa415085630062 0x31418289d6818b 0x16c041809d0c4e) (w 0x16e0158023008e 0x2952041c33f0edd 0x59447b409d834e 0x24fc1378c67123a)) (q (w 0x92c3ba8089146e 0x2dac548882b06fa 0xb140188a6103f6 0x25a062c31513d6) (w 0x31402880cd8d7a 0x11c015831513d6 0x2742062c02314fa 0x16c04e80c5060a)))) (q (q (q (w 0xdb42e2405b8046 0x3163b080310a42 0x33e18a87a513c5 0x1edc23a8e151035) (w 0x181c4b88a4f11e6 0xc8c560895b0afa 0xdcc208862919e2 0x137c673810112b2)) (q (w 0x38ac13283991026 0x1d843c081af018a 0xad418a86e50e1e 0xa8401884651c8a) (w 0x26452740c585de 0x16bc1a08b2e8133 0x156c354818b1056 0x36672281131556))) (q (q (w 0x78c06c84c5126d 0x1b94062809902da 0x17404cc0cf0062 0x9f202ec0990a3e) (w 0x91204cc15d024e 0x3162a38dbd10aa 0x1edc1a68acd0cd1 0x27944de80c513be)) (q (w 0x11c40e08854818b 0x2a5439287030766 0x3141a08b59105a 0xdcc04c80510d7a) (w 0x1da4187861d060a 0x1b94018805d0a8e 0x27604e805d862a 0x4a448e885501a5))))) (q (q (q (q (w 0xd04577882b0cd2 0x14451b88171522 0x24fc1b98099176a 0x1da418780890c3a) (w 0x1b7404e82370a8e 0x27ac18289d103f6 0x16c232805d14c2 0x8c18a80310056)) (q (w 0x63459d405b808e 0x27740188a1f1456 0x28a202eca25062a 0x1e042d787610682) (w 0x2aac0c586a91056 0x78c49a8c7b0226 0xc450f8e450dca 0x1cfc18a89dd144a))) (q (q (w 0x28a204ec3051386 0x22449a809907c6 0x27450e876906b6 0x17423283051386) (w 0x16c50f8a2513ba 0x8c0188315008e 0x16e33a89e2808f 0x176268868b16b9)) (q (w 0x2cba04ec03b14c9 0x30dc59f809d1132 0x194c01885ed1586 0x3161828b41062e) (w 0x144a02dc31500b5 0x2722067c1c7039a 0x1af404b83050cea 0x31402d8c590ed6)))) (q (q (q (w 0xf2c0628281062e 0x28c40228a6480b7 0x16c023409794ce 0x642011c02b0046) (w 0x172015c06b00e2 0xb141f485d503f6 0x16e0388e3e808f 0x292202ec4bd1471)) (q (w 0x4c2062c0230a5e 0x115c5d740d986d2 0x13c05640df84fe 0x1c2412b808d1752) (w 0x3032046c1790e8a 0x12a2056c3b915b6 0x392443e40ff8346 0x426011800902da))) (q (q (w 0x31401880231765 0x47e18a89de8237 0x312091c3050189 0x12f44ef4125862a) (w 0x8c004812513ba 0x4042278470824b 0x7fc387854f162e 0x2164081818d126e)) (q (w 0x20dc3ba83170236 0x242b180c50ed6 0x12f44e241018046 0xd44244411b8c02) (w 0x153c58b88711872 0x28f40db87690942 0x271408184bd126e 0x1c7425e8a310236)))))))) (q (q (q (q (q (q (q (w 0x42406280310202 0x4060118009024a 0x122208dc8371431 0x6dc61c8b5310e2) (w 0x1da4250854f162e 0x18040818a2b126a 0x287c4e1811b0e3a 0x42406280310202)) (q (w 0x48c0118009024a 0x40e2948a248203 0x40601180090202 0x245448884bd1225) (w 0x47a080c0230202 0x8c0628235106e 0x49e18b80c48247 0x1d84095802f03a9))) (q (q (w 0x78c0ff89370dc2 0x1b0459c8127031a 0xc451d8bb3145e 0x31411a88370202) (w 0x28dc09183b10046 0x8c0628235106e 0x128438784c6805f 0x331c18b818d03fe)) (q (w 0x165c51b8b390382 0x14428e81ab0eea 0x8d441b802f0ac6 0x40406280310046) (w 0x14625e8b3a805f 0x8c00485310189 0x18040288b388247 0x314092802f0246)))) (q (q (q (w 0x2332094c0230012 0x34e407e837301d6 0x9427780d3087a 0xfcc5b38865162e) (w 0x8841ba893706c2 0x28cc51e8b390ed2 0x217c15083410d7a 0x233407e40eb8db6)) (q (w 0x374072843d020a 0xd841f984ef01a6 0x28ac49a837510ca 0x1af411084bd1442) (w 0x1b6c42f82a10682 0x24094812301d6 0x42409281270046 0x1440628101005e))) (q (q (w 0x24094812301d6 0x42408080c50046 0xbe092802f024e 0xb140fd856907e5) (w 0x8c0818a4681cb 0x1a5c454402f805e 0xc404e8a6681d7 0x2760178653018a)) (q (w 0x11c27784cf025d 0xb1435e837d164e 0x28f2023c1fb0682 0x47c3bf80470796) (w 0xc451886db1672 0x31418b80230012 0x8c2284047805e 0x5b4351876a81fb))))) (q (q (q (q (w 0x11c062802f01fa 0x11e50c80fd02da 0x20dc066849b01c9 0x240238359013a) (w 0x28ac09381250046 0x8c0048047097a 0x240288046813b 0xf2c04e80c50046)) (q (w 0x5b2011c0c5005e 0x214102402f8996 0x1465438022808f 0x3445998409002d) (w 0x27636385930bce 0x30ac1c3817d0641 0x2ab445d8339058e 0x1c1401186cf115e))) (q (q (w 0x3362cb8a3a818b 0x3960118a87149d 0x296a029cb0700a5 0x3f6011800b150e) (w 0x299a080c00b13ad 0x195c0e741038016 0x14fc00b41058ef2 0x48e0058a828213)) (q (w 0x1ae44d8823f04f5 0x2c4a241258046 0x4a600589f0824f 0x232095c00b14b5) (w 0x14e4092408d811e 0x1ae419c8c2b1576 0x5fc2d841258046 0x207c1be8d4115b2)))) (q (q (q (w 0x1bd44578aad1176 0x4be01186cf0d72 0x8c35c80f51a69 0x18d430740f5867a) (w 0x214097856e826f 0x35040ac83f316ce 0x1c1401186b906fa 0x144c2d4412f8682)) (q (w 0x76430986c71b2e 0x1de416c85930bc6 0x29940d589188273 0x5160668a2e8277) (w 0x48c005821b14b5 0xdf40238b708247 0x2c53e40478046 0x51e0a38a2482af))) (q (q (w 0x286a0acc00b1499 0xc4450e411b8236 0x48c094415d93ba 0x51e0a389108247) (w 0x28aa0afc00b1479 0x2c49141638016 0x59e280836e82cb 0x5ce4ee82ff1385)) (q (w 0x2ee41e6838f1659 0x106c54a8b0d155a 0x2da437a88b1115e 0x1ae4329862b0b96) (w 0x5f638280230d9e 0x1b3c35c834101d5 0x9442fb40eb8046 0x126c29c8aef152a)))))) (q (q (q (q (q (w 0xe94416842509ea 0x1ae46ae8b870136 0xe0401187050d9e 0xbe46298d928137) (w 0xaf468c417f86ba 0x21416d8068830f 0x234c40f87a9152a 0x75c2928a8b11b6)) (q (w 0x90c03a80c3021a 0x1b4c162885f0d72 0x14f2034c7050046 0x23b43388291033e) (w 0x11fc30c84530a4a 0x144c00b87af03a2 0x33f203ac77902c2 0x149c01140c384b6))) (q (q (w 0x270c26480228313 0x90c098418b938a 0x63608981b71abe 0xdf41a0806f00d1) (w 0x67c07383f680d3 0x28cc49b88ef01fe 0x374054893480df 0x61c03784c90936)) (q (w 0x35c0c6805f00d2 0xdf41e782e316ce 0x1bb442f86b90682 0x328c3168023058a) (w 0x1a6011800b049a 0x1be4ae80851c01 0xb640c5806909d9 0x8c00585930b92)))) (q (q (q (w 0x28942648a3681cf 0x5b401180e701ff 0x180a073c3030312 0x25d2082c023020a) (w 0x7cc03f85bf0c52 0x1fe07a8b71010a 0x3d6011810501fd 0x8c42280e702da)) (q (w 0x19644ba804681cf 0x22145488aad052e 0x38c19f88091cea 0x11e01186b91c0a) (w 0x39c01185d71435 0x126c06e80a881ff 0x8c42f86b9051a 0x9c411781308153))) (q (q (w 0x5c1fa84ab16da 0x36142c280951266 0x28a436380d1013a 0x7040218aa10152) (w 0x17241d880471d2e 0x2c67c86ed0b26 0x287450c8e951442 0x10e01185d70ca6)) (q (w 0x3fc021824d13b9 0x8c07385d70606 0x8c073865318fa 0x270c26489c48087) (w 0xc0c42f81fd008f 0x2fc1bc40958046 0xb143d4885f04aa 0x22ec40f837d010a))))) (q (q (q (q (w 0x27601186b90dea 0x2a64ea80191379 0x272c097809d0275 0x207c3d48a950606) (w 0x1ae437a88bb1162 0x11040818a5d0086 0x2da068c0230016 0x152c06140e78036)) (q (w 0x25437a40c388f2 0x25601186cf0d72 0x27ac4de82d900d1 0x25412685930bce) (w 0x91c021830301ea 0x34412689e480d3 0x6340378944812b 0xd041f980d701ba))) (q (q (w 0x22ec4f8881f0f52 0xb1437a824d147a 0x1a4651810101ea 0x91c00580950606) (w 0x10c42f80230d72 0x1be181818a80d3 0xd0c037837d00fd 0x20d440f87a9155a)) (q (w 0x1ae437a88bb115e 0x179c01186cf0016 0x8a037c5930dda 0x194c0c4806f0c5a) (w 0x254126804300d2 0x5b4011800b09da 0x1db406180408087 0x10c4aa80228083)))) (q (q (q (w 0xb842b782e280d3 0x2fa037c0230d72 0x10c441580491522 0x231c04185371656) (w 0x217c35c81a5067e 0xdf401186d3058a 0x168c54380688093 0xdc59340698046)) (q (w 0x8c38286b90692 0x1f5201bc341058a 0x240c08e80c5133e 0x1c1442f86b90702) (w 0x22ec41a83410046 0xe045c588b1152a 0x1ae41a08725084a 0x2a540118705195e))) (q (q (w 0x584740407f9162 0x20e0378a370ef2 0x2f840b0872f0b19 0x20c2648a250ef2) (w 0x10ec0e086030a3a 0x1ea4457816d035a 0x27416280510086 0xdf40428d41093e)) (q (w 0x1ae437a88bb103e 0x1a40c4800b0882 0x51c50e40838046 0x16341548c24810b) (w 0x27244e88d9502c2 0x16142308466812b 0x12e44ca8525018e 0x18ac708841d0826))))))) (q (q (q (q (q (q (w 0x242428e81c1012a 0x22ec41a82550702 0x22bc55683430086 0x2c22086b90dea) (w 0x2724011849f00d2 0x58404440958312 0xdcc2868d95013b 0x44c0db854908ba)) (q (w 0x27544e48095125a 0x1ae437a88af0106 0x8c034800b0882 0x62424f80510086) (w 0x58a041c0230c5a 0x2c27640958992 0x20e0118083017f 0x44c2a483730115))) (q (q (w 0x13bc4968d8904d2 0x86403f84250896 0x32bc4e289c90c0a 0x217c097834106fe) (w 0x2a5445d87a9103e 0x1bd44578aad1162 0x1a400584410d72 0x62424f80430046)) (q (w 0x18bc028862d0e0a 0x1bd44588a950106 0x1a400584410d72 0x20d422c408b8046) (w 0xfcc06e881f0682 0x1ae437a88bb0f52 0x8c034800b0882 0x15241b980d88187)))) (q (q (q (w 0x30c09385b10226 0xfcc0b280d70382 0x404094812b1c0a 0x10c041808b147a) (w 0x22ec40f87a900a2 0x110424f86b90dea 0x8c03481890016 0x17440428a288107)) (q (w 0x127c02880430b96 0x21601180830312 0x38c012878f0999 0x2e0410080fb0862) (w 0xcfc0318503033a 0x110442f86b9010a 0xdf416280690016 0x127c02880430ba2))) (q (q (w 0x9601180830312 0x287449a87790139 0x17440128a2918fa 0x1a401180510086) (w 0x29ac0418189093e 0x3a6404180690046 0x96041802300d2 0x63c60688cf00dd)) (q (w 0xb141a082010b4a 0x15ac024809706fa 0x110424f86b9008a 0x8c03481890016) (w 0x116012871d0106 0x13bc5f981091d3d 0x1dc242804d006e 0xa4404d819f11da))))) (q (q (q (q (w 0x28740e08a19112a 0x1a442f87f118fa 0x17442e583410b92 0x62424f80230086) (w 0x20ac2d281c28093 0x11040248cfb00c6 0xd0401180690016 0x62424f804306fa)) (q (w 0x141c27a82688093 0x90c001803711b6 0x110442f813d1432 0x10c1be80230016) (w 0x20f40c98a21093e 0x15240db80691616 0x62449a8113143a 0x1fc43de8a188007))) (q (q (w 0x152441e8de10006 0x24d45858113036e 0x174413b8049143a 0x127c03480450086) (w 0x172401181890016 0x29ac01287050106 0x3a64041802300d2 0x3a6c04180690046)) (q (w 0x8c00580690106 0x245c00c89208007 0xe1268002804b 0x5b201bc2550045) (w 0xc0c001404380a2 0x1d404d8a288007 0xcfc42f8381033a 0xc1498e42808b)))) (q (q (q (w 0x217c35c88a90093 0x13600188df0046 0x8c00186f3042d 0x2fcc0de801680c7) (w 0x1a740e240698382 0x12d411e82410872 0x11ac02a84e70026 0x1a403c800f1a5e)) (q (w 0x147468d817902ea 0x8c19783410c06 0x7040988c050006 0x24d4264893680d3) (w 0x23b46ef8a2480df 0x23bc6ef8a3680eb 0x180c28e80750992 0xe044be807f13d2))) (q (q (w 0x704034806f0092 0x22ec41a82ef1d52 0xc35c86cf0dea 0x18c37881170046) (w 0x147430140698086 0x8c19783411a36 0x11fc3c340758382 0x2f242c38585002e)) (q (w 0x2c2c011800b0de6 0xdcc2ef40778a92 0x146c5bb885b11f6 0xc35c807709de) (w 0x1bc460281c10046 0x72a041cb0b022e 0x14c4bf8d1b0e62 0x97c03a80830a3a)))))) (q (q (q (q (q (w 0x32e402a83eb04c2 0x2a540348b0b0a92 0x1bd445d88b1106a 0x8c35c86f30d9e) (w 0x18c08b81310de2 0x8a029c0430382 0x23aa029c053017e 0xae4118814f05aa)) (q (w 0x13c0bb87871532 0xf1c047810f0172 0x250c1c08c6711f6 0x8c00580030de6) (w 0x3014009851b0382 0x15669781150de2 0x4ec363861f0191 0xe0415b88f70a1a))) (q (q (w 0x217c07581510ac6 0x13943bc8bfb11be 0x4543788c050026 0x13419781c11a5e) (w 0x35c4578aad0686 0x3a40778261007e 0x1bd445d87a9106a 0x8c00186b90d9e)) (q (w 0xafa034c02300de 0x5dc04f814f047a 0xf1c04780b9009e 0x154272877900d2) (w 0x301409680130a36 0x13419780630de2 0x2ab446f834301d6 0x22ec45788350f52)))) (q (q (q (w 0x217c35c86cf0dea 0x35c0e080230006 0x4540218d2f007e 0x14c07480ef04c2) (w 0x28f404a8022807f 0xfe011800b007e 0x13a40b48d2500ed 0x60400981930a36)) (q (w 0x5041fa80591a46 0x45401f8b0b0a92 0x3a407782611a5e 0x4e02181c100a6) (w 0x12401b807f1241 0x1bd445d8835112e 0xfe01186b90d9e 0x23fc4a1848f126d))) (q (q (w 0xd0c4588013007e 0x1b3c37a88af155a 0x2db201fc0230d72 0xbec0f885b90b6e) (w 0x52c1948017047a 0x124c2798545196e 0x9845e783eb05ae 0xc098807100d6)) (q (w 0x12608b86f1180a 0x124c2a28ce50d61 0x1bc45e783eb05ae 0x37c22d8ce0809b) (w 0x3dc0198baf04fe 0x96438d86c7009a 0x30141e388af155a 0x237402481170de2))))) (q (q (q (q (w 0x20d41c08c671b06 0x1b3c37a80371176 0x4b401180030d72 0x319c6c188dd0092) (w 0x22ec41a80370702 0xc35c86cf0dea 0x4c031803f0046 0x13b4011806f0086)) (q (w 0x180a019c0230016 0x301403b84ef16ee 0x4c44b80630de2 0x10c01981b70226) (w 0x1b3c37a88b1152a 0x2aa01bc0230d72 0x15c63187c10416 0x4c4235802b0512))) (q (q (w 0x30141f581b70006 0x137435781130de2 0x115c594402b8a92 0xa2463181971376) (w 0x294289403f87d6 0xfc36b83c702de 0xac38d80f7005a 0xfac26e8c050d5e)) (q (w 0x4c01b80630de2 0x15240db81131616 0x2c27680430066 0x24ac01140138046) (w 0x1e4001402b8026 0x277a016c1170262 0x60a009c0130056 0x3ec54b870d066e)))) (q (q (q (w 0xe3443482f50446 0x207c458885f058a 0x1ae436786f51176 0x2aca015c0230006) (w 0xce00180230bba 0x270c09c803b1451 0xcc60c8be702c6 0x8c2e985d90bba)) (q (w 0xb2019c0130006 0x1f7428d8271011a 0x11fc02289110382 0x301409c80171432) (w 0x176449a8051143a 0x17740b181170de2 0x164c4298c1905b2 0xc0118be70b92))) (q (q (w 0xd4a016c0330026 0x32e40df869d0ac2 0x5c0288a1d0a92 0x2f9c16c802d163a) (w 0xc00985dd1832 0xcc08b86f10046 0x8c00985dd13ba 0x4449d40138006)) (q (w 0x8c0958a4f1392 0x207c0bf40118006 0x1bd44578b0d1176 0x18ac01180030d72) (w 0x28c42478918805b 0x144008403394ca 0x207c00981210032 0x2c65186f51176))))))))) (q (q (q (q (q (q (q (q (w 0xde01180030d72 0x299452c803d0f6d 0x6d4089800300a2 0x2df4334403b8026) (w 0x1445178025040e 0x1ea43db8373027e 0x1dec00c81b50226 0x1bd445d881f0076)) (q (w 0x4c01180030d72 0x4c01d801901ca 0x1ae437a88bb103e 0x2c65180370046) (w 0xe3403740258046 0x4405180330f6e 0x207c458801300a2 0x2c65186f51176))) (q (q (w 0x1c7401180030d72 0x10643414011804a 0x154c0b38017092a 0xe1422e87d50ab2) (w 0x1edc37e85fb06e6 0x2ab442f86b903f6 0x1ea40118361115e 0x22ec40f80030c1a)) (q (w 0x4c0da81130e0a 0x28bc20c8136806f 0x14942a48543193e 0xdcc1c2845d0faa) (w 0x1ae40fd87b70bf6 0x2ab44588a9510be 0x1ea40118361115e 0x22ec40f80030c1a)))) (q (q (q (w 0xee00981b50226 0xec52780a30065 0x194c458801300a2 0x1bd401280110e3a) (w 0x8c35c800b1946 0x11742a480fc8023 0xdcc019c013036a 0xbe43db812701f2)) (q (w 0x4453a8a67000a 0x207c24f802506c2 0x328c37a88bb0f52 0x8c00186b90016) (w 0x1edc0168abc8023 0x1ae437a88bb103e 0x2952012c0230006 0xb453d801900a2))) (q (q (w 0x64017403d8026 0x4c01e8a1f14ca 0x44011800b1946 0x26c47018a30807b) (w 0x14d407d8573092a 0x2a34434864b0a72 0x24f452e8a61071a 0x22c454a885f004a)) (q (w 0x4416288af155a 0x1ea41b0881f0c1a 0x2c65186f51176 0xf401180030d72) (w 0xb401b803a8023 0x211401186b90dea 0x2c651803d0022 0x132c09140118046))))) (q (q (q (q (w 0xec424f800506c2 0x28ac53a87a90026 0x1600180230016 0xdcc0028033024d) (w 0x299c17c87b701f2 0x1bd445d881f0022 0xc35c800b1946 0x2a401740058046)) (q (w 0x270c01180130762 0x28c4844011800a 0x2714028848f1392 0x328c37a88b10026) (w 0x9601186b90016 0x24b4008817d13a2 0x2734011800b13ae 0x1f22016c0051396))) (q (q (w 0x27244e88549006a 0x2ab40088051004a 0x1ae465186f5115e 0x272c011800b13ae) (w 0xb40da8113000a 0xfc412e40058026 0x5b400c86028023 0x24200cc0130046)) (q (w 0x34c10440258f0a 0x660288018805b 0x28dc01580a30875 0x8c0058a3d1466) (w 0x28c512402f8026 0xbc24784c90876 0x22c4009802300de 0x640b686b90dea)))) (q (q (q (w 0x8c0058ca300a2 0x56c0738294805f 0x14e429a81250c96 0x1304015838d0a4a) (w 0x28f45198a19126e 0x2a5445d881f10be 0x22844578aad1162 0xc35c86f5116e)) (q (w 0x14400c871d000a 0x194c011800b1946 0x2c6c00b402b805e 0x56c2a68c050fba) (w 0x14940f980f90c52 0x356c5b7864b181a 0x10ec2648163071a 0x22ec40f849f00de))) (q (q (w 0x1437688af155a 0xbc329805102da 0x22c400c802b091e 0x1ae40058ca30dea) (w 0x28c012402b8046 0x5a012ca2f146e 0x44c3768b1d0022 0x1e14016891c805f)) (q (w 0x1524008802f1872 0x22c4012848f0086 0x1ae40058ca30dea 0x14400286ed0046) (w 0x4c01581b50032 0x4cc4d187fa804b 0xf0c1a681950b22 0xb40dd88231226)))))) (q (q (q (q (q (w 0x32e4008802f0916 0x28bc243860d0e0a 0xc35c8a3d1466 0x168c011800b093e) (w 0x44c0bd82c50dda 0xbe3298013036a 0x10c008802d0875 0x94329802f091e)) (q (w 0x14400c83610056 0x22ec3d4881f0026 0x2c65186f51162 0x1401180030d72) (w 0x1600982ff0316 0x1ef448880a31565 0x2f9c03e8a290e0a 0x28640b180131832))) (q (q (w 0x8c00180050bba 0xec400285dd02e6 0xe01180030026 0x622002c06b04c1) (w 0x149401340038006 0x6600182a28027 0x8e001835712c5 0x287a012c62b0215)) (q (w 0xc33581630222 0xb61f28c888057 0x2e2a017c0030615 0xdf42e986f50026) (w 0x7ec53780268027 0xaa013c37d0ba6 0x173c012402b8582 0x7e001801e804b)))) (q (q (q (w 0x7ec20940339ade 0x4c516403586fa 0x2fa42e986f51536 0x1b74336830b0cf2) (w 0xc18389df02be 0x11dc74e846c8027 0x174c1be86dd0d6a 0x23bc33e8c66806f)) (q (w 0x12c4480806f01f2 0x286426182471616 0xf9401b86790ef2 0x174c52f85810a4a) (w 0x4c489802f03f6 0x28cc0a4815f06fa 0xc1c4ef8033145e 0x2cda009c0030dba))) (q (q (w 0x130c08d40378006 0x2cc31f8707048e 0xe5433c87790046 0x1f7c5ab403b8006) (w 0x1eac0bc87f503ea 0xcd41a288bb04da 0x2e2c37a8445065e 0x28642ee823b094e)) (q (w 0x328c51981490cd6 0x277c0af837d0016 0x28c42f18593060e 0x28bc0e086b5146e) (w 0xf600180f10066 0x145400b82d90a4d 0xcc517803d0a36 0x129a01eca371462))))) (q (q (q (q (w 0xec01e887b06c6 0x4c1be8a31005e 0x277c01b8a3902be 0x28cc51b8a2f060e) (w 0x4e00180330292 0x3ca01bc00305d9 0xc169403d8006 0x10e001866a807f)) (q (w 0xd52022c00305d1 0xc0f740498006 0x13e0018364809b 0x2ea028c00315d9) (w 0xc36540538006 0x15e001870080ab 0xbf202cc0030cd9 0xc18440638006))) (q (q (w 0x1ae00187f280d3 0xffa038c0030ea5 0xc4d340758006 0x1f600181e680ef) (w 0xe5203fc0030ead 0xc07840838006 0x22e00187a0810b 0x32a046c003060d)) (q (w 0xc00a40918006 0xe00181ea802b 0x5b204bc89f14f1 0x16633c803300b2) (w 0x1adc2e980270de9 0x121443a40278dba 0x26e3bc8c59038e 0x32245f583e507f9)))) (q (q (q (w 0xedc07c8691065e 0x2c3441882f105e6 0x89c3f5878d1522 0x26c47c829f00ce) (w 0x289c4a085d5033a 0x5840448027123e 0x168c1be816d0ef2 0x316402c81fb0dba)) (q (w 0xcc0098837048e 0x74a02cc02f0cf2 0x224497838d14de 0x1adc2e981610dea) (w 0x1644f689e31b9a 0xcc046824718b2 0x20dc33c86dd0b46 0x16601781fb0026))) (q (q (w 0x9c04dc01f14f1 0x295452382eb13d6 0x19e4019802f00b2 0x2a0202cc013106e) (w 0x91c62c8015012a 0x1640098679106e 0x540ab809a802b 0xcc0b6401580b2)) (q (w 0x4c42d6800480b3 0xb45854005810a 0x24ac0138094805b 0x67c24b4095811a) (w 0x22c12480c0813b 0x1428b804d010e 0x21e042804300b6 0x20d454a899f0425))))))) (q (q (q (q (q (q (w 0xcbc46d88d30596 0x14940bc8a8d16ba 0x2d405384b11be2 0x2cc124828f107a) (w 0x85400181430262 0x3c01f8057021a 0x27447c8485010e 0x289c35d817b0756)) (q (w 0x27b41be87050e7e 0x2140e0808d0cea 0x2a441618b6a8007 0x89c0b587eb006e) (w 0x8e4026829f0b0a 0x18403c88f912ae 0x1423583a90326 0x152402a883d0262))) (q (q (w 0xc4a08b0b0226 0x1c7402181c1010a 0x1cfc046867513da 0x2504586802c8007) (w 0x2ddc0ce86911182 0x142c1a38c6f164e 0x18a431b8003123e 0x1aec2d187050216)) (q (w 0x175404689ed03f6 0xe33a8095144e 0x68c033834718e9 0x23e448f8373053e) (w 0x31942a386a50c3a 0x17540018a810eda 0x19d404a89ed144e 0x2340fd871d0b46)))) (q (q (q (w 0x107c00e8adc8007 0x380c3fd83190f22 0x1a4c165804b04ea 0x2dac178899f01da) (w 0x2b3c54a8aad0b4e 0x18d441a881f0fea 0x22c4457896f0c6e 0x1c141be83911176)) (q (w 0x12fc54988670dea 0x1bcc00585d30bf6 0x3e0fd86bb0dba 0x26004801f1bc5) (w 0xc0a4808d001e 0x4c00a802f00b2 0x4c18b80968007 0x9c53e401d8006))) (q (q (w 0x2344f5800b001e 0x54001801d0136 0x220a001c0130292 0x1a0419788f5019e) (w 0x2f9c044893d130e 0x1de40b0803b0276 0x18fc059400f8cf2 0x3a00ac08300fa)) (q (w 0x5453189e50d6e 0x1de412380230cea 0x20dc309802f05d6 0x157a007c0330cf2) (w 0x2e2c11d8335068a 0xcbc6754015894e 0x10bc219843b00d6 0x1bec056840306a6))))) (q (q (q (q (w 0x642ee821f002e 0x375431480b30476 0x1c1402181f30b7e 0x178c041859306fa) (w 0x84200ec6ed05b2 0x16fc34f801504ce 0x52411d86290bf2 0x9845828016802b)) (q (w 0x2f46548bef011e 0x12140e086ed1a32 0x15240d981188047 0xa7c476802300be) (w 0x9e04286ed0522 0x301403e8615002d 0x2f0c20180f90c52 0xb641be800b1946))) (q (q (w 0x10bc0de402d8dda 0x64024801706a6 0x67c47680230492 0x164c021805f126a) (w 0x21437682d90bc6 0x46402684ac8033 0x178c0898549163a 0xb201dc6ed05b2)) (q (w 0x178c2c980270032 0x31ba00cc03b05b2 0x24442858027833a 0xec49a8019182a) (w 0x1bb400e80150bba 0xdf45eb85930bc6 0x328c35d871d0e0a 0x164007800b005e)))) (q (q (q (w 0x1200ac0130006 0x2b041248c7101aa 0x23f46c184850046 0xdec23b868102ca) (w 0x58c093805f0bba 0x178c16c86ed0076 0xbc00a81030b26 0x328c001800f0d76)) (q (w 0x24ac02c80130016 0x12fc1238013011a 0xd1c013400b8026 0x3a8200ac6bb0a16) (w 0x6637682610a2e 0xacc5f2866f0b09 0x1343ee8cd3095a 0x70401d85e30086))) (q (q (w 0x7633a82d91bae 0xfc02b84930899 0x704042801d0032 0x25045408015123e) (w 0x178c376803b0082 0x19d453189ed0b26 0x24046871d0086 0x1640018013001e)) (q (w 0x4240ad40098016 0x2fcc04289ad037a 0x6c05b83c08017 0xc404b400f82b6) (w 0x4c001800914c2 0x2602680368007 0x19d4009c04713a5 0xc01989c913a2)))))) (q (q (q (q (q (w 0xf4400f89d2802b 0x1362001c003002a 0x19843858253087e 0x94415889b0626) (w 0xdf401a862b049e 0xe4200ac5db0542 0xaa00cca3117da 0x1adc37a88b70992)) (q (w 0x1bcc36c86530032 0x18b401780030bb2 0x6602c867905d6 0x298a00ec077144d) (w 0x5400e4023803e 0x9e01780030292 0x8c013801f13d9 0x6402c867905d6))) (q (q (w 0x9e3b58a7e8033 0x4408c8b1d00e9 0x1bb42c981130a92 0x361400588ec8057) (w 0x24d443087e11222 0xef419781990056 0x1bd445d883513d2 0x1b640198a190d6e)) (q (w 0xa841be865300b2 0xb601780030bb2 0x11d4633819f1ca9 0x23ba01ac2a100ce) (w 0x5e403d80350016 0x10ec73881c1009e 0xee264865300a2 0x14940ad822500e9)))) (q (q (q (w 0x2ab407c8ad9180a 0xef433f882b0cfa 0x164c01d819d10c2 0xa841be86530dda) (w 0xbc00180590bb2 0xb600c8679005a 0x16400c802b00dd 0x23e2016c679005a)) (q (w 0x1fc03d80350016 0x704042851d009e 0x268a01ac0310ca6 0x194202403b826a) (w 0x2dc1f7846907ba 0x1c2c1da8869080e 0xfe2ed86d90d1e 0xfc56c8525001d))) (q (q (w 0x1ffc3ea87fb1072 0x168c24f86d90ca6 0x204014400f86fa 0x80c07081df00ca) (w 0x21a414a80fb016e 0x1b64347870b076a 0x22844158a91105a 0xdf40ce83bd1062)) (q (w 0xb344d940298542 0x6c05b83b505e2 0x149429a815b052a 0x194c007802915b2) (w 0x20fc4158aad1522 0xef441888a1105e 0x3e150837d033a 0x176c23186310625))))) (q (q (q (q (w 0xf7c3478b6a8053 0x2a441be86d903ea 0xccc01d403f955a 0x2284014803f001e) (w 0xef4415882d1062 0x250401a891f033a 0x28e45368a270056 0xc40a48679005a)) (q (w 0xa841be80590032 0x28a2007c02f0006 0x13240a2402982ba 0xa6019800f0052) (w 0xa401382eb13d9 0xcc00c8031001e 0x240ad400f80b2 0x194c50f804300d6))) (q (q (w 0x2619785250006 0x403280210439 0xb0c16680090886 0x366c10684d7114e) (w 0x1f142bf883b07b2 0x2fd41de8347066a 0x1fd442188a113d2 0x17e43198525106a)) (q (w 0x22bc45c88b70f12 0x8ec3c38b8b1176 0x1bcc2ec8d4f0d6a 0x1b6439f86530292) (w 0xec438e8059093e 0xbc01282a106fa 0x6001800f0e0a 0x3c3828025143d)))) (q (q (q (w 0x289a004c02f0006 0x2600080090062 0x1c1401780250045 0x660008003001e) (w 0x83423084ef096d 0x149429a858b0b0e 0x1c1436c8c0d1a12 0x375c0a9402186fa)) (q (w 0x13aa011c1c1039a 0x342401080b1030a 0x20ac4188aad0f72 0x19c23a8c67033e) (w 0x1b640e0802311f2 0x1e1c2ed86bb06fa 0x1c74329873f0762 0x8615086fb123e))) (q (q (w 0x442c3846b0125 0x6c42a480851616 0x1e1c48f80211282 0x1bec00480190062) (w 0xa8401280010ece 0x1cfc32981490762 0x1c1438e8059005e 0x277a000c003001e)) (q (w 0x2344ee4009811a 0x400440118002 0x298a004c0110992 0x27b200cc9e500d2) (w 0x40048021811a 0x8c03480728047 0x640aa8373071a 0x4007870500b2)))))))) (w 0xc00885db0012 0xc4010400f805e 0x60008009001e 0x0)))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,118209714839607),(1,1491056),(2,720662262109585553),(5,4868350301184745636526951700340881),(6,9408979020254495383767),(9,16644489270),(10,2576173062949459680340995293503529),(11,14631420108),(14,983112),(15,249),(18,38387896287281848531738665),(23,40),(24,2040039),(25,97),(27,1098981675118133396),(28,631424986422679044703336316969),(30,1220741),(33,245),(34,1548467),(38,1351813),(41,12685000861),(44,224),(45,1116972981668618360),(46,136347495620681),(49,183),(54,1035951623783301279),(56,129757540360325),(66,1286293),(70,193),(72,52291945368091361784529041),(76,77078356151944172831252695),(78,257513593465923039463133667345),(80,4868335443788174236634706569470088),(87,68009641239055924328562821),(102,123703380312128),(105,1080987620459790493),(109,4237311747681774469810101278292298413587349508),(131,77077876473534114012848285),(143,16710795328),(148,105561572974656),(164,1491011),(166,116010960257179),(172,117656200880214),(173,1080990919061856388),(175,8456708180),(177,8456708168),(182,1835104),(184,9408970008107035582668),(217,968361340992364677),(268,1711436583985127484),(282,16711860310),(291,1753174),(304,9798992004),(324,549710363109187388973622886534),(333,14020088513048594620445),(395,2039848),(452,309519165960660268822827368477),(467,981897982155620454),(499,32702415033070910310111986987623380248706257633324),(562,140203169374423),(565,999917325514866823),(599,14362288213),(659,1753209),(806,594273787852494545017615015977),(813,140202833797267),(828,2064508),(857,1711436585126035516),(947,8053899348),(1006,1013422626704695429),(1009,140202162569375),(1051,8322211925),(1054,15436669071),(1076,93696104699460626541699079),(1281,16913186940),(1346,11806208974138932191261),(1352,3383607),(1354,3416445),(1365,140202162667679),(1376,936835043887792261),(1383,3416405),(1406,37783212016539602115731488),(1414,3383655),(1497,139103657705574),(1567,14020088509750529499195),(1619,11437445232199360462895),(1647,4503234731599910820776388678795406),(1693,8302034746649542385821)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2601304 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x7400084af1431 0x17400085268013 0x3e0048001048e 0x545d94011862e) (w 0x5245018837019a 0x4400782350062 0xc02c80010012 0x1d9c012811e802b)) (q (w 0x3c11a84bd0de6 0x1c1400080090022 0x28e2000c003002a 0x58c513400982be) (w 0x564524400f8002 0x3c26480088023 0x329c1f340158002 0x864347868b0c12))) (q (q (w 0x2a5414d86b3187e 0x20b457e8a91161a 0x1aec542819d1056 0x6636e83470a16) (w 0x44c0db883d19bd 0x644a087e300da 0x151c5368a6308ca 0x247c04689ed0cb6)) (q (w 0x7625e800e8033 0x1932005c1c70015 0x1456080a10122 0x5c47c847b00b6) (w 0x5ec1bd80af013a 0x160e080850762 0x41c3578053006d 0x13400289411556)))) (q (q (q (w 0x2140e0846b04c2 0x7ec32d85470086 0x262002c5a308ca 0x6433c40178086) (w 0x5242d18005002e 0xcc0b680090ca6 0x2a0401780030bb6 0x11400540058002)) (q (w 0x12442c286b10912 0x5c401c83a701a6 0x151c0ad80070dd2 0x10ac69d400b8382) (w 0x10c00587dd00e2 0x2e2a3815b0b26 0xbcc24e81f501b5 0x1a1434683db10d2))) (q (q (w 0x181c14d859f0d1e 0xe245488acf152a 0x2a140ce882b105a 0xc0a4804306f6) (w 0xd1c28586bb005e 0xdc192814c802f 0x6dc0d986af0512 0x5c4a08aab0226)) (q (w 0xf4026800b123e 0x56c33c80070036 0x145318593001a 0x545368a810a8e) (w 0xc3298043001e 0xcc000816d0012 0x4a44f64003805e 0x140018010800b))))) (w 0x2400e8001011a 0x7c009801f0002 0xc6 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h44 h64 h76 h92 h100 h106 h114
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2601304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z956,Z4086,Z956,Z956⟩,(R u44 Z1835 44),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z264,Z3789,Z264,Z264⟩,⟨(R u85 Z1159 85),Z4166,(R u85 Z1159 85),(R u85 Z1159 85)⟩,Z2052,(R u57 Z2916 57)⟩,⟨⟨Z530,Z3941,Z530,Z530⟩,(R u92 Z1427 92),Z2343,(R Z3099 u108 108)⟩,⟨⟨Z735,Z4018,Z735,Z735⟩,Z1563,Z2481,Z3308⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1010 u28 28),(R Z4108 u100 100),(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R u37 Z1911 37),(R u114 Z2797 114)⟩,⟨⟨Z333,Z3829,Z333,Z333⟩,Z1200,(R u44 Z2177 44),(R u121 Z2935 121)⟩,⟨⟨Z558,Z3959,Z558,Z558⟩,Z1470,(R Z2377 u106 106),(R Z3179 u64 64)⟩,⟨⟨Z787,Z4035,Z787,Z787⟩,Z1597,(R u114 Z2593 114),Z3331⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3656,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1066 85),Z4126,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u37 Z1961 37),Z2840⟩,⟨⟨Z405,Z3873,Z405,Z405⟩,Z1230,(R u44 Z2228 44),(R u121 Z2973 121)⟩,⟨⟨Z648,Z3978,Z648,Z648⟩,Z1513,Z2411,(R Z3232 u64 64)⟩,⟨⟨(R u76 Z816 76),Z4052,(R u76 Z816 76),(R u76 Z816 76)⟩,(R u92 Z1633 92),Z2643,Z3424⟩⟩,⟨⟨⟨Z141,Z3725,Z141,Z141⟩,⟨(R u85 Z1109 85),Z4150,(R u85 Z1109 85),(R u85 Z1109 85)⟩,Z2011,(R Z2881 u64 64)⟩,⟨⟨Z477,Z3898,Z477,Z477⟩,(R Z1310 u28 28),(R u101 Z2311 101),(R u121 Z3026 121)⟩,⟨⟨Z696,(R Z3996 u106 106),Z696,Z696⟩,Z1543,Z2434,Z3291⟩,⟨⟨Z897,Z4069,Z897,Z897⟩,(R u114 Z1757 114),(R Z2673 u50 50),Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,Z4095,Z971,Z971⟩,(R u101 Z1889 101),Z2767⟩,⟨⟨Z285,Z3799,Z285,Z285⟩,(R u85 Z1169 85),(R Z2060 u100 100),(R u57 Z2922 57)⟩,⟨⟨(R Z536 u12 12),Z3945,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u92 Z1433 92),Z2347,(R u57 Z3112 57)⟩,⟨⟨Z748,(R Z4022 u100 100),Z748,Z748⟩,Z1570,Z2485,Z3314⟩⟩,⟨⟨⟨Z61,Z3613,Z61,Z61⟩,⟨(R Z1015 u28 28),(R Z4112 u100 100),(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R u101 Z1933 101),Z2806⟩,⟨⟨(R Z347 u69 69),Z3835,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1215,Z2207,(R u121 Z2940 121)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z3963,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,(R u85 Z1487 85),Z2388,Z3183⟩,⟨⟨(R Z799 u12 12),(R Z4039 u106 106),(R Z799 u12 12),(R Z799 u12 12)⟩,Z1601,Z2613,Z3339⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3663,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4130,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,Z1983,Z2851⟩,⟨⟨Z429,Z3877,Z429,Z429⟩,(R u57 Z1245 57),(R u44 Z2237 44),(R u121 Z2979 121)⟩,⟨⟨(R Z666 u69 69),Z3982,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1517,Z2415,(R Z3236 u64 64)⟩,⟨⟨(R u76 Z822 76),Z4056,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1659,Z2647,Z3441⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3732,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u21 Z1130 21),Z4154,(R u21 Z1130 21),(R u21 Z1130 21)⟩,Z2023,(R Z2885 u64 64)⟩,⟨⟨(R u76 Z486 76),Z3903,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u92 Z1315 92),(R u101 Z2320 101),(R u121 Z3037 121)⟩,⟨⟨Z703,Z4000,Z703,Z703⟩,Z1547,(R u44 Z2442 44),Z3296⟩,⟨⟨(R u114 Z925 114),Z4074,(R u114 Z925 114),(R u114 Z925 114)⟩,Z1773,Z2678,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3569,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z983,Z4099,Z983,Z983⟩,(R u101 Z1894 101),(R Z2778 u50 50)⟩,⟨⟨Z291,Z3818,Z291,Z291⟩,Z1182,(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z544 76),(R Z3949 u100 100),(R u76 Z544 76),(R u76 Z544 76)⟩,(R u92 (R u76 Z1437 76) 92),Z2353,(R u121 Z3137 121)⟩,⟨⟨Z771,Z4027,Z771,Z771⟩,Z1583,(R Z2511 u50 50),Z3321⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3617,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 Z1033 92),(R Z4117 u106 106),(R u92 Z1033 92),(R u92 Z1033 92)⟩,(R u101 Z1937 101),Z2814⟩,⟨⟨Z378,Z3859,Z378,Z378⟩,Z1220,(R Z2218 u108 108),(R u121 Z2945 121)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3967,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1501,Z2392,Z3199⟩,⟨⟨Z807,Z4044,Z807,Z807⟩,Z1606,Z2619,Z3372⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1083 21),Z4135,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u101 Z1988 101),Z2858⟩,⟨⟨(R u65 Z449 65),Z3881,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1268 121),Z2276,(R u57 Z3001 57)⟩,⟨⟨Z671,Z3986,Z671,Z671⟩,Z1524,Z2420,Z3242⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4061,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u37 (R u1 Z1678 1) 37),Z2655,Z3449⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3756,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u21 Z1141 21),Z4158,(R u21 Z1141 21),(R u21 Z1141 21)⟩,Z2028,Z2906⟩,⟨⟨(R u76 Z497 76),Z3908,(R u76 Z497 76),(R u76 Z497 76)⟩,(R Z1362 u28 28),Z2330,(R u121 Z3041 121)⟩,⟨⟨Z718,Z4010,Z718,Z718⟩,Z1552,Z2463,Z3300⟩,⟨⟨Z930,Z4078,Z930,Z930⟩,Z1808,(R u114 Z2688 114),Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3575,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z990,(R (R Z4103 u100 100) u106 106),Z990,Z990⟩,Z1905,Z2793⟩,⟨⟨(R Z323 u5 5),Z3825,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1193,Z2124,(R u121 Z2931 121)⟩,⟨⟨Z551,Z3954,Z551,Z551⟩,(R u92 Z1442 92),Z2369,(R u121 Z3150 121)⟩,⟨⟨Z777,Z4031,Z777,Z777⟩,Z1591,(R u114 Z2589 114),Z3326⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1060 85),(R Z4121 u106 106),(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 Z1941 101),Z2829⟩,⟨⟨Z401,Z3863,Z401,Z401⟩,Z1224,Z2222,(R u57 Z2950 57)⟩,⟨⟨(R Z643 u5 5),Z3971,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1507,Z2402,Z3208⟩,⟨⟨Z812,Z4048,Z812,Z812⟩,(R (R Z1628 u28 28) u64 64),Z2636,Z3395⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1105 85),Z4139,(R u85 Z1105 85),(R u85 Z1105 85)⟩,(R u101 Z1998 101),Z2866⟩,⟨⟨Z465,Z3885,Z465,Z465⟩,(R u121 Z1280 121),(R u37 Z2296 37),(R u57 Z3012 57)⟩,⟨⟨Z684,Z3992,Z684,Z684⟩,Z1536,Z2426,Z3260⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4065,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 (R u65 Z1704 65) 101),Z2665,Z3473⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3774,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1154,Z4162,Z1154,Z1154⟩,Z2045,Z2910⟩,⟨⟨Z512,Z3915,Z512,Z512⟩,(R Z1366 u28 28),Z2339,(R u92 Z3087 92)⟩,⟨⟨Z723,Z4014,Z723,Z723⟩,Z1558,Z2470,Z3304⟩,⟨⟨Z944,(R Z4082 u106 106),Z944,Z944⟩,(R Z1814 u100 100),(R u37 (R u21 Z2716 21) 37),Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z957,Z4089,Z957,Z957⟩,(R u44 Z1836 44),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z270 u5 5),Z3792,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u85 Z1166 85),Z4167,(R u85 Z1166 85),(R u85 Z1166 85)⟩,Z2053,(R u57 Z2918 57)⟩,⟨⟨Z531,Z3942,Z531,Z531⟩,(R u92 (R u76 Z1428 76) 92),Z2344,Z3105⟩,⟨⟨Z737,Z4019,Z737,Z737⟩,Z1565,(R Z2482 u108 108),Z3309⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1011 u28 28),(R Z4109 u100 100),(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R u37 Z1912 37),(R u114 Z2798 114)⟩,⟨⟨Z334,Z3830,Z334,Z334⟩,Z1201,(R u44 Z2179 44),(R u121 Z2936 121)⟩,⟨⟨Z564,Z3960,Z564,Z564⟩,(R u85 Z1475 85),(R Z2380 u106 106),(R Z3180 u64 64)⟩,⟨⟨Z791,Z4036,Z791,Z791⟩,Z1598,Z2594,Z3333⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3658,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1068 85),Z4127,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u37 Z1969 37),Z2841⟩,⟨⟨Z406,Z3874,Z406,Z406⟩,Z1235,(R u44 Z2231 44),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z650,Z3979,Z650,Z650⟩,Z1514,Z2412,(R Z3233 u64 64)⟩,⟨⟨Z818,(R Z4053 u100 100),Z818,Z818⟩,(R u92 Z1639 92),Z2644,Z3425⟩⟩,⟨⟨⟨Z151,Z3726,Z151,Z151⟩,⟨(R u85 Z1111 85),Z4151,(R u85 Z1111 85),(R u85 Z1111 85)⟩,Z2017,Z2882⟩,⟨⟨Z478,Z3900,Z478,Z478⟩,(R Z1311 u28 28),(R u101 Z2313 101),(R u121 Z3027 121)⟩,⟨⟨Z697,Z3997,Z697,Z697⟩,Z1544,Z2435,Z3292⟩,⟨⟨(R Z906 u50 50),Z4070,(R Z906 u50 50),(R Z906 u50 50)⟩,(R (R Z1760 u100 100) u106 106),(R u114 Z2674 114),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z980,Z4096,Z980,Z980⟩,(R u101 Z1890 101),Z2768⟩,⟨⟨Z286,Z3810,Z286,Z286⟩,(R u85 Z1170 85),Z2064,(R u57 Z2923 57)⟩,⟨⟨(R u76 Z539 76),Z3946,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u92 (R u76 Z1434 76) 92),Z2348,(R u57 Z3117 57)⟩,⟨⟨Z749,(R Z4023 u106 106),Z749,Z749⟩,Z1571,(R Z2486 u108 108),Z3317⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 Z1020 92),(R Z4113 u100 100),(R u92 Z1020 92),(R u92 Z1020 92)⟩,(R u101 Z1934 101),Z2811⟩,⟨⟨(R Z349 u69 69),Z3841,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1216,Z2214,(R u121 Z2941 121)⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z3964,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,(R u85 Z1490 85),Z2389,(R Z3184 u64 64)⟩,⟨⟨(R u76 Z804 76),Z4040,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1602,Z2615,Z3341⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3665,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1077 21),Z4131,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1985 101),Z2852⟩,⟨⟨(R u65 Z434 65),Z3878,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1248 57),(R u44 Z2240 44),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨(R Z668 u69 69),Z3983,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1518,Z2416,Z3237⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4058,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u37 (R u1 Z1666 1) 37),Z2652,Z3445⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3742,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u21 Z1131 21),Z4155,(R u21 Z1131 21),(R u21 Z1131 21)⟩,Z2025,Z2887⟩,⟨⟨(R u76 Z488 76),Z3904,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u92 Z1325 92),(R u101 Z2322 101),(R u121 Z3038 121)⟩,⟨⟨Z707,Z4004,Z707,Z707⟩,Z1548,(R u44 Z2448 44),Z3297⟩,⟨⟨(R u114 Z927 114),Z4075,(R u114 Z927 114),(R u114 Z927 114)⟩,Z1775,Z2680,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,Z4100,Z985,Z985⟩,(R u101 Z1895 101),(R u114 Z2790 114)⟩,⟨⟨(R Z298 u69 69),Z3820,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1187,(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z545 76),(R Z3950 u106 106),(R u76 Z545 76),(R u76 Z545 76)⟩,(R u92 Z1438 92),Z2358,(R u121 Z3138 121)⟩,⟨⟨Z772,Z4028,Z772,Z772⟩,Z1586,(R u121 (R u114 Z2516 114) 121),Z3322⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,(R Z4118 u106 106),Z1038,Z1038⟩,(R u101 Z1938 101),Z2815⟩,⟨⟨Z379,Z3860,Z379,Z379⟩,Z1221,(R Z2219 u108 108),Z2946⟩,⟨⟨Z618,Z3968,Z618,Z618⟩,Z1503,Z2394,Z3205⟩,⟨⟨(R u76 Z808 76),Z4045,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1609,Z2620,Z3378⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1085 21),Z4136,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u101 Z1995 101),Z2859⟩,⟨⟨(R u65 Z450 65),Z3882,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1271 121),(R u37 Z2278 37),(R u57 Z3003 57)⟩,⟨⟨Z672,Z3987,Z672,Z672⟩,Z1530,Z2421,Z3245⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4062,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u101 (R u65 Z1692 65) 101),Z2656,Z3454⟩⟩,⟨⟨⟨Z179,Z3762,Z179,Z179⟩,⟨(R u21 Z1142 21),Z4159,(R u21 Z1142 21),(R u21 Z1142 21)⟩,Z2029,Z2907⟩,⟨⟨(R u76 Z499 76),Z3909,(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1363 u28 28),Z2332,Z3052⟩,⟨⟨Z719,Z4011,Z719,Z719⟩,Z1553,Z2464,Z3301⟩,⟨⟨Z936,(R Z4079 u100 100),Z936,Z936⟩,Z1809,Z2691,Z3514⟩⟩⟩,⟨⟨⟨⟨Z35,Z3577,Z35,Z35⟩,⟨Z992,(R Z4104 u100 100),Z992,Z992⟩,(R u37 Z1907 37),Z2794⟩,⟨⟨(R Z326 u5 5),Z3826,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1195,(R u44 Z2130 44),(R u121 Z2932 121)⟩,⟨⟨Z554,Z3955,Z554,Z554⟩,(R u21 Z1449 21),Z2370,Z3155⟩,⟨⟨Z779,Z4032,Z779,Z779⟩,Z1592,(R u114 Z2590 114),Z3327⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1061 85),(R Z4122 u106 106),(R u85 Z1061 85),(R u85 Z1061 85)⟩,Z1957,Z2837⟩,⟨⟨Z402,Z3864,Z402,Z402⟩,Z1226,(R u44 Z2224 44),(R u57 Z2952 57)⟩,⟨⟨(R Z644 u5 5),Z3972,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1510,Z2404,Z3209⟩,⟨⟨Z813,Z4049,Z813,Z813⟩,(R (R Z1629 u28 28) u64 64),Z2639,Z3397⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u85 Z1106 85),Z4140,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1999 101),Z2871⟩,⟨⟨Z466,Z3886,Z466,Z466⟩,Z1282,(R u101 Z2304 101),(R u57 Z3013 57)⟩,⟨⟨Z686,(R Z3993 u100 100),Z686,Z686⟩,Z1539,Z2427,Z3261⟩,⟨⟨Z883,Z4066,Z883,Z883⟩,Z1712,Z2666,Z3488⟩⟩,⟨⟨⟨Z247,Z3784,Z247,Z247⟩,⟨(R u85 Z1156 85),Z4163,(R u85 Z1156 85),(R u85 Z1156 85)⟩,Z2046,Z2911⟩,⟨⟨Z524,Z3916,Z524,Z524⟩,Z1393,Z2340,(R u92 Z3091 92)⟩,⟨⟨Z724,Z4015,Z724,Z724⟩,Z1559,Z2475,Z3305⟩,⟨⟨Z945,Z4083,Z945,Z945⟩,(R u44 Z1820 44),(R u37 (R u21 Z2719 21) 37),Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3540,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z959,Z4090,Z959,Z959⟩,Z1841,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z272 u5 5),Z3793,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1167 85),Z2057,(R u57 Z2919 57)⟩,⟨⟨Z532,Z3943,Z532,Z532⟩,(R u92 (R u76 Z1430 76) 92),Z2345,(R u57 Z3106 57)⟩,⟨⟨Z742,Z4020,Z742,Z742⟩,Z1566,(R Z2483 u108 108),Z3310⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1013 u28 28),(R Z4110 u100 100),(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R u37 Z1913 37),Z2799⟩,⟨⟨Z335,Z3832,Z335,Z335⟩,Z1202,Z2188,(R u121 Z2937 121)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z3961,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,(R u85 Z1481 85),Z2382,(R Z3181 u64 64)⟩,⟨⟨Z793,Z4037,Z793,Z793⟩,Z1599,Z2601,Z3335⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3660,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1069 85),Z4128,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 Z1972 37),Z2849⟩,⟨⟨(R u1 Z408 1),Z3875,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1239 57),(R u44 Z2234 44),(R u121 Z2976 121)⟩,⟨⟨Z651,Z3980,Z651,Z651⟩,Z1515,Z2413,(R Z3234 u64 64)⟩,⟨⟨(R u76 Z820 76),(R Z4054 u106 106),(R u76 Z820 76),(R u76 Z820 76)⟩,(R u92 Z1645 92),Z2645,Z3427⟩⟩,⟨⟨⟨Z157,Z3727,Z157,Z157⟩,⟨(R u85 Z1112 85),Z4152,(R u85 Z1112 85),(R u85 Z1112 85)⟩,Z2019,(R Z2883 u64 64)⟩,⟨⟨Z479,Z3901,Z479,Z479⟩,(R Z1312 u28 28),(R u101 Z2316 101),(R u121 Z3028 121)⟩,⟨⟨Z700,Z3998,Z700,Z700⟩,Z1545,Z2437,Z3293⟩,⟨⟨(R Z908 u50 50),Z4072,(R Z908 u50 50),(R Z908 u50 50)⟩,Z1765,(R u114 Z2675 114),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z981,Z4097,Z981,Z981⟩,(R u101 Z1891 101),Z2769⟩,⟨⟨Z287,Z3816,Z287,Z287⟩,(R u85 Z1171 85),(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z542 76),Z3947,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u92 Z1435 92),Z2349,(R u57 Z3118 57)⟩,⟨⟨Z757,Z4024,Z757,Z757⟩,Z1572,(R Z2487 u108 108),Z3318⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1024 92),(R Z4114 u106 106),(R u92 Z1024 92),(R u92 Z1024 92)⟩,(R u101 Z1935 101),Z2812⟩,⟨⟨(R Z352 u69 69),Z3854,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1217,Z2215,(R u121 Z2942 121)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z3965,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,(R u85 Z1493 85),Z2390,Z3188⟩,⟨⟨Z805,Z4041,Z805,Z805⟩,Z1603,Z2616,Z3351⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u21 Z1080 21),Z4132,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u101 Z1986 101),Z2855⟩,⟨⟨(R u65 Z437 65),Z3879,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1251 57),(R u44 (R Z2245 u12 12) 44),Z2999⟩,⟨⟨(R Z669 u69 69),Z3984,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1519,Z2417,Z3239⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4059,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u37 (R u1 Z1672 1) 37),Z2653,Z3446⟩⟩,⟨⟨⟨Z173,Z3746,Z173,Z173⟩,⟨(R u21 Z1133 21),Z4156,(R u21 Z1133 21),(R u21 Z1133 21)⟩,Z2026,Z2897⟩,⟨⟨Z491,(R Z3906 u100 100),Z491,Z491⟩,Z1339,Z2325,(R u121 Z3039 121)⟩,⟨⟨Z709,Z4008,Z709,Z709⟩,Z1549,Z2450,Z3298⟩,⟨⟨(R u114 Z928 114),Z4076,(R u114 Z928 114),(R u114 Z928 114)⟩,Z1785,(R u114 Z2684 114),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,Z4101,Z986,Z986⟩,(R u101 Z1898 101),(R u114 Z2791 114)⟩,⟨⟨Z300,Z3821,Z300,Z300⟩,Z1189,(R u121 Z2109 121),(R u57 Z2929 57)⟩,⟨⟨(R u76 Z547 76),Z3951,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u92 (R u76 Z1439 76) 92),Z2359,(R u121 Z3143 121)⟩,⟨⟨Z773,Z4029,Z773,Z773⟩,Z1588,(R u114 Z2568 114),Z3323⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3619,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1044 21),(R Z4119 u106 106),(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 Z1939 101),Z2823⟩,⟨⟨Z380,Z3861,Z380,Z380⟩,Z1222,(R Z2220 u108 108),(R u57 Z2947 57)⟩,⟨⟨Z621,(R Z3969 u100 100),Z621,Z621⟩,Z1504,Z2398,Z3206⟩,⟨⟨(R u76 Z809 76),Z4046,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1620,Z2626,Z3384⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1102,Z4137,Z1102,Z1102⟩,(R u101 Z1996 101),Z2860⟩,⟨⟨Z455,Z3883,Z455,Z455⟩,(R u121 Z1274 121),(R u37 Z2285 37),(R u57 Z3010 57)⟩,⟨⟨Z675,Z3988,Z675,Z675⟩,Z1532,Z2424,Z3258⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4063,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 (R u65 Z1698 65) 101),Z2657,Z3456⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3763,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u21 Z1143 21),Z4160,(R u21 Z1143 21),(R u21 Z1143 21)⟩,Z2030,Z2908⟩,⟨⟨Z502,Z3911,Z502,Z502⟩,(R Z1364 u28 28),Z2335,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z720,Z4012,Z720,Z720⟩,Z1554,Z2465,Z3302⟩,⟨⟨Z941,(R Z4080 u100 100),Z941,Z941⟩,Z1811,(R Z2698 u100 100),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3578,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z993,(R Z4105 u100 100),Z993,Z993⟩,(R u37 Z1908 37),Z2795⟩,⟨⟨Z331,Z3827,Z331,Z331⟩,Z1197,Z2142,(R u121 Z2933 121)⟩,⟨⟨Z556,Z3957,Z556,Z556⟩,(R u21 Z1461 21),Z2371,Z3158⟩,⟨⟨Z780,Z4033,Z780,Z780⟩,Z1595,(R u114 Z2591 114),Z3328⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3652,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1062 85),(R Z4123 u106 106),(R u85 Z1062 85),(R u85 Z1062 85)⟩,Z1958,Z2838⟩,⟨⟨Z403,Z3866,Z403,Z403⟩,Z1227,(R u44 Z2225 44),(R u57 Z2953 57)⟩,⟨⟨Z645,Z3974,Z645,Z645⟩,Z1511,Z2405,Z3210⟩,⟨⟨(R u76 Z814 76),Z4050,(R u76 Z814 76),(R u76 Z814 76)⟩,(R (R Z1631 u28 28) u64 64),Z2641,Z3408⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1107 85),Z4148,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z2000 101),Z2875⟩,⟨⟨Z469,Z3896,Z469,Z469⟩,Z1288,(R u101 Z2307 101),(R u57 Z3014 57)⟩,⟨⟨Z690,(R Z3994 u100 100),Z690,Z690⟩,Z1541,Z2428,Z3262⟩,⟨⟨Z894,(R Z4067 u100 100),Z894,Z894⟩,Z1723,Z2667,Z3489⟩⟩,⟨⟨⟨Z261,Z3786,Z261,Z261⟩,⟨(R u85 Z1157 85),Z4164,(R u85 Z1157 85),(R u85 Z1157 85)⟩,Z2047,(R u57 Z2914 57)⟩,⟨⟨Z528,Z3917,Z528,Z528⟩,(R u92 (R u76 Z1423 76) 92),Z2341,(R u92 Z3093 92)⟩,⟨⟨Z728,Z4016,Z728,Z728⟩,Z1560,Z2476,Z3306⟩,⟨⟨Z946,Z4084,Z946,Z946⟩,(R u44 Z1823 44),(R u37 (R u21 Z2720 21) 37),Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3543,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z967,Z4092,Z967,Z967⟩,(R u37 (R Z1888 u5 5) 37),Z2753⟩,⟨⟨Z284,Z3797,Z284,Z284⟩,(R u85 Z1168 85),(R Z2058 u100 100),(R u57 Z2921 57)⟩,⟨⟨(R Z534 u12 12),Z3944,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u92 (R u76 Z1432 76) 92),Z2346,(R u57 Z3111 57)⟩,⟨⟨Z747,Z4021,Z747,Z747⟩,Z1569,(R Z2484 u108 108),Z3312⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3602,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1014 u28 28),(R Z4111 u100 100),(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R u101 Z1932 101),Z2803⟩,⟨⟨Z336,Z3833,Z336,Z336⟩,Z1214,Z2196,(R u121 Z2939 121)⟩,⟨⟨(R u92 (R u76 Z597 76) 92),Z3962,(R u92 (R u76 Z597 76) 92),(R u92 (R u76 Z597 76) 92)⟩,(R u85 Z1482 85),Z2385,(R Z3182 u64 64)⟩,⟨⟨Z797,(R Z4038 u100 100),Z797,Z797⟩,Z1600,Z2606,Z3337⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1073 85),Z4129,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u37 Z1974 37),Z2850⟩,⟨⟨(R u1 Z411 1),Z3876,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u57 Z1242 57),(R u44 Z2235 44),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z654,Z3981,Z654,Z654⟩,Z1516,Z2414,(R Z3235 u64 64)⟩,⟨⟨(R u76 Z821 76),Z4055,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1656,Z2646,Z3428⟩⟩,⟨⟨⟨Z160,Z3729,Z160,Z160⟩,⟨Z1129,Z4153,Z1129,Z1129⟩,Z2022,(R Z2884 u64 64)⟩,⟨⟨(R Z481 u12 12),Z3902,(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1314 u28 28),(R u101 Z2317 101),(R u121 Z3036 121)⟩,⟨⟨Z702,Z3999,Z702,Z702⟩,Z1546,Z2439,Z3295⟩,⟨⟨(R u114 Z924 114),Z4073,(R u114 Z924 114),(R u114 Z924 114)⟩,Z1771,(R u114 Z2677 114),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3568,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z982,Z4098,Z982,Z982⟩,(R u101 Z1892 101),(R Z2776 u50 50)⟩,⟨⟨Z288,Z3817,Z288,Z288⟩,Z1180,(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z543 76),Z3948,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u92 (R u76 Z1436 76) 92),Z2351,(R u121 Z3132 121)⟩,⟨⟨Z763,Z4025,Z763,Z763⟩,Z1573,Z2488,Z3319⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3616,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 Z1029 92),(R Z4115 u106 106),(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R u101 Z1936 101),Z2813⟩,⟨⟨Z376,Z3858,Z376,Z376⟩,Z1218,(R Z2217 u108 108),(R u121 Z2944 121)⟩,⟨⟨(R u92 (R u76 Z608 76) 92),Z3966,(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,Z1500,Z2391,Z3198⟩,⟨⟨Z806,Z4043,Z806,Z806⟩,Z1604,Z2618,Z3352⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1081 21),Z4134,(R u21 Z1081 21),(R u21 Z1081 21)⟩,(R u101 Z1987 101),Z2856⟩,⟨⟨(R u65 Z443 65),Z3880,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1265 121),(R u44 (R Z2247 u12 12) 44),(R u57 Z3000 57)⟩,⟨⟨(R Z670 u69 69),Z3985,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1520,Z2418,Z3240⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4060,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u37 (R u1 Z1677 1) 37),Z2654,Z3447⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3752,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u21 Z1140 21),Z4157,(R u21 Z1140 21),(R u21 Z1140 21)⟩,Z2027,Z2899⟩,⟨⟨(R u76 Z496 76),(R Z3907 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,Z1341,Z2329,(R u121 Z3040 121)⟩,⟨⟨Z715,Z4009,Z715,Z715⟩,Z1550,(R Z2459 u64 64),Z3299⟩,⟨⟨(R u114 Z929 114),Z4077,(R u114 Z929 114),(R u114 Z929 114)⟩,Z1791,(R u114 Z2686 114),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z4102,Z989,Z989⟩,(R u101 (R Z1904 u69 69) 101),(R u114 Z2792 114)⟩,⟨⟨Z320,Z3823,Z320,Z320⟩,Z1191,(R Z2112 u106 106),(R u121 Z2930 121)⟩,⟨⟨(R u76 Z548 76),Z3952,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u92 (R u76 Z1440 76) 92),Z2365,(R u121 Z3144 121)⟩,⟨⟨Z775,Z4030,Z775,Z775⟩,Z1589,(R u114 Z2588 114),Z3325⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z4120 u106 106),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1940 101),Z2824⟩,⟨⟨Z400,Z3862,Z400,Z400⟩,Z1223,(R Z2221 u108 108),(R u57 Z2949 57)⟩,⟨⟨Z622,(R Z3970 u106 106),Z622,Z622⟩,Z1506,Z2401,Z3207⟩,⟨⟨(R u76 Z810 76),Z4047,(R u76 Z810 76),(R u76 Z810 76)⟩,(R Z1627 u28 28),Z2630,Z3385⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 Z1104 85),Z4138,(R u85 Z1104 85),(R u85 Z1104 85)⟩,(R u101 Z1997 101),Z2863⟩,⟨⟨Z459,Z3884,Z459,Z459⟩,(R u121 Z1277 121),(R u37 Z2287 37),(R u57 Z3011 57)⟩,⟨⟨Z678,Z3991,Z678,Z678⟩,Z1533,Z2425,Z3259⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4064,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u101 (R u65 Z1703 65) 101),Z2664,Z3460⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3769,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u21 Z1145 21),Z4161,(R u21 Z1145 21),(R u21 Z1145 21)⟩,Z2031,Z2909⟩,⟨⟨(R Z510 u106 106),Z3914,(R Z510 u106 106),(R Z510 u106 106)⟩,(R Z1365 u28 28),Z2336,(R u92 Z3085 92)⟩,⟨⟨Z721,Z4013,Z721,Z721⟩,Z1557,Z2469,Z3303⟩,⟨⟨Z943,(R Z4081 u106 106),Z943,Z943⟩,(R Z1813 u100 100),(R u37 (R u21 Z2710 21) 37),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3579,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z996,(R Z4107 u100 100),Z996,Z996⟩,(R u37 Z1910 37),(R u114 Z2796 114)⟩,⟨⟨Z332,Z3828,Z332,Z332⟩,Z1199,Z2170,(R u121 Z2934 121)⟩,⟨⟨Z557,Z3958,Z557,Z557⟩,(R u21 Z1467 21),Z2375,Z3178⟩,⟨⟨Z785,Z4034,Z785,Z785⟩,Z1596,(R u114 Z2592 114),Z3330⟩⟩,⟨⟨⟨Z88,Z3654,Z88,Z88⟩,⟨(R u85 Z1065 85),Z4124,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u37 Z1960 37),Z2839⟩,⟨⟨Z404,Z3868,Z404,Z404⟩,Z1229,(R u44 Z2226 44),(R u57 Z2956 57)⟩,⟨⟨Z647,Z3977,Z647,Z647⟩,Z1512,Z2409,Z3211⟩,⟨⟨(R u76 Z815 76),Z4051,(R u76 Z815 76),(R u76 Z815 76)⟩,(R (R Z1632 u28 28) u64 64),Z2642,Z3412⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1108 85),Z4149,(R u85 Z1108 85),(R u85 Z1108 85)⟩,Z2009,(R Z2880 u64 64)⟩,⟨⟨Z476,Z3897,Z476,Z476⟩,(R Z1309 u28 28),(R u101 Z2310 101),(R u57 Z3015 57)⟩,⟨⟨Z694,(R Z3995 u106 106),Z694,Z694⟩,Z1542,Z2432,Z3263⟩,⟨⟨Z895,(R Z4068 u106 106),Z895,Z895⟩,Z1727,(R Z2668 u50 50),Z3491⟩⟩,⟨⟨⟨Z262,Z3787,Z262,Z262⟩,⟨(R u85 Z1158 85),Z4165,(R u85 Z1158 85),(R u85 Z1158 85)⟩,Z2051,(R u57 Z2915 57)⟩,⟨⟨Z529,Z3940,Z529,Z529⟩,(R u92 (R u76 Z1426 76) 92),Z2342,(R u92 Z3096 92)⟩,⟨⟨Z731,Z4017,Z731,Z731⟩,Z1562,Z2477,Z3307⟩,⟨⟨Z954,Z4085,Z954,Z954⟩,Z1825,(R u101 (R u85 Z2736 85) 101),Z3524⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
