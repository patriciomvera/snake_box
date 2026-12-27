import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1069536 : Store4 := (node (node (node (node (node (lf 57349) (lf 4362575921) (lf 8121131093) (lf 57349)) (node (lf 117659959279767) (lf 16040730831) (lf 3350935) (lf 117659959279767)) (node (lf 56628003282983) (lf 119311441666201) (lf 3457353) (lf 56628003282983)) (node (lf 1499191) (lf 1843297) (lf 123155503644696) (lf 1499191))) (node (node (lf 92919001391241) (lf 56630151028807) (lf 16577781975) (lf 92919001391241)) (node (lf 14631010459) (lf 5704933395) (lf 3326235) (lf 14631010459)) (node (lf 11812544648) (lf 6376087635) (lf 3539287) (lf 11812544648)) (node (lf 31339772715033) (lf 1892455) (lf 109961766567966) (lf 31339772715033))) (node (node (lf 82814444134824463330082835) (lf 99135754527527676485861384) (lf 2072701) (lf 82814444134824463330082835)) (node (lf 8191210140627843104918) (lf 103367511432038939215151174) (lf 3260715) (lf 8191210140627843104918)) (node (lf 7449600047) (lf 105181121531399715726917660) (lf 3539303) (lf 7449600047)) (node (lf 94905178124558541550665754) (lf 8121032777) (lf 109963242962996) (lf 94905178124558541550665754))) (node (node (lf 47830433718291) (lf 5167947789) (lf 8389599329) (lf 47830433718291)) (node (lf 123705863954585) (lf 53332287348809) (lf 3244349) (lf 123705863954585)) (node (lf 3557187603) (lf 52232909938719) (lf 3219847) (lf 3557187603)) (node (lf 138551351550108) (lf 16040902862) (lf 136352864600136) (lf 138551351550108)))) (node (node (node (lf 4630618117) (lf 106115624304800) (lf 8121147479) (lf 4630618117)) (node (lf 84628054252200188107210772) (lf 16040714383) (lf 3326217) (lf 84628054252200188107210772)) (node (lf 56628540203047) (lf 123709622493337) (lf 3244363) (lf 56628540203047)) (node (lf 93696104730989123407855638) (lf 106389051217826615441096736) (lf 86871887822876) (lf 93696104730989123407855638))) (node (node (lf 9887797121271134789636) (lf 56630687883271) (lf 136905708339416) (lf 9887797121271134789636)) (node (lf 51131384602653) (lf 14698602707) (lf 3178789) (lf 51131384602653)) (node (lf 483373) (lf 16846135515) (lf 3342685) (lf 483373)) (node (lf 35737953542169) (lf 108203214782563847118798918) (lf 1474612) (lf 35737953542169))) (node (node (lf 46731190542357) (lf 647245) (lf 114852565098911132447113276) (lf 46731190542357)) (node (lf 35736342749209) (lf 103367511432038939215052822) (lf 3309875) (lf 35736342749209)) (node (lf 26941189333009) (lf 123709890928845) (lf 3457393) (lf 26941189333009)) (node (lf 68723570860085) (lf 128108608430249) (lf 138550545711156) (lf 68723570860085))) (node (node (lf 47832447000599) (lf 15906513101) (lf 991329) (lf 47832447000599)) (node (lf 123705863938201) (lf 66526426882073) (lf 3350935) (lf 123705863938201)) (node (lf 1482805) (lf 15101321435) (lf 3391869) (lf 1482805)) (node (lf 35738356211743) (lf 974931) (lf 136354475212896) (lf 35738356211743)))) (node (node (node (lf 2617434119) (lf 1613893) (lf 7986667575) (lf 2617434119)) (node (lf 720660063086346376) (lf 5436416017) (lf 3490067) (lf 720660063086346376)) (node (lf 1384489) (lf 123709622395033) (lf 3375445) (lf 1384489)) (node (lf 16510337207) (lf 1013431976714698912) (lf 105563585773596) (lf 16510337207))) (node (node (lf 1187857) (lf 117661570236615) (lf 16712007896) (lf 1187857)) (node (lf 121506572230805) (lf 102762974726248130400632900) (lf 3162407) (lf 121506572230805)) (node (lf 4094042157) (lf 68725718605909) (lf 3490145) (lf 4094042157)) (node (lf 35737953443865) (lf 135255904026855) (lf 1736788) (lf 35737953443865))) (node (node (lf 46732801187861) (lf 1695949) (lf 139104999932092) (lf 46732801187861)) (node (lf 53330676293657) (lf 9076798002144061571222) (lf 3522869) (lf 53330676293657)) (node (lf 3288703017) (lf 139103053717709) (lf 3375481) (lf 3288703017)) (node (lf 68723570810925) (lf 1941613) (lf 126456051843126) (lf 68723570810925))) (node (node (lf 47832447049751) (lf 5436465223) (lf 3162371) (lf 47832447049751)) (node (lf 123705863905425) (lf 66526963769417) (lf 3178821) (lf 123705863905425)) (node (lf 93091568025198314593337380) (lf 15101321423) (lf 1179664) (lf 93091568025198314593337380)) (node (lf 11732412989545260630046) (lf 811059) (lf 11732412989545260630046) (lf 11732412989545260630046)))) (node (node (node (lf 22541666164743) (lf 14295834821) (lf 16712130743) (lf 22541666164743)) (node (lf 972865490711134344) (lf 941365585509941392) (lf 3408153) (lf 972865490711134344)) (node (lf 89464347826474012186542088) (lf 9150562459341049888920) (lf 3539285) (lf 89464347826474012186542088)) (node (lf 31339772813337) (lf 15906709701) (lf 1294366) (lf 31339772813337))) (node (node (lf 82209907429036952849072140) (lf 40136939708425) (lf 8255135803) (lf 82209907429036952849072140)) (node (lf 88521357615255) (lf 990910679573217476) (lf 3522857) (lf 88521357615255)) (node (lf 3288719399) (lf 53332555767837) (lf 3309923) (lf 3288719399)) (node (lf 4094124083) (lf 7047274569) (lf 2031736) (lf 4094124083))) (node (node (lf 117108525703317) (lf 5436448837) (lf 137455464071358) (lf 117108525703317)) (node (lf 106113677910173) (lf 53332287348821) (lf 3506487) (lf 106113677910173)) (node (lf 106114751733905) (lf 1826911) (lf 3506553) (lf 106114751733905)) (node (lf 139101174472885) (lf 1957999) (lf 123158187999296) (lf 139101174472885))) (node (node (lf 100615985504407) (lf 5302181903) (lf 3252619) (lf 100615985504407)) (node (lf 29139809902597) (lf 119311441764505) (lf 3162439) (lf 29139809902597)) (node (lf 1540277) (lf 14967070879) (lf 98966247473176) (lf 1540277)) (node (lf 12819292319) (lf 2023635) (lf 12819292319) (lf 12819292319))))) (node (node (node (node (lf 141838207991812) (lf 4362477601) (lf 8121131061) (lf 141838207991812)) (node (lf 1253401) (lf 16040714439) (lf 3547567) (lf 1253401)) (node (lf 30239321546759) (lf 136903762043033) (lf 3490121) (lf 30239321546759)) (node (lf 30239992635415) (lf 6510338141) (lf 126454038577176) (lf 30239992635415))) (node (node (lf 110511187435657) (lf 56630687899719) (lf 16577650871) (lf 110511187435657)) (node (lf 51129237069845) (lf 5839151123) (lf 3522847) (lf 51129237069845)) (node (lf 15570698409) (lf 8255168603) (lf 3178845) (lf 15570698409)) (node (lf 66524279136297) (lf 61029808365639) (lf 123155906297886) (lf 66524279136297))) (node (node (lf 1220629) (lf 114912455614661) (lf 8389615709) (lf 1220629)) (node (lf 8191210140627843072142) (lf 103366625961301253300994070) (lf 3309867) (lf 8191210140627843072142)) (node (lf 91277957943850287122137102) (lf 123709890978005) (lf 3342701) (lf 91277957943850287122137102)) (node (lf 1548349) (lf 8121032745) (lf 123157382692916) (lf 1548349))) (node (node (lf 30238650343447) (lf 7315628109) (lf 8389599297) (lf 30238650343447)) (node (lf 123705863954577) (lf 66526963769431) (lf 3277117) (lf 123705863954577)) (node (lf 3959873587) (lf 52232641437727) (lf 3277179) (lf 3959873587)) (node (lf 1564735) (lf 663601) (lf 138551887888456) (lf 1564735)))) (node (node (node (lf 2483200005) (lf 869299194305052832) (lf 8121147447) (lf 2483200005)) (node (lf 84628054252196339615170568) (lf 1712209) (lf 3178765) (lf 84628054252196339615170568)) (node (lf 56628540137479) (lf 119311307448473) (lf 3260747) (lf 56628540137479)) (node (lf 93696104703966975552176150) (lf 1013431976714764496) (lf 1277980) (lf 93696104703966975552176150))) (node (node (lf 13691388045) (lf 12027736546106405347334) (lf 16712122600) (lf 13691388045)) (node (lf 88521223397525) (lf 119861130461395) (lf 3227941) (lf 88521223397525)) (node (lf 483375) (lf 9224371956933029675162) (lf 3211615) (lf 483375)) (node (lf 31339638497305) (lf 108203214782563847118798886) (lf 1490998) (lf 31339638497305))) (node (node (lf 46730922074117) (lf 745549) (lf 139104127525053) (lf 46730922074117)) (node (lf 53328528793625) (lf 135804653068487) (lf 3375413) (lf 53328528793625)) (node (lf 3288719401) (lf 139103322218709) (lf 3482023) (lf 3288719401)) (node (lf 35738221977645) (lf 16712016073) (lf 105565330604086) (lf 35738221977645))) (node (node (lf 47830836371475) (lf 15906480325) (lf 991297) (lf 47830836371475)) (node (lf 123705863938193) (lf 66526963769429) (lf 3440961) (lf 123705863938193)) (node (lf 29140480991253) (lf 123710025162959) (lf 3416479) (lf 29140480991253)) (node (lf 34638576148511) (lf 974899) (lf 138553498501216) (lf 34638576148511)))) (node (node (node (lf 4764917767) (lf 46734412161093) (lf 2040055) (lf 4764917767)) (node (lf 7969714099905612644488) (lf 123709085573321) (lf 3178773) (lf 7969714099905612644488)) (node (lf 22542605918217) (lf 136904298930329) (lf 3391829) (lf 22542605918217)) (node (lf 135252682399894) (lf 1013431976446263456) (lf 123155772080156) (lf 135252682399894))) (node (node (lf 44531361898505) (lf 126457663258823) (lf 2056315) (lf 44531361898505)) (node (lf 8117414157133615890572) (lf 102762974726248130400632852) (lf 3211559) (lf 8117414157133615890572)) (node (lf 4094009381) (lf 51133398294557) (lf 3514795) (lf 4094009381)) (node (lf 66524816023593) (lf 135255501365446) (lf 1753174) (lf 66524816023593))) (node (node (lf 46732801122309) (lf 1794253) (lf 139104060407996) (lf 46732801122309)) (node (lf 87046201075363972919820312) (lf 9076770979996205891734) (lf 3359031) (lf 87046201075363972919820312)) (node (lf 35737416572945) (lf 139103053717661) (lf 3408249) (lf 35737416572945)) (node (lf 68723570810909) (lf 1639378441399271468) (lf 138550679928886) (lf 68723570810909))) (node (node (lf 47832446984199) (lf 6376005711) (lf 3187075) (lf 47832446984199)) (node (lf 123708011454617) (lf 53332287234073) (lf 3260741) (lf 123708011454617)) (node (lf 93091568025198314593337364) (lf 15101321375) (lf 85772107743256) (lf 93091568025198314593337364)) (node (lf 106115691372703) (lf 679987) (lf 106115691372703) (lf 106115691372703)))) (node (node (node (lf 22541666164741) (lf 14295867589) (lf 2023655) (lf 22541666164741)) (node (lf 972865490711117960) (lf 1728595) (lf 3424537) (lf 972865490711117960)) (node (lf 89464347826477860678582280) (lf 6376104027) (lf 3359063) (lf 89464347826477860678582280)) (node (lf 66524279136309) (lf 1933544) (lf 98966650126366) (lf 66524279136309))) (node (node (lf 97316511015049) (lf 44535120453641) (lf 1702428837122097210) (lf 97316511015049)) (node (lf 122608365592731) (lf 990910679573217428) (lf 3162411) (lf 122608365592731)) (node (lf 4228259887) (lf 68725718556749) (lf 3342691) (lf 4228259887)) (node (lf 8254890043) (lf 7047274537) (lf 2064508) (lf 8254890043))) (node (node (lf 117110136316053) (lf 6241787981) (lf 137454927200446) (lf 117110136316053)) (node (lf 123705863954589) (lf 48934106603593) (lf 3522871) (lf 123705863954589)) (node (lf 12886352016) (lf 53332690034775) (lf 3539321) (lf 12886352016)) (node (lf 139101174472861) (lf 7449927727) (lf 138551351017536) (lf 139101174472861))) (node (node (lf 118208171548823) (lf 7449862223) (lf 3260675) (lf 118208171548823)) (node (lf 1315075283132653572) (lf 123709622509769) (lf 3227975) (lf 1315075283132653572)) (node (lf 12617949332) (lf 122609976598687) (lf 100065759117336) (lf 12617949332)) (node (lf 105565935550622) (lf 2056403) (lf 105565935550622) (lf 105565935550622))))) (node (node (node (node (lf 1409359877) (lf 96716463925156082222497824) (lf 8389566549) (lf 1409359877)) (node (lf 18143619768341) (lf 13893165199) (lf 3383707) (lf 18143619768341)) (node (lf 56628540153895) (lf 123709622493385) (lf 3162443) (lf 56628540153895)) (node (lf 93694038668630720082395158) (lf 53332690051105) (lf 136349643374616) (lf 93694038668630720082395158))) (node (node (lf 110512261243017) (lf 47833655336967) (lf 2039929) (lf 110512261243017)) (node (lf 51131384569883) (lf 14430150867) (lf 3211553) (lf 51131384569883)) (node (lf 15570641032) (lf 14967087323) (lf 3244381) (lf 15570641032)) (node (lf 66524279136281) (lf 56631493189671) (lf 138549069316126) (lf 66524279136281))) (node (node (lf 46732801122323) (lf 128107132035271) (lf 8389615677) (lf 46732801122323)) (node (lf 1318945) (lf 103367511432038939215151126) (lf 3326251) (lf 1318945)) (node (lf 1450033) (lf 139103322218715) (lf 3285391) (lf 1450033)) (node (lf 35738222026805) (lf 7047028777) (lf 126455917625396) (lf 35738222026805))) (node (node (lf 47830836387863) (lf 14027432133) (lf 1024097) (lf 47830836387863)) (node (lf 123708011454623) (lf 66526426882121) (lf 3162431) (lf 123708011454623)) (node (lf 3691405331) (lf 12913153249393756454942) (lf 3309947) (lf 3691405331)) (node (lf 35738356244535) (lf 13577299093589848621104) (lf 117661971955796) (lf 35738356244535)))) (node (node (node (lf 4630683653) (lf 106115624206496) (lf 7986798679) (lf 4630683653)) (node (lf 84628054252200188107194376) (lf 6510223433) (lf 3244303) (lf 84628054252200188107194376)) (node (lf 10847144907794660253702) (lf 136903762026649) (lf 3293515) (lf 10847144907794660253702)) (node (lf 93696104730989123407757334) (lf 8302034753247350751392) (lf 98966515908636) (lf 93696104730989123407757334))) (node (node (lf 9961593105864873598982) (lf 127008023060679) (lf 16712122584) (lf 9961593105864873598982)) (node (lf 103914654638235) (lf 1744981) (lf 3309861) (lf 103914654638235)) (node (lf 163831125229612) (lf 1810525) (lf 3318163) (lf 163831125229612)) (node (lf 66524279119913) (lf 108203214755541699262988326) (lf 1572928) (lf 66524279119913))) (node (node (lf 46732801155093) (lf 745551) (lf 139105000063196) (lf 46732801155093)) (node (lf 35736342732825) (lf 9076798002144061571270) (lf 3391797) (lf 35736342732825)) (node (lf 35737416605737) (lf 139103322218701) (lf 3359091) (lf 35737416605737)) (node (lf 35738221977629) (lf 16712016041) (lf 109963377180726) (lf 35738221977629))) (node (node (lf 47832446984211) (lf 15906611405) (lf 8120967233) (lf 47832446984211)) (node (lf 123708011454621) (lf 66526426865737) (lf 3522881) (lf 123708011454621)) (node (lf 33538661720085) (lf 15101321431) (lf 3383707) (lf 33538661720085)) (node (lf 34638307647519) (lf 1007715) (lf 34638307647519) (lf 34638307647519)))) (node (node (node (lf 4765048839) (lf 46734143692805) (lf 16712130791) (lf 4765048839)) (node (lf 972865490711134356) (lf 123709085556937) (lf 3277079) (lf 972865490711134356)) (node (lf 26940786647049) (lf 136903761928345) (lf 3473749) (lf 26940786647049)) (node (lf 16510279830) (lf 1013430876934635680) (lf 126454307012636) (lf 16510279830))) (node (node (lf 82209907356971112272592904) (lf 1646665) (lf 8389615707) (lf 82209907356971112272592904)) (node (lf 1302559) (lf 102762974708232082422267924) (lf 3227943) (lf 1302559)) (node (lf 3020201997) (lf 53332555767885) (lf 3162467) (lf 3020201997)) (node (lf 66524279021593) (lf 1908841) (lf 1835104) (lf 66524279021593))) (node (node (lf 83417800140907063963435012) (lf 1794255) (lf 137455464202462) (lf 83417800140907063963435012)) (node (lf 87046201075363972919820304) (lf 9076798002144061472918) (lf 3408183) (lf 87046201075363972919820304)) (node (lf 4362477609) (lf 8265136760400524181660) (lf 3449251) (lf 4362477609)) (node (lf 95509714830349899919622172) (lf 16980484301) (lf 109964048269376) (lf 95509714830349899919622172))) (node (node (lf 84022336846697872777953286) (lf 6375989319) (lf 3195139) (lf 84022336846697872777953286)) (node (lf 123708011454609) (lf 123709622509781) (lf 3293509) (lf 123708011454609)) (node (lf 93091568007182266614972436) (lf 14967070935) (lf 86871619387416) (lf 93091568007182266614972436)) (node (lf 12953575607) (lf 111830139851395718072385586) (lf 12953575607) (lf 12953575607)))) (node (node (node (lf 40134926082057) (lf 1630279) (lf 2023639) (lf 40134926082057)) (node (lf 10404369013426501156891) (lf 5839167571) (lf 3490073) (lf 10404369013426501156891)) (node (lf 89464347826477860678565896) (lf 8255152219) (lf 3473751) (lf 89464347826477860678565896)) (node (lf 35737953558569) (lf 1900740) (lf 100066161770526) (lf 35737953558569))) (node (node (lf 1543675923) (lf 99135754527527676485877828) (lf 2072827) (lf 1543675923)) (node (lf 7010483411371519295630) (lf 1761367) (lf 3195179) (lf 7010483411371519295630)) (node (lf 3154436111) (lf 51132995575837) (lf 3359079) (lf 3154436111)) (node (lf 4228341787) (lf 66527500755017) (lf 100067638165556) (lf 4228341787))) (node (node (lf 116560313417877) (lf 6241755205) (lf 135255903944894) (lf 116560313417877)) (node (lf 88521357598865) (lf 66526426882133) (lf 3522875) (lf 88521357598865)) (node (lf 3691421747) (lf 53332690001999) (lf 3162491) (lf 3691421747)) (node (lf 139100905971869) (lf 1648378493358686254) (lf 123158724870216) (lf 139100905971869))) (node (node (lf 118209782161559) (lf 14027448519) (lf 3293443) (lf 118209782161559)) (node (lf 1315079681447600132) (lf 136904298930391) (lf 3293511) (lf 1315079681447600132)) (node (lf 1482900) (lf 14967038111) (lf 105563317338136) (lf 1482900)) (node (lf 1581121) (lf 16779231442) (lf 1581121) (lf 1581121))))) (node (node (node (node (lf 4630585349) (lf 106115624304816) (lf 7852433461) (lf 4630585349)) (node (lf 13745439023113) (lf 16040845519) (lf 3178761) (lf 13745439023113)) (node (lf 56627600613383) (lf 136904298930389) (lf 3195211) (lf 56627600613383)) (node (lf 93696104730989123407855654) (lf 6510321697) (lf 138548666662936) (lf 93696104730989123407855654))) (node (node (lf 109962438246537) (lf 56630687948871) (lf 113643491687329514818043960) (lf 109962438246537)) (node (lf 51129505521685) (lf 14698586323) (lf 3244321) (lf 51129505521685)) (node (lf 385069) (lf 14832853203) (lf 3277149) (lf 385069)) (node (lf 35737953542185) (lf 61029808136231) (lf 1376296) (lf 35737953542185))) (node (node (lf 29139004497941) (lf 128106595147913) (lf 8389369917) (lf 29139004497941)) (node (lf 18144022470681) (lf 103367511405016791359471638) (lf 3522863) (lf 18144022470681)) (node (lf 35737416622121) (lf 139103053766813) (lf 3342703) (lf 35737416622121)) (node (lf 33539064504349) (lf 16712016103) (lf 136351522422836) (lf 33539064504349))) (node (node (lf 47830433718279) (lf 14832771277) (lf 1024065) (lf 47830433718279)) (node (lf 106113677893785) (lf 48934106505241) (lf 3244351) (lf 106113677893785)) (node (lf 11289668611578937106450) (lf 123710025195735) (lf 3342715) (lf 11289668611578937106450)) (node (lf 35738356211759) (lf 958515) (lf 136353804124246) (lf 35738356211759)))) (node (node (node (lf 4630814725) (lf 106115489988768) (lf 7986798647) (lf 4630814725)) (node (lf 119307280507029) (lf 53331750363153) (lf 3522833) (lf 119307280507029)) (node (lf 10847144912193109417990) (lf 136904298930377) (lf 3342667) (lf 10847144912193109417990)) (node (lf 12752183446) (lf 1013431976714764448) (lf 100066027552796) (lf 12752183446))) (node (node (lf 13825605775) (lf 127008023109831) (lf 136905708339416) (lf 13825605775)) (node (lf 103914386186389) (lf 51132995510293) (lf 3326245) (lf 103914386186389)) (node (lf 3288703013) (lf 53332555817045) (lf 3342687) (lf 3288703013)) (node (lf 66524279119897) (lf 108203214782563847118569510) (lf 1638472) (lf 66524279119897))) (node (node (lf 46731190509573) (lf 181425459019852) (lf 139105000063164) (lf 46731190509573)) (node (lf 35736342732817) (lf 8191327264458147414166) (lf 3506485) (lf 35736342732817)) (node (lf 26941055115281) (lf 139103322218653) (lf 3252619) (lf 26941055115281)) (node (lf 33538661785629) (lf 1117020816129196200) (lf 123157516910646) (lf 33538661785629))) (node (node (lf 47830836371463) (lf 1695823) (lf 794689) (lf 47830836371463)) (node (lf 106113677861009) (lf 66526426865689) (lf 3547567) (lf 106113677861009)) (node (lf 93089501971846011145191444) (lf 123710025162911) (lf 85771570872336) (lf 93089501971846011145191444)) (node (lf 11732417495893935570990) (lf 811091) (lf 11732417495893935570990) (lf 11732417495893935570990)))) (node (node (node (lf 1122313) (lf 1459208065542299652) (lf 16712130775) (lf 1122313)) (node (lf 972861642219094152) (lf 123709085524113) (lf 3375385) (lf 972861642219094152)) (node (lf 89464347826477860678582308) (lf 8265118743802991411352) (lf 3490133) (lf 89464347826477860678582308)) (node (lf 31339772813353) (lf 23757373539) (lf 138548935098396) (lf 31339772813353))) (node (node (lf 82209907429028706310520840) (lf 44535120453701) (lf 8389615675) (lf 82209907429028706310520840)) (node (lf 86441664369572614550798350) (lf 121510599237781) (lf 3326247) (lf 86441664369572614550798350)) (node (lf 7315234853) (lf 68725987057749) (lf 3228003) (lf 7315234853)) (node (lf 4228358203) (lf 8121032807) (lf 1884262) (lf 4228358203))) (node (node (lf 99516339658901) (lf 14631420108) (lf 137455464202430) (lf 99516339658901)) (node (lf 88521357631641) (lf 1777753) (lf 3473719) (lf 88521357631641)) (node (lf 3288670225) (lf 9298154428528259072156) (lf 3473785) (lf 3288670225)) (node (lf 106115557138589) (lf 16913375436) (lf 117660629778496) (lf 106115557138589))) (node (node (lf 84023517438318590189256710) (lf 7449731143) (lf 3227907) (lf 84023517438318590189256710)) (node (lf 29140078370853) (lf 136903762043093) (lf 3342661) (lf 29140078370853)) (node (lf 93091568025198314593222676) (lf 122610245099679) (lf 1245208) (lf 93091568025198314593222676)) (node (lf 12953575583) (lf 2056439) (lf 12953575583) (lf 12953575583)))) (node (node (node (lf 79791760533807327459983364) (lf 47834058006599) (lf 2023607) (lf 79791760533807327459983364)) (node (lf 10604478619) (lf 6107603027) (lf 3522841) (lf 10604478619)) (node (lf 128104984289417) (lf 6241869851) (lf 3490135) (lf 128104984289417)) (node (lf 35737953558553) (lf 1933508) (lf 105563719991326) (lf 35737953558553))) (node (node (lf 3422740499) (lf 99135754527527676485877768) (lf 16980599003) (lf 3422740499)) (node (lf 8191075032088930599054) (lf 52232641372183) (lf 3244331) (lf 8191075032088930599054)) (node (lf 7449468967) (lf 68725718556701) (lf 3457383) (lf 7449468967)) (node (lf 8254906427) (lf 66527500754985) (lf 105565196386356) (lf 8254906427))) (node (node (lf 1237015) (lf 7315497029) (lf 1024121) (lf 1237015)) (node (lf 106113677910169) (lf 48934106603545) (lf 3178813) (lf 106113677910169)) (node (lf 3959857203) (lf 53332690001951) (lf 3187075) (lf 3959857203)) (node (lf 105565801316508) (lf 16040911055) (lf 126457259802696) (lf 105565801316508))) (node (node (lf 117658348617879) (lf 14966989007) (lf 3326211) (lf 117658348617879)) (node (lf 30239724216359) (lf 123709622509721) (lf 3342663) (lf 30239724216359)) (node (lf 12617949332) (lf 8265145767599913156766) (lf 109961363914776) (lf 12617949332)) (node (lf 35738356260897) (lf 8389599349) (lf 35738356260897) (lf 35738356260897))))))
set_option maxRecDepth 65536 in
private def p1069536 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17b611182e10581 0x17be113835d0581 0xb0a2f8c29d0589 0x5ca161c2c907d2) (w 0xb260ae8407009a 0x146a1f4c1d702f5 0x15b426945f38ada 0x15a62b5856889a7)) (q (w 0xfee1fc83fb08a9 0x125a055c0ab013d 0x5740c445f58be6 0x10f422645f780e2) (w 0xa7416d82b28bf3 0x17f620e82d08bf7 0x104416d8071058d 0xfe416a45ff853a))) (q (q (w 0x38404c42cf859e 0xc5418985dc85ab 0x17a418885e08bbb 0x10f422845dd8bba) (w 0x17a602d82ba8bc3 0x146e28d856d0a21 0x180607980df0b45 0xfd2301c1d90bc1)) (q (w 0xe3a1fac4850a9a 0x152c28e448586e6 0x7e40c9451d8a7e 0x15ac289454d883e) (w 0x15fc1e585848a27 0x181e0cd81748c0b 0x172a298c5330a61 0xc442ec46098a9a)))) (q (q (q (w 0xc442d145d58baa 0x10f4227460b8b42 0x2f606b80bc889f 0x181a06bc4130855) (w 0xf9c0b7460782ba 0x14b4286416f82ee 0x5de096824f0986 0x10b21f3c4170859)) (q (w 0x7dc106460d8832 0x1204262460f81be 0x15ac2a944c5825a 0x107c0c94611899a) (w 0x18560fb80c28c27 0xaea30bc1dd08a1 0x15ac266461986a6 0x145c29984ce899b))) (q (q (w 0x10a22b5c2b502ea 0x14cc28b461b8826 0x170c07985be8a2f 0x14f62b6853c8c3b) (w 0x6522b6c43f0655 0x130c096461f883e 0x1886209842c8987 0x188e07083730725)) (q (w 0x1852312c34f0c2d 0x166230ac0e506e6 0x65203dc5b300f6 0x83a313c5ab0846) (w 0x24a314c0e703b6 0x8641ce40238046 0x18b621e84548c57 0x12fc317c54f08ed))))) (q (q (q (q (w 0x18bc28446318006 0x61a317c24f0006 0x120423f463382ba 0x1206299851e88ff) (w 0x13c410b451f89b2 0x93c282863588e6 0xce402882b28c6f 0x10442fb4639880e)) (q (w 0x18ee28f818a8bef 0x127a281c5330a05 0x1242c6449f8906 0x11e423b80028c7b) (w 0x11e624184b888ef 0x5d225cc48309b5 0x136e026819902ba 0x4b2241c48309a1))) (q (q (w 0x12fc09644d18c62 0x1426284824e897f 0x5d22a4c54b0a91 0x1402318c407009a) (w 0x13431e45018a96 0x18fe28984988c7b 0x11ce23984710005 0x11c6001863508e1)) (q (w 0x22231ac63b058d 0x126a31fc2b30c7e 0x115a24dc4eb0aaa 0xfac0c244eb887a) (w 0xae20c2c1e3031a 0x11bc2df418d8432 0xfae18684288433 0xe322aac4110c69)))) (q (q (q (w 0xf2c218463584fa 0x1fa321c30f0c83 0x10640f9842d05fa 0xb1c1f783a88c8b) (w 0xf9e17e83e68c8f 0xaca148c291047d 0x19140c84649867e 0x192e183842c8c8b)) (q (w 0x193620a83c70765 0xb32322c6450329 0x1162327c2a906ce 0x108e21181f506da) (w 0x19462f8851b0565 0x1162329c3c70855 0x18242cf465586e6 0x194e20a86528c13))) (q (q (w 0x1732322c4190c89 0xfbc1d646578796 0x196e187842c8cb3 0xb6c2fd851b058d) (w 0x146e14e840d0446 0x16ba32ec3130859 0xa541ca465f8796 0x19860ec8178852b)) (q (w 0x189a29fc54b0a7d 0xc4c310407d80fa 0x189e1e384308a97 0xb0c331c5f30aa1) (w 0x199e0fa81908ccb 0x3cc1044669883e 0x19b6079820c8cd7 0x176a23fc47f0005)))))) (q (q (q (q (q (w 0xdb42fe466f88be 0x13b627784ec8bfb 0x1922338c1f50c25 0xffe1ff82dd053a) (w 0x183203ec18100f9 0x152c2dc460d8626 0x19a42d581a30ce7 0x19142d546758b5a)) (q (w 0x15dc0da81a10b72 0x16aa0d0c5ad0cea 0x6742dc85770c1a 0x6860d081b30362) (w 0x17220d8c34b0575 0xa7432842bb88be 0x63e0f9818e8c8b 0x171a251c4ef0945))) (q (q (w 0x16122e3c579036a 0x16162e381ad0356 0x11722e3c0790a99 0xba22dc45b07ee) (w 0x15c1f442898512 0xb260cc82c888bb 0x136a303c4030c0d 0x10342f644db880e)) (q (w 0x17be20685ee8bdb 0xa202c4050c91 0x11d4001447d88fa 0xe23d800288eb) (w 0x4b2020c4910081 0x12f4096447b8976 0x4b6260812c8923 0x59a0a1c4c70285)))) (q (q (q (w 0x13740e041678992 0x12ee282824e8383 0x93a25ec507049d 0x143412744c18a16) (w 0x93e287824e898f 0xe5a264c537072d 0x14e41cb44dd8a76 0xe5e29a83968a0b)) (q (w 0x10ea283c5630875 0x159421d450b8ace 0x10ee2ae843a8a1b 0x10224ec5330939) (w 0x13bc24740418a66 0x50e2778142891f 0x13920e0c4ef0381 0x157c25844e58abe))) (q (q (w 0x13be2af84f88963 0x12ea23dc55f08f5 0x157c1cb44bb8abe 0x10ee2af843a872f) (w 0x124223ac56108e9 0x158425e44918ac2 0x12ae2a784aa897b 0x13ea25ac54f0969)) (q (w 0x153c26444f98a9e 0x13ce2a284f28993 0x4b2001c5450005 0x1514260412d8a8a) (w 0x13d629684f48983 0x11f227dc52d09f9 0x14b4263447d8a5a 0x12be27484ae898f))))) (q (q (q (q (w 0x12da250c4e90941 0x13a424444b789d2 0x7a403881888913 0x13a625c818883d3) (w 0x116227ec61102e5 0x11da0fdc43d03f6 0xb1416182a3044a 0x102416e85f08547)) (q (w 0xa8414f862e8a1f 0x40408384d08543 0x14b621e8458820f 0x45a0b2c1650311) (w 0x10742964533821e 0x7d40fb859c8a6b 0xdf40fb85348a6f 0x9b6136845086fb))) (q (q (w 0x622081c1030315 0x11f4256453580c6 0x14ee0fc852c8a73 0x2322a2c3f10759) (w 0x165a2a7c01b0096 0x5ea2aec1d903ae 0x127c2ad417b83b2 0x158600e823e8abf)) (q (w 0x130a2b1c5030ab1 0xac20a3c147029a 0x12e42a0414d853e 0x162c0eb8178853f) (w 0x15961f0862c8a83 0x61a136c26d089d 0x79e20781e70212 0x19121bac3750599)))) (q (q (q (w 0xc0c216444f8802 0x125403a4567882e 0xa4c1c940758006 0x184615583fc8b2f) (w 0x143a01dc03b0419 0xd64296420d80e2 0x192632c85ec8c8b 0x1782328c28707c1)) (q (w 0x11fa1a9c1db06a6 0xa8c32cc06100ce 0xeb2151c509049e 0x104c296451d8a3a) (w 0x636182818c8ceb 0xc162f9853d0c8d 0xc8618d83210565 0x1542323c069058d))) (q (q (w 0x3cc1c7467789a6 0x19ee02380888cf3 0x67e0cf80d10111 0x17a233ec3b50855) (w 0xdac31a45e98612 0x19fe07980948c6b 0x114a340c05102e5 0x37c04a445383b6)) (q (w 0x25e01280968d07 0x1482342c43d0c49 0xd3c2f044e989d2 0x1a261e684308d0f) (w 0xb4233fc3130cfd 0x8a17bc41705ee 0xc34216402381ba 0x1a2e20b842e81bb))))))) (q (q (q (q (q (q (w 0x121206dc0db071d 0xf8422a40e181c2 0x16430c44858826 0x1a360e981728c33) (w 0x5ca347c1db0bc1 0xdcc1c8469182ba 0x100416e84268d27 0x15b61b3856c8d2b)) (q (w 0x108a214c3cd0851 0xd2c2fc4423887a 0x1a6602d817c8d2f 0x134234dc0250131) (w 0x79c0c581e5007a 0x14c23f41e7830e 0xaa42b644d1808a 0x100c213456d868a))) (q (q (w 0x31c33d469d835e 0x10741548374818f 0x94185809a86eb 0x1cc08180fa8137) (w 0x130c25f847d0956 0x62c00a82c68207 0x156c2a884b90be6 0x9c4115401580e6)) (q (w 0x2242af84268957 0x10741b6852c8abf 0x1a7e1e680d68cf7 0x372350c0df0411) (w 0xd6422d46a3882a 0xc3431046a587b2 0xec414182308d4f 0xec618684308507)))) (q (q (q (w 0xb74354c19b084d 0x1ab60ed82088d57 0xe52357c2d70c41 0x3cc33c827f84fe) (w 0x18a60a286288d63 0x16c217bc2a505ed 0x102434a405b80b6 0x7a620881e88d2b)) (q (w 0x191a136c43d04d9 0x10742b246478822 0x113e204844e8acb 0x52182c40d0609) (w 0x6cc2d340158822 0x113e16e844e8367 0x1ace1978335049d 0x100c34e81af09f9))) (q (q (w 0x1a761a7859089fb 0x17c229dc41f0a75 0x48a2fac0890bea 0x6e40c346b5879a) (w 0x88c1d441b7836e 0x694034808a8373 0x174c2e385a48d6f 0x14ac1b246b98b0e)) (q (w 0x88c16344bd897a 0xcc4158452b881a 0x4fc1ee46bb849e 0x11cc24980548d7b) (w 0x4be09780fc80ab 0x124e28786630d29 0x195213fc27f071d 0x4403b450f83ee))))) (q (q (q (q (w 0x193a008c189030e 0x8aa03bc421045a 0x169a327c47f09fe 0x8409041a7834e) (w 0x121e23984868243 0x18b229cc53901f5 0x1a42fa46558826 0x102c35446638822)) (q (w 0x16162c285a68d53 0xe5607982ff0729 0x137235fc2df0be1 0x1b06111822509a2) (w 0x32606480650be9 0x142202ac03d00a9 0x1a022fac35d06b6 0x19ba340c407039a))) (q (q (w 0x84c31746c388d6 0x66403481888d8b 0x8aa363c15d0822 0x142227cc50909f2) (w 0x41431946c98992 0x1b3624f808a8d97 0x1b3e0d181050235 0x169a063c49d018d)) (q (w 0xc3c11846d18342 0x15c0f0423185fa 0x192202bc17902fa 0x121c00f41798446) (w 0x14f42a2818683c3 0x16404a41878972 0x121e0e1817285fb 0xe322a2c563047d)))) (q (q (q (w 0x10c0be438d852e 0x2760de809c8ac7 0x12520dec34f08a5 0x1a6a008c0110006) (w 0x39c17e44538602 0x64033808a85fb 0xb0400980548033 0xb7414e84090926)) (q (w 0x125634a85510be6 0xac229dc3730a75 0xc6c0a6464988e2 0x53627b824f042e) (w 0x1a6e27b82170d75 0xd0235dc31d07e9 0x18b2260c4c10a4e 0x9341a046d38836))) (q (q (w 0x63e0c785a48dab 0x1b5e2c786710b21 0x167a30bc43d0c2d 0x1b662ec85cb0a76) (w 0xe4422d82970511 0xa2607283730c2a 0x46408e8139021d 0x157c32c86b28c2b)) (q (w 0xacc204838506ba 0x144c14e82dd0802 0x59a2afc6950aa6 0x18541fa80fd0252) (w 0xa8c25984ad063a 0x11f426e801d043e 0x1a432c847108ea 0x17cc160806700c2)))))) (q (q (q (q (q (w 0x49c08746db84ba 0x185409780fd0236 0x124c02f86088dbb 0x4cc0f882048dbf) (w 0x4bc07e8129024e 0x1a423586de83e3 0x6d436fc49300ca 0x1b8e0ec820e8dc3)) (q (w 0x153c08e80c5028a 0x11c4372c007001e 0x156c23c849f0446 0xb04249806700c2) (w 0x9742a885f30812 0xb7420082b3056a 0x1a542a98513053a 0x1b9436d46e7836a))) (q (q (w 0x11e424f81690dce 0x154420484930ab6 0xb7420082b3056a 0x1a542a98513053a) (w 0x88c23846e5836a 0xb0403380610db6 0x82a36dc25d0be6 0x7f436b853703ae)) (q (w 0x63e0c785d283af 0x75a373c4b70c29 0x3140a2818f07fe 0x1c007854f023a) (w 0xacc15a86e50db6 0x11e424f81690802 0x17c2a985130ab6 0xb74249806500d2)))) (q (q (q (w 0x1a542a8829d0812 0xfa436b46e5836a 0x7f437280430092 0x124c02f80690dc2) (w 0x9cc12743e9836a 0x18432c84710ac2 0x80c3044561857e 0x153c032806900be)) (q (w 0x1c23c800f023a 0x64159825d0ac2 0xfa4190855b093e 0xa7415a85590a06) (w 0x6d434a85530a26 0x75a101c40105ba 0x11e408e8145018a 0x63a0ebc6950ab6))) (q (q (w 0x80c0eb84050dc6 0x153c08e80c5028a 0x1942b08007001e 0x140c23c805f00d2) (w 0x641f483210ab2 0xad412e855b093e 0xa7416e84010566 0x6d434a85530a26)) (q (w 0x7400d863683af 0x75c163808b04ea 0xacc15a832104ba 0xb7414e84090802) (w 0x154c289855b093e 0x6d434a85510be6 0x185c2ed41b587d2 0x14341fa41d78b22))))) (q (q (q (q (w 0x12cc25686dc8407 0x6d21f4c47508fa 0x4bc08c41b58ac6 0x193c25681050d9e) (w 0x180c2e9440588fa 0x464097811a8a1b 0x1826109824e8ac7 0x185e003823908e1)) (q (w 0x9d400382390c6d 0x232370c2c70116 0x127c2af8385000e 0xa7415a82b30ab6) (w 0xb7434a85530a26 0xc8437043858802 0xacc15a825d0d7e 0x6d42d3455f853a))) (q (q (w 0x15362a6859a836b 0x166c2e4853b0b85 0xccc15146e58b7a 0x75409684e28dd3) (w 0x111c0b7412d8262 0x6d42c286de89c7 0xda36fc4250106 0x130c0a4811b027a)) (q (w 0x35418e83f502be 0x3dc37483410052 0x8dc10f85050c2a 0x185c238808d0446) (w 0x123c23c849f0db6 0x7f403280690ab6 0x129432c852908fa 0x11cc24584750966)))) (q (q (q (w 0x17cc20482c100c2 0x97424980670aa2 0xb7420082b3056a 0x1a542a98513053a) (w 0x11c410f82a28053 0xad412e80290662 0x154c28984010566 0xb04249806700c2)) (q (w 0x17cc14e840905ba 0x16f2014c6950aa2 0x17c014804d0a9a 0xa6249806500d2) (w 0x5bc0af80a90259 0xde0fe85a90c62 0x170c2e081f30511 0x124c02f85bd0b36))) (q (q (w 0x4e401b84e3065a 0x8540078119023a 0x6c2a782b3056a 0x19436f80290096) (w 0xa74200849300d2 0x120c23c849f05ba 0x1a542a985130ab6 0x109404181b50b0a)) (q (w 0x17cc2b086e08053 0xad412e83210032 0x1024200829d0566 0x144c2ad849f05ba) (w 0x156428185510aa6 0x20c0da85850d2a 0x16fa00cc029084a 0x640da804d08d6)))))))) (q (q (q (q (q (q (q (w 0xc6414b802a806f 0xe44059838f07aa 0x3b41a781bd03b6 0xd64021863d0576) (w 0x20c01482ad057a 0x1342e18037084a 0x16a200cc1b50032 0xea430a402b836a)) (q (w 0x5dc248827b0966 0x4c408c811d0272 0x18c40b783f102be 0x3c15f811d0056) (w 0xc8435b808b04ba 0x12c00d82b3056a 0x100401480190002 0x127c16e829d0812))) (q (q (w 0x144c2ad848308f2 0x1a542a8853d0aa6 0x109404181b50b0a 0x156c23c86da8003) (w 0xad424985510812 0xa7416e84010566 0x6634a85530a26 0xacc00c83870a9d)) (q (w 0x144c2ad849f0802 0x1a5414e82dd0aa6 0xe2412c84708033 0x88c11386b30562) (w 0x11f425984ad0dba 0x214043865908ea 0x11e420080190096 0x14c42a985130ab6)))) (q (q (q (w 0x19c03080690ab2 0x102416e82c10926 0x1a542a885f3053a 0x185c1c3808c8033) (w 0x13415982b5066a 0xb0403080670032 0xa7420484010926 0x144c2ad849f05ba)) (q (w 0x1a542a885f30aa6 0x7dc06c86ac8033 0x6c23085c88037 0xe1431e846d0b7e) (w 0x161400c835f0b36 0x40da84250106 0x6c02683848037 0x6d42c280010032))) (q (q (w 0x62d384250106 0x16042b986850b0d 0x14ec2d040198af2 0x171c2d1401b8b9a) (w 0x187c2c740298b9e 0xae02f843d0c4a 0xde2ea80e10b3d 0x15d4025c1f70511)) (q (w 0x1604338857b041a 0xe8c1fa40678afe 0x12a425a86dc810b 0x158a043c4bb0a12) (w 0x1b72054c3f50306 0xe5c26e84a9096e 0x5c16a85888167 0xe942f0856303ba))))) (q (q (q (q (w 0x18dc18e833307ea 0x12bc196829d044e 0xc4412e821709ee 0x4ac299401b8036) (w 0x54c067843b03e2 0x93400f83f50056 0x6c11586dd0a0a 0x13d401f805f053a)) (q (w 0x1b403586b90dca 0x12c4272801308e2 0x122425784f109de 0xa412e821709ee) (w 0x974238806d00d6 0xc74043401b8026 0xfa401f80b307ea 0x12b418e80a8803f))) (q (q (w 0x11f4127802989ba 0x88c00f806d08fe 0x16b400d821f0472 0x6e009825d053a) (w 0x4641d286e709b9 0xfd427d85048057 0xfe126831d0456 0x3c08e81550b59)) (q (w 0x124c200801b000e 0xb042ad847909da 0xb7434a85510be6 0x46200dc29d0812) (w 0x88c0828471001e 0x87c31740878c2e 0xc4401140a9842a 0x1104231866e8047)))) (q (q (q (w 0x144c15982b50036 0xb7434a84010aa6 0x6e0008577053a 0x2a423f847d0051) (w 0x21c30b829d042a 0xa612e801300da 0x16f2059c6710a19 0x17c05980cf8ce2)) (q (w 0x183c2d240b3865a 0x17aa06ac0f30dc6 0x35606a80d98c06 0x166c18883730cf1) (w 0x51406a85c30b82 0x185c238800f023a 0x2cc106806d0052 0xcb42ad84790802))) (q (q (w 0x17cc160801304ba 0x102416e86950aa2 0x1b5a059c493053a 0x33c070c1fd08ba) (w 0x166c02585c0819f 0xa4025c5410b86 0x17c20080cf041a 0xb04196855b08f2)) (q (w 0xb7434a85510be6 0xffc249829d0812 0x42bb801b0166 0x154c28982b3056a) (w 0xa7416e86950802 0x89c08081768037 0x4060dd83f48167 0x87c11c8029003d)))))) (q (q (q (q (q (w 0x17cc14e85ed042a 0x16fa00fc01304ba 0xcdc196846d03ae 0x7d40c940298672) (w 0x39c077856e825b 0x5141c3820f006a 0x241388279023a 0x185c23884f9001e)) (q (w 0x1574070806d010e 0x156c247847900be 0x17cc160801304ba 0x102416e86950aa2) (w 0xcdc1978493053a 0x1a3c2c640098672 0x7c2bb80090b92 0x124c00084010052))) (q (q (w 0x17cc160855b08f2 0x102416e86950aa2 0xce419b832d053a 0x144c15982b50036) (w 0xa7420086950aa6 0xcfc06c400985ba 0x6e22e8593065a 0x6c227805f0ce1)) (q (w 0x170c2c085d90b9e 0x6cc0d184690002 0x18ba004c0090342 0x6e0278333067a) (w 0x7e002800b0239 0x12fa014c61f0b95 0x72c0b740358292 0x4c40b7408781ee)))) (q (q (q (w 0x1b041fa40d981ee 0x39e00683e881c3 0x12542c68629003d 0x88c07382b10036) (w 0xc4400b85c1043e 0x17c20080950122 0x154c289855b08f2 0x15442f982c10026)) (q (w 0xa7420482dd0d2a 0x124c01e80430af2 0x4f6111861481df 0xe40f041498472) (w 0x54e19981d48073 0xc4400b813d0bc5 0x161c07980950122 0x12d430a413d8bd6))) (q (q (w 0x2ce08c84bf0166 0x52c08d813f07c9 0xf4c0af84c3027f 0x141418e833107ea) (w 0x11c411180a9046e 0x102420080f70c2e 0x156c23c8551053a 0x6b434a85570a92)) (q (w 0x11fc2a1847d04ba 0x5dc0a4847082ef 0x156c23c84750966 0x144c15982b504ba) (w 0xb0400984010aa6 0xb7434a85510be6 0x6b4249829d0812 0x63c23585da82ef))))) (q (q (q (q (w 0x5cc0e184470bc2 0x17c0d6816100d6 0x137c0a9406b865a 0x4e4100847b0166) (w 0x4740af844701b2 0x1c0ba816f0232 0x4c12e817701f2 0x15442f982c100d6)) (q (w 0x144c15982b50812 0x120c14e82dd0aa6 0x124c34a855b08f2 0x85a003c401035a) (w 0x149c25d84f3043e 0x1ae12e83410a46 0x2ce10f82230d91 0x87c05984c70405))) (q (q (w 0x1e003800881b3 0x9041ee811507c9 0x142c131825b0256 0xfd4221831d0682) (w 0xa7410f82230d82 0xabc2a3852900a2 0x89c282411582d6 0xcec221869b07ea)) (q (w 0x76c2e54153853a 0x194427541778b1e 0x11440bb841f08b2 0x50c0f1818f887a) (w 0x46c1f281e10066 0x12fa019c4790296 0x63c01981e30382 0xc4404a403388ee)))) (q (q (q (w 0x161c36185e301e6 0xe9401941438bd6 0xfc1fa83a10746 0x11341e8831d063e) (w 0x16b2019c32d087a 0x107c275803f83ea 0x63e01f818e8327 0xd04124864f0742)) (q (w 0x10f422881770066 0x5b408a81530286 0x102420080f702d6 0x14402182dd053a) (w 0x154c28985510ab6 0x155c2a485590a06 0x11423e81ad0d2a 0xcb4268852900a6))) (q (q (w 0x5440a584be8067 0x6d613183d28367 0x43c35e812707ca 0x1422087c1b3022e) (w 0x5c20dec33b0662 0x43c0af81c18202 0x1b0430a823b037a 0x11dc14e821f0446)) (q (w 0x12cc26885470a86 0x43e022805308ea 0x5dc0ebc03f0c25 0x7760a1843d08a2) (w 0x77201ac14f0069 0x43c196805108be 0x120c2ab85490066 0x1a542a8855b08f2))))))) (q (q (q (q (q (q (w 0x10c2008409035a 0xce009805f08d6 0x10e41e9813f097d 0x84c28483f5086a) (w 0x87c11c82370d82 0x43e0b580f7053a 0x6cc25f83db07c9 0x11440c98176827f)) (q (w 0x1a742ec414f887a 0x173c1a7858e82d7 0x53e0a7819303bb 0x10f4228818f02ed) (w 0x77401f8206831f 0xe7c0c7816b0896 0x53c1ec83e5028a 0x193c1d0845f0286))) (q (q (w 0x11c4124825904be 0x11e402f8043021e 0x11dc2ab85490ab6 0x13442a18053008a) (w 0xcc15882110026 0x10242a885f30582 0x1a542a985130926 0xb74200829d035a)) (q (w 0x7020b5c05108d6 0x6cc0f0815f0056 0x53c1ec83e502ae 0x96412f845f0286) (w 0x10c0b5814908e2 0x156c241847900be 0x12cc23b85570a92 0x114029801308ea)))) (q (q (q (w 0x17cc16080330562 0x144c24984090aa2 0xa740d686950aa6 0x14423582dd0802) (w 0x4e40f081188057 0xce23b84bf006a 0xae00380010055 0x28c00d8279016d)) (q (w 0x8e40734035814e 0x2141f240a38446 0x92c12c864f0a16 0x117c05184710492) (w 0x59c0f780350562 0x4bc0948127026e 0x11f427384ad01fa 0x15403a847f08ee))) (q (q (w 0x11e401e84010016 0x154c289855b0946 0xb0400985570a92 0xb7434a85510be6) (w 0xd6249829d0812 0x19a02ac3e30481 0x1400f8055019e 0x156c23c805f092a)) (q (w 0x15442f985590a06 0xcb424982dd0d2a 0x3ba02ac5ad055e 0x19e33085c30c3a) (w 0x11d42bb84b3027a 0x16b402a804f067e 0x11e401e805f0086 0x17cc16080130ab6))))) (q (q (q (q (w 0x102416e86950aa2 0xd601a8493053a 0x50c01480670aed 0xac4051804300be) (w 0x10042a98513006a 0xb042ad84790026 0xb7434a85510be6 0x124c01e829d0812)) (q (w 0xac003800108be 0x6842da400788d6 0x92436a4007800e 0xa601c811a8027) (w 0xae0838033022d 0x97405485050d75 0x57416e82b3056a 0x88c2008409053a))) (q (q (w 0x18cc08982408067 0x45c07f84be806b 0xad412e84708073 0x4140f3403d8566) (w 0x924009864880ab 0x142a03ac64f00cf 0x28e18e80858376 0x6f408a817101c2)) (q (w 0x140c2ad848305ba 0x5742ab85490ab2 0xa740d186950aa2 0x29e10f84010812) (w 0x3fc09881bb097d 0x46408e817107ea 0xac411c810f0a0a 0xb741118033014e)))) (q (q (q (w 0x144c2ad848308f2 0x5742ab85490aa6 0xa740d186950aa2 0x11f423b84010812) (w 0xf2053c47f0a86 0xdc2be40b78802 0xdcc30540378bb2 0x24e07980930722)) (q (w 0x4fc14585770b6a 0x15cc07686ac819f 0x164a049c0930b0e 0xa2c04985eb0d1e) (w 0x6fc1fa83a307ca 0x5743678017019e 0x68c36581e301ee 0x76c10540938812))) (q (q (w 0x168c2f5859301be 0x514067c5770cda 0x78c01b81b50126 0x54c009864f0d96) (w 0x152423c84b9065a 0x10242a8815d0aae 0x14a423e84770802 0x10c235847f0a86)) (q (w 0x144c05380b700a2 0x68c34a855b0aa6 0x3dc14e82dd0002 0x176c1a780368127) (w 0x51406785d90b22 0x4fc095802d0052 0x11dc25380d3091a 0x504081403783c6)))))) (q (q (q (q (q (w 0x11241f684370756 0x193c08286cb006e 0x92412c825f04c2 0x5b404982b108e2) (w 0x12e4038805f01ee 0x14f42b4848f08f2 0x15440ae85570a92 0x14423584010812)) (q (w 0x154c28980a7016e 0x1cc0d186950ab6 0xa7416e800100da 0x6dc0d98116806f) (w 0x24c08280748127 0x1d623f852908ee 0x7441fa802b0a09 0x57403a84450392))) (q (q (w 0x14401b817108fa 0x416e80a7016e 0x11e425c807300da 0x154c289855b0906) (w 0x68c34a855102ba 0xae2008409053a 0xde02980f90c0d 0x72c0e281470071)) (q (w 0x18ca01cc15d02e2 0x6fc01a40758226 0xc741a0850b04b6 0xd60288529055e) (w 0x3fc319813b0235 0x84c12784390206 0x3dc01a82b10472 0xd610f815d053a)))) (q (q (q (w 0xac409882390239 0x5c40dd80a303aa 0x1440ae829d006a 0x10d430482b0806b) (w 0x1b041fa8035037a 0x87c270829d02ba 0x11fc2948066806b 0x120c01b802a80cf)) (q (w 0xae0d186950ab6 0x6c158823707c9 0x4bc093813707ba 0xb7414e840101fa) (w 0x155c2a485530a26 0x11fc2a381a30d2a 0x1b423e821f095a 0xac2049c22300e6))) (q (q (w 0x28e08e82390036 0x84c1fa8439049d 0x6c25f82b102c6 0x141423f84770296) (w 0x24c051822308fa 0xac0048495043e 0x154c28985f30582 0x1b4039855b08f2)) (q (w 0x68c24986950aa2 0xa7416e8001000e 0x28c0a884010812 0x156c23c84010126) (w 0x2424a85530a26 0x1b400080730056 0x17cc160821f0926 0x1c0d186950aa2))))) (q (q (q (q (w 0x24e14e840905ba 0x92413b83d307c9 0x45c082864f0956 0x11fc2a184ff01fa) (w 0x1cc036847d095a 0x31404885768147 0xac423882590052 0xb400d8105002e)) (q (w 0x17c200864f080a 0x156c247847900e2 0x17cc16085530a26 0x102416e86950aa2) (w 0x123424a8043053a 0x124c039806d08ee 0x9dc1f2401b8346 0x4dc09a801b04e2))) (q (q (w 0x17cc16080a3024e 0x11e42ab8549053a 0x124c34a85510ab6 0x6e20482dd0346) (w 0x1414126850b07e9 0x45c08281830c9e 0x100405181290036 0x155c2a4855b08f2)) (q (w 0x1a542a885f30582 0x11fc14e840905ba 0x124c039806d08fa 0x106c287401b8346) (w 0x3542e1859b0b8a 0xcb423585ad0aee 0x11c41fa82b10866 0x4140c182490a0a)))) (q (q (q (w 0x55c0f08563080a 0x1c4200801b028a 0x154c289855b08f2 0x17cc160802b0012) (w 0x102416e86950aa2 0x1b423e84ad053a 0x68c24980730002 0x6e22f8093000e)) (q (w 0x17642e1817b0bd5 0x11e40aa801e8053 0xac004801b0ab6 0x10242a885f30582) (w 0x1c0d186950926 0x166a016c2dd053a 0xa430080d50d26 0x400c802d0b5a))) (q (q (w 0x514027804300e2 0xcb42ad8479003e 0x2400d800d0562 0x15442f982c10056) (w 0x154c28984930812 0xa7400381a30d2a 0x131200cc2dd0802 0x93c1fa843702a2)) (q (w 0x640de83310992 0x87c120828b04b6 0xac400f85590a06 0x3fc2a98513001a) (w 0x1408c8183020a 0x6c005855b08f2 0x17cc160802b0012 0x1a542a8849305ba))))))))) (q (q (q (q (q (q (q (q (w 0x102414e80070346 0x12c2d640058802 0x1c402f800502aa 0x156c23c801f009e) (w 0x6c00682b1065a 0x17cc160802b0012 0x144c24984090aa2 0x1c0d186950aa6)) (q (w 0x1616e8401053a 0x58406c810102e5 0x1e14e80b30152 0x1a002c4690009) (w 0x8940544007844a 0x1bc26840098426 0x84c004824f058e 0xd8c1b08045053a))) (q (q (w 0x1c03782c68013 0x3e40b0863708fe 0x17cc14e816f02e6 0x7d4335400b849e) (w 0x176c2c385d30bd6 0xd8c00581c30bc2 0xeaa005c25d065a 0xfc40b0815f020e)) (q (w 0x5cc2e880f901ee 0x107c20d83d902de 0x1784296845b0386 0x361ac86d90a6e) (w 0x169420f80790259 0x342ed85870ba6 0xc84196853d0016 0x2e14e82b3056a)))) (q (q (q (w 0x3620f803f0a59 0x163c2f0834f0b9d 0x174a00cc00d02ee 0x6400dc5db0cd2) (w 0x11a41ac800b00a2 0x416e84090802 0x156c2418551000a 0x6b434a85530a26)) (q (w 0x1b4239400188d6 0xd040358523058e 0x1b4020400b84ba 0x9ec1d785048033) (w 0xcc12780ff07ea 0xf423f81030a0e 0x29400c800308fa 0x14f425c8559038e))) (q (q (w 0x542048551006e 0x9740ae81730642 0xb7420082b3056a 0x3dc2a98513053a) (w 0x1a542ad84830c0e 0x1b41634003835a 0x17d431b8477000e 0x974001800b06ba)) (q (w 0x144c15982b50642 0x120c01b85f30aa6 0x100420485510ab6 0xb7434a815d002a) (w 0x8fa001c1ad053a 0x9cc03381e500ea 0x14bc1b2850b04ea 0x15426e83f50646))))) (q (q (q (q (w 0x12e40f4803901ee 0x140c2a9851308f2 0x100420485510ab2 0x11dc23e84d100a2) (w 0x57400a8003008a 0x120c01b829d05ba 0x1e0d686950ab6 0x62c005c1050c9d)) (q (w 0x1c41b18009058e 0x26022815d053a 0x13741fa81bf0a15 0x57429e8633075e) (w 0x5c404283f4803f 0x7c082811309ba 0x9cc13d8067047e 0x14bc0ae836504ea))) (q (q (w 0xe841e7839c803f 0x5341fa82350a0a 0x7c126824b0646 0x11423e84d100a2) (w 0xa740ae80090422 0xd400540098be6 0x7c03882c70316 0x1440ae85f3053a)) (q (w 0x4c022847709a2 0x1c00482b10636 0x144c23c84b9084a 0x15442ac85030aa6) (w 0x14a402884010812 0xdc002800309a2 0x57400a855b0906 0x6b414e82dd0d2a)))) (q (q (q (w 0x622f84690002 0x16b2001c4690b69 0x1b40b240058cc2 0x2630185ac800f) (w 0x11ac002c0050b51 0x58c080400b8b76 0x2e22f800a803f 0x16aa000c1110002)) (q (w 0x66c00a40298cd2 0xae268801582ba 0x17da016c45f0b75 0xa2019c55b0972) (w 0x7dc35040358d56 0xde2c5859903b6 0x16d42c581db0d0d 0xd201cc5a900a2))) (q (q (w 0xe415985130aa6 0xa7423486610b52 0xb416e84090802 0xa7401540358b5a) (w 0xe94086402b85ba 0xf611282c68073 0x18f42b980510af1 0x12e1ec845a8083)) (q (w 0x166201ec0730079 0x11ac01a404f8a76 0x16ea02ac383006b 0xcb422f846b0012) (w 0x1542da4009806a 0x19e03f819480ab 0x62004c0090b51 0x3c23b8007013a)))))) (q (q (q (q (q (w 0x5740158175056a 0x100414e819b002a 0x12e42ac82dd0812 0x154c289855b0906) (w 0x1a42af40078942 0x1ae16e84090802 0x97429784d10569 0x1be18d84bd06ca)) (q (w 0x4c29480070a49 0x5418d840100de 0x154c289829d05ba 0x117c006801a800f) (w 0x3623583590b56 0xfd2009c3110719 0x11d428584b30072 0xad402980450056))) (q (q (w 0xb1c0f681eb04ba 0x1c42fb84c10316 0x102422f800706c6 0xe0401a831b0002) (w 0xa7400a819b00aa 0x144c2ad84b902ba 0x1aa42a885f30aa6 0x2420082dd001a)) (q (w 0x73c00c8538800f 0x5cc15a800f014a 0x144c00380510c0e 0x156c2a985590906) (w 0x1aa40cd801502ba 0x100414e8009001a 0x1e01a800105ba 0x2603481a50925)))) (q (q (q (w 0x16b2006c0290b59 0x242bb40198cd2 0x16aa004c007001a 0x1342bb401b8c3e) (w 0x2623580088057 0x1c42d680370b75 0x117c006819b0926 0x24005800700a2)) (q (w 0x3c09985388013 0x144c3038173056a 0x156c2a9806d0906 0x57435480150926) (w 0xa74004800d0336 0x1c00082dd0802 0x1aa000c46b0016 0x8543624007834a))) (q (q (w 0x90400b80908013 0x360be85a88017 0x191a007c2830765 0x12042af40158a3a) (w 0x135426c8513093a 0x260368008806b 0xe741cd826b07ad 0x8f41ad8008806f)) (q (w 0x88c2f685ef0a56 0x2614e8411007a 0x1b4a01cc6cd0a41 0x42dc403d87be) (w 0x1ae18b862080ab 0xd603480350d8d 0x17cc24e85170abd 0x22037c4cb099e))))) (q (q (q (q (w 0x144428a85f30a02 0x103420885d08013 0x17fc28f81e880eb 0x2161b980da80f3) (w 0x17c2049c2810909 0x8a42aa409d89d2 0x120c16440a38216 0x1afc04e81ff0a42)) (q (w 0x10440d4804d0cc6 0xe4a04ec06902ba 0xc5432040a58626 0x2a631d82c4814f) (w 0x1742039c0730145 0xc542d740a3878e 0x162a059c413085a 0xf1c2db40b783b6))) (q (q (w 0xd1c30840cf8856 0x1212069c5e1087a 0x17841aa8255064a 0x1974069843d04da) (w 0x18e4146800881a7 0xa7405b85b50052 0xaf41d080d30cba 0x104c05980cf055a)) (q (w 0xa1c29640098aee 0x16b205bc43d08ae 0xf1c06940098012 0xab406b8413057a) (w 0x33c0ec85a8819f 0x262d680090aee 0xd2067c1ab0b4d 0x22a01ac04d080e)))) (q (q (q (w 0x148426d849f0226 0x5742f8806f0152 0x134203829d00d2 0xe601c852a80df) (w 0xd40f1864500dd 0x1a7c00480cf0822 0x740328038806b 0x199c32b80a30b3a)) (q (w 0x10ac1e5806b0a1e 0x1340678035087a 0x1a7c14e82bd055a 0x16a2004c0090106) (w 0x104c00480358cc2 0x19f42d6869f0b4e 0x173c18785cc8013 0x26209800880d7))) (q (q (w 0x242dc405580aa 0x1be1e185a68013 0x962d780250249 0x1542bb83b500de) (w 0x942bb406f8012 0x1541e0806e804b 0xc9c15540558012 0x10f420d845107fa)) (q (w 0xaf415683b70b6e 0x7cc0c8406f8002 0x1be03780088117 0x17cc24e8517000d) (w 0xa416484cb099e 0x76c0ec863d0b52 0x2402a806f0386 0x260cd8690800f))))))) (q (q (q (q (q (q (w 0x13aa003c0070b59 0xf2c06b405587c2 0x28e237800680df 0x198a054c06f0b5d) (w 0x147c16240cf81a2 0x16ac064804e81a3 0x15dc2db809d081a 0xda4308404f800e)) (q (w 0xc4c306808503f6 0x21621e834f0826 0xd6424282550c21 0xab42da8085009e) (w 0x104c21e81fd057a 0x15204ec007034e 0x1b2c2d54055816e 0x88c16085210972))) (q (q (w 0x13c30680750b6e 0x104c14e805503c6 0x126c102404f8b6a 0x73400e80cd011a) (w 0x41a046c5950b06 0x15cc0e280f900c2 0xfc4340817302ea 0x14f404381b9075e)) (q (w 0x146c28c85110906 0x88c20684070bf6 0x21e0ef85e080c3 0x812030c0610119) (w 0x1b2c062858f039a 0x18342db80a500ea 0x146427684b900c2 0xa04043832d0bf6)))) (q (q (q (w 0x19d424283d903c6 0x55402783590c5a 0x7f404e85b5078a 0x10f400381a7080e) (w 0x214015404f8826 0x7f415e82ad0b6a 0x18b2015c04f000e 0x16241b986230126)) (q (w 0x88c2c7815d00f2 0x164c2ca83130c1a 0x13c028802b0082 0x69c329843d0826) (w 0x16a42d380a3000e 0x1642d8402b8152 0x13e17d80768083 0x4a028c4030d51))) (q (q (w 0x100c004401381e2 0x16620786ca8013 0xe2030c40d02f1 0xe64218403985ce) (w 0x113418383f90572 0x1d632583f70696 0x19a02cc19700b1 0x604006801b011e)) (q (w 0x5a4310819103f2 0x3601582bd0832 0x6e00e80690071 0x125c29684d30309) (w 0x1c067819f06b2 0x16dc08285b500d2 0x28c035401d8826 0x7432d85ae8073))))) (q (q (q (q (w 0x1814003819d0826 0x169c31080d70072 0x177200ec653001a 0x1c00e862108de) (w 0xa7400d85b6803b 0x6e00385ab033a 0xe62bb854b0b69 0x742d3801b0146)) (q (w 0x3634f8653001a 0x3200dc6050c35 0x1442006c5b90d5e 0xeb200ec519030e) (w 0xfc42aa406b853e 0x560348411002a 0x1262bb80490b15 0x1de2da82d90145))) (q (q (w 0x152c21e86250091 0x3603b800d0056 0x1dc209865d0035 0x3416d82df05ae) (w 0x362dc869f0b72 0x3416e846b000d 0x361db85de800f 0x6e1ea821b073d)) (q (w 0xdfa015c08b00cd 0x16e2024c25104a6 0x16e2033c6af05c6 0x12c182407788d2) (w 0x1e601285a68097 0x1fe2d5807f03ad 0xce0cd803300a1 0x1b1c0cc80c709b1)))) (q (q (q (w 0x1994028408580e2 0xa9c1fe408780e2 0x2dc024808b84ae 0x10f41c082bd0cea) (w 0x2142bb40498826 0xaf42cc858b00fe 0x2160cb85a680ff 0x7f402481e300fd)) (q (w 0x16a420980dd06a6 0x10f420983fc80ff 0x23e237857c811b 0x1da049c46f0b3d) (w 0x104c02a40498092 0x27623785ca80ab 0x1b1a051c6a700ed 0x27414d841101a2))) (q (q (w 0x1940f1835f011a 0x12404980a3011e 0x19603b806700fe 0x124032846f007d) (w 0x12623785ac807f 0x19c03f803f0431 0xf5412b403f80ee 0x104c05b85f900cb)) (q (w 0x19e0fb867506f2 0x2dc033835104ad 0x7dc33a83790826 0xfe03b803f0092) (w 0x15540c583ef00d5 0x1ae186868880cf 0x5600a83f300cd 0x180c31082b702fd)))))) (q (q (q (q (q (w 0xfc03b804903b2 0x1262a28426807f 0x1fe17482e50afd 0x236023815d09f9) (w 0x16d200ac0690029 0xda412b403f807e 0xf541a583090cf2 0x11c2c540698d2e)) (q (w 0x17a430c81de808f 0xc241a585e1054e 0x24e23585ac811f 0x5608282230029) (w 0x77a04ec3090d61 0x3a414083fb0bd2 0xdc4184827f0716 0x57402384fc8147))) (q (q (w 0x180c1a985a90812 0xf0400640478052 0x3420d808a801b 0x63403f8577008e) (w 0x1a41ea8065054e 0x10f434b85e10386 0x232006c03f0696 0xa42c582e9076e)) (q (w 0xf42bb85b70b52 0xdc41a986030386 0xd2c04e84090bc2 0x16e4049803f001a) (w 0x3403a803e801b 0xb9c2088014801b 0x1c00685b0802b 0xf600385b0801b)))) (q (q (q (w 0x25a01fc1210ae1 0xd6404340478616 0x1961ec83a708b6 0x1784051808f04ad) (w 0x1a634b83d50696 0x1fe11683c90765 0x21e15282f50599 0x22e07c82150ad5)) (q (w 0x23605c80ad013d 0x23e12982550531 0x25e1538345031a 0xe2c2dc8643011d) (w 0x23e1a2838f01c6 0xb3c12182450739 0x28e23585d6813b 0xe2c047800d013a))) (q (q (w 0xd141c780e50172 0x38c12982550532 0x2761a2838b071e 0x3404e856d0145) (w 0xd141c780e5011e 0x27600385b2811f 0x2960d7819b0af5 0x274027c04f0ac9)) (q (w 0x1c051409d84aa 0x28c04f856c8147 0x27414c80f501d6 0xe3c1c5825304aa) (w 0x27a04ec08f068a 0xa6204fc56d011e 0x94c12a809f01d6 0x27e1a2838b071e))))) (q (q (q (q (w 0x27c2f386270909 0x274003843f04aa 0x190c02785e68147 0x27400382550146) (w 0x27600685e4809f 0xa9c0d880ab0655 0x27c04e8345087e 0x13c0478345071e)) (q (w 0x342fe85e4811f 0x25c1c7832b011a 0xe2c047804f052e 0x23621f834508a2) (w 0x25c04682a90139 0xd141c5808f052e 0xdac2cb404f809e 0xf42d9408d85f6))) (q (q (w 0x18b203ec07d007b 0x9f4119408f883a 0x9a4132839e812f 0x13e1b3804e813b) (w 0x95c1a6809d0729 0x23a027c2ff009e 0x13c1b583930502 0xf2027c2ff01e6)) (q (w 0x56a01ec07507ce 0x8609181250042 0x8203ac4670b75 0xf1c01b4021879a) (w 0x1c02d408f8882 0x159c2d9817d00ae 0x1a403085b480af 0x1c32a85b106b2)))) (q (q (q (w 0xebc1ec84670b76 0x120405385af0446 0x16426b84d90a7e 0x16a42b385b3081a) (w 0xeec08285b900ae 0x15403a40578b5a 0x16e41d0805703c6 0x169a02ac5ad0aee)) (q (w 0x16e42bb80550042 0x104c06e807c8043 0x16b401085ab00ea 0x16c2010c5770b72) (w 0x23c2dd80070d46 0x159c2d980210b6e 0xff2010c5770b72 0x95a02ac43d054a))) (q (q (w 0x15e1c9838f04ce 0x16ba02dc41d00a9 0x1861da83bd0c56 0x42010c0930041) (w 0x460ae804500a6 0x2e147800b0aed 0x172022c4610b75 0x8cc01180130162)) (q (w 0x3041678285005e 0x4e17f836f0186 0x824057803b0179 0x37c04a805d0132) (w 0x5a415685770042 0x3041bd802e8047 0x2bc104402f817a 0x25402e8023005e)))))))) (q (q (q (q (q (q (w 0x16d423485b90606 0x5a41d081e30026 0x16cc010859901be 0x4e156857700f6) (w 0xee01086a10aed 0x10a2024c3bd0091 0xa3c02485b9082e 0x87411986350b6a)) (q (w 0x2bc01d80bb059e 0x114c2d783a10162 0x26400b82ad00ba 0xee010857701be) (w 0xba029c3e70b69 0x101c207803b03ee 0x842cc80df0b66 0x1742b8857700f6))) (q (q (w 0x16e2017c169055a 0xbc18182ff0006 0x11ea017c5770b66 0x3ec15084a9003e) (w 0x2c09982150426 0x140c1d2800902ea 0x15442ac80490906 0xef4213828f0ab6)) (q (w 0xbfc00b85b90b6a 0xbc34180910606 0x101c0ae840f0ae2 0x114c2d781090216) (w 0x166406f85b30b4e 0x262bb807b0042 0x240188159007d 0x18cc2d3810b0022)))) (q (q (q (w 0x842bb801300b2 0x47c3454009881e 0x16e418180990d6a 0x15dc06f819b010a) (w 0x47c217400b8042 0x16e420b83030132 0x114c2d783b9084e 0x1ad42dc40118aee)) (q (w 0x4409183b5084e 0x4e2b385768023 0x16e200fc3bf084d 0x442d3801f0026) (w 0x2c00484d30aa2 0x166406f840f080e 0x15dc03d85b30042 0xdec12382328013))) (q (q (w 0xfac17b809905a6 0xbe415280df082e 0xa1405080be8017 0x46165823304aa) (w 0x7e1bb837b04ad 0xb4400882470c55 0x16ec00d801f059e 0x162c021817303a6)) (q (w 0x37c17e80950132 0x15dc17c82a50042 0x156c24183a102ba 0x16e4030840f084e) (w 0x15dc01083a10016 0x2c2dc84030336 0x16cc03d80090b62 0x16641d080210aee))))) (q (q (q (q (w 0x104346858a8013 0xc24341400b8086 0x2c01084610b6a 0x184213855b0906) (w 0x57415685bb081e 0x11842da40118aee 0x166400680108037 0x7e1e685a68023)) (q (w 0x15da017c00d0b75 0x4600885b90d4e 0x100c018c6a70b71 0x66c018403b8aee) (w 0xec2bb80110063 0xc601885768023 0x88c0338105003d 0x197c1da815d081e))) (q (q (w 0xc1435282c2803f 0x169c04d85af0446 0x62c00581e3020a 0x12e424185f30312) (w 0x109c2dd855b0aa2 0x103c00f85b9001a 0xc401d82ad02ba 0x37c004801100be)) (q (w 0xed401085770b32 0x5c1488570807f 0x48c092822302b2 0x62c08285a7004a) (w 0x156c2ac84b90a06 0x103c0108061084e 0x5c1d885b8802f 0x4402f8031007e)))) (q (q (q (w 0x242bb815d0076 0x155411180b2802f 0x41414e815d0aee 0xc623285ba804b) (w 0x78c00e403b800e 0x11dc0de82b30046 0xb5402180270116 0x16ec207867f0626)) (q (w 0xa740ae8073000e 0x35c1da806d020a 0x101c2d3802500be 0x15dc2cc80170b62) (w 0x242d782230042 0x1c01d85b4800f 0xf2c00480170b62 0x1e34f808501ae))) (q (q (w 0xed41de83bf00f1 0x1c2dc40018002 0x2400b85b10002 0x169c0428024800f) (w 0x16ca004c0710d3e 0x1c00480178026 0x1c400f83b08013 0x15dc04280130b66)) (q (w 0x15dc00485b100d6 0x11c2d74009800e 0x2c2d383050446 0x78c2dd810500ca) (w 0x1c4019800d0316 0x6042bb85b30102 0x12e42a880b502ba 0x184213855b0906)))))) (q (q (q (q (q (w 0x103c201819b0b62 0x107402a802c8017 0x1c005c5b10016 0xa003c0090b72) (w 0xb40108577009e 0x16e400380010b66 0x117c2dc40038012 0xbac02d85b0800f)) (q (w 0x342d9804f0b6a 0x21a004c0210aee 0x8d417685b1012e 0x95c1948454803b) (w 0x16bc046801f87c2 0xe3c1c98267003a 0x842bb80f306da 0xe8400d841d05ae))) (q (q (w 0x95a004c0090b76 0xe4c1a183490526 0xd2414a401d871e 0x741b8836904ae) (w 0x16d42d780f3003b 0x417182e50b62 0x842bb80090b66 0x16e2004c00305ae)) (q (w 0xc16b80090c42 0xd5a001c0210052 0x99c04b837508ba 0x3cc1b68393071e) (w 0x15dc010869905fe 0x16ec2d482350036 0x6e133801e8013 0xdb41c9808d071e)))) (q (q (q (w 0xc0402285b501e6 0xe8420e80090b5e 0x1a642d880010b66 0xc2d485770042) (w 0xc01a86730013 0x16ca00fc5770042 0x8e2d885670076 0xd400485b90d32)) (q (w 0xc2d485770042 0x8a001c01f0b6a 0x1dc2bb841301ba 0xe4a00fc0390013) (w 0x10741b6838f0036 0x742d880010b66 0x9bc1d085af0622 0x242da80f30006))) (q (q (w 0x7c2dc85770042 0xdb41ba80568037 0xdcc025401d85fe 0x15442cc805f03ee) (w 0x16a4028800b0022 0x417285b10d32 0x3cc014801d0b66 0x15dc01080090b6a)) (q (w 0x7c2dc83bd0442 0x9bc00d82350466 0xb2000c3a10006 0x11bc00c4003801a) (w 0x119401740098b56 0x16b401a80308017 0x121c2f0400d88de 0x18fc24c832d099a))))) (q (q (q (q (w 0xa6c03180cb0112 0xff42cc8407009a 0x16c21e837d0b62 0x4c0cc84650b76) (w 0x16e420b846f0b5a 0x57400585b308d2 0x16e2004c009001a 0xbcc17882e1002e)) (q (w 0x2603b80a90012 0x2e004803d0b69 0xaa006c00900a5 0x16cc00a85ab0832) (w 0xf342d386d1001a 0x4041800b006e 0x242da85b70772 0x8c2000c06f0b5e))) (q (q (w 0x1934313800f045e 0x1bc0008415078e 0x16b2000c0090b6a 0x16d401e800100ea) (w 0x11ac2dc40018012 0xb40b480050002 0x1a002c0010b72 0x108403f40078002)) (q (w 0xf0c2db85af0b4e 0x42dc83b70782 0x400185b88017 0x14433b85348007) (w 0x1664177840b02ba 0x15dc2d580a503c6 0x13c211867b06fa 0x16e400485b5005a)))) (q (w 0x2c00285a90002 0x16c404980030b66 0x16ea000c0010b72 0x16cc000805b000e) (w 0x6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1069536 : (runProg 5 (evenMask 217) (s1069536,get4 s1069536 0) p1069536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  intro h64 h81 h92 h114 h120 h122 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u56 := (R (R u81 Z4010 81) u120 120)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1069536 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z1621 64),(R u57 Z2949 57),(R u1 Z3 1)⟩,⟨(R (R Z564 u67 67) u73 73),(R u101 Z1987 101),Z3328,(R (R Z564 u67 67) u73 73)⟩,⟨Z943,Z2258,Z3656,Z943⟩,⟨Z1341,Z2435,Z3931,Z1341⟩⟩,⟨⟨Z184,Z1771,(R u121 Z3039 121),Z184⟩,⟨(R (R (R Z669 u69 69) u73 73) u93 93),(R u57 Z2074 57),Z3449,(R (R (R Z669 u69 69) u73 73) u93 93)⟩,⟨(R (R (R Z1036 u82 82) u83 83) u92 92),(R u37 Z2287 37),Z3724,(R (R (R Z1036 u82 82) u83 83) u92 92)⟩,⟨Z1402,Z2594,Z3969,Z1402⟩⟩,⟨⟨Z429,Z1844,Z3158,Z429⟩,⟨Z773,Z2191,Z3522,Z773⟩,⟨(R u21 Z1144 21),Z2353,Z3792,(R u21 Z1144 21)⟩,⟨Z1470,(R u56 Z2664 56),Z4038,Z1470⟩⟩,⟨⟨Z516,(R u37 Z1912 37),(R u64 Z3276 64),Z516⟩,⟨Z810,Z2228,Z3601,Z810⟩,⟨(R u57 Z1245 57),Z2395,Z3868,(R u57 Z1245 57)⟩,⟨(R (R Z1550 u86 86) u93 93),(R (R (R Z2855 u87 87) u117 117) u120 120),Z4111,(R (R Z1550 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1655 u92 92) u128 128),(R u57 Z3002 57),(R u1 Z42 1)⟩,⟨Z588,(R u101 Z2000 101),Z3359,Z588⟩,⟨Z954,Z2262,Z3665,Z954⟩,⟨Z1364,Z2457,Z3940,Z1364⟩⟩,⟨⟨(R Z272 u5 5),Z1785,(R (R Z3099 u122 122) u128 128),(R Z272 u5 5)⟩,⟨Z687,(R u121 Z2102 121),Z3488,Z687⟩,⟨(R u21 Z1046 21),(R u101 Z2310 101),Z3749,(R u21 Z1046 21)⟩,⟨Z1406,Z2615,(R u81 Z3984 81),Z1406⟩⟩,⟨⟨Z472,(R u37 Z1873 37),Z3183,Z472⟩,⟨Z783,Z2195,Z3560,Z783⟩,⟨Z1188,Z2366,Z3829,Z1188⟩,⟨Z1507,Z2683,Z4048,Z1507⟩⟩,⟨⟨Z522,(R u101 Z1934 101),(R u64 (R u56 Z3281 56) 64),Z522⟩,⟨Z816,Z2233,Z3613,Z816⟩,⟨Z1288,(R u127 Z2411 127),Z3874,Z1288⟩,⟨Z1559,(R u57 Z2921 57),Z4138,Z1559⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1712,(R u57 Z3015 57),(R u1 Z102 1)⟩,⟨(R Z612 u92 92),(R u56 Z2030 56),Z3408,(R Z612 u92 92)⟩,⟨Z989,Z2267,Z3707,Z989⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),(R Z2485 u128 128),Z3946,(R (R (R Z1389 u83 83) u89 89) u92 92)⟩⟩,⟨⟨Z353,(R (R Z1813 u67 67) u97 97),(R (R (R Z3104 u92 92) u122 122) u128 128),Z353⟩,⟨Z704,Z2138,Z3498,Z704⟩,⟨(R u21 Z1078 21),Z2335,Z3762,(R u21 Z1078 21)⟩,⟨Z1411,(R (R Z2642 u83 83) u113 113),(R u81 Z3996 81),Z1411⟩⟩,⟨⟨Z478,(R u101 Z1889 101),(R (R Z3207 u122 122) u128 128),Z478⟩,⟨Z796,Z2219,Z3570,Z796⟩,⟨(R u56 Z1195 56),Z2372,Z3858,(R u56 Z1195 56)⟩,⟨Z1518,Z2753,Z4058,Z1518⟩⟩,⟨⟨Z531,(R u37 Z1959 37),Z3317,Z531⟩,⟨Z821,Z2240,Z3632,Z821⟩,⟨Z1310,(R u127 Z2416 127),(R u81 Z3899 81),Z1310⟩,⟨(R Z1579 u63 63),(R u57 Z2927 57),(R Z1579 u63 63),(R Z1579 u63 63)⟩⟩⟩,⟨⟨⟨Z149,(R u114 Z1752 114),(R u121 Z3029 121),Z149⟩,⟨(R Z616 u92 92),(R Z2060 u120 120),Z3433,(R Z616 u92 92)⟩,⟨Z1013,Z2273,Z3715,Z1013⟩,⟨Z1397,(R u114 Z2579 114),(R u81 Z3962 81),Z1397⟩⟩,⟨⟨Z377,Z1822,(R u57 Z3124 57),Z377⟩,⟨Z751,(R Z2164 u122 122),Z3515,Z751⟩,⟨(R u21 Z1130 21),Z2342,Z3773,(R u21 Z1130 21)⟩,⟨(R u21 Z1452 21),(R u56 Z2653 56),(R u81 Z4012 81),(R u21 Z1452 21)⟩⟩,⟨⟨Z498,(R u37 Z1906 37),(R (R u127 Z3260 127) u128 128),Z498⟩,⟨Z806,Z2224,Z3578,Z806⟩,⟨Z1225,Z2382,Z3863,Z1225⟩,⟨Z1539,Z2806,Z4070,Z1539⟩⟩,⟨⟨Z544,(R u37 Z1971 37),Z3322,Z544⟩,⟨Z897,Z2253,Z3642,Z897⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R u127 Z2424 127),Z3923,(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R u127 Z1598 127),(R u121 Z2937 121),(R u127 Z1598 127),(R u127 Z1598 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u64 Z1626 64),(R u57 Z2950 57),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z565,(R u101 Z1996 101),Z3339,Z565⟩,⟨Z944,Z2259,Z3658,Z944⟩,⟨Z1355,(R u64 Z2438 64),Z3933,Z1355⟩⟩,⟨⟨Z185,Z1773,(R u121 Z3041 121),Z185⟩,⟨Z678,(R u57 Z2080 57),Z3467,Z678⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),(R u37 Z2290 37),Z3742,(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨Z1403,Z2606,Z3972,Z1403⟩⟩,⟨⟨Z459,Z1845,(R u64 Z3161 64),Z459⟩,⟨Z775,Z2192,Z3524,Z775⟩,⟨Z1154,Z2356,Z3817,Z1154⟩,⟨Z1500,(R u56 Z2665 56),Z4041,Z1500⟩⟩,⟨⟨Z518,(R u37 Z1913 37),(R u64 Z3277 64),Z518⟩,⟨Z812,Z2229,Z3602,Z812⟩,⟨(R u57 Z1248 57),Z2400,Z3870,(R u57 Z1248 57)⟩,⟨Z1553,(R u64 (R u56 Z2879 56) 64),Z4112,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1656 u128 128),(R u57 Z3003 57),(R u1 Z43 1)⟩,⟨Z589,Z2011,Z3372,Z589⟩,⟨Z956,Z2264,Z3666,Z956⟩,⟨Z1365,(R Z2482 u128 128),(R u81 Z3942 81),Z1365⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R Z1788 u33 33),(R (R (R Z3100 u92 92) u122 122) u128 128),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨Z698,(R (R Z2112 u73 73) u97 97),Z3491,Z698⟩,⟨(R u21 Z1050 21),Z2325,Z3752,(R u21 Z1050 21)⟩,⟨Z1408,Z2616,(R u81 Z3986 81),Z1408⟩⟩,⟨⟨Z474,(R u37 Z1875 37),Z3204,Z474⟩,⟨Z784,Z2213,Z3563,Z784⟩,⟨(R u56 Z1189 56),Z2367,Z3830,(R u56 Z1189 56)⟩,⟨Z1511,(R u114 Z2687 114),Z4050,Z1511⟩⟩,⟨⟨Z525,(R u101 Z1937 101),(R u64 (R u56 Z3282 56) 64),Z525⟩,⟨Z818,Z2235,Z3616,Z818⟩,⟨Z1296,Z2413,Z3875,Z1296⟩,⟨Z1565,(R u57 Z2922 57),Z4139,Z1565⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1723,(R u127 (R u121 Z3026 121) 127),(R u1 Z103 1)⟩,⟨Z613,Z2042,Z3412,Z613⟩,⟨Z992,Z2268,Z3708,Z992⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z2486 u128 128),Z3952,(R (R Z1390 u89 89) u92 92)⟩⟩,⟨⟨Z360,(R (R Z1814 u67 67) u97 97),Z3105,Z360⟩,⟨Z723,Z2140,Z3500,Z723⟩,⟨(R u21 Z1081 21),Z2336,Z3763,(R u21 Z1081 21)⟩,⟨Z1412,(R (R Z2644 u83 83) u113 113),(R u81 Z3998 81),Z1412⟩⟩,⟨⟨Z479,(R u101 Z1891 101),(R (R Z3210 u122 122) u128 128),Z479⟩,⟨Z800,Z2220,Z3572,Z800⟩,⟨Z1199,Z2374,Z3859,Z1199⟩,⟨Z1519,(R (R Z2778 u50 50) u53 53),Z4063,Z1519⟩⟩,⟨⟨Z532,(R u37 Z1960 37),Z3318,Z532⟩,⟨Z822,Z2241,Z3637,Z822⟩,⟨Z1311,(R u127 Z2418 127),Z3918,Z1311⟩,⟨Z1585,(R u57 Z2928 57),Z1585,Z1585⟩⟩⟩,⟨⟨⟨Z155,(R u114 Z1755 114),(R u127 (R u121 Z3036 121) 127),Z155⟩,⟨(R Z617 u92 92),Z2064,Z3434,(R Z617 u92 92)⟩,⟨Z1014,(R u37 Z2278 37),Z3716,Z1014⟩,⟨Z1398,(R (R u114 (R (R Z2589 u82 82) u113 113) 114) u122 122),Z3964,Z1398⟩⟩,⟨⟨Z385,Z1825,(R (R Z3129 u53 53) u63 63),Z385⟩,⟨Z766,(R Z2166 u122 122),Z3517,Z766⟩,⟨(R u21 Z1131 21),Z2346,Z3774,(R u21 Z1131 21)⟩,⟨(R u21 Z1456 21),(R u56 Z2654 56),(R u81 Z4014 81),(R u21 Z1456 21)⟩⟩,⟨⟨Z501,(R u37 Z1907 37),(R (R u127 Z3261 127) u128 128),Z501⟩,⟨Z807,Z2225,Z3579,Z807⟩,⟨(R (R (R Z1232 u86 86) u87 87) u120 120),Z2383,Z3864,(R (R (R Z1232 u86 86) u87 87) u120 120)⟩,⟨Z1542,(R u56 Z2813 56),Z4077,Z1542⟩⟩,⟨⟨Z545,(R u37 Z1972 37),Z3323,Z545⟩,⟨(R (R Z906 u17 17) u50 50),Z2254,Z3645,(R (R Z906 u17 17) u50 50)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2426,Z3924,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R (R Z1600 u87 87) u93 93),(R u121 Z2940 121),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1627,(R u57 Z2952 57),(R u1 Z37 1)⟩,⟨Z566,(R u101 Z1997 101),Z3341,Z566⟩,⟨Z945,Z2260,Z3661,Z945⟩,⟨Z1362,Z2439,Z3937,Z1362⟩⟩,⟨⟨Z187,Z1774,Z3052,Z187⟩,⟨Z681,(R u121 Z2093 121),Z3470,Z681⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),(R u101 Z2304 101),Z3745,(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨Z1404,Z2610,Z3979,Z1404⟩⟩,⟨⟨Z469,Z1850,(R u64 Z3162 64),Z469⟩,⟨Z777,Z2193,Z3525,Z777⟩,⟨Z1182,Z2358,Z3823,Z1182⟩,⟨Z1501,(R u56 Z2666 56),Z4043,Z1501⟩⟩,⟨⟨Z519,(R u101 Z1932 101),(R u64 (R u56 Z3278 56) 64),Z519⟩,⟨Z813,Z2231,Z3606,Z813⟩,⟨(R u57 Z1251 57),(R Z2406 u63 63),Z3871,(R u57 Z1251 57)⟩,⟨Z1554,(R u56 Z2882 56),Z4114,Z1554⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1657 u92 92) u128 128),(R u57 Z3013 57),(R u1 Z44 1)⟩,⟨Z591,(R u56 Z2028 56),Z3385,Z591⟩,⟨(R Z959 u17 17),Z2265,Z3668,(R Z959 u17 17)⟩,⟨Z1366,Z2483,Z3944,Z1366⟩⟩,⟨⟨(R Z326 u5 5),Z1799,(R (R (R Z3101 u92 92) u122 122) u128 128),(R Z326 u5 5)⟩,⟨Z700,Z2117,Z3495,Z700⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2329,Z3756,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1409,Z2618,(R u81 Z3988 81),Z1409⟩⟩,⟨⟨Z475,(R u37 Z1879 37),(R (R Z3205 u122 122) u128 128),Z475⟩,⟨Z789,Z2217,Z3564,Z789⟩,⟨Z1193,Z2369,Z3833,Z1193⟩,⟨Z1512,(R u114 Z2688 114),Z4053,Z1512⟩⟩,⟨⟨Z528,(R u101 Z1939 101),(R u64 Z3283 64),Z528⟩,⟨Z819,Z2237,Z3619,Z819⟩,⟨Z1305,(R u127 Z2414 127),Z3881,Z1305⟩,⟨Z1570,(R u57 Z2923 57),Z1570,Z1570⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1727,(R u121 Z3027 121),(R u1 Z104 1)⟩,⟨(R Z614 u92 92),Z2048,Z3427,(R Z614 u92 92)⟩,⟨Z1001,Z2269,Z3712,Z1001⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),(R Z2487 u128 128),Z3954,(R (R (R Z1391 u83 83) u89 89) u92 92)⟩⟩,⟨⟨Z375,Z1818,(R u57 Z3111 57),Z375⟩,⟨Z724,Z2141,Z3501,Z724⟩,⟨(R u21 Z1082 21),Z2340,Z3765,(R u21 Z1082 21)⟩,⟨Z1414,Z2647,(R u81 Z4000 81),Z1414⟩⟩,⟨⟨Z480,(R u101 Z1895 101),(R (R u127 Z3258 127) u128 128),Z480⟩,⟨Z801,Z2221,Z3574,Z801⟩,⟨(R u56 Z1200 56),Z2377,Z3861,(R u56 Z1200 56)⟩,⟨Z1524,(R u114 Z2796 114),Z4067,Z1524⟩⟩,⟨⟨Z533,(R u37 Z1969 37),Z3319,Z533⟩,⟨Z823,Z2250,Z3639,Z823⟩,⟨Z1312,(R u127 Z2420 127),Z3919,Z1312⟩,⟨(R u127 Z1586 127),(R u57 Z2929 57),(R u127 Z1586 127),(R u127 Z1586 127)⟩⟩⟩,⟨⟨⟨Z161,Z1765,(R u127 (R u121 Z3037 121) 127),Z161⟩,⟨(R Z642 u5 5),(R u57 Z2067 57),Z3437,(R Z642 u5 5)⟩,⟨Z1015,(R u37 Z2284 37),Z3721,Z1015⟩,⟨Z1399,(R (R u114 (R (R Z2591 u82 82) u113 113) 114) u122 122),Z3965,Z1399⟩⟩,⟨⟨(R u1 Z408 1),Z1839,(R u127 (R u121 Z3132 121) 127),(R u1 Z408 1)⟩,⟨Z771,Z2170,Z3519,Z771⟩,⟨(R u21 Z1141 21),Z2347,Z3784,(R u21 Z1141 21)⟩,⟨(R u21 Z1461 21),Z2655,Z4034,(R u21 Z1461 21)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u37 Z1910 37),(R (R u127 Z3262 127) u128 128),(R (R Z510 u66 66) u73 73)⟩,⟨Z808,Z2226,Z3596,Z808⟩,⟨(R u57 Z1239 57),Z2387,Z3865,(R u57 Z1239 57)⟩,⟨Z1545,(R (R Z2832 u53 53) u63 63),Z4105,Z1545⟩⟩,⟨⟨Z548,(R u101 Z1985 101),Z3325,Z548⟩,⟨(R (R Z908 u17 17) u50 50),Z2255,Z3649,(R (R Z908 u17 17) u50 50)⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R u127 Z2427 127),Z3925,(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨Z1606,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122),Z1606,Z1606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z1654 u92 92) u128 128),(R u57 Z2956 57),(R u1 Z39 1)⟩,⟨Z567,(R u101 Z1998 101),Z3351,Z567⟩,⟨Z946,Z2261,Z3663,Z946⟩,⟨Z1363,(R u64 Z2451 64),Z3938,Z1363⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),Z1782,Z3076,(R (R Z190 u66 66) u67 67)⟩,⟨Z684,(R u121 Z2096 121),Z3471,Z684⟩,⟨(R u21 Z1044 21),(R u101 Z2307 101),Z3746,(R u21 Z1044 21)⟩,⟨Z1405,Z2613,(R u81 Z3982 81),Z1405⟩⟩,⟨⟨Z471,Z1854,(R u64 Z3174 64),Z471⟩,⟨Z778,Z2194,Z3543,Z778⟩,⟨Z1187,Z2365,Z3825,Z1187⟩,⟨Z1506,(R u114 Z2675 114),Z4047,Z1506⟩⟩,⟨⟨Z521,(R u101 Z1933 101),(R u64 (R u56 Z3279 56) 64),Z521⟩,⟨Z815,Z2232,Z3609,Z815⟩,⟨(R Z1256 u17 17),Z2409,Z3872,(R Z1256 u17 17)⟩,⟨Z1558,(R u57 Z2918 57),Z4130,Z1558⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1658 u92 92) u128 128),(R u57 Z3014 57),(R u1 Z45 1)⟩,⟨Z595,Z2029,Z3399,Z595⟩,⟨(R Z962 u17 17),Z2266,Z3670,(R Z962 u17 17)⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),(R Z2484 u128 128),Z3945,(R (R (R Z1388 u83 83) u89 89) u92 92)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),Z1808,(R (R Z3102 u92 92) u122 122),(R (R (R Z349 u67 67) u69 69) u87 87)⟩,⟨Z703,Z2135,Z3496,Z703⟩,⟨(R u21 Z1077 21),Z2330,Z3757,(R u21 Z1077 21)⟩,⟨Z1410,Z2619,(R u81 Z3994 81),Z1410⟩⟩,⟨⟨Z477,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3206 u122 122) u128 128),Z477⟩,⟨Z791,Z2218,Z3569,Z791⟩,⟨Z1194,Z2371,Z3854,Z1194⟩,⟨Z1517,(R Z2698 u120 120),Z4056,Z1517⟩⟩,⟨⟨Z530,Z1958,(R u64 (R u56 Z3284 56) 64),Z530⟩,⟨Z820,Z2239,Z3620,Z820⟩,⟨Z1309,Z2415,Z3896,Z1309⟩,⟨(R Z1575 u63 63),(R u57 Z2926 57),(R Z1575 u63 63),(R Z1575 u63 63)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1735 u33 33) u50 50),(R u121 Z3028 121),Z141⟩,⟨(R Z615 u92 92),Z2055,Z3432,(R Z615 u92 92)⟩,⟨Z1011,Z2271,Z3713,Z1011⟩,⟨Z1396,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3959,Z1396⟩⟩,⟨⟨Z376,Z1819,(R u57 Z3112 57),Z376⟩,⟨Z748,Z2156,Z3506,Z748⟩,⟨(R u21 Z1083 21),Z2341,Z3769,(R u21 Z1083 21)⟩,⟨(R u21 Z1449 21),(R u56 Z2652 56),(R u81 Z4004 81),(R u21 Z1449 21)⟩⟩,⟨⟨Z497,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u127 Z3259 127) u128 128),Z497⟩,⟨Z804,Z2223,Z3577,Z804⟩,⟨(R u56 Z1201 56),Z2380,Z3862,(R u56 Z1201 56)⟩,⟨Z1538,(R (R (R Z2803 u86 86) u117 117) u120 120),Z4069,Z1538⟩⟩,⟨⟨Z534,(R u37 Z1970 37),Z3321,Z534⟩,⟨Z894,Z2252,Z3641,Z894⟩,⟨Z1314,Z2421,(R u81 Z3921 81),Z1314⟩,⟨(R u127 Z1589 127),(R u121 Z2935 121),(R u127 Z1589 127),(R u127 Z1589 127)⟩⟩⟩,⟨⟨⟨Z163,Z1770,(R u127 (R u121 Z3038 121) 127),Z163⟩,⟨(R (R (R Z665 u69 69) u73 73) u93 93),(R u57 Z2070 57),Z3439,(R (R (R Z665 u69 69) u73 73) u93 93)⟩,⟨Z1034,(R u37 Z2285 37),Z3722,Z1034⟩,⟨Z1400,(R (R u114 (R (R Z2592 u82 82) u113 113) 114) u122 122),Z3966,Z1400⟩⟩,⟨⟨(R u1 Z420 1),Z1843,(R u121 Z3137 121),(R u1 Z420 1)⟩,⟨Z772,Z2188,Z3521,Z772⟩,⟨(R u21 Z1142 21),Z2348,Z3789,(R u21 Z1142 21)⟩,⟨(R u21 Z1462 21),Z2656,Z4035,(R u21 Z1462 21)⟩⟩,⟨⟨Z512,(R u37 Z1911 37),(R u64 (R u56 Z3275 56) 64),Z512⟩,⟨Z809,Z2227,Z3598,Z809⟩,⟨(R u57 Z1242 57),Z2389,Z3866,(R u57 Z1242 57)⟩,⟨(R (R Z1547 u86 86) u93 93),(R u127 Z2849 127),Z4107,(R (R Z1547 u86 86) u93 93)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u101 Z1986 101),Z3327,(R (R Z560 u67 67) u73 73)⟩,⟨Z941,Z2256,Z3651,Z941⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),Z2430,Z3928,(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨Z1609,(R u57 Z2947 57),Z1609,Z1609⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1069536 ok1069536)
