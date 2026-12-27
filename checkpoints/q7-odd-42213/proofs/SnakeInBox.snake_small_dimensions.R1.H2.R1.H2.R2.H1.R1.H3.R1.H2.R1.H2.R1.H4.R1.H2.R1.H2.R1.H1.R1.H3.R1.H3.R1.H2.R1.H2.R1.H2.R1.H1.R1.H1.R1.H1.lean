import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2608772 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227925) (lf 57349) (lf 57349)) (lf 106113677910173) (lf 34638576148511) (lf 1135028616763637916)) (node (node (lf 110512261177481) (lf 3277119) (lf 110512261177481) (lf 110512261177481)) (lf 1044931881915941000) (lf 47834058006599) (lf 2040041)) (node (node (lf 117108257235077) (lf 3359091) (lf 117108257235077) (lf 117108257235077)) (lf 12953460905) (lf 15906480325) (lf 2023635)) (node (node (lf 32437673631771) (lf 100067638165556) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023605) (lf 122610110881991) (lf 13946306041455445753914))) (node (node (node (lf 10000343173) (lf 3522847) (lf 10000343173) (lf 10000343173)) (lf 95119098552453) (lf 140200686117047) (lf 1004422578034032798)) (node (node (lf 96217938911367) (lf 3342663) (lf 96217938911367) (lf 96217938911367)) (lf 90673421238059478307602444) (lf 127008023044231) (lf 16980484269)) (node (node (lf 47832447000599) (lf 3441021) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 16040845519) (lf 2040053)) (node (node (lf 51129237069845) (lf 116561118134336) (lf 51129237069845) (lf 51129237069845)) (lf 12819341499) (lf 66526426865737) (lf 1139548161054703804))) (node (node (node (lf 10134560903) (lf 3408169) (lf 10134560903) (lf 10134560903)) (lf 56627600613383) (lf 4362592289) (lf 1892455)) (node (node (lf 82814444134824463330082835) (lf 3490133) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468967) (lf 114912455614601) (lf 140203773452495)) (node (node (lf 100615582834823) (lf 109961363914776) (lf 100615582834823) (lf 100615582834823)) (lf 1098977826827436180) (lf 6107603027) (lf 8523800631)) (node (node (lf 52231030448159) (lf 2080894) (lf 52231030448159) (lf 52231030448159)) (lf 33538661785629) (lf 1117012018962530456) (lf 1148553160883421374))) (node (node (node (lf 40134926016521) (lf 3391797) (lf 40134926016521) (lf 40134926016521)) (lf 1035927981531652230) (lf 46734412161093) (lf 9076870068535266164902)) (node (node (lf 46732801155093) (lf 3162467) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 1695949) (lf 958515)) (node (node (lf 84628054252196339615170568) (lf 98966650126366) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1107989974220161174) (lf 119311307530389) (lf 8121131113)) (node (lf 1318945) (lf 139101174472877) (lf 1810525) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3293463) (lf 1106053) (lf 1106053)) (lf 88521223381137) (lf 69823216672799) (lf 52232909938719)) (node (node (lf 42333143965709) (lf 3473729) (lf 42333143965709) (lf 42333143965709)) (lf 163831125229612) (lf 56630687948871) (lf 16712016041)) (node (node (lf 117110136348821) (lf 3408249) (lf 117110136348821) (lf 117110136348821)) (lf 3691421747) (lf 6376005711) (lf 2056371)) (node (node (lf 10404369013426366930962) (lf 126455917625396) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35737953443865) (lf 8191327264458147414166) (lf 17114816731))) (node (node (node (lf 11074183301) (lf 3326241) (lf 11074183301) (lf 11074183301)) (lf 11342749829) (lf 105015911309471) (lf 1892579)) (node (node (lf 26940249612297) (lf 3162443) (lf 26940249612297) (lf 26940249612297)) (lf 12684992677) (lf 1035945575865442438) (lf 1957999)) (node (node (lf 30238650327047) (lf 3506559) (lf 30238650327047) (lf 30238650327047)) (lf 93089501971846011145191444) (lf 1712209) (lf 16980549845)) (node (node (lf 51131384602653) (lf 117661166649416) (lf 51131384602653) (lf 51131384602653)) (lf 16845889723) (lf 119311441764553) (lf 1139544861982818492))) (node (node (node (lf 13355835527) (lf 3195179) (lf 13355835527) (lf 13355835527)) (lf 10847144912193109417990) (lf 96716463925156082222497824) (lf 56631493189671)) (node (node (lf 10403111059) (lf 3473751) (lf 10403111059) (lf 10403111059)) (lf 91277957943850287122137102) (lf 128107668971721) (lf 16040960209)) (node (node (lf 118208171532435) (lf 138548666662936) (lf 118208171532435) (lf 118208171532435)) (lf 34638307680279) (lf 14698586323) (lf 17114800375)) (node (node (lf 52231030431767) (lf 139654889193596) (lf 52231030431767) (lf 52231030431767)) (lf 95509714830349899919687708) (lf 8255152219) (lf 8523817025))) (node (node (node (lf 92918464454791) (lf 3359031) (lf 92918464454791) (lf 92918464454791)) (lf 26940786647049) (lf 1459212463857246212) (lf 66527500754985)) (node (node (lf 46732801122309) (lf 3342691) (lf 46732801122309) (lf 46732801122309)) (lf 26941055115281) (lf 1679437) (lf 1007667)) (node (node (lf 88520954929289) (lf 1294366) (lf 88520954929289) (lf 88520954929289)) (lf 35737953558581) (lf 8117540287063797563540) (lf 136905708437736)) (node (lf 35736342749209) (lf 139100905971869) (lf 51132995575837) (lf 3178761)))) (node (node (node (node (lf 1409359877) (lf 3490073) (lf 1409359877) (lf 1409359877)) (lf 725166411895472272) (lf 96114251527134608856825886) (lf 12913288357382577569822)) (node (node (lf 95118293082253) (lf 3260741) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 127007486189767) (lf 15638012073)) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 7449862223) (lf 9224480056518695862450)) (node (node (lf 120407194837147) (lf 105565330604086) (lf 120407194837147) (lf 120407194837147)) (lf 4228358203) (lf 9076798001593970114710) (lf 8389615709))) (node (node (node (lf 1105927) (lf 3309861) (lf 1105927) (lf 1105927)) (lf 12148056197) (lf 140200551833775) (lf 16443613381)) (node (node (lf 7674638247921714299016) (lf 3293515) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906349229) (lf 57729259986953) (lf 1648378493358686254)) (node (node (lf 84022336846697872777953286) (lf 126453501706256) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 93091568025196665124454420) (lf 14027448465) (lf 16443416757)) (node (node (lf 85837127663781805736280084) (lf 138551887888456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026781) (lf 119311441666201) (lf 69826438225983))) (node (node (node (lf 7305658333200028598407) (lf 3326251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 100616656707719) (lf 106115557105825) (lf 108203214755541699262988326)) (node (node (lf 46730922074131) (lf 3195229) (lf 46730922074131) (lf 46730922074131)) (lf 16040468655) (lf 8560226109437932765320) (lf 130857723298000)) (node (node (lf 118209782210711) (lf 100066027552796) (lf 118209782210711) (lf 118209782210711)) (lf 93696104730989123407855654) (lf 14698569875) (lf 17114783975)) (node (lf 88521357615255) (lf 139101174472891) (lf 8255135771) (lf 3187075))) (node (node (node (lf 110512261111943) (lf 3522871) (lf 110512261111943) (lf 110512261111943)) (lf 89464347826477860678565896) (lf 14295834821) (lf 16712016103)) (node (node (lf 117108257235091) (lf 3506535) (lf 117108257235091) (lf 117108257235091)) (lf 11879702697) (lf 7315497029) (lf 111830139851395718072385586)) (node (node (lf 119307817394313) (lf 98967321215016) (lf 119307817394313) (lf 119307817394313)) (lf 35737953558569) (lf 9003002018649834291348) (lf 136905574121688)) (node (lf 35736342732817) (lf 9298010295745849426076) (lf 121510733455517) (lf 3211535)))) (node (node (node (node (lf 2483200005) (lf 3293467) (lf 2483200005) (lf 2483200005)) (lf 29139809902597) (lf 106115691405471) (lf 140202699579599)) (node (node (lf 9961593105864873598982) (lf 3211591) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4094009381) (lf 127007083520135) (lf 2072813)) (node (node (lf 30238650343447) (lf 3309947) (lf 30238650343447) (lf 30238650343447)) (lf 12148170899) (lf 16040730831) (lf 8389566549)) (node (node (lf 120409073868947) (lf 126456051843126) (lf 120409073868947) (lf 120409073868947)) (lf 8254906427) (lf 48934106603545) (lf 114852565098911132447113276))) (node (node (node (lf 4764852231) (lf 3260711) (lf 4764852231) (lf 4764852231)) (lf 25841275035655) (lf 9371810785588751483038) (lf 1062977070576468132)) (node (node (lf 1204243) (lf 3375445) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 99135754527527676485877768) (lf 16040911023)) (node (node (lf 118207768879251) (lf 92369177608216) (lf 118207768879251) (lf 118207768879251)) (lf 134702322458773) (lf 14027399313) (lf 8121147479)) (node (node (lf 8117414157133615939732) (lf 126458199326806) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977645) (lf 136903762026649) (lf 1148555360443678942))) (node (node (node (lf 40134925950983) (lf 3522863) (lf 40134925950983) (lf 40134925950983)) (lf 127005338427527) (lf 869299194305052832) (lf 9076870068535266394310)) (node (node (lf 29139004497941) (lf 3277151) (lf 29139004497941) (lf 29139004497941)) (lf 12819226767) (lf 647245) (lf 129757943038128)) (node (node (lf 18143619768341) (lf 126454307012636) (lf 18143619768341) (lf 18143619768341)) (lf 93696104730988573316399126) (lf 102762089264516544363790356) (lf 16577781943)) (node (lf 8191075032088930599054) (lf 106115557138605) (lf 14967070931) (lf 3260675))) (node (node (node (lf 110511187370117) (lf 3277117) (lf 110511187370117) (lf 110511187370117)) (lf 1044931881915957412) (lf 117111747289221) (lf 15638257865)) (node (node (lf 86321931657349) (lf 3211631) (lf 86321931657349) (lf 86321931657349)) (lf 11879686313) (lf 14027432133) (lf 2007251)) (node (node (lf 972861642219094152) (lf 1376296) (lf 972861642219094152) (lf 972861642219094152)) (lf 66524279136297) (lf 103366625961301253300994070) (lf 8389615675)) (node (lf 10625612834976808763408) (lf 35738356211759) (lf 139103053717661) (lf 3358995))))) (node (node (node (node (node (lf 155653) (lf 3211543) (lf 155653) (lf 155653)) (lf 88521357598865) (lf 69823216705591) (lf 1135028616360984732)) (node (node (lf 110512261243017) (lf 3326271) (lf 110512261243017) (lf 110512261243017)) (lf 385069) (lf 56630151028807) (lf 1908937)) (node (node (lf 117110136316053) (lf 3391859) (lf 117110136316053) (lf 117110136316053)) (lf 11879653521) (lf 13758931085) (lf 2023603)) (node (node (lf 50029859676187) (lf 105565196386356) (lf 50029859676187) (lf 50029859676187)) (lf 31339638497305) (lf 122610110881943) (lf 17114833147))) (node (node (node (lf 11074084997) (lf 3178785) (lf 11074084997) (lf 11074084997)) (lf 11611218085) (lf 106115691307167) (lf 1144036915530023070)) (node (node (lf 113811198828687) (lf 3408201) (lf 113811198828687) (lf 113811198828687)) (lf 11879686309) (lf 963883583378350214) (lf 15906480301)) (node (node (lf 30238650327059) (lf 3506557) (lf 30238650327059) (lf 30238650327059)) (lf 33538661834773) (lf 14966972559) (lf 16712114389)) (node (node (lf 51131384569883) (lf 1572928) (lf 51131384569883) (lf 51131384569883)) (lf 12685107379) (lf 48933972287513) (lf 1139548161054572732))) (node (node (node (lf 11208302727) (lf 3457321) (lf 11208302727) (lf 11208302727)) (lf 56628540203047) (lf 35738221944865) (lf 57731273482279)) (node (node (lf 10134659219) (lf 3539285) (lf 10134659219) (lf 10134659219)) (lf 4228243471) (lf 128106595147913) (lf 140203773452463)) (node (node (lf 118207768879239) (lf 1245208) (lf 118207768879239) (lf 118207768879239)) (lf 9002857884217955877012) (lf 5704933395) (lf 7986798679)) (node (node (lf 34636696870935) (lf 138553901154406) (lf 34636696870935) (lf 34636696870935)) (lf 68723570810925) (lf 1117012018962432152) (lf 9408965512754617893054))) (node (node (node (lf 40134926082057) (lf 3473717) (lf 40134926082057) (lf 40134926082057)) (lf 1384489) (lf 46734143692805) (lf 9076870067985174806694)) (node (node (lf 29139004465157) (lf 3195235) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622121) (lf 1794253) (lf 974931)) (node (node (lf 84628054252200188107210760) (lf 100066161770526) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1107986125593821334) (lf 121510599237829) (lf 8121032761)) (node (lf 18144022470681) (lf 139101174472861) (lf 68725718605909) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 1204359) (lf 1204359)) (lf 106113677893785) (lf 69823216607263) (lf 69825364418639)) (node (node (lf 9887797121270329483268) (lf 3522881) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433773) (lf 56630687883271) (lf 15638012073)) (node (node (lf 117110136283269) (lf 3449251) (lf 117110136283269) (lf 117110136283269)) (lf 3959857203) (lf 6375989319) (lf 1859795)) (node (node (lf 10404369013426501148690) (lf 136351522422836) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 66524816023593) (lf 9076798002144061571222) (lf 17114816699))) (node (node (node (lf 13221666949) (lf 3178789) (lf 13221666949) (lf 13221666949)) (lf 99517413499013) (lf 140200551866551) (lf 15906660549)) (node (node (lf 82209907356971112272592904) (lf 3195211) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11611185293) (lf 1646665) (lf 69826438291535)) (node (node (lf 47830836371463) (lf 3342721) (lf 47830836371463) (lf 47830836371463)) (lf 93091568025198314593337380) (lf 44535388905489) (lf 16980549813)) (node (node (lf 51129237020685) (lf 1638472) (lf 51129237020685) (lf 51129237020685)) (lf 9224227824150620029082) (lf 136903762043093) (lf 2089087))) (node (node (node (lf 11208417415) (lf 3244331) (lf 11208417415) (lf 11208417415)) (lf 100617059377319) (lf 106115691421873) (lf 61029808136231)) (node (node (lf 7748434236364146507923) (lf 3490135) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702695) (lf 119311039013001) (lf 16040960177)) (node (node (lf 118209782145171) (lf 139648178307096) (lf 118209782145171) (lf 118209782145171)) (lf 30239992635415) (lf 14295916691) (lf 16712130791)) (node (lf 52231030431759) (lf 95509714830349899919622172) (lf 6376087635) (lf 8389599297))) (node (node (node (lf 110510650499207) (lf 3408183) (lf 110510650499207) (lf 110510650499207)) (lf 89464347826477860678582308) (lf 117111747322053) (lf 57731273269289)) (node (node (lf 83417800140907063963435012) (lf 3359079) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416572945) (lf 5436448837) (lf 811091)) (node (node (lf 119307817394327) (lf 126454441230366) (lf 119307817394327) (lf 119307817394327)) (lf 31339772813353) (lf 9003002018649834406036) (lf 136905708437720)) (node (lf 35736342749201) (lf 139100905906333) (lf 68725718556701) (lf 3211529)))) (node (node (node (node (lf 2483101701) (lf 3522841) (lf 2483101701) (lf 2483101701)) (lf 864779649745649808) (lf 96114251527134608588390430) (lf 140202699612375)) (node (node (lf 112710479126669) (lf 3293509) (lf 112710479126669) (lf 112710479126669)) (lf 3288703013) (lf 113812943986823) (lf 136904835670185)) (node (node (lf 17044108140563) (lf 3187075) (lf 17044108140563) (lf 17044108140563)) (lf 11289668611578937106450) (lf 6375989263) (lf 8389599349)) (node (node (lf 102814874558611) (lf 109963377180726) (lf 102814874558611) (lf 102814874558611)) (lf 4094124083) (lf 1777753) (lf 8389615677))) (node (node (node (lf 1543577607) (lf 3326245) (lf 1543577607) (lf 1543577607)) (lf 810742502202318980) (lf 140200551833759) (lf 15906414757)) (node (node (lf 7674638256168252850316) (lf 3342667) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218125) (lf 57729259970569) (lf 1648386740299874350)) (node (node (lf 84023517438318590189256710) (lf 139647641436176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 93091568025198314593222676) (lf 14027432137) (lf 2023543)) (node (node (lf 85837127663781805736280076) (lf 139651399532616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 33539064504349) (lf 136903762043033) (lf 115457101795695841518534718))) (node (node (node (lf 1122313) (lf 3391789) (lf 1122313) (lf 1122313)) (lf 127005875314855) (lf 869299194305052832) (lf 108203214782563847118569510)) (node (node (lf 29139004465171) (lf 3277149) (lf 29139004465171) (lf 29139004465171)) (lf 12819226791) (lf 8560262138234951729288) (lf 130857723297968)) (node (node (lf 118209782145159) (lf 105563585773596) (lf 118209782145159) (lf 118209782145159)) (lf 93696104730989123407855638) (lf 1744981) (lf 17114783959)) (node (lf 122606352326807) (lf 103916399665309) (lf 14967087323) (lf 3195139))) (node (node (node (lf 92918464454789) (lf 3359035) (lf 92918464454789) (lf 92918464454789)) (lf 97318121824421) (lf 117111478853765) (lf 15638257865)) (node (node (lf 99516339626131) (lf 3539303) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783057) (lf 5167947789) (lf 2023669)) (node (node (lf 720660063086346376) (lf 100066832859176) (lf 720660063086346376) (lf 720660063086346376)) (lf 35737953558553) (lf 1761367) (lf 2056315)) (node (lf 35736342700049) (lf 1564735) (lf 139103053766813) (lf 3244303)))) (node (node (node (node (lf 4630683653) (lf 3326235) (lf 4630683653) (lf 4630683653)) (lf 1315075283132653572) (lf 140200686117051) (lf 122609976598687)) (node (node (lf 87420906365063) (lf 3227975) (lf 87420906365063) (lf 87420906365063)) (lf 3020201997) (lf 127008023109831) (lf 1941709)) (node (node (lf 47830836387863) (lf 3342715) (lf 47830836387863) (lf 47830836387863)) (lf 12550856883) (lf 14966972615) (lf 8389566517)) (node (node (lf 981871590655615122) (lf 138550679928886) (lf 981871590655615122) (lf 981871590655615122)) (lf 3959840795) (lf 66526426882121) (lf 139105067049149))) (node (node (node (lf 2617434119) (lf 3309863) (lf 2617434119) (lf 2617434119)) (lf 56628003282983) (lf 1581121) (lf 1099005867595432100)) (node (node (lf 1543675923) (lf 3391829) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 99135754527527676485861384) (lf 17114718415)) (node (node (lf 87421443301511) (lf 98966247473176) (lf 87421443301511) (lf 87421443301511)) (lf 846776247694688404) (lf 941365585509941392) (lf 8121147447)) (node (node (lf 8117414157133615890572) (lf 1884262) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738221977629) (lf 136903761928345) (lf 1148555360443678910))) (node (node (node (lf 22541666164741) (lf 3178801) (lf 22541666164741) (lf 22541666164741)) (lf 819750800968704134) (lf 106115624206496) (lf 9076870068535266394278)) (node (node (lf 46731190542357) (lf 3318163) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 745549) (lf 974965)) (node (node (lf 13745439023113) (lf 138548935098396) (lf 13745439023113) (lf 13745439023113)) (lf 105015642742935) (lf 102762974726248130400632852) (lf 16577650871)) (node (lf 8191210140627843104918) (lf 106115557138589) (lf 16846151899) (lf 3293443))) (node (node (node (lf 110512261111941) (lf 3326269) (lf 110512261111941) (lf 110512261111941)) (lf 8560081976655523119240) (lf 14295801989) (lf 15638257833)) (node (node (lf 99516339658901) (lf 3285391) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766673) (lf 14832771277) (lf 2007219)) (node (node (lf 972865490711134344) (lf 126455112319016) (lf 972865490711134344) (lf 972865490711134344)) (lf 66524279136281) (lf 103367511432038939215151126) (lf 8523833435)) (node (lf 10625612834976674545680) (lf 35738356211743) (lf 139103053652125) (lf 3490067))))) (node (node (node (node (node (lf 155655) (lf 3227927) (lf 155655) (lf 155655)) (lf 106113677910169) (lf 34638307647519) (lf 1826911)) (node (node (lf 15944059559941) (lf 3350935) (lf 15944059559941) (lf 15944059559941)) (lf 483373) (lf 56630687899719) (lf 1908905)) (node (node (lf 99516339626117) (lf 3252619) (lf 99516339626117) (lf 99516339626117)) (lf 12953460881) (lf 8707854109071898083468) (lf 2056419)) (node (node (lf 10404368998033204142098) (lf 109963242962996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119913) (lf 122609976631495) (lf 16980599003))) (node (node (node (lf 13221568645) (lf 3211553) (lf 13221568645) (lf 13221568645)) (lf 99517145063557) (lf 140200686117039) (lf 1859683)) (node (node (lf 927837191354318991) (lf 3457353) (lf 927837191354318991) (lf 927837191354318991)) (lf 12685025453) (lf 1035941177416278150) (lf 16980484301)) (node (node (lf 47830836371475) (lf 3359103) (lf 47830836371475) (lf 47830836371475)) (lf 29140480991253) (lf 16040714383) (lf 16712114357)) (node (node (lf 33537319477269) (lf 138551351017536) (lf 33537319477269) (lf 33537319477269)) (lf 12685107355) (lf 66526426865689) (lf 1139548160517701820))) (node (node (node (lf 13355786375) (lf 3522857) (lf 13355786375) (lf 13355786375)) (lf 56628540137479) (lf 4362575921) (lf 57731273252903)) (node (node (lf 10403094675) (lf 3359063) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 119311039013061) (lf 140203773255855)) (node (node (lf 118209782161559) (lf 126454038577176) (lf 118209782161559) (lf 118209782161559)) (lf 1098981675319459988) (lf 5839151123) (lf 7986798647)) (node (node (lf 52231030431771) (lf 139653412798566) (lf 52231030431771) (lf 52231030431771)) (lf 68723570810909) (lf 1117012018828214424) (lf 8523849849))) (node (node (node (lf 79791760533807327459983364) (lf 3506485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 22542605918217) (lf 46734412128261) (lf 1908841)) (node (node (lf 46731190509573) (lf 3228003) (lf 46731190509573) (lf 46731190509573)) (lf 26941189333009) (lf 1794255) (lf 974899)) (node (node (lf 84628054252200188107194376) (lf 105563719991326) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1107989974220062870) (lf 121510330671253) (lf 113643491687329514818043960)) (node (lf 35736342749213) (lf 103915996946589) (lf 51133398294557) (lf 3547567)))) (node (node (node (node (lf 9798992004) (lf 3408153) (lf 9798992004) (lf 9798992004)) (lf 106113677893777) (lf 96114251527134608856891438) (lf 52232641437727)) (node (node (lf 9887797121271134789636) (lf 3547567) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1532079) (lf 12027736546106405347334) (lf 16712016073)) (node (node (lf 6641530511650192507012) (lf 3473785) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3557187603) (lf 7449731143) (lf 1859763)) (node (node (lf 87421711769747) (lf 138550545711156) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023577) (lf 9076770979996205891734) (lf 16846119099))) (node (node (node (lf 13221798021) (lf 3195173) (lf 13221798021) (lf 13221798021)) (lf 12148121765) (lf 140200551866527) (lf 15906709669)) (node (node (lf 82209907429028706310520840) (lf 3244363) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 15906218149) (lf 44535120453701) (lf 69826438291503)) (node (node (lf 47832447049751) (lf 86871082516496) (lf 47832447049751) (lf 47832447049751)) (lf 93091568025198314593337364) (lf 1513254010252525584) (lf 2007253)) (node (node (lf 51131384569877) (lf 126457259802696) (lf 51131384569877) (lf 51131384569877)) (lf 1548349) (lf 119311441764505) (lf 8523604031))) (node (node (node (lf 13355901063) (lf 3260715) (lf 13355901063) (lf 13355901063)) (lf 96218610196615) (lf 106115691421857) (lf 108203214782563847118798918)) (node (node (lf 1220629) (lf 3539287) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 8560262142083443769540) (lf 16040927409)) (node (node (lf 100615985488007) (lf 92369446043676) (lf 100615985488007) (lf 100615985488007)) (lf 34638307581975) (lf 14698602707) (lf 16712130775)) (node (lf 86440483642843358226989070) (lf 106115557187765) (lf 8255168603) (lf 211114689265728))) (node (node (node (lf 92919001325703) (lf 3473719) (lf 92919001325703) (lf 92919001325703)) (lf 89464347826474012186542088) (lf 13758963909) (lf 66527500509225)) (node (node (lf 86321931657363) (lf 3408231) (lf 86321931657363) (lf 86321931657363)) (lf 11215908654132681342992) (lf 6241787981) (lf 811059)) (node (node (lf 88520954912905) (lf 138549069316126) (lf 88520954912905) (lf 88520954912905)) (lf 31339772813337) (lf 9002984002601856041108) (lf 1121531563521933528)) (node (lf 18143888220177) (lf 7084401006900703232156) (lf 12839492372788972978204) (lf 3178765)))) (node (node (node (node (lf 4630585349) (lf 3244315) (lf 4630585349) (lf 4630585349)) (lf 1351717) (lf 96114251522628260181950494) (lf 122610245099679)) (node (node (lf 918828892453732493) (lf 3342661) (lf 918828892453732493) (lf 918828892453732493)) (lf 4094042157) (lf 127008023060679) (lf 1941613)) (node (node (lf 30238247673875) (lf 3219847) (lf 30238247673875) (lf 30238247673875)) (lf 12282405043) (lf 14027448519) (lf 8121131093)) (node (node (lf 120407060603027) (lf 117659958689846) (lf 120407060603027) (lf 120407060603027)) (lf 8254890043) (lf 48934106603593) (lf 68727731888189))) (node (node (node (lf 2617319431) (lf 3211559) (lf 2617319431) (lf 2617319431)) (lf 1368103) (lf 140200551768223) (lf 1099008067021586628)) (node (node (lf 7674638256168252850312) (lf 3178833) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1433647) (lf 99135754527527676485877828) (lf 17114718439)) (node (node (lf 87421443301523) (lf 85772107743256) (lf 87421443301523) (lf 87421443301523)) (lf 99517816152213) (lf 114912724066449) (lf 8523817079)) (node (node (lf 85837127663781805736230924) (lf 1736788) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570860085) (lf 136903762026697) (lf 140204310388959))) (node (node (node (lf 22541666164743) (lf 3457325) (lf 22541666164743) (lf 22541666164743)) (lf 127004935774343) (lf 106115624304816) (lf 131407277777063)) (node (node (lf 46731190509587) (lf 3342685) (lf 46731190509587) (lf 46731190509587)) (lf 11745419407) (lf 8560262142083443769480) (lf 130857723101360)) (node (node (lf 7895918115861830975622) (lf 109961632350236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 93696104703966975552176150) (lf 51132995510293) (lf 17114783927)) (node (lf 122608365592719) (lf 139100906021045) (lf 16846135515) (lf 3227907))) (node (node (node (lf 110510650499205) (lf 3178813) (lf 110510650499205) (lf 110510650499205)) (lf 97318121808009) (lf 13490495621) (lf 15638257833)) (node (node (lf 117108525670547) (lf 3178861) (lf 117108525670547) (lf 117108525670547)) (lf 12953460911) (lf 7315628109) (lf 2056437)) (node (node (lf 7969714099905612644488) (lf 105564391079976) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023607) (lf 52232641372183) (lf 8523849851)) (node (lf 10625612834976808796184) (lf 35738356244535) (lf 139103053717709) (lf 3326223)))) (node (node (node (node (lf 4630814725) (lf 3490077) (lf 4630814725) (lf 4630814725)) (lf 1315079681447600132) (lf 106115691372719) (lf 140202699579551)) (node (node (lf 96217938927759) (lf 3260743) (lf 96217938927759) (lf 96217938927759)) (lf 7315234853) (lf 118211393151111) (lf 1941677)) (node (node (lf 30238247673863) (lf 3391869) (lf 30238247673863) (lf 30238247673863)) (lf 12282388627) (lf 16040714439) (lf 7852433461)) (node (node (lf 981886983952629915) (lf 139650191573046) (lf 981886983952629915) (lf 981886983952629915)) (lf 8254873627) (lf 48934106505241) (lf 139104127525053))) (node (node (node (lf 4764917767) (lf 3326247) (lf 4764917767) (lf 4764917767)) (lf 30239321546759) (lf 35738356260897) (lf 1099008066618687652)) (node (node (lf 3422724115) (lf 3424597) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 114912455614661) (lf 17114718383)) (node (node (lf 100615985504407) (lf 100065759117336) (lf 100615985504407) (lf 100615985504407)) (lf 1098981675319574692) (lf 1728595) (lf 8523800679)) (node (node (lf 1302559) (lf 2031736) (lf 1302559) (lf 1302559)) (lf 68723839311925) (lf 1117012018962530504) (lf 1148555360443547838))) (node (node (node (lf 22541666230281) (lf 3309875) (lf 22541666230281) (lf 22541666230281)) (lf 1035923583082487942) (lf 106115489988768) (lf 8781695141208057757862)) (node (node (lf 29138736029701) (lf 3342687) (lf 29138736029701) (lf 29138736029701)) (lf 16040452239) (lf 745551) (lf 958563)) (node (node (lf 84628054144109948558278664) (lf 139648446742556) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 855784546461073558) (lf 102762974708232082422267924) (lf 2039929)) (node (lf 8191210140627843072142) (lf 139101174472885) (lf 14967070875) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 3211583) (lf 92919001391241) (lf 92919001391241)) (lf 1044928033423917192) (lf 954875284611965060) (lf 136904835915945)) (node (node (lf 117108525703317) (lf 3342703) (lf 117108525703317) (lf 117108525703317)) (lf 12953460909) (lf 15906513101) (lf 2056439)) (node (node (lf 972865490711117960) (lf 138549740404776) (lf 972865490711117960) (lf 972865490711117960)) (lf 35737953542185) (lf 103367511405016791359471638) (lf 8523833403)) (node (lf 88521357631641) (lf 69823350956087) (lf 995415378645057692) (lf 3522835))))) (node (node (node (node (node (lf 141838207991812) (lf 3277079) (lf 141838207991812) (lf 141838207991812)) (lf 106113677910161) (lf 69823216672815) (lf 69825364451415)) (node (node (lf 24740957921293) (lf 3375425) (lf 24740957921293) (lf 24740957921293)) (lf 483375) (lf 47833655336967) (lf 16712016073)) (node (node (lf 117108525670533) (lf 3375481) (lf 117108525670533) (lf 117108525670533)) (lf 1466419) (lf 5436465223) (lf 2056403)) (node (node (lf 10404369013426501156891) (lf 1474612) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524279119897) (lf 9076798002144061571270) (lf 16980598971))) (node (node (node (lf 11074117765) (lf 3244321) (lf 11074117765) (lf 11074117765)) (lf 12148088997) (lf 140200686117023) (lf 23757373539)) (node (node (lf 927837191354310790) (lf 3490121) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906250925) (lf 1035945575462789254) (lf 16980484269)) (node (node (lf 47832446984211) (lf 3383707) (lf 47832446984211) (lf 47832446984211)) (lf 33538661720085) (lf 8781650092566125265038) (lf 2072821)) (node (node (lf 51129505521685) (lf 139650862661696) (lf 51129505521685) (lf 51129505521685)) (lf 12819325083) (lf 66526426767385) (lf 9335178535360133824700))) (node (node (node (lf 11208351879) (lf 3162411) (lf 11208351879) (lf 11208351879)) (lf 10847144907794660253702) (lf 4362477601) (lf 61029808365607)) (node (node (lf 12013707411) (lf 3408215) (lf 12013707411) (lf 12013707411)) (lf 7449468943) (lf 114912455598217) (lf 1144045712428351662)) (node (node (lf 100615985488019) (lf 136349643374616) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 14430150867) (lf 7986667575)) (node (node (lf 34636696838159) (lf 138555109113976) (lf 34636696838159) (lf 34636696838159)) (lf 68723570745373) (lf 6376104027) (lf 8523849793))) (node (node (node (lf 84122371432583) (lf 3522869) (lf 84122371432583) (lf 84122371432583)) (lf 26940786663433) (lf 1459208065542299652) (lf 66527500755017)) (node (node (lf 46732801187861) (lf 3309923) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605737) (lf 14631420108) (lf 1007715)) (node (node (lf 88520954929301) (lf 117658348077086) (lf 88520954929301) (lf 88520954929301)) (lf 9076653868811560468630) (lf 9003002018649834406084) (lf 1121531563521933528)) (node (lf 18144022437905) (lf 139100905971885) (lf 68725718556749) (lf 3383707)))) (node (node (node (node (lf 1089541) (lf 3473689) (lf 1089541) (lf 1089541)) (lf 106113677861009) (lf 96114251527134608856891422) (lf 69825364418591)) (node (node (lf 86321394720901) (lf 3178821) (lf 86321394720901) (lf 86321394720901)) (lf 12483674284) (lf 118211393167559) (lf 16712016041)) (node (node (lf 7822230220957683957892) (lf 3506553) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3959873587) (lf 5302181903) (lf 1728691)) (node (node (lf 102815008792731) (lf 139650057355316) (lf 102815008792731) (lf 102815008792731)) (lf 66524279021593) (lf 9076798002144061472918) (lf 2072701))) (node (node (node (lf 7231862348606289805445) (lf 3227941) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185285) (lf 105015642808479) (lf 15637979301)) (node (node (lf 82209907429036952849072140) (lf 3260747) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12684992653) (lf 40136939708425) (lf 1648386740300070990)) (node (node (lf 47832446984199) (lf 1179664) (lf 47832446984199) (lf 47832446984199)) (lf 93091568007182266614972436) (lf 14027448521) (lf 2007221)) (node (node (lf 85835946946058649289785356) (lf 136352864600136) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738222026805) (lf 136903762043081) (lf 69827243532351))) (node (node (node (lf 13356032135) (lf 3309867) (lf 13356032135) (lf 13356032135)) (lf 127005338443943) (lf 106115691323553) (lf 108203214782563847118798886)) (node (node (lf 29138736029715) (lf 3178845) (lf 29138736029715) (lf 29138736029715)) (lf 11879702671) (lf 7969930299079227113608) (lf 16040730801)) (node (node (lf 118208171532423) (lf 98966515908636) (lf 118208171532423) (lf 118208171532423)) (lf 93694038668630720082395158) (lf 14430134419) (lf 16712130743)) (node (lf 86441664369572614550798350) (lf 106115557187741) (lf 6376087579) (lf 3162371))) (node (node (node (lf 110511187370119) (lf 3506487) (lf 110511187370119) (lf 110511187370119)) (lf 89464347826477860678582280) (lf 112713432342661) (lf 1908967)) (node (node (lf 99516071190675) (lf 3457383) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783081) (lf 6241755205) (lf 679987)) (node (node (lf 119307817394325) (lf 139648580960286) (lf 119307817394325) (lf 119307817394325)) (lf 66524279136309) (lf 9003002017000365523092) (lf 136905708339416)) (node (lf 35736342732825) (lf 9298023808194401632412) (lf 139103053766869) (lf 3244301)))) (node (node (node (node (lf 4630618117) (lf 3277083) (lf 4630618117) (lf 4630618117)) (lf 29140078370853) (lf 106115691405495) (lf 140202699612319)) (node (node (lf 9961593105863934074886) (lf 3162439) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315267629) (lf 118210990497927) (lf 200118431744044)) (node (node (lf 47830433718291) (lf 3277179) (lf 47830433718291) (lf 47830433718291)) (lf 12550840499) (lf 14966989007) (lf 8121131061)) (node (node (lf 120409073885339) (lf 1490998) (lf 120409073885339) (lf 120409073885339)) (lf 4228341787) (lf 66526426882133) (lf 8389369917))) (node (node (node (lf 4764803079) (lf 3227943) (lf 4764803079) (lf 4764803079)) (lf 30239724216359) (lf 7084410014100092207262) (lf 1099008067021586596)) (node (node (lf 7674638256168252833928) (lf 3211601) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 99135754527523827993837576) (lf 16040911055)) (node (node (lf 100615582834835) (lf 86871619387416) (lf 100615582834835) (lf 100615582834835)) (lf 103915996881045) (lf 14027432081) (lf 8121147495)) (node (node (lf 8117288054694580748428) (lf 1753174) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570860061) (lf 119311307448473) (lf 140203773386943))) (node (node (node (lf 40133852209159) (lf 3522861) (lf 40133852209159) (lf 40133852209159)) (lf 127005875364007) (lf 106115624304800) (lf 128108608413863)) (node (node (lf 46732801122323) (lf 3211615) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 8560262142083443753096) (lf 130857454665904)) (node (node (lf 1253401) (lf 1277980) (lf 1253401) (lf 1253401)) (lf 93696104730989123407757334) (lf 102762974726248130400632900) (lf 16577781975)) (node (lf 7010483411371519295630) (lf 139100906021021) (lf 14832853147) (lf 3252619))) (node (node (node (lf 92919001325701) (lf 3244349) (lf 92919001325701) (lf 92919001325701)) (lf 792726454291169416) (lf 14295867589) (lf 16712016103)) (node (node (lf 117110136283283) (lf 3244397) (lf 117110136283283) (lf 117110136283283)) (lf 106114751766697) (lf 6241755149) (lf 2007267)) (node (node (lf 972865490711134356) (lf 109962437656616) (lf 972865490711134356) (lf 972865490711134356)) (lf 31339772715033) (lf 103367511432038939215151174) (lf 8389615707)) (node (lf 10625612834976808796176) (lf 35738356244511) (lf 121510330736797) (lf 3522833)))) (node (node (node (node (lf 9463472261) (lf 3522845) (lf 9463472261) (lf 9463472261)) (lf 99517413531813) (lf 106115691372703) (lf 140202699514015)) (node (node (lf 113810124972175) (lf 3293511) (lf 113810124972175) (lf 113810124972175)) (lf 4094009357) (lf 127007486173319) (lf 16980484301)) (node (node (lf 47830433718279) (lf 3416479) (lf 47830433718279) (lf 47830433718279)) (lf 12550824083) (lf 13893165199) (lf 16980582645)) (node (node (lf 1286173) (lf 109964048269376) (lf 1286173) (lf 1286173)) (lf 94905178124558541550665754) (lf 66526426882073) (lf 1139548161054703836))) (node (node (node (lf 4765048839) (lf 3375401) (lf 4765048839) (lf 4765048839)) (lf 56628540153895) (lf 4362592305) (lf 1099008067021340836)) (node (node (lf 3422740499) (lf 3473749) (lf 3422740499) (lf 3422740499)) (lf 3154436111) (lf 119311039013063) (lf 16040714415)) (node (node (lf 118208171548823) (lf 105563317338136) (lf 118208171548823) (lf 118208171548823)) (lf 1098981675319574676) (lf 5839167571) (lf 8523800663)) (node (node (lf 52229017165847) (lf 2064508) (lf 52229017165847) (lf 52229017165847)) (lf 35738221912093) (lf 977398781112287384) (lf 1148555359906676926))) (node (node (node (lf 40133852274697) (lf 3375413) (lf 40133852274697) (lf 40133852274697)) (lf 1035927981128999046) (lf 1613893) (lf 9076843046387410583718)) (node (node (lf 46730922074117) (lf 3514795) (lf 46730922074117) (lf 46730922074117)) (lf 8781505959783715618958) (lf 181425459019852) (lf 958547)) (node (node (lf 84628054252200188107210772) (lf 92369580261406) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1107989974220161190) (lf 102762974726248130400518164) (lf 8121147497)) (node (lf 8191210140077751713934) (lf 106115557073053) (lf 9224371956933029675162) (lf 3326211))) (node (node (node (lf 110511187435657) (lf 3244351) (lf 110511187435657) (lf 110511187435657)) (lf 1044931881915957384) (lf 1630279) (lf 128108608430249)) (node (node (lf 99516071190661) (lf 3482023) (lf 99516071190661) (lf 99516071190661)) (lf 11879686289) (lf 14832738501) (lf 2023651)) (node (node (lf 17044376608787) (lf 139649252048936) (lf 17044376608787) (lf 17044376608787)) (lf 35737953542169) (lf 103367511432038939215052822) (lf 8255135803)) (node (lf 88521357631633) (lf 35738356146207) (lf 1135028616763703452) (lf 3178773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272e4da8597136d 0xd761ae870306c9 0xcee19d86fb0689 0xcea1b2c31506c1) (w 0x15ea4e6c105044a 0x109414749cf8a7e 0x1b8c2bc441b8836 0x1f9c46285798afe)) (q (w 0x1e922bfc1631016 0xcb23d2c7a90dea 0x1ea6184871d01c2 0x161a4e8c3db067d) (w 0x23124e9c7530c32 0x1bb41aa49d5924e 0x249c43449d78ca2 0xd4c4edc80b13b3))) (q (q (w 0x3844eec30902be 0x247648f891c93bf 0x18e631c86f70c7d 0xa24203823706a1) (w 0x1f5c415884b0436 0x1c3e787d50fa2 0x1c3432d463f8e82 0x16640af49e18e06)) (q (w 0x1c1c3dc49e38242 0x1a643cf49e58e02 0x27a6394878513cf 0x15ea4f5c9d51015) (w 0x15a24f6c6e50dde 0xd4a2b4c5710df2 0x27be09685718612 0x27c639487830f3d)))) (q (q (q (w 0x27ce29f85950ab5 0x4fc4fac7530b15 0x3bc07f800c93ef 0x2496493892493f3) (w 0x1d1c2ca812d0af9 0x1c042c749fb8a7e 0x11cc2b645898b12 0x364196458f8216)) (q (w 0x1b7c1bf83bb13fb 0x23ec41c49ff8dde 0x280634c898c9073 0xa3a501c6fd0f3d) (w 0x5ea20cc4190846 0x16ec4d54423840a 0x250c503c9bd140b 0x282e3c187a29413))) (q (q (w 0x22e2506c1030ad5 0x1dba462c8c5124e 0x25a23b7c7710de6 0x28460bd8a0f840a) (w 0x282a0ebc42703ad 0x28561ee8a138e56 0x165c2bb88c50ab9 0x1bc250bc53f0e2a)) (q (w 0x1d9a480c7e71202 0x1a4c3b74a198e46 0x1e0c1f387a29437 0x287e21a828e943b) (w 0x28864d585b1136d 0x142508ca111345 0x23fc4644a23892e 0x276442f4a2591de))))) (q (q (q (q (w 0x1d542198360944f 0x28ae48f88ba9453 0x28b64a08687128d 0x18d2517c6990c69) (w 0xdbc1974a318d16 0x17441ce818a9467 0x269c5148990873b 0x28d624a858c8ba3)) (q (w 0x22f251bc71f0ed5 0x8140eb48bd9216 0x242e235856683af 0x283251cc7830f41) (w 0x1ce450b4a0d8e62 0x28ee4018130942f 0x1dba51ec9d9110d 0x1c0c19f4a3f8d1a))) (q (q (w 0x290e17b828e9483 0xd42522c7490ed1 0x15a2161c2c3057e 0xc0422e4a4788d6) (w 0x7660fe81d89493 0xca2519c3091465 0x2632194c3330dc2 0x1e92199c7250e3e)) (q (w 0x1f744044a4b8d32 0x1bec38487a08fbb 0x1f8e3f1881c9013 0x137c42788db1161) (w 0x1af4147481d8512 0x293e3a7876a949b 0x32528c30108a9 0x87c19d4a53892e)))) (q (q (q (w 0x295e35e86d294ab 0x296639583dd0f45 0x15662ac86df0abd 0x157e102842708b5) (w 0x214614487e110a1 0x296e430891f1211 0xd8252ec5470ad5 0x9441ae4a5f8eaa)) (q (w 0x1e8a531c41f14c3 0xa3a532c3e90e56 0x18744fb4a678f0e 0x257e096895e93ef) (w 0x1352402c9051009 0xa3a534c4d309f2 0x247c4304a6b8546 0x29be34f87a494db))) (q (q (w 0x237c4324a718bf6 0xcbc53ac8c114e7 0xc241b48a778aba 0xfa419f4a798e3a) (w 0x29f6125835c94f7 0x2302215c42b051d 0x1c7453b48c191be 0x29fe180828094ef)) (q (w 0x25a2540c20b1345 0x28ac4844a8383fa 0x23ae49388ea950b 0xd8a543c6990da1) (w 0x1b4a544c7010e1e 0x1d541b14a8b8d32 0x2a3e377855c951b 0x1daa427c84f0511)))))) (q (q (q (q (q (w 0x14743634a918e92 0x2a5637d879e9527 0x6562a881950bbd 0x116a2a8c2f90501) (w 0xbe436c4a978602 0xab43694a998d42 0x29ea54dc6910502 0x3253dc3150e56)) (q (w 0x9fa54ec141026e 0x267254fc6910602 0xf8c22e4aa1953a 0x17dc5234aa38416) (w 0x2a96238856c948f 0x2a9e27c84fd0c69 0x18ea554c7210ed9 0x1bbc1964aab88e2))) (q (q (w 0x2abe2da8766955b 0x1f52558c7830f71 0x1c4258ab3920a 0xf541f3828e956b) (w 0x1c55988ac956f 0xc241954ab389be 0x22ec48f88a29573 0x22ee18483509147)) (q (w 0x8b419e4abb86d2 0x2afe3a08aba957b 0x2b061eb83eb051d 0xa3a3efc7e10fbd) (w 0xcfc21487e18552 0x2b0e18a83650682 0x21bc562c8df1195 0x1f444478466958f)))) (q (q (q (w 0x2b2e26f88a91593 0x2afa566c31b051d 0x1d2c3b44abf87fa 0x115a32bc657159f) (w 0x1c8432b4ad1882e 0x2b4e38f87688caf 0x2b5629f87470aed 0x1b4c28a86a309cd)) (q (w 0x1c843b44ad78dae 0x1c8c2d5876695b3 0x2b76563857895b7 0xdb44f7c74713dd) (w 0x2b863c5828e95bf 0x1b5a571cac706a9 0x237c4534ae58a2a 0x204e3f28812914f))) (q (q (w 0x117422d83df0831 0x36c4a74ae78402 0x2ba63928768929f 0x1a45ec8bd1241) (w 0x18d23eac7d70faa 0x85431c47d78e42 0xb4c16584549243 0xcbc377855a95d7)) (q (w 0x1f4447a869695db 0xcf247ac4df1152 0x1f944224aef862a 0x21c63f28870908b) (w 0xcba578c24f051d 0x2bce070836d0612 0xa223f2c7e510cd 0x8b45774867956a))))) (q (q (q (q (w 0x212e4258288956b 0x137a57ac3f30f85 0xf3414748ad915a 0xf941e9828e95ef) (w 0x177a57dc95315f3 0x1e2430b8afd8322 0x2c0634c863695ff 0x2186430891f1019)) (q (w 0xcba581c2a9067d 0x277a582c71d01c2 0x277e3a081190812 0x203c452c8ff1149) (w 0x253e070894e960f 0x18da584c3070685 0x28ac4064b0b8d4e 0x1f443e78006961b))) (q (q (w 0x2c3e4ea885e8fa3 0x203c421c8ff1085 0x1c56487ce9623 0x278c4f5857c8f9f) (w 0x2b2629f87470242 0x1eea589cae30af9 0x2c340af4b158842 0x2c342ad4b178ab6)) (q (w 0x2c6e08e81629633 0xd5a58ec31b0755 0x1eea58fc74707f6 0x1b941a74b218f06) (w 0x46c4b1434f86ae 0x2c8e430832e86af 0x18ea592c30906a9 0x1bbc2be4b2788f6)))) (q (q (q (w 0x2cae06e81649653 0x1f9e3f3886906a9 0x1b6c4088a730659 0x29ce583816290d3) (w 0x135a583c47b0ad1 0x10b43e14b2d88e2 0x28662dc8a18965f 0x162a589c7471625)) (q (w 0x1e2c5974b318a8e 0x2cce088857c965f 0xd64563cac70af9 0xf6457b43598e8e) (w 0x2cd615483ee95ef 0xcb259bc2310681 0x276c0af4a27944e 0x2cee2a3856c9673))) (q (q (w 0x2cf6204812d06b1 0x2cfe36b84fd0da5 0x2b22053c2d5014d 0x18c13742d58b32) (w 0x193437387b29593 0x2d0e34087689683 0x183c2bc4b458e9e 0x19325a3c59d090a)) (q (w 0x2d125a4c57d0dd6 0xbcc57b4b4b8e42 0x25425a6c45b08ae 0x17ac4f94b4f81b6) (w 0x1e84316833c96a3 0x1dbc3b586fd0e06 0xa8c19e4b538e4a 0x2d5615387a10e12))))))) (q (q (q (q (q (q (w 0x116a5abc9eb02b9 0x17ac2ad4b5985ea 0x6040c1881c96b7 0x1d2c33b87688307) (w 0x228e45184ba96bb 0x1d6c0a5854f0b19 0x273c462855a96bf 0xf3c1ef828e96c3)) (q (w 0x2d9617e845c96c7 0x259258ccb1902b9 0x28942be45d18ba2 0x46c2e84b678ca6) (w 0x1ab440e45d18222 0x1bac32846ad8d56 0x2dae390876a96d3 0x16544f988c50af9))) (q (q (w 0x231629f8743090a 0x19424f9c6810edd 0x232c37688df11e2 0x117420e8b629197) (w 0x2d8c5684b6d88b6 0x2db417e82f5051e 0x2db617a8af695a3 0x1d0c2be88cb06b1)) (q (w 0x232e1ec8b6486b3 0x2d4a45ec8bd0f31 0xbf420c4b5387ba 0x23ba5b2c45708ba) (w 0x2c3c19848ef91fe 0x26741b5898e961f 0x2dc6317856c96df 0x10843dd865506bd)))) (q (q (q (w 0x2dce338876e8cab 0x2dd60bd802102ed 0xd0419f83a11669 0x2dde165845a966b) (w 0x2de61ec8af70832 0x115c22e82fb0831 0xbcc04e82de96f7 0xf6457b8b790832)) (q (w 0xbf41474b7996f6 0x115c22e8417083a 0x2dfe3908b5c96fb 0x241a5c0cb690af9) (w 0x1a0c36b4b8393aa 0x2e1e20b828e970b 0xd7a0c7c18f0755 0xcea5c4c7550842))) (q (q (w 0x156a5c5c0210046 0x19a44d64a85950a 0x12c12d4b8d8cda 0x1e821adc2d306b6) (w 0x33419d4b8f8d32 0x29ae1668a6a9723 0xcfc1a2831708ba 0x2e4e30281dc868b)) (q (w 0x1eea5cac1030ad9 0x2e5e3a886630e0a 0x2e6637b870d0679 0x1d4431486b50cc5) (w 0x1bdc38683409737 0x1cc42a38b94973b 0x2e8616887ba973f 0x1b523efc7df000d))))) (q (q (q (q (w 0x2e8e17a845b05b6 0x2dde20e8b7706bd 0x2c5637a86f31629 0x2bda527c725149d) (w 0x2e9622e845b083a 0xd6259bc72f166d 0x12143294ba7890a 0x2eae04d80b49753)) (q (w 0x97221cc3a10871 0x1eec1af86bd0d6a 0x10c42154bad8eaa 0x2ebe16b835e8857) (w 0x1d543c184310f76 0xd9416983629763 0x2ed61478bb3862a 0xd925dbc6fd0f0e))) (q (q (w 0x2ecc21c4bb98eb2 0x2c0c1a0443986ca 0x2eee07f8b369607 0xd92445c88d1115) (w 0x2b0c21c4bbd8856 0x10e618a833f1766 0x1e92561c7551779 0x1d541b24bbd855a)) (q (w 0x2ec455b4bbf8842 0x2b843dd4bb1862a 0x2f0e2ca89ce9783 0x1c4c2cb853f16b5) (w 0xa3c20e8b58978b 0xa3a5e3c3e107a2 0x2d6a5e4c3e107a2 0xfc25e5c71d01ce)))) (q (q (q (w 0x2c825e6c28b051a 0x1eea5e7cbc905a2 0x18a432c4bd18e12 0x2d8629f8b6097a7) (w 0x15da5eac0250ad9 0x107c1ae4bd7890a 0x2086446882097b3 0x262a5edc74916d5)) (q (w 0x251a4c5c93b071e 0x251e4c583850706 0x1f043de86bd15c1 0xc5409e8a289317) (w 0x2cbc50f898a97bb 0x2df250fc7510d6a 0x18f2597cba516da 0x2f7e3cf8ba58e0a))) (q (q (w 0x2b84147842d0f79 0xf741a2845697c3 0x1efc37e87c0868b 0x25ac09689988f7f) (w 0x11e02380a68f83 0x2ba2053c74d15b5 0x16b45cf4adb8e9e 0x274607d89d0973f)) (q (w 0x28ca3d4c36d0f51 0x1cac50e4a338e2e 0x298e0a68a62943b 0x2aaa579c71d15e5) (w 0x1c9c5854aab8e5a 0x2c9e3968b269617 0x2d1a5cac7311729 0x4b458f4b478236)))))) (q (q (q (q (q (w 0x2f7e3938bde963f 0x2d525adc71916b5 0x1c943b84b5587ce 0x2a6e17c8a9a8ee3) (w 0x17424efc36d13bd 0x81c5bd45d18242 0x2d9e3a18b6696f7 0x195239ec73d1681)) (q (w 0x81c5bc46558eaa 0x1f6e3ed80069683 0x1a3e9c7d3000d 0x1fe406040078fb2) (w 0x1fe63fd80c08fb3 0xa22060c7fd0181 0x212414447fb908e 0xa2642682888ffb))) (q (q (w 0xa82423c8530541 0x215c150484990aa 0xb2642c82c88543 0xe7a189c85d0625) (w 0x22a426f439f90e6 0x214e45584de909b 0x137a42ac8af09bd 0x22cc26f48579162)) (q (w 0x2166472862689bf 0x189a42ec8e90c4d 0x239c313487391c6 0x189e47086269153) (w 0x1e02378c9030de1 0x246c3c048ab922e 0x1e0648c8780915f 0xe7a3ecc9270fb1)))) (q (q (q (w 0x247c423439f924e 0x1bc648f86f0908f 0x2042424c8ff1091 0x237c3fc481191be) (w 0x207e446881e8ff3 0x3023fbc88d0fed 0x223415040c1911a 0xb2644682c88543)) (q (w 0x1fea446c913112d 0x244c42647fb9226 0x189e4898626909b 0x2342416c9151059) (w 0x24543e94897922a 0x1ff648a87fc8fa7 0x21ca429c91510a5 0x24144004873922a))) (q (q (w 0x20be482882e9003 0x226a41bc905106d 0x241442c489b920a 0x224647d889090b3) (w 0x1a44ec8fb1139 0x23ec144400791f6 0x215647d88548513 0x224a40cc8db1031)) (q (w 0x236c44f489391b6 0x1f6e46d87da913f 0x220a42bc8db10ad 0x22143fa4883910a) (w 0x20ce44288328feb 0x20f240dc8851035 0x221443d483d910a 0x20a6442882890f7))))) (q (q (q (q (w 0x2f3a442c72b16a9 0x28f4224444b8896 0x219a458c3fb13de 0xcb410c830d0616) (w 0x1a0c59648b38652 0xfec096835291a3 0x94c3ac865e91b7 0x2386438835291bf)) (q (w 0x18dc18b869d07dd 0x1cbc5ce833b0682 0x27ba471c685044e 0xcb2472c40906de) (w 0xc641a048e794b6 0x10ac52f48e9844e 0xdd41c0898091f7 0x2614242898891ff))) (q (q (w 0x241635a86d29207 0xb6c21b49138cf6 0x24563c18ab10f7a 0x15e42a284870fa9) (w 0x182442b49178af6 0x8941a049198c1a 0x247e39583151237 0x249e3e587c91391)) (q (w 0x28f639c8597139d 0x22c61dd83691161 0x196c34e824f15c1 0x1d4435a89130f76) (w 0x116a596c6850c52 0x2f242258b55884a 0xbcc17d8b868897 0x116a5bcc45d08ae)))) (q (q (q (w 0x112c22b4b87883a 0x2f3e014833c8897 0x2f8e2a185411565 0x29b45158a8f0659) (w 0x1e8c1538a66951f 0x16ac3b54a678f4a 0x219a5f2c74d0e46 0x1ef2120c23b0482)) (q (w 0xbcc1474be78f06 0x4543ea42f385f6 0x2fa6383858c85f7 0xd4a0c7c317031d) (w 0x45608a8beb8622 0x2f9a5f6c8431219 0xa1c2094bef8ea6 0x109c4b1440f881e))) (q (q (w 0x10844b74413933a 0x57a209c413083e 0xd4a089c0d10226 0x27642ad86ef0dc6) (w 0x57c406880b1456 0x1bbc1a946e38232 0x2fce3c387a297e3 0x2fd630e842717dd)) (q (w 0x274a5fbc23f0ca1 0x17d44854bf9891e 0x2fee11e83549217 0x1d60478075016d) (w 0x1162035c06b1755 0x107c229408f884e 0xbee08e82fa88a7 0x24b610682011259)))))))) (q (q (q (q (q (q (q (w 0xe4420882891101 0x2eae2d4856a9103 0x20c25fec61b0b11 0x300610e8bff8fb6) (w 0x163a601c7530f85 0x1a8451c458f8e62 0x301e100808e980b 0x216a604c41908b1)) (q (w 0x22d2176c2ed0ff6 0x100c1a8485b909a 0x1d5c24a8586916b 0x22d618788b49817) (w 0x2f9a606c315067d 0x8545844c0f8866 0x11541ec898a9613 0x1bb43284c118842))) (q (q (w 0xae415b834e9827 0x305e15c8350982b 0x1942047c207011d 0xf741a14c19807a) (w 0x16c06f81649837 0xf741ed895a983b 0x1cac1ee8c0c983f 0x306601d8c189843)) (q (w 0x58c611c8131221 0xfcc1a84c258eca 0x30a61cc8410984f 0x73a615c6b50dad) (w 0xf745774c2d8312 0x108422a4c2f8e56 0x2eae2a38baa9863 0x1962619c6b50f7d)))) (q (q (q (w 0x151c2b74c35892a 0x30e629c84d0986f 0x12e261dc3b1035d 0xb40064c3d80c6) (w 0x2c6e02a8b1a987f 0x1f0a620c01904d9 0x1d6c1b24c438d6a 0x311e421826e988b)) (q (w 0x24ca624c8a7121d 0x13fc3004933860a 0xf9c6024c4b8ada 0xbf422c4c058e56) (w 0x313621382011316 0xb8e17182e7109d 0x313e35c82570cb5 0x108460882fd1315))) (q (q (w 0x107422a4c118eaa 0x125c0a9858c98a3 0x10ac3de4c538eb6 0x315e3c18c0518ab) (w 0x155a62cc23504d9 0x106c4c54c5b8a82 0xbd420d8bc098bb 0x81c22c4bc185fa)) (q (w 0x14cc2734c5f860a 0x1e1c3d04c618a5e 0x2ac416d8be098c7 0x9b2632cc0517de) (w 0x17d45374b119622 0x319e43888f294df 0xd3a634c4351315 0x4644edc16313b6))))) (q (q (q (q (w 0xfa45384c6b87f6 0x2d3416d8af698db 0x2d061038b7b1682 0xa3a5a6c3db08a9) (w 0xd8a637c2fd05ea 0x301420d4c5998b2 0x31ce384834098e3 0x139a63ac47f0b21)) (q (w 0x1d145fb4c77891e 0x31e607b800c97ef 0xcfa07bc0f70ad9 0x4441a74bcf979e) (w 0x153c0064c7b8b12 0x31fe35e87ba98fb 0x320634f85f513e1 0x320e35e84350f75))) (q (q (w 0xd0a642c7490ecd 0x4644b345658aca 0x4641fd835292cf 0xfe41218350990f) (w 0x9141aa4c898e8a 0x213c42587db05f6 0x2d400f80b29917 0x2ce125835e803f)) (q (w 0x322a646c6130b0d 0x1c545b04c8b8e8a 0x196432b865a991f 0x1d342d9876a8caf) (w 0x180c27185fe9923 0x180e2da8a3e8bff 0x5f2649c7230ad9 0xd1264ac07901fe)))) (q (q (q (w 0x1d5459043458e56 0x326639389e6992f 0x1d542254c9b8f0a 0x2f1c5be444b8842) (w 0x32760a28176978f 0x327e3a886b51781 0x1b62650c0450949 0x5142c54ca38d36)) (q (w 0x329e33b876c994b 0x2a260a28a890b19 0x32654c74d16d5 0x1a1c5544cab80de) (w 0x32be39789d0995b 0x162c658c51b0949 0xf7434c8a389967 0x106c22b4cb58e56))) (q (q (w 0x28f265cc8cb196f 0x199c4bd4cbb825a 0x2e7431d4cbd92ee 0x1bcc37f863a997f) (w 0x330e30287bc9983 0x18da662c71f1685 0x2f0a663c69d045a 0x18cc2b74bc3825a)) (q (w 0xcfc384870f0f4e 0x18a431b4cc98676 0x33364ea857a9997 0x333e33886290fad) (w 0x16325d7c2db175d 0x1d0c4e74cd18a8e 0x3356238856899a7 0x95c3618bd11711)))))) (q (q (q (q (q (w 0x335e025825c84af 0x1d2c33886290cad 0x45c08f87de8caf 0x22b426f89170ce3) (w 0x1dbc39185be99b3 0x280c5a14cdb8ed2 0x194266ec7210d32 0x121425c4a25944a)) (q (w 0x33862a3856699bf 0x1db2671c73f16c1 0x2f9a672c6870b5e 0x2ebc5704ce78e92) (w 0x33a621587bf0f7a 0x2af2082c105166d 0x23ac5a44abd87b2 0xb2c12e4b4993aa))) (q (q (w 0x2d0e3908b4299d7 0x172e2e385cb0ab5 0x29aa676c1210af9 0xe9e22e8457074e) (w 0x1c42535c9d9120d 0xac2b54cef8c52 0xc6461f4cf18ace 0x57a61fc33b067e)) (q (w 0x1a2413e4cf381b2 0x33de3498ae899eb 0x1efa67cca750659 0x1cb42b54cfb8d7a) (w 0x41c239856899fb 0x310e3a88c4299ff 0x1b04680c4910cb1 0x28c0ee4d038ea2)))) (q (q (q (w 0x776113833a8147 0x34163a886b50f71 0x341e2a385ad13ed 0x3262684c7571869) (w 0x1c9c5c74d0b8f06 0xe9e1d3833a971f 0x23a2686c0e70659 0x8140cd48e98e5e)) (q (w 0x1d5c2c6419b8416 0x344615682329a1f 0x1a64689c3e30f49 0x345e1808aa29a2b) (w 0x28d268cc20502ed 0xf8c3d14a358eae 0x34763798a0a9a37 0x347e35d861f0f7d))) (q (q (w 0x1c9c3c183e10f41 0x23844664d218d4e 0x25604a802e91c3 0x320a691c6810ecd) (w 0x1a243b74d258f06 0x162c28d858c9a4f 0x34ae3468c849a53 0x464696c36d06a5)) (q (w 0x13fc2b64d2f8612 0x312c2b54d318ad6 0x34ce24d89d29897 0x135a69ac7211921) (w 0xcfa69bc46f0a66 0x1d245a14d398e4a 0x34f63908c849a77 0x1d2c6534d3f8d1a))))) (q (q (q (q (w 0x34be2048d2e994f 0x162a6a0c7251489 0x16226a1c587009a 0x351e0a78d45893a) (w 0x2aa26a4c74d15b1 0x1d343b34aa98e9a 0x1a046a44d4b8e3e 0x3536025858c9a93)) (q (w 0x195a6a7c5f91a29 0x17c0b14d518d6a 0x1c6c1b4832c9aa7 0x1b413f4d558612) (w 0x2a963968aa49aaf 0x151c2d487291215 0x356629784d69217 0x1d926adc6cb08b1))) (q (q (w 0xf740ee4d5d8cda 0x358624c84d29abf 0x350a632c75318c9 0x1bc26b1c6fd0e0e) (w 0xc241964d658612 0x35a61ed81dc9acf 0x292a6b5c3010db1 0xf745244d6d87ba)) (q (w 0x33560818cd49adf 0x3bc18c854f0195 0x152c2b54d718272 0x9e4169845a9ae7) (w 0x1a646314d7585e2 0x35de16686d498c7 0x1d926a2c1431a89 0x2a926bcc7150b2e)))) (q (q (q (w 0x18a431d4d7b8a96 0x35fe67c855c9afb 0x360628b85190f7d 0xd4a6c1c4710999) (w 0x15346a14d8587fa 0x33963a68ce49b0f 0x2aa26c4c54f1469 0x2e3a554c5af0d1a)) (q (w 0x1a345694d8b8f06 0x363e2df876e9b1b 0x364629b8093016d 0x364e3c183e9171d) (w 0x1b4a6cac52f0dad 0x360a6cbc6d90a32 0x360e247852f0d06 0x6e26ccc6bf0da5))) (q (q (w 0x33526cdc20b01f6 0x16b452e4cd58b6e 0x11c46704a5d8206 0x36765cc863a99c3) (w 0x162a6cfc23504dd 0x1c2c31a4da18a9a 0x18ec68886349b47 0x35ea6d2c6f90e16)) (q (w 0x1bc0bd4d7b81e2 0x36a6210835c9b4f 0xd026d5c25306c5 0x2a226d6c1030e62) (w 0x2a263ad8043008a 0x2cc26d7c4e30c45 0x19dc5694b318eb6 0x36c639783408cef))))))) (q (q (q (q (q (q (w 0x3bc1a04db3862a 0x2c826dac72f044e 0xaac1194db78d52 0x1d5421983669b73) (w 0x36ce1138db29b77 0xd526dec0e113c5 0x10b40c74dbf93da 0x162c2508c7c831f)) (q (w 0x219a63ec7570b12 0x32241aa83f50176 0xc5c19e4c8986a2 0xbbc5214dc1844e) (w 0x93c178827e9487 0x147402284a89b87 0x19626e2c4cd09ae 0x1d443304dc78ea2))) (q (q (w 0xb41194dc98d6a 0x37361f489529b97 0xd4a6e7c62911bd 0x339236dc6e10db6) (w 0x3a43ef4ce58e4a 0x10ac64b4dd181ae 0xe1c38b8764992f 0x37561d0828e9ba7)) (q (w 0x375e3d1879f0562 0x9da679c1e319e5 0x33826ecc0290042 0x15346464ce18e5a) (w 0x19d46e74c8d8ea6 0x1c141f187a09b9f 0x2fec10d4ddb8dee 0x212c3ed882f025e)))) (q (q (q (w 0xfc2be4ddd909e 0x241c43889d506aa 0x12326efc12f1222 0x308c3b24de18a0e) (w 0x1a243b44de382be 0x2ca6f3c7251bcb 0x18bc5ca4de9883a 0x2c0c561462f9b5a)) (q (w 0x37ae1138c2e9b5b 0x5926f6c0ff123d 0x3240aa4c239846 0x2a240bd4def84a2) (w 0x37ce34f8a389be3 0x37d643688ef0c9d 0xd526fbc70f0681 0x1bf45c74df994d6))) (q (q (w 0x1bfc1138b009bf7 0x1cac3448b0195d2 0x37fe1168b0a9bfb 0x2a92700c20508ad) (w 0x2e3a701c5470b52 0x1d445904e0587ba 0x18a461a4e078d6a 0x32463928c90986b)) (q (w 0x382635486050f7d 0x9b2705c50108f9 0x8146044bed97da 0x1cbc1e68dc09813) (w 0x383e0f681649c1b 0x232c57b841b16b1 0x16dc5524b599972 0x38462dc89f29973))))) (q (q (q (q (w 0x1162709c421152d 0x1cb42b74e1585c2 0x1aec6ca4e1788e2 0x1c8c2da8c849b2b) (w 0x38662dc876e990b 0x165c70dc36f0ec9 0x2b663448ad89c3b 0x1da23b6c74f0ed9)) (q (w 0x20c2de4e1f8e9e 0x3792710c17702e6 0x158c6674de58e9e 0x38963f288f29c47) (w 0x1bc2713c6bd1791 0xeb45254e298ef6 0x38b653a855a9c57 0x38be23a807909a5))) (q (q (w 0x1b1a6c4c1391b11 0x38c636986d90a32 0x28d2719c02d08f9 0xf8c5384a358b62) (w 0x38de38f8a389c6b 0x35ea670c5a919c1 0x1cc452e4d7b8b6e 0x36262d88d8894bb)) (q (w 0x35e2047c305011d 0x1c9c6314d798e72 0x370e33d8dc298c7 0x360a6cdc3db1b35) (w 0x1cbc6e04d838b52 0x29063798a409b83 0x236a4f4c5ef13d1 0x79445848db8e8e)))) (q (q (q (w 0x2c6e1bb8b1a9163 0x33b2643c373190d 0xdb46de4ced8e8e 0x2a3e38e8a8e9b7b) (w 0x323a62bc75518ad 0x1d6412b4c8f8e72 0x2d263a18b4884af 0x33a26efc7471bbd)) (q (w 0x1d1c6df4ce98eaa 0x197437f86609b7f 0x19861c589788cbb 0x323a6dac3191b69) (w 0x10c412b4c8f8b2e 0x38e6038800c84af 0x332271dc21f185d 0x332608483e90bf2))) (q (q (w 0x24225c6cb8d1979 0x2a3e6e98387151e 0x1c5c6e9838711cd 0x38f642e8900997b) (w 0x1b62451c8a30aad 0xca271fc6a105fe 0x17841d6855b14ea 0x2f82720c79f0f42)) (q (w 0x17cc5324e439a4a 0x1a3c5694a658f0a 0x391e28087a49c8b 0x1dac38087030c5d) (w 0x27546df462f8b72 0x1c7c5804dbf93b2 0x39264f58cec9603 0x18dc725c4ff1c65)))))) (q (q (q (q (q (w 0x393634c8cdd0c6a 0x273a607c755181d 0x2a724f5c15f13d6 0xe4c1a84e4f81fe) (w 0x4840b04e518722 0x310a72ac37b1ca7 0xf9c3d24e578f06 0x2f744b64e598d42)) (q (w 0x26344a4899b1392 0x50c09c800c9cb7 0x2c004810e9cbb 0x397e46b8610821f) (w 0x12142be4e6190a6 0x42c63c4e638e86 0x137c2f1855698f3 0x399e3ef87cf1ccb))) (q (q (w 0x39a6093831106a9 0x1ffe3e887ff01d5 0x120456a85090971 0x39b6149821c9cd7) (w 0x3002737c2e90a59 0xa4c06f80e101a2 0x168c137826d02c2 0x2e0c6bc4c0180c6)) (q (w 0x9da738ca3d1707 0x36d40064e73844e 0x49c09787fe9ceb 0xabc6ea4e778242) (w 0x7640db81b905b2 0x1142c441d983b6 0x18242bd40418082 0x228424641db8236)))) (q (q (q (w 0xdc06f82af8fbe 0x3756089816302be 0x1f4c06f84650ab9 0xfc246889910a6) (w 0x37540e0834f022a 0x204c51589d519da 0x2424483860910e2 0x14fc6bc8e711222)) (q (w 0x4561bd811b0e2a 0x119608d81e902c5 0x1db26eac5d30c41 0x3e40064e798d12) (w 0xdf44bc4e7b81da 0x39f62e9862286fb 0x73a61ac6731869 0x92c1474e7f812e))) (q (q (w 0x1bf4384878706c6 0x20541638c2c9d03 0xb1e3ed87d5109e 0x86a616c7d10fd1) (w 0x1c846f2421b97fe 0x3a0e38f8de497ff 0x3a163a4874b1389 0x3a1e3a3812113d5)) (q (w 0x3a2634f85330da1 0x11626aec3851ab9 0x1bb4327420d841a 0x21c447583551d17) (w 0x391a746c911120e 0x1e142fe4e4789fe 0x386a747c7a10f4a 0x389c5904e1b8e76))))) (q (q (q (q (w 0x9fc01182789c4f 0x3a4e2cd85769d23 0x25e254ac7091529 0x5145984947928e) (w 0x3a562cc89ce9663 0x3a5e63e84a50b11 0xcac19680190435 0x182c2408e928437)) (q (w 0x374442e4e938e6a 0x28ea74cc485090e 0x2ec3ff4a3b8fa6 0x23ec1258acc9d37) (w 0x10ac3e14acd86ba 0x1c741dd8d0c9d3b 0x3a862308ab29d3f 0x2f142ab80e501aa))) (q (q (w 0x120429f87130b36 0x1d646d54ea3890e 0x1c1438683aa9b57 0xdb409083529d4b) (w 0x2bb2753c3090e8e 0x244448487e51456 0x3aa602284a295db 0x1232755c66f0cb5)) (q (w 0x22b244dc8ad1136 0x8fc45d4ead90b2 0x3ac623e86389d5f 0x3ace11f8119069d) (w 0x18da75ac1e702c5 0x3840b04eb79b96 0x3aee40981609d73 0x3af61bc823f04dd)))) (q (q (q (w 0x335e1af8cd706c1 0x36fa75fc7510f75 0x1bbc6764ec18242 0x372c31a4ec386aa) (w 0x3c40bc4ec58c6e 0x3b40064ec78272 0x82473d817481db 0x4845f88cec9d93)) (q (w 0x241c4ea891110e2 0x3b2e3a48ad297e3 0x192766c6fb06bd 0x4bc5c04c2d985a) (w 0x5141ae4b818916 0x3b4609f85889d9f 0x3b4e37987030679 0x353276ac24104d5))) (q (q (w 0x13c2524d4d809e 0x3b6610a832a9daf 0x9e2564c3891591 0x8541944edb842a) (w 0x3b7e07e81769dbb 0xcb2033c06702f5 0x312425c4ee1875a 0x3b8e185832a9893)) (q (w 0x2eaa42dc85b0a59 0x3845474bab8e52 0x3b9603184ba951f 0x3b9e425823d0fa9) (w 0x3b0a61ac7571869 0xd60908037006a 0x1f7a761c0cd1b65 0x86431f4ee9807e))))))))) (q (q (q (q (q (q (q (q (w 0x9601285689dd7 0x3882776c107160d 0x1b9c3274eef81f6 0x3bce09787d49de3) (w 0x3b7a77ac5bd02f5 0x47c0b04edf8416 0xfc1374ef780aa 0x3bee24680371df3)) (q (w 0x39c42bb803d1d35 0x27542cb853f0e72 0x378a77ecd79120e 0x15f277fc1e90236) (w 0x1ce477f4f018a16 0x3c0e3e785569dff 0x137c23385c718b5 0x119c7324c5b912a))) (q (q (w 0x1acc3274e65912a 0x3c1e2e489009e0b 0x3c2642a88d30bd9 0x2d428f809b0951) (w 0x1704269409b89a2 0x1ad43a88ab08a3f 0x3c3626e85ec9e17 0x1f7c2be80551df1)) (q (w 0x23643084ef98ce2 0xd741708d9e9e1f 0x25b460f8453083e 0x3732229c99b134a) (w 0x2efc4a94d9f87ba 0x114a6e6c95d12a2 0x26944b6895b0402 0x27145dc899c88a7)))) (q (q (q (w 0x268c1ee84131416 0xadc124495b8e56 0x265a5dcc26d04e2 0x1cac6cf8f11981a) (w 0x1f7c02a81609e27 0x4444ad4f158ce2 0x142c305860d0afa 0x3c5e01f826c92b7)) (q (w 0x3c6608f80550afa 0x395a78dcc21132d 0xa141894e57884e 0x2ee44808f1d843a) (w 0x336441a88310b92 0x1f6c42e80630902 0x48433887cf0fa6 0x27542bb811f022e))) (q (q (w 0x364c4ce4f1f89de 0x111c1384f2192a2 0x3c8e00a801d183a 0x36ea792c4850f9e) (w 0x25b44e48f27862a 0x13bc7924f299336 0x3c947918f1e9e4b 0x1c542ad855d1346)) (q (w 0x244442288130642 0x165c2bb89091456 0x241c4ea853f0e72 0x39c408f81171af2) (w 0x17845254f23871e 0x9bc14182489e4b 0x3cae5dc8e6d043a 0xa0c14c84150891))))) (q (q (q (q (w 0x1056736821d050a 0xc544e08dbb12d1 0x1f2c7944f2d9e42 0x105413682351e5a) (w 0x21f441889a30f92 0x5640ad87d30fb6 0xc8479180db01be 0x44448888451116)) (q (w 0x46c08f81170242 0x3c8e1c78d791ce2 0x3c92794c3dd08b9 0x165c38a855b07ba) (w 0x35e44848a2b0a7e 0x12143e74f2d871e 0x15dc08f81171e3e 0x116278fc4ef13aa))) (q (q (w 0x3cbe6e6841307b6 0x3cc621d84530f8a 0x3cce4cd8bd912d9 0x3cc279ac83d1771) (w 0x8d41708f33178a 0x3074136827103c2 0x3cb478f8015003a 0xc8438a855b0aba)) (q (w 0x28ac48888451026 0x46c09081111212 0x14fc39c85971ce2 0x3cb61c78d79120e) (w 0x1162798c2150675 0xb8404c80ab125a 0x3cc41368271056e 0x1f146e6841307b6)))) (q (q (q (w 0x179c2ab84eb09e6 0x122478d84531cce 0x20d44188f2b090a 0x56c3e987db0fe2) (w 0x33406d80df02b2 0x46c791843b1e5a 0x4440908117023e 0x1ce438a8e710aee)) (q (w 0x211419085970a7e 0x242451589110fee 0xe3c6bc890713aa 0x30f428484de8157) (w 0x15d408b86710f9e 0x9c422389a2925b 0x307400a8845003a 0x172c77b84ef125a))) (q (q (w 0x204c48788a70aba 0x165c38a855b1222 0x35e44848a2b0a7e 0x269a791c0ab071e) (w 0x3c9e4c889651e4e 0x2364796c7c50c21 0x10ec7974f3790aa 0x3cbc3058f369e5f)) (q (w 0x8d40f08f291e66 0x211413882e104da 0x3cca79bcd791222 0x3c8c79b8b5b1e52) (w 0x9c40f0823505c2 0x5400e8c1d04da 0x444090811b125a 0x172c48788a7108a)))))) (q (q (q (q (q (w 0x24444098ef70156 0x1c542ad855d09de 0x2424515853f0b2e 0x2b2a791c38f1af2) (w 0x584285806300b6 0x172c2778f230afa 0x1ce438a855b0aba 0x244440985970a7e)) (q (w 0x241c4ea89091456 0x3c8e055838f1af2 0x194c11a87cb1e4d 0x316c2f685110c16) (w 0x36c47589091456 0x233c3ef811b0222 0x1c5439c89070fa2 0x20d43ed88311e56))) (q (q (w 0x47c06f80d10fa6 0xc8448888450242 0x229c2aa84b70b8e 0x165c1c78d79121e) (w 0x268a793c57502b6 0x3cde3088f298f92 0x2ac2e38f2709b2 0x3443e988d70236)) (q (w 0x3c9e08f8f2301be 0x105413882eb0a59 0x13743038c3d1346 0x15d408d892d0f9e) (w 0x1f6c41888b710fa 0xc84090811f0fa6 0x235c08d8f36882b 0x136426d811f0fa6)))) (q (q (q (w 0x1c547938557082a 0x211444585970a7e 0x229c4848a2b1222 0x2ac1c78d79121e) (w 0x56c0ac80d101be 0x8044b441599e46 0xb847988270882b 0x37341ed84151e5e)) (q (w 0x10ec2e384df0c16 0xa7414c879890fb 0x3cbc1708271043a 0x3c4c6e68453082a) (w 0x155c49685cd0c0e 0x444190853f10fa 0x10ec08d811f0242 0x10ec78d845290fb))) (q (q (w 0x244442286110f8a 0x21f426d84d91af2 0x1f7c46b883102b2 0x165c38a87d30fb6) (w 0x24745158911108a 0x35e448788a71212 0x36c06680ab071e 0x48408880d101be)) (q (w 0x3c8c0ad811b023e 0x1f7c7368f1882b3 0x3cda0adc8331df2 0x2ac2be850b0b8e) (w 0x3440ac815b11ba 0x241c4ea8f2301be 0xe3c6bc8911108a 0x1ce429f85970642))))) (q (q (q (q (w 0xfa43c1895c88a7 0x26fc43eca4b1932 0x56c06d84df0bce 0x241c4ea80df01a2) (w 0xe3c6bc8911108a 0x1ce429f85970642 0x171c229860f0bc2 0x564055857d0a16)) (q (w 0x35e448389d51e46 0x1ce429f8597071e 0x20d44188f2a88a7 0x121c61ec7d30fb6) (w 0x136c62d8063090a 0x242451587c90c22 0x56c46e857d0a16 0x275406f80d10e2a))) (q (q (w 0x35e44888845120e 0x1ce429f8597071e 0x9c410a8db09df3 0x2404183830f05c6) (w 0x1214243885d0fb6 0x136c2e68c5b00c6 0x268c77c87c90c22 0x2ac2be850b019a)) (q (w 0x3440ac815b11ba 0x241c4ea8f2301be 0x1ce41908911108a 0xe3c6bc89091456) (w 0x36c62cb87150a7e 0x8fc75e8e6d04d9 0x3af63ed82af1062 0x26c228fc6830a3d)))) (q (q (q (w 0x270428f899318ae 0x15cc2a9875d0f96 0x14c22f847f02ae 0x15f44848a2b0aae) (w 0x14fc39c890713aa 0x204c23280630e2a 0xe3c2cb8d791222 0x26c411f8b1e9363)) (q (w 0x11940318055055e 0x114c6d8860f1346 0x1814488881310e2 0x142c79180d101be) (w 0x27542cb81590afa 0x1ce41c78d79120e 0x3c4202ac0ab0a7e 0x179c229cc1f0e5e))) (q (q (w 0xc844ea815b09be 0x17b24d8c5c70a7e 0x3c626d8c8d50f8a 0x24444228ddf1612) (w 0x3a2a584c90713aa 0x8fc1a783550f62 0x1cbc584cb09055e 0x26c46d885e7183e)) (q (w 0x171c30888eb10e2 0x56c46e857d0a16 0x2444422890713aa 0x165c190838f1af2) (w 0x36c24d8c7390a7e 0x18444d88ee509da 0x243c45385550b8e 0x15f428580db019a))))))) (q (q (q (q (q (q (w 0x37c068815b11ba 0x2444422890713aa 0x165c190838f1af2 0x114a4d8c7390a7e) (w 0x1f1460f872f1612 0x21c423384db0c22 0x22542be850b11d6 0x241c4ea815b11ba)) (q (w 0x1ce41908911108a 0x35e44848a2b0aae 0x165c38a853f071e 0x2c2630384de88a7) (w 0xba4138829b0159 0x1734480830f109e 0x8dc04c8b090c22 0x20d441881f71e56))) (q (q (w 0x1f6c60087f1104a 0x121c0b1885d0fa6 0x18c2428461095a 0x204c4d8855708a6) (w 0x3344848a2b0fee 0x23742be850b01b6 0x37c068871502b6 0x2444422890713aa)) (q (w 0x165c190838f1af2 0x114e21d87390a7e 0x26c64cd8a151339 0xd5420286ed1e09) (w 0x45608a823f1d66 0x307c3978c0d1362 0x23ac43884df0bce 0x2444422815b11fa)))) (q (q (q (w 0x27542cb81db0642 0x1ce41c78d79120e 0x22b2584c5e10a7e 0x3b94600c7d509da) (w 0x229c2aa8b09090e 0x37c06d80cd121e 0x165c0ed857d01a2 0xe3c6bc890713aa)) (q (w 0x9ba584c53f0e72 0x25726d8c26d1cda 0x3c42745c9511822 0x4543978e8b07b6) (w 0x56c47e88eb10e2 0x2444422890713aa 0xe3c6bc87390642 0x137a08ac5970a7e))) (q (q (w 0x155c08a8e8b88c2 0x114c30781db1612 0x33430289091456 0x56c2be850b01b6) (w 0x275406f80d10e2a 0x35e44888845120e 0x14fc2cb8321071e 0x3c844cd41158e72)) (q (w 0x56408a805482b7 0x1564bc80ab1e46 0x2ae00a84af0f9d 0x142c00a84af1595) (w 0x172c08ac57d02c2 0x156c2ae84ef1d2a 0xb0413741598a7e 0x26945608f2483b7))))) (q (q (q (q (w 0x1d544e242c1856a 0x2f7a229c3630eb2 0x114c4cd8b098d32 0xb8c56482350f92) (w 0xc1c185884f0582 0x4442f685c91202 0x3c5446a845f0bc2 0x1f6c4548813033e)) (q (w 0x12145dc8217042a 0x2ac3e988350f9e 0x27542bb811f022e 0x156c78f812109de) (w 0x21144848a2b0aba 0x39c46bc89071222 0x1c5439c853f0b2e 0xb042f18cd88583))) (q (q (w 0x47c08b87cf0902 0x275439c85771ce2 0x156c2ae84ef120e 0x28ac29f85970e2a) (w 0x3362160cd791212 0x15dc24084538bca 0xb043e789570a7e 0x1ce4738811f022e)) (q (w 0x1574277890713aa 0x14fc2cb87150ab6 0xb066bc89091456 0xa541e5828910f1) (w 0x2c14194830b0513 0x6a419448799306 0x111c4c188791593 0x14fc2ad89110fca)))) (q (q (q (w 0x165c6bc89091456 0xca243cc2b70e2a 0x3be64c18ee58f2e 0x3be42218329130d) (w 0x3074136827110f2 0x15741608015003a 0x165c29f87150ab6 0x24443f288451026)) (q (w 0xb066bc89091456 0xb04221c0e1130d 0x1d740ab8055128e 0x9bc15f80ac8583) (w 0x2404185884f05ca 0x17b404681f70b92 0x22a45dc821708a6 0x59424284ad0902))) (q (q (w 0x204c78f80ab0f9e 0x48448887f7108a 0x23543ed843b0236 0x1f4c41a88250ce2) (w 0x15dc08b87d10fda 0x47c48389d50e72 0x156c2ae84ef1ce2 0x28ac29f85970e2a)) (q (w 0x3362229cd791212 0x114c2f187cf0902 0x1c542ad855d09de 0x47c08b89091456) (w 0x1ce42cb85771ce2 0x35e448389d50a7e 0x6a414444538886 0x261c58283290616)))))) (q (q (q (q (q (w 0x3b944c341a98876 0x9b413882b70352 0x30742ad855d003a 0xb0422980df00b6) (w 0x204c2cb853f0e2a 0x28ac48887e5108a 0x1544a38d791212 0x4520d4c75d02ae)) (q (w 0x172c77b89d5125a 0x14fc2ad855d09de 0x204c2cb87390e2a 0x241c4848a2b1222) (w 0x251c6bc890f114e 0x6a43ae815700aa 0x31341ef898a822b 0x15422181148513))) (q (q (w 0xb0602a8986822b 0x144441a864d1771 0x9c415b881d0ffa 0xc2c14a845384da) (w 0xb0458283290dda 0x13bc00e857504e2 0x15742e58e5502c2 0x406f805b0ab6)) (q (w 0x1ce438a81a9022a 0x211440985970a7e 0x242451589110fca 0x251c6bc890711d6) (w 0x1563ae815700aa 0x2f744b4411592f2 0x2b0a0d4c9971382 0x26944c889a7143a)))) (q (q (q (w 0x20ac41b8f2a8583 0x29ea256c84d115a 0xd2c6d8487981f6 0x20f4795492d9202) (w 0x20f6313885d1056 0x49c09281a9130d 0x6a601e84ef0f9e 0x20f448085c90959)) (q (w 0x24b2256cc3d017e 0x20f642e88310b92 0x49c3ef87db09be 0x12042578485095a) (w 0xf4277853f0352 0x2704546815a8353 0x2634685898e82b7 0x2404183815a895b))) (q (q (w 0x73a0adc5c90bca 0x25c0f2818307ee 0x20143fa85ed0262 0x22b426f881d119e) (w 0x3cd442e4097909a 0x73a324c26d0c92 0x4c40f283f70302 0x225c3fe87dd0bda)) (q (w 0x12245dc88351076 0x19240ad80970a1e 0xadc01e81110a7e 0xb9c175826d046a) (w 0x19cc6e4409784e2 0x26ac4e089bb02b7 0x12b404b823f0fbb 0x7413682351346))))) (q (q (q (q (w 0x6a40018463002a 0x20844228e710e2a 0x11fc27785e11222 0x35e448389d50aee) (w 0x3ca429f87390b2e 0x3ec18a8dac812f 0x269c6e689910e5e 0x7413641a99306)) (q (w 0x2ac242823f0f9e 0x118c2408ab28feb 0x20163e589a28ffb 0x28ac2ad855d012e) (w 0x165c6bc87151212 0x25e08a89430a7e 0x261c44bcd6d137d 0x20f24a3c5e1125b))) (q (q (w 0x118c3fe87df0fb6 0x49c3fa80ab0a7e 0x296241ec4ef007a 0x2efc1b189c90dfa) (w 0x260250ec9b1062a 0x287650e898f1b52 0x261c4df8a151381 0x366c1ed83a6960b)) (q (w 0x373454083a781f6 0x1f725eec9870876 0x1ce42cb857708fe 0x9b411a8c1d8a7e) (w 0x20f43fa87cf003a 0x1c543e28bdd024e 0x178448888450222 0x27542bb803d09de)))) (q (q (q (w 0x1ce42cb8d79120e 0x20f64a38e710a7e 0x2ac09387c517b9 0x25c4a38bc5107a) (w 0x178408881151286 0x28ac2ad855d09de 0x15dc01e87151212 0x165c6bc890713aa)) (q (w 0x25e738853f0e72 0x20f6244823b1039 0x21e64ae88791339 0x24ec4a48cb51295) (w 0x2f762108360928f 0x255c2f085eb112d 0x225e18a872f13a2 0x318c11686fd1769))) (q (q (w 0x26fc1ee8c2f171e 0x4445df89c10f8a 0x268c4cb8897191e 0x225e08a89871286) (w 0x274620b841d051d 0x2edc5c74bb586c2 0x19841bc8896989b 0x17a45594097812e)) (q (w 0x310244bc0e50bca 0x641384c418022 0xc545464cb58022 0x250c43c899719b3) (w 0x249c66c899a90f3 0x216c25d49278f96 0x21e4493485b8902 0x4400c826d046a)))))))) (q (q (q (q (q (q (q (w 0x211473881111dfa 0x19243ccd791222 0x924171826f015e 0x12240e783ff07ee) (w 0x225c283850f0902 0x1f4c3ed87eb106a 0x69c0d581a11476 0x211405d887901ca)) (q (w 0xf448887f71042 0x35e448389d50aee 0x39c429f87390b2e 0x26ec0ad89aa8343) (w 0x26fc2f385e310b6 0x8d411f887d1382 0x6465a826d05d6 0x15542f08efd0022))) (q (q (w 0x243c4538911108a 0x1ce42cb857708fe 0x241c4ea81a10a7e 0x1784685415b9af2) (w 0x225c244885c8343 0xfd41a487811202 0x6b40d3853f0892 0x1f6c3ef85eb0bca)) (q (w 0x69e01e80bb01ca 0x26fc0d5c1a11381 0x268c0ad85eb035b 0x56e04b81151e52) (w 0x1eca0e7c7c5137d 0x92626e877b0d62 0x250a1a4c2e51095 0x32ac2de43f7822a)))) (q (q (q (w 0x30240bb81730456 0xc6419d8969040a 0x8ae39583dd067e 0xfdc19f831718de) (w 0x1cac1ee8f1b1976 0x3342b985530eba 0x39c40888321012e 0x3ca46bc890713aa)) (q (w 0x3c6c0e74507839e 0x141c33083791346 0x141e1908097019a 0x1e0610b82950651) (w 0xcb214bc29704e1 0x9223f5c30d1c56 0x18fc3fe82870806 0x85c47e87cf0fea))) (q (q (w 0xc240938a330fbe 0x24443f2884510e2 0x27542bb803d124a 0x13bc7388739120e) (w 0x165c38a855b0aba 0x35e44848a2b0a7e 0x216e71583288493 0x1ff474c877b1201)) (q (w 0x21e606b853f08c2 0x30f243ece991201 0x143435849278036 0x1df41a887b3047e) (w 0xa1e1438403061e 0x18e431486831205 0x141c4c346b18c7a 0x28cc10c82489207))))) (q (q (q (q (w 0x1ecc15d81da8493 0x2404185884b0816 0x2ee442e85c9042e 0x1f3c05584850ffa) (w 0x13bc4928911108a 0x28ac38a855b0aba 0x20d43ef87d51212 0x27542bb803d0fa6)) (q (w 0x1ce42cb8d79120e 0xf451d8e710a7e 0x35e448389d50aee 0x39c429f87390b2e) (w 0x12145dc41db8fd6 0x2bc616440b895e 0xa7c604c2710fd7 0x1df43d9429f852a))) (q (q (w 0x143c14f83cb0806 0x21dc6f082af0a1a 0xa7c195450f8faa 0x100c4258099042e) (w 0x13ac1578eaf080e 0x225443c846709b2 0x3a43ea87f31ba2 0x18fa43cc30901ae)) (q (w 0x76a61ec309042e 0x178448887e50432 0x14fc2cb87150ab6 0x216c6bc89091456) (w 0x156c2f089110fca 0x28ac29f85970e2a 0x1f941248d791212 0x265a0edcd791222)))) (q (q (q (w 0x39c4ab8a81178e 0x92621d894303b6 0x5d428784ab0b79 0x9c41358053047e) (w 0x30f419583cb052a 0x32ec184828703ea 0x2a0441388770492 0x255c3ea88a111fa)) (q (w 0x39c07480d71ba2 0x240c4a181db019a 0x1d743c78f290876 0x4542b987150aa6) (w 0x1f9442288710222 0xf449289110fee 0x35e448389d50aee 0x39c429f87390b2e))) (q (q (w 0x9262f283ca83b7 0x261a0edc1db039d 0x76e28381db070a 0x212c41e88371771) (w 0x117c584428784da 0x1ad43148dc68a0f 0x27244e1850f8cde 0x12143fe85e30a0e)) (q (w 0x13bc2f082150f9e 0x102c3e7450788fe 0x21143e988350a0e 0x156c2ae84ef1222) (w 0xf438a89091456 0x35e448389d50aee 0x39c429f87390b2e 0x292c4df4507870a)))))) (q (q (q (q (q (w 0xc3419683ad0f2e 0x92241bc5e1070a 0x11143fd828710ea 0xc2c3cb8781056e) (w 0xcbc194826d04e2 0x13bc2838219002a 0x27542bb8837007a 0x156c2ae8739120e)) (q (w 0x14fc2cb89091456 0x35e448888450fca 0x92638a83851ce2 0x119a283c75517b9) (w 0x234c42688910902 0x1e0627785ed119e 0x1e5e24084851d59 0x2b2c44784890c4d))) (q (q (w 0x1e54480879708ce 0x25a3cbc4ef0f02 0x1122124c1db0492 0x9bc1ff8c2d03d6) (w 0x1f6c3ea82e31096 0x342c4e043ff8482 0x1f2c0d647fb937e 0x20de5cd89c2835b)) (q (w 0x3a6448087910f99 0x20f6192892b0a7e 0x399448084891151 0x1e4629f85e70f22) (w 0x216e4a883e31321 0x20f43c8c7910f99 0x165c39c8715064a 0x35e44848a2b120e)))) (q (q (q (w 0x3a406b87db070a 0x22b2448cdd11256 0x1f34481c5e70bc6 0x374449587d50902) (w 0x1f72584c0d701d2 0x1f76422826b046a 0x1f741a4c2e90691 0x39942448bb9185a)) (q (w 0x14fc18587cd0bce 0x11fc4848a2b0b2e 0x20d46e8892b0faa 0x2c2406b80e90fa6) (w 0x35e448888451122 0x2c243c88715070a 0x241c2cb87390e2a 0xe146bc89091456))) (q (q (w 0x24ac07480d70fb6 0x6b601e81ad1ba2 0x1d54314866f0cbd 0x1f763e5899b1386) (w 0x18f43148ac112b1 0x22463938699171e 0x1f744e44b0988be 0x9bc15a82351612)) (q (w 0x1dcc3bf82e31096 0x3a6423088ad1202 0x1c542408485095e 0x241c073853f0e72) (w 0xe146bc8911108a 0x85c10a87cb08fe 0x1a0c31c47dd864a 0x8544d58b098d32))))) (q (q (q (q (w 0x1f543ee89bf1737 0xf407480d70fb6 0x28ac0d6855708be 0x14fc1c28d791212) (w 0x1f763e585970e2a 0xc8c171884707fd 0x3b521ffc7db0616 0xcac22283b9075e)) (q (w 0x13c427982af07fe 0x1f7420587cf09b2 0x24443f288451116 0xf43e988351476) (w 0x6b42ab80d701d2 0xe146bc89091456 0x15dc2cb87150a7e 0x39c439c890713aa))) (q (q (w 0x165c29f83851af2 0x24043bb87cc87ff 0x120474c8461115a 0x25023eec3250a7e) (w 0x5cc28f484782e6 0x11fc2b985530eba 0x1ce448389d50aee 0x2424515855708be)) (q (w 0x14c2cb87150a7e 0x9bc0f08053108e 0x193c16282bb058e 0x1de4373884b0482) (w 0x211408887cd0f32 0x23ac48e89111042 0x13c426d87d51476 0x155c3e784d9055e)))) (q (q (q (w 0xf438a89091456 0x241c4ea85771ce2 0x14fc39c85971af2 0x85c19387dd0577) (w 0x3a406b87d5019a 0x155c01e8dd11256 0x241c4ea8577035a 0x24245158e710e72)) (q (w 0x1c5429f83851af2 0xb1e07383ff0b2e 0xabc15d83b50481 0x28ac2ab87cf09b2) (w 0x39c401e87151212 0x35e448389d50aee 0x14fc39c8597070a 0xf0c150451f8f9a))) (q (q (w 0x13cc278826b0a3e 0x1f4c41a840b0f9e 0x15dc01e8911108a 0x39c439c890713aa) (w 0x35e44848a2b0aae 0x165c38a853f070a 0xd2461648478f9a 0xaec28f83b504da)) (q (w 0x1f4c41a840b0faa 0x1c544848a2b0aae 0x27542bb8e71007a 0x14fc39c8597120e) (w 0xe146bc8911108a 0x39fa15dc8470f9a 0xba40c4840d03f6 0x211c15d82850506))))))) (q (q (q (q (q (q (w 0x1fcc43f8a3b1042 0x13643ea8827102a 0x20d420587cf09b6 0xf448888450fa6) (w 0x1ce448389d50aee 0x242451585571ce2 0x1c5429f83851af2 0x24ac06682c70b2e)) (q (w 0x35c074803d1ba2 0x241c4ea8577035a 0xe146bc8e710e72 0x39c1ff85970a7e) (w 0xadc616826c835b 0xaee3ea884b0692 0x6b2163c3b51dc5 0x6b612481db022a))) (q (q (w 0x76c2f0815b0959 0x11240e181b282b7 0x87473683bf0536 0xec412042e983ca) (w 0x2bc0e38449077e 0x794138826b185a 0xb8c0c081b2838f 0x13cc15781c7088a)) (q (w 0x102c3e784d909d6 0x79441a883105d2 0x3a6c51d87d30fb6 0x1c540ad85570036) (w 0x1f2c21d81ad022a 0x211444582490176 0x28ac48887f7103e 0x27542bb803d1212)))) (q (q (q (w 0x1ce42cb8d79120e 0x71e3308e710a7e 0xba624284af124d 0xec63ef892b0f99) (w 0xede3bc83b70f31 0x50409b8b370019 0x268c4c38bbf062a 0x71c4a189c1132e)) (q (w 0x3340ed8115035a 0x136478641ad8492 0x9263f5826e838f 0x90612082bb04d5) (w 0x13bc3fe88a91e0d 0xc242cb855b0aba 0x121438a87390a7e 0x22ec13284ba877f))) (q (q (w 0x17b41fa84ed07ff 0x3a6448085c9115e 0x155446a83090a7e 0x9ac11b884a881b) (w 0x11141dc83af0a3f 0xb223f5c3090656 0xb8c1fc82370586 0x11843fe877f1bba)) (q (w 0x103474c85571202 0x120424286af077e 0x242451588710b2e 0x14fc483890f114e) (w 0x23f43ed87150e72 0x24443f28e9f0fbe 0x85c18483791af2 0x157427787ce8587))))) (q (q (q (q (w 0x8fc644440d8ab6 0x13640e38f028d5f 0x103435782af0fe7 0x3a7c3f582170586) (w 0x211443885970f96 0x242451589110fca 0x14fc1bc8d790612 0x23543ea87150e72)) (q (w 0xe5445742c38fbe 0x21f4413c5c90fd7 0x1f94481883d0656 0x35e448383091222) (w 0x1c5439c853f06f2 0xe54425483d8902 0xcac4808237052a 0x1f74454826d04e2))) (q (q (w 0xefc41e8557095e 0x1f944228597090a 0xc244848a2b1222 0x14fc1bc8d79120e) (w 0x1f6c3ea87150e72 0x1f7616187df1256 0x1e4241ec7150819 0x1c5439c89070612)) (q (w 0xb0c3ef892b0fb6 0x35e44848a2b0fba 0x18f23c8c59706f2 0x3772423c7270f3a) (w 0x1b9c3bc864f058a 0x8fc75783b10f32 0x1f3c26c84f1055e 0x85c19387910aae)))) (q (q (q (w 0xc24475891d10e2 0xb0c38a8739120e 0x242451587dd107a 0x4bc1bc8d791222) (w 0x1b9e29f8597024e 0xf0c48082411151 0xc241d88793076a 0x1f74373832b0fb6)) (q (w 0x4bc09381150586 0xc2448887e5108a 0x14fc1bc8d79120e 0x28ca161c7150e72) (w 0x147a1d8c0e90432 0xcac1dc83af05c6 0x99445d451f8612 0x13b41cc83fe8dcf))) (q (q (w 0x15542e485ed115e 0x9ba1ffc0e711aa 0x377411b88bb0572 0x12bc23084df0efe) (w 0x14fc10b83ff0aae 0x9c21ffc4810612 0xf2c2ab8295095e 0xffc1958395104e)) (q (w 0xffe07383090a7e 0x240c3bb8e8b0aad 0xc2474c890107fe 0xffe24088770a7e) (w 0x17263ef88d50fe5 0x24443f283b10585 0x25aa161c3791af2 0x1bfc3148ab71a4a)))))) (q (q (q (q (q (w 0x2e3c34c86b1108e 0x1ac623f88370e4e 0x27145c78629108d 0x1dcc3fd86b11392) (w 0x9bc11a834b1202 0x225c2ab845f095e 0x1ce438a82151cda 0x4b448385970a7e)) (q (w 0x24245158911108a 0x120441883791af2 0x4bc09387db1152 0x225c2ab46b1890a) (w 0x24023bfc271095e 0x22c1a581b3073a 0x155c257846104da 0x1114175844702b6))) (q (q (w 0x1fbc40f812d0876 0x1f6c45487d5102a 0x1204358877f090a 0x76c16180971dfa) (w 0x242451589d50aee 0x49c0978911108a 0xde47388d79120e 0x14fc2cb8115035a)) (q (w 0x24ac3e687150e72 0x49c09781db0fbe 0x22e0d683791ce2 0x1dfc04582e70f99) (w 0x244442287150d62 0x25c77e89091456 0x1f7c49581db0586 0x39c40938115025e)))) (q (q (q (w 0x241c4ea85770902 0x165c0d683791af2 0x3a8a045c53f0e72 0x36c41a589010eee) (w 0x22c2f58557095e 0x244442287151152 0x25c77e89091456 0x1f6c41881db0586)) (q (w 0x39c40978115024e 0x241c4ea8577090a 0x165c0d683791af2 0x1f32045c53f0e72) (w 0x13643e78557034e 0x874135823f055e 0x20c43ef892b0a7e 0x111609781270fb6))) (q (q (w 0x62c61681f10365 0x1f3c26c84db1d7a 0x1ce438a81a70aae 0x4b448385970a7e) (w 0x244440f88451116 0xde46bc89091456 0x4bc09387d5102a 0x24ac14c829b0f9a)) (q (w 0xa14093812f0fbe 0x27542bb8efd088a 0x21144848a2b0a7e 0x35e448389111116) (w 0x1ce42cb83791ce2 0x22bc480418b8e2a 0xd2c15788a909ba 0xa140c5826b047e))))) (q (q (q (w 0x21144458715088a 0x15dc4848a2b1222 0x165c6bc890713aa 0x1f7c77e853f0e72) (w 0x39c409781270fb6 0xbac3e6418b86f2 0x56e21d815a834f 0x241c4ea85770586)) (q (w 0x14fc39c85971af2 0x76c0d683791ce2 0xa6e58289a283e3 0x1f3c2ab85e103e2) (w 0x69c6168ebd09b2 0x244442287150316 0xb0c04b89091456 0x35e448389d50aee))) (w 0x76c29f87390b2e 0x45409387df1256 0x6b41bc8e71025e 0x18b8116)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(15,7674638256168252850309),(18,8117540287059636330629),(26,56830784658962734433836142835762536455),(32,999917878961578119),(35,113260906135695),(42,50779349004302458756079641),(51,7969714099905612619911),(53,62871559003799854343397511),(58,62871559003799854209179781),(69,3407744426338527382975781466873860),(71,1148524020469325969),(74,4138096883630202113681146359382149),(75,3407744426338527382975780057587732),(77,315820256148460409418912161102249963167880),(81,67103020796438582157107350),(83,136904768676053),(85,2804224892711754342406),(89,9076653868811560542377),(96,130869245464505973024653331),(118,707149264137011332),(123,73752444949314404689027219),(130,99517748977797),(135,954862087519248519),(137,693273021504043187489376247827),(138,6198651001501764984857),(172,3813890259493122497546893155188301107986350100),(173,1873431396837248168973348641175763165431365673),(193,23576857594774246954082331),(197,3407751859117066795027376753680388),(199,77078245219249011094184093),(202,9224371956933029240979),(205,8043649699386536173714),(208,17114832989),(212,475415222032776995981106774044),(213,16979574877),(214,415984427043277268429660667945),(227,1567320846287626268),(231,16912474233),(235,77076142159802075190575246),(236,4503239673990855957787666187206804),(237,415986241059241028724246356009),(238,103366241099924),(262,7121298999746992775313),(269,51177630745803016331866063484804546566),(277,344406965732819657512458903179284786085918),(288,27038940069580326979078660048261544201340403630084),(292,14865844342373469631526674712314492913824261934629028945248260),(299,1148544911525994671),(323,1814552550646313900074974005904629177447382508899510845446),(324,77078097798422107887231133),(331,732893450322704615037775151112),(333,990861195576082484),(335,14865844342373469631533481688962044535273465719105768438939652),(336,130870204740245898366582796),(343,30830486416546749686530052),(349,27038940027382987291307516608172175045702564495364),(352,544751652403305787060518387766),(353,228690688366233339739682294446672920780823),(355,93091900318794869966807076),(356,130870278536229392593764366),(362,215427259092119380839597547540),(369,1819489987478298665),(372,27038940047802421913341586416839963956795477737478),(374,2361444477154332344336),(377,106115355779217),(381,1787959290313760772),(393,14905230450026009223186),(404,11363464596172608667668),(409,136905640345652),(413,103366241058964),(418,1139516820744831124),(420,1783457341564592145),(423,11437260579666835849238),(427,6715326459403781218327),(428,17282053251296826546188019068156821526),(429,105014636109975),(430,104465886920854),(434,1107989974220185750),(446,92363339276341),(462,1270082716897075218),(463,124826092160020613624643610),(467,8117436686676826235033),(472,93091752605228492617228293),(475,114852565071885135562367005),(479,37729516226938160112699869512237001485595288158214),(507,6198790622437203173461),(511,3446363439873614180586295853969124632833917221203345412618786475841269109133351588855519297814532),(517,3300910478727759944180449990833265700547887110),(518,56494542798276087805665015453133619204),(519,11732696719620923899934),(521,869299739899117598),(522,106113677893662),(524,106115691282591),(525,140200686117036),(529,7969862721992052097160),(533,140200551833772),(540,628947897897755379059177734292),(545,98961750958101),(549,1148557006153900192),(553,147287522780573062713559578614957088581832923398757462334450499590),(562,693273021577870709375000322056),(598,990890882524741684),(623,224306412503116),(643,1148524020133937302),(647,17114652870),(655,4505289588553670359311806661542366688869425188),(680,1044930232648499336),(684,12544200349672429617172),(687,1148524019664019609),(690,604181540181999570305777287332),(692,990910679573102740),(696,93696104730989123407880214),(700,12617996333166656798742),(703,1906764406486890619787100750528520),(708,999917878962077846),(711,7969952822025367494789),(740,3791295483079789720939944016984602189810941956),(741,102762974739760578751537172),(744,58035006949893827085934615),(767,138553297895580),(769,16711852233),(787,26106183779),(791,9187577555123835412633),(796,129757942939812),(799,421971237652915203154838600619451693973508),(804,49183545459774255349246959020136267782),(810,77078245421935184387170482),(811,16712057063),(814,1071984270166769830),(816,92367097438265),(824,1842020078028251140),(827,139104933036263),(854,38387490413869084560539692),(855,3456776136164562210913729242144156536277090308),(877,11437508280944943357974),(881,157906306158329487247986210662206088093716),(883,6287839149721705668258651084988425),(888,126035018231867610875183154),(926,7748766872050519959116362566647870),(950,1121530463204868279),(951,16712007896),(952,136904768684213),(960,307037240588886133775888777220),(971,37726326915477117235296702726980511166976470777860),(978,139104060407996),(980,11363577188362450542617),(991,140203706269886),(992,8486322015906839584791),(999,2804229396311381688324),(1000,213856219611140),(1001,216055242866692),(1002,218254266122244),(1003,1121526065158439108),(1004,124824616366432827151122451),(1005,222652312633348),(1007,224851335888900),(1008,103916332499109),(1009,3514653),(1010,3547445),(1011,124825944559043676800860182),(1013,15053110685878018850877),(1018,3300651863962746538902743577730923873322549254),(1019,3547409),(1020,129660319644891343849947155),(1022,1825632291587963895034968969199622),(1023,15717068780756244143063044),(1024,3252501),(1026,12885926009),(1028,139104060145843),(1032,3514649),(1033,3547417),(1036,3318043),(1037,3350811),(1038,3320765255823988736044),(1039,3547421),(1040,3547423),(1044,3350817),(1046,3219749),(1047,3252517),(1049,3350821),(1052,3285287),(1057,3481897),(1058,3547433),(1059,9335070436322008604836),(1060,128452353101016640017170444),(1061,217707194990636),(1062,213861052039244),(1063,222105241501740),(1064,224854020571180),(1065,216060075294796),(1066,220458121805900),(1067,222657145061452),(1068,26643054691),(1069,9334903781686459678748),(1070,27381252195),(1072,2531609),(1075,2140029502323630850052),(1076,84931429423264009921380372),(1080,3547447),(1081,26374619235),(1084,6268716995999047309905938436949042010958492950576633687502410496674956531426864046086),(1085,3350845),(1088,38083524784862568542208030),(1089,3350847),(1090,139100369068205),(1093,3547457),(1094,3187015),(1096,76473782345463345558896668),(1097,3318085),(1099,28110661603829374198628358),(1101,30830929165428868883472390),(1102,3285319),(1103,3318087),(1105,19275915537287626663686616996913905672),(1106,3481929),(1107,3514697),(1108,27112816739),(1109,14757962780698666025018),(1110,217709342736460),(1111,15053110685878018850874),(1112,26296534901074886576562205),(1113,51177630745803016331848049086362189830),(1114,93696437024585678647124006),(1117,93696104730989123407880230),(1118,103065538357668497993728060),(1120,3514709),(1122,287233222348656069942127542292),(1125,106115020202144),(1128,972894631460675720),(1133,93694961046367352297766943),(1135,8560329705973257527465),(1136,103669742742809814099181590),(1137,9298023803795214139540),(1138,93696437038111870624899103),(1139,113945538413550667857018900),(1140,99517144924307),(1141,3383655),(1143,3481959),(1146,490941842641748012),(1149,1148518522240204950),(1151,819754096348635193),(1152,124826092412252981700476978),(1153,1783494178157273166),(1154,1148547662922703024),(1157,1139528917520589001),(1161,1148547662855143593),(1162,631425893670432554441829171358),(1163,8052963399303364421297108674592772),(1164,1824010081726464031),(1165,9002826357370692731013),(1166,3416445),(1167,9334876759545986842757),(1168,129757942939685),(1170,3383679),(1174,120959232081972),(1177,1144020420103487504),(1187,7121127828872801714200),(1191,810733700538114069),(1197,31242418841694223067838550851212705002094647050294),(1199,6198817625339981004823),(1203,7895918079571503816727),(1221,1148553159809417388),(1240,66498041341771702936240182),(1253,117661972242521),(1254,846776247090651269),(1255,103367511432038939215175702),(1256,106115691372716),(1257,9408812373322977894598),(1258,3383639),(1259,59489240650537402473281076778280206358),(1260,3383607),(1261,1785005566613209172068741805162504),(1262,19607897943394122334570776875350802452),(1263,314463369482712331315556114457),(1264,1071984270166614182),(1265,693272719272588296476533399572),(1266,140203706269907),(1267,139105000128732),(1268,16980336853),(1269,19608019702233996569353263451172159508),(1270,12617996333166656643094),(1271,93694961032856553415680031),(1272,1148557009039884501),(1273,2040024),(1274,9408839395470833500310),(1275,9408812373322977501337),(1276,99516071190662),(1277,103366367693365725098336287),(1278,762606125262424593148619759641),(1279,11363568183911840456729),(1280,130304208502836),(1281,1139546511787262172),(1282,136903761535048),(1283,119307280253000),(1284,119305065267224),(1285,1148557009576755388),(1286,8117540287063797440665),(1287,106113677860894),(1288,7969682573058013397022),(1289,1148557007965880501),(1290,1148557007965921461),(1291,36573474423088291454156820),(1292,1121531562716471449),(1293,136903694819497),(1294,544751954081358368506525433908),(1295,1148544913472061599),(1296,119307279974472),(1297,64987179143083960426365063),(1298,103669742931986839857840166),(1299,93998262389909286474366996),(1300,1148518522240098454),(1301,3416405),(1302,1049422284114690072),(1303,1139544861714432196),(1304,9003074081740625051817),(1305,11363739315200122454036),(1306,8523364151435908554902),(1307,139104933036248),(1308,1148557009576886460),(1309,16321605477540953080250372),(1310,12618117933655130808342),(1311,16711876809),(1312,135802303979668),(1313,106115355779241),(1314,140204444647656),(1315,7969952819276588228756),(1316,106115489931424),(1317,16980345020),(1318,140203773083820),(1319,136903694672053),(1320,106115624304809),(1321,968384434159108228),(1322,846776247359185044),(1323,1148547662922252463),(1324,1139548159443738805),(1325,3088693),(1326,990910129817165977),(1327,1148522370866495638),(1328,855784545856962695),(1329,869295344739147911),(1330,139102919237789),(1331,9335151500565008490670),(1332,8560262140434176327816),(1333,3088695),(1334,3416373),(1335,139102516781244),(1336,139101979771037),(1337,99437395542479395497361416),(1338,2793781),(1339,1785062519713513823478733091405844),(1340,1785062519713513864012229450694676),(1341,1139511323186667668),(1342,855784546259771542),(1343,1044941227764777096),(1344,88521223381056),(1345,88521223381022),(1346,113945538557683450266664980),(1347,139104194724048),(1348,7969961814377993674887),(1349,139104194724016),(1350,1148518522240155798),(1351,2454463747326441790823180771172377),(1352,140204444647640),(1353,1144045712428294318),(1354,139104060407987),(1355,106115624149152),(1356,1139538263033618601),(1357,1071967223843987592),(1358,100615582834820),(1359,905329639316308104),(1360,9371635123209427206198),(1361,1139516820409262233),(1362,972894631594893460),(1363,1099005867595538637),(1364,16711868617),(1365,1044959372659728548),(1366,93091568128783305247465492),(1367,9187586568371679437001),(1368,1148557009711120606),(1369,3320765255821304053764),(1370,1098981675453817005),(1371,139100905971886),(1372,93091568025198314727579684),(1373,93696104744503220824875046),(1374,1098984424098644141),(1375,11437553318590417379366),(1376,139100905914525),(1377,1148518522441531542),(1378,3514711),(1379,93998336303003415255498774),(1380,762599173791374336295316987924),(1381,3320765255824928448516),(1382,9408695262137929769110),(1383,136905574121703),(1384,106115154313373),(1385,139104933036264),(1386,103366625961301253502320695),(1387,8781695134059420057773),(1388,16712122537),(1389,136904768413877),(1390,11474298200596664598550),(1391,93694961032856003525468185),(1392,140204578291884),(1393,103669742715787666243502102),(1394,1071984268556165296),(1395,106114684543133),(1396,136905708339381),(1397,106115489980583),(1398,7646755650474334818982092440109076),(1399,1098981675453816996),(1400,1040433780048076967),(1401,11363577185613537116185),(1402,9408965512754617892927),(1403,106115557138606),(1404,103915996954781),(1405,7084401004151520624668),(1406,75566055071195379098968221),(1407,9408830389920510238877),(1408,1139547610493132969),(1409,1098977826827509908),(1411,990910679572709509),(1412,139101711401124),(1413,1139538264241578148),(1414,2793753),(1415,103669668946824670403133460),(1416,84930876002919152781393928),(1417,1785067471473744751977227037753366),(1418,1148552611127369911),(1419,19275672138467955724196192034754838548),(1420,19275672138467955724088101795205906440),(1421,84628054247701536751951879),(1422,9224227824150620070042),(1423,93694961046367352297668639),(1424,1148557009711120574),(1425,84931318724783519685705748),(1426,93696104703966975753502742),(1427,1044959372659425413),(1428,103367511405016790554009622),(1429,693273020434118520414937350149),(1430,1148544911324610729),(1431,106115154485408),(1432,8191327264458348617881),(1433,103368729025234195102449734),(1434,623995531359238162279860240532),(1435,99517748904069),(1436,93997229354213564211183636),(1437,9002984003701568995476),(1438,2576083923407838528698169916964895),(1439,130857454641328),(1440,106115020087441),(1441,2040054),(1442,16712106167),(1443,103367843513964111937658905),(1444,1022571721747150195846537592854),(1445,2039991),(1446,869299193835290781),(1447,6715317451105014849557),(1448,841837009925958029095454613524),(1449,1139547609419489461),(1450,1148524019664150688),(1451,103668635803040358059900936),(1452,140200686035104),(1453,102763306749625409193877524),(1454,16712106215),(1455,972895730301067411),(1456,2393611563733162676467502080507924),(1457,106115557081245),(1458,106115489857695),(1459,2231322579062941979623303044972566),(1460,108203214755541698256355366),(1461,16712122584),(1462,106115557138609),(1463,9371765743541136334889),(1464,73753072152125359902728340),(1465,16711999704),(1466,972865490711134341),(1467,9076667379610442653856),(1468,869298094457749649),(1469,106115489849489),(1470,106115490046112),(1471,2040039),(1472,59489889687644719326815724926044258311),(1473,12655011427300108050488),(1474,130855843995824),(1475,869295345209041056),(1476,1148524020133937318),(1477,103366240837765),(1478,1035937876733272169),(1479,16980590780),(1480,103366241058837),(1481,7010483411371250794591),(1482,7969952822025031950489),(1483,9408911461310067622054),(1484,124807187701924),(1485,139101374840869),(1486,124806717800596),(1487,968391031027835033),(1488,9408965512751396298927),(1489,1062963874222170272),(1490,1130537662727880868),(1491,17282053251296826546201529867038933014),(1492,886400735498763035596462563366),(1493,9335043411426850447508),(1494,77078245228254011124416646),(1495,1108016912255041711),(1496,1148557005885464757),(1497,1107986125795221654),(1498,9076667379610442629270),(1499,9335183005420965167254),(1500,49187399129987718734583325122975825926),(1501,99517748945029),(1502,1139531664621674661),(1503,1148524020133961878),(1504,1148553160883183793),(1505,846786653651258485350775316511),(1506,102763306898245296610058260),(1507,139101174423712),(1508,139101174472878),(1509,102763306749625409194074141),(1510,1135011022027219100),(1511,1098981675319574661),(1512,1148553160883159219),(1513,1108016365787996358),(1514,73752444949314401467441285),(1515,846786653983331405525146026057),(1516,869295344537821334),(1517,17114800344),(1518,9408947469215358926998),(1519,1139540462862368932),(1520,9408947485157673500831),(1521,3136320334185749331972),(1522,16711868629),(1523,1148557009710989502),(1524,9261373529272213880982),(1525,93696104730989123407626259),(1526,113945095673670252974342152),(1527,1148557008100319422),(1528,7646760601025529179849719768604697),(1529,1139544860908814523),(1530,1148557007630377119),(1531,108202698242201285109932073),(1532,9408812373322977894601),(1533,767558489734897463723628347399),(1534,7969961827575153287318),(1535,16711606441),(1536,28110846084807848009711620),(1537,9408965508355497582782),(1538,140204712566957),(1539,9408708775685859303581),(1540,14865844342373469631526674712314487962064104793107929348751364),(1541,8523395679932775022793),(1542,1098981675453816980),(1543,1148557008100057247),(1544,1148539963723669685),(1545,108203214755541697383784486),(1546,11437233557518913232918),(1547,767558489734897463724165423142),(1548,108203214755541699262603271),(1549,76473560971027511392895124),(1550,6936995118627541920586728041259080),(1551,869298644079050780),(1552,1139516820879220884),(1553,113944505377854945593819144),(1554,20106967047813607907177487843408920584),(1555,93698798207825464135139366),(1556,96114251792847536963043358),(1557,1148545463832150192),(1558,21761550277852453192908804),(1559,1139516820879220900),(1560,1148524020469522608),(1561,140203236507838),(1562,130857387614409),(1563,9003002018100078477460),(1564,8560194582591139094664),(1565,703169589535524665697258078220),(1566,421971237652915203154949267573095069171716),(1567,9002898420463094104198),(1568,89464347826474012186419205),(1569,1148555359436914878),(1570,968378385771700374),(1571,128452205509049651562856456),(1572,113945095817806883876028424),(1573,623995532318581461697774715028),(1574,9334899278644440826006),(1575,9076843046387410460847),(1576,869298094457880751),(1577,7969961829224622252167),(1578,9408965512753543831724),(1579,1148557008100057269),(1580,49186425769944242720278811128732352520),(1581,67797524091526755435472179186492833796),(1582,1148553159809441964),(1583,869299194304913553),(1584,14631444681),(1585,16980082875),(1586,9408979010357816631455),(1587,2941239),(1588,9408947485157740609695),(1589,1785012994253444884350391602585608),(1590,139101979713693),(1591,12953534641),(1592,1148557006153965749),(1593,1130537659036631188),(1594,9076798001593969721415),(1595,981902929958609095),(1596,117110136283270),(1597,6288096687799387791154188489515046),(1598,8523395679932774531204),(1599,1148555360443285679),(1600,140204712829133),(1601,1148555360443162783),(1602,1148554809748136137),(1603,93696104744499372198453273),(1605,421967249968927848407219898209318868238340),(1606,1148538315999994054),(1607,36573474445607390108893204),(1608,136903627546777),(1609,9187451443338951557268),(1610,7969898762884168753285),(1611,1148557009173799084),(1612,16980590812),(1613,16980345051),(1614,7969961814378463568020),(1615,140203236270257),(1616,1035941177416278153),(1617,127557309145264),(1618,74357129233564152391721113),(1619,136905574113496),(1620,16711876823),(1621,905307647540011140),(1622,136905708208329),(1623,869294245831483545),(1624,1035950523265114246),(1625,4990042280206309504225034221305990),(1626,89464347826477860678443013),(1627,1148524020469432480),(1628,959382182840967316),(1629,103367622112502831582208031),(1630,2454463747326441678224943078383636),(1631,9003056050848098713748),(1632,135805256892580),(1633,1148555360443285599),(1634,16980582646),(1635,1099005867595309229),(1636,1139544860438995101),(1637,1099008067021627556),(1638,124825944730198607066185750),(1639,136905037242564),(1640,9076770979996407218326),(1641,103366958029716727928627222),(1642,990909029500231833),(1643,74357424264358147099312296),(1644,1148518522441482390),(1645,9187586561773401604248),(1646,16980582620),(1647,812120101642945084477869203464),(1648,120960709206217),(1649,2576153250166027710283027342082068),(1650,136903627710645),(1651,1148557009912316094),(1652,1148539963052540076),(1653,1035925232349929606),(1654,103366404595866019574505497),(1655,9224480056519031406770),(1656,9003002018649834406021),(1657,693273020434118519865450110998),(1658,1121489227089215624),(1659,1121531560635834537),(1660,103065206037019005284663316),(1661,140202632265903),(1662,990910679573217428),(1663,8117540287063193264261),(1664,74357719601440902302261449),(1665,9408884439714182586569),(1666,140204511650014),(1667,1148536116774953113),(1668,8781695141208057897161),(1669,17114833116),(1670,762606126184779812882075762717),(1671,8523368657784919343254),(1672,1067452079008948356),(1673,1139540462862344349),(1674,139102986444957),(1675,1139516819939500185),(1676,7969862721992052097172),(1677,9335178535359059861661),(1678,1148557009778081980),(1679,140201625632927),(1680,140204712665261),(1681,136905708437720),(1683,16711876777),(1684,9076770979996205965462),(1685,1148554810553467081),(1686,767558489956258394258014412822),(1687,93696437024583479422345241),(1688,9002984002601856114836),(1689,9408879927867479834831),(1690,16711868569),(1691,8560262140434175819909),(1692,1121499673456427156),(1693,2089209),(1694,140204444549336),(1695,140204444418249),(1696,140204444549301),(1697,9076798002144061571207),(1698,8191327264457945718919),(1699,8191327264457945768071),(1700,2040023),(1701,1139547610493419735),(1702,9076770979996205637767),(1703,139102516682909),(1704,17114800359),(1705,693273021061321329719944331281),(1706,93091900089111838659616788),(1707,8560081976655523029127),(1708,8560262141533687939208),(1709,8818611126460476784800),(1710,930967483902603376592316440617),(1711,1139516820744904852),(1712,70126220906298579530875015),(1713,1130525566757953671),(1714,1032478869355459468289500438581),(1715,93091568025198314727579668),(1716,869294245227503764),(1717,1062977069368484009),(1718,139102986444981),(1719,1139516820744904864),(1720,968373436022988947),(1721,9003002018649833898131),(1722,8560158541147924627616),(1723,1071986467646464175),(1724,13872496536164938457144),(1725,117111478493331),(1726,1099005867930976420),(1727,19275591001400993670946697155134767124),(1728,140201759989950),(1729,118211795869897),(1730,767561212105432901075004178454),(1731,9076798003793396162695),(1732,1040449724912705683),(1733,17114833084),(1734,139104933036233),(1735,9187523501482879549592),(1736,7563957791726800871560),(1737,140204712566941),(1738,1148545462221480112),(1739,129757943029936),(1740,1062977069301235887),(1742,9003056050848568615076),(1743,1139514621720789020),(1744,9076798003793396162710),(1745,1099008067021463748),(1746,8560239617486827618436),(1747,7969898751338826875015),(1748,1148524020133838998),(1749,1040432131183288470),(1751,1144036914724708510),(1752,6004316231097974687095264643186692),(1753,100617462030484),(1754,99517144965267),(1755,1148557009710727279),(1756,810740302977540228),(1757,9408663734191356371094),(1758,84628017489329076144701465),(1759,1022566885453503851782761398294),(1760,103366643851433),(1761,127005338443912),(1762,591805464962424588981524570308),(1765,887308094182588581),(1767,127006882062505),(1768,1842018980395655174),(1769,113643491687322916674248729),(1770,1004424227301474462),(1771,9335178535359059845294),(1772,792726454291046533),(1773,1139540463332106397),(1774,3456776133505964242476671934652583634553421828),(1775,933433389199311043900706537479),(1777,20106967047813607907177487843408920596),(1778,136905573720233),(1779,136905707921577),(1780,9076667379610442653865),(1781,1139516820879220905),(1782,9334876759545986883717),(1783,529893651406141811864989008023),(1784,65289927183388373549236359),(1785,1148557009576632508),(1786,93998336402091954316001318),(1787,1098994319703179412),(1788,113945612182512014228504598),(1789,16980566204),(1790,139104932503721),(1791,1139538264241643693),(1792,869299194304913561),(1793,118211795820692),(1794,139104999710901),(1795,140204712976574),(1796,140200484135007),(1797,1067469673342738564),(1798,106115422920873),(1799,693273020434010430175254290440),(1800,16711852185),(1801,1148524020133863584),(1802,869299194304921649),(1803,990909030104375444),(1804,136904768659609),(1805,113643491678315717419524149),(1806,7626485628130126933109549048455221),(1807,136905574121655),(1808,614082944839078682571887001748),(1809,9187541525227841986773),(1810,2941237),(1811,9408979023550479843517),(1812,1032480380512733986576573022258),(1814,93393799624234754296659988),(1815,8560262138234951377029),(1816,9372008966515296960686),(1817,954875284611965093),(1818,139101979811997),(1819,1148557009912430780),(1820,905316443633033348),(1821,9334921796642577686697),(1822,1022661787384861841762177138738),(1823,1139538263033618577),(1824,2821384590527285573202816272439180496963141652),(1825,9408979023552425853087),(1826,139104933036201),(1827,139101979844796),(1828,84930285846742924660236313),(1829,995412079304810661),(1830,76473745668179870252433608),(1831,824258247880007829),(1832,93696104726487173115076646),(1833,693273021577830176428195479560),(1835,9408979015306088816799),(1836,139102986346669),(1837,76166975773704256911294488),(1838,118207768879236),(1839,14462814859574179905566),(1840,4649007398022665568286),(1841,103366958002694580072947734),(1843,3791296844209257404693797833607582357229977604),(1844,93696104843579114092019731),(1845,56831149707673279064043743775665086472),(1846,1315079681783144452),(1847,101552757571491347288137769),(1848,36573843389496063554945046),(1849,815248300920062088),(1850,815244451555360900),(1851,26296165952668867930267652),(1852,1121530462130856105),(1853,86321931657350),(1854,1144036915731349662),(1856,9335183005420361162902),(1857,139104932520105),(1858,136905774579814),(1859,1906764406487444022121956890583060),(1860,1139541563179376841),(1862,7646760607675248525644175455338518),(1863,76473561164699339545084060),(1864,1044931881915957381),(1865,103367843595028905834700873),(1866,103367511432038389324652566),(1867,549710667369995835210221011076),(1868,29924124151777002802028565),(1870,77078245480485829779841196),(1871,93090424349583742737989661),(1872,222854899623056136557652131844),(1874,1022421581635739802),(1875,11437373172956055117849),(1876,963883583378350217),(1877,1108016365720846502),(1879,767558491468922935149192454185),(1880,71335183601388607151308932),(1881,767553956484439344097144332313),(1882,693273020434019437374643249160),(1883,604186074354930009303074308264),(1884,693273021504043199033845661704),(1885,130869466852455905547681800),(1886,221504549906650244399487647106834637503162430611570692),(1887,1148555359906750654),(1888,1022566885453503851782761398297),(1889,100617462030357),(1890,73753182904654541010337960),(1891,7969961830870668173448),(1892,65287787225962336325009542),(1893,140204713124072),(1894,1108020211259728038),(1895,968378385771577497),(1896,8191327264457341788313),(1897,135802303979684),(1899,1035941177416278183),(1900,93093376058321316486750258),(1901,1044931881915957285),(1902,11363937476332707291156),(1903,7969952812676565639318),(1904,93094261502034655320621076),(1907,143617668984422448746939432964),(1908,1842011282874712068),(1909,3456788378852681344245344732031725977282428934),(1910,990910679572783237),(1911,5030567484122175330022912754393238),(1912,108203399286036679835312166),(1913,14647106637931078631428),(1914,614082944839218294160335487112),(1915,693273021577830168731614085127),(1917,54172044679000361373051270024059551785),(1918,164713947460441350224453671857334356451332),(1919,20106926453279003920856112278397984788),(1920,846786653688156478197937594390),(1924,4575211414528572620828),(1925,140204712976606),(1927,14757962764753532731422),(1931,732891937947944985687117332487),(1933,1139516820744732726),(1934,1000343805319901705229530447876),(1936,9334872255943473020956),(1938,16980082781),(1941,3300910509964962717885223335778096046315454468),(1942,105785621447286267929280542),(1945,76169447826614099730939934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2608772,get4 s2608772 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2608772 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0c3cc86b31de1 0xd24135821d0532 0x3af41db823f185a 0x1f3c26c84f1055e) (w 0x1c540c585eb0aae 0x24745158911108a 0x25c77e88eb1212 0x241c4ea85770586)) (q (w 0x14fc39c85971af2 0x1f7c47e87d503b6 0x45409387db1062 0x6b41bc8e71025e) (w 0x8ac4df408b8116 0x62e4a189a3130e 0x6ca0d3c1f90365 0xc3c7288351072e))) (q (q (w 0x8fc61680a90692 0x136427982af1d7a 0x1f541bc85550f9e 0x6c0ad85568153) (w 0x15dc16180970116 0x39c439c890713aa 0x35e44848a2b03b6 0x1c5429f81ad06f2)) (q (w 0x154c3ae818b0b2e 0x4b408881150ae6 0x211465a82e1019a 0xb0c04b808b1222) (w 0x1ce448389d50aee 0xde46bc81db1ce2 0x56e2cb853f035a 0x22dc3bc8e6f10a1)))) (q (q (q (w 0x216426f88531202 0x13b40ad89030bc6 0x243c45384810976 0x28ac00d8557196a) (w 0xd2c11f82371212 0x2444422801104da 0xb0c04b808b0032 0x76c2cb89d50aee)) (q (w 0xde46bc89071ce2 0x1c5439c853f035a 0x9b411f8235183a 0x6448888450022) (w 0x15dc16180970116 0x39c439c890713aa 0x6b41bc8d7903b6 0x269200cc5970a7e))) (q (q (w 0x2c244cf408b9a16 0x296404589a6812f 0x82c568408b895a 0x56e4a5895d133a) (w 0x156c0c5c1a1137d 0x35e44848a2b0a7e 0x6b638a8597070a 0x292c1d68edd17bd)) (q (w 0x6b44e481db8d32 0x156c2ae85e108be 0x1f942cb853f0e2a 0x35e44848a2b1222) (w 0x2e6c19541ad870a 0xb8c26f830b08c2 0x4ac22487df0fb6 0x35c07481bf0392))))) (q (q (q (q (w 0x726304860d08be 0x7c623084870ff9 0x262c55883a11499 0x2c2431a82a90dfe) (w 0x2e3c34c87270d06 0x7c42be422b8f06 0x35c29f86090392 0x1af432688908393)) (q (w 0x18f436a86250d52 0x12e417082150a52 0xec019826f04da 0x1c9c3c185751476) (w 0xc9420542c38d32 0x17343e98901106a 0x15f40f88e99090e 0x8ac4d581c90586))) (q (q (w 0x181429f8b8f075a 0x35c07488eb13aa 0x155c073845f0f06 0x37420e4c53f0342) (w 0x7c426f857d0256 0x182406b853f08c2 0x7244df42c38c1a 0x222c2cb87390e2a)) (q (w 0x28ac48887e5108a 0x243c45389071212 0x640d683851af2 0x3c5a0d6c9c1022a) (w 0x4ac2be81c9806e 0x183430484df1ba2 0xcc13643978a7e 0x7260e4857d0076)))) (q (q (q (w 0x2b04273842f0145 0x4f40ec87a70322 0x14c62c40a383fa 0x17cc273852f09a2) (w 0x28ec2be847f0146 0x1bfc382870d0392 0x1a0c5848635042a 0x26ac09e87270d32)) (q (w 0x250c4cb895712d2 0x117c29f84e908c2 0x6463e481ac8147 0x178422f81db137d) (w 0x14fc0d6c55b0aba 0x28e43aa885a83fb 0x56c393869917ce 0x56a1dbc9a30826))) (q (q (w 0xb0c4d189ab0456 0x117c0738605076e 0x56c4d343b7937e 0xedc0c5855682b7) (w 0x7f4073815b0a7e 0x34544ab418b93aa 0x30644ac41fd9346 0x18f431286291bb6)) (q (w 0x37442be81c9042a 0x1a6426f8acb03e2 0x39c29f89a30e4e 0x28c22f80d701d2) (w 0x14fc0fe85e10aae 0x35c07480e7019a 0x181c30581ad137e 0x181429f818b0c1e)))))) (q (q (q (q (q (w 0x1c540c888eb13aa 0x6408a85970e72 0x28ac48887e5108a 0xe146bc89071212) (w 0x9e0138db88147 0x12e20c5c42117cd 0xf04194419180b2 0x28ec2be41ad842e)) (q (w 0x49c3e841fd8c1a 0x17b43c088cf0afa 0x49c3fc43b789de 0x144432988a8888b) (w 0xefc26f82371202 0x1f7c61e8ddd1156 0x111400387db081a 0x21c448783b30346))) (q (q (w 0x1ce448383b111d6 0xc2419685cb1bbe 0x1c542ad855d09de 0x2424515853f0b2e) (w 0x24443f28a33042e 0x172c1db83851af2 0x2424515855b0aba 0x24443f283b113aa)) (q (w 0x377c38a8739120e 0x14fc2cb8d790612 0x1b9c25c41a3870a 0x142c28485c907ea) (w 0x173446e8611115e 0x1abc42e89010f92 0x21c446d851f042e 0x229c4848a2b108a)))) (q (q (q (w 0x1c5439c8907121e 0x1f543ed8dd101ce 0xc246ef81a301ae 0x1f941d8853f0b2e) (w 0xede1c28d791222 0xd541dfc23f055d 0x1834161857d09d3 0x35c184853f025a)) (q (w 0x194c16286b28a3f 0x3a64454823f1d5e 0x136c2e68c5b1202 0x14fc18488eb09ba) (w 0xe6445744dd91fa 0x22ec329885d1202 0x24021ccc30911d6 0x99442e832b0fd6))) (q (q (w 0x172425c8399047e 0x184428585090a22 0x13741ccc8dd0612 0x35c3ed8dd101ce) (w 0x17264ea853f0a3e 0x18fc201877d073d 0xe7e1848217064e 0x8fc75787b10ca5)) (q (w 0xa0c04c829e8d5f 0x217448083950796 0xe7c19582838d5e 0x61426f846109d6) (w 0x172443c86070c16 0x23ac4ea851f03ea 0x3744073853f0612 0x205c3e888751046))))) (q (q (q (q (w 0x35c3e987f1000e 0xd541ff83be853f 0x14fc1cc812d0afa 0x3744073830913aa) (w 0x38f21cac0d70faa 0xd541a9823f0f5e 0x15d425a82828733 0x6141cf832b0732)) (q (w 0x13b41ca860f03ea 0x155c2e385ed038e 0x211443883b7053e 0x23ac4848a2b0fee) (w 0x1ce4483890f114e 0x374446a80e70e2a 0x205c3e888751046 0x35c3e987f1000e))) (q (q (w 0x1f941d880190346 0x35e41848ddf1222 0x28c1c2853f0b2e 0x15d427440a3822a) (w 0x1ef43a889ba830b 0x7f426f41a38f06 0xc343e787df0ffa 0x71e2cb853f0e72)) (q (w 0x8ec30886ad0ca5 0x1f7c42c88d7024a 0x137c4568853103a 0x194c13284b883fb) (w 0x23ac44a885d08ce 0xa0e48788a7120e 0xa7e13482650591 0x223c313823b0ca5)))) (q (q (q (w 0x103c14f84b908ce 0x1834141888310a2 0x142428985110c16 0x1e5c480857d03fa) (w 0xcb410b83b50f2a 0x23ac39c81c7065e 0x1f2c5e5890f114e 0x15742e5855b0bce)) (q (w 0x242448389d51456 0xe146bc89110fca 0x71e38a853f0b2e 0x12e413782e50a59) (w 0x121c02c88b70472 0x8e65658853103a 0x56c4cb85071345 0x142c305857d0222))) (q (q (w 0x85c183830b0472 0xa7e39c83850392 0x194c23388931151 0x1444019803b0972) (w 0x8e4480857d0a12 0xcb41da87950f2e 0x71c0e48217053e 0x243c45388eb0e72)) (q (w 0x156c2f387cb1796 0x2754515855d0b96 0x21143f28909120e 0x165c1c28d791222) (w 0x114a0e3c7150a7e 0xc2c1e182b7050e 0xca413682710dda 0x410c8015065e))))))) (q (q (q (q (q (q (w 0x15742e585e7038e 0x211439c87150ab6 0x241c47589110fca 0x35e44848a2b0b2e) (w 0x15f20e3c53f070a 0xe5c3e78a3b0816 0x1ba42aa879909e2 0x7243e988350646)) (q (w 0x35c074853f064a 0x240c51d8f008473 0x14fc0e487d5072e 0xa1e2f380d701d2) (w 0x1c5419282390aae 0x247448888450e72 0x28ac2cb890713aa 0x14fc1c28d791212))) (q (q (w 0x17344804239838e 0x28ec2be81f11d32 0x35c07489d50586 0x1ad4755429f8a7e) (w 0x1ef215bc7510c52 0x265c185c7550842 0x1dcc0ad83239346 0x181419383258f32)) (q (w 0xafc0df80ae872b 0x123413580650afa 0x213c12082bb1772 0xe5419583b50786) (w 0x1f6c1c287390c22 0x1f4c41a87d10fd2 0x136c27584f109e6 0x1f2c14f846709b2)))) (q (q (q (w 0x225445088dd0f8a 0x1fdc3f288451ba2 0x2f2c4ea891d1222 0x3a44848a2b0b2e) (w 0x35e4483823901ae 0x1c5439c853f070a 0x268a032c1c70aaa 0x1bcc37a87bd0826)) (q (w 0x189434a815b0c7a 0x18242e689010f32 0x181429f87390e2a 0x214c1618e5e815f) (w 0x26620adc0e91596 0x104c18587bd0ea2 0x189c48087731346 0x194c23389c1111e))) (q (q (w 0x15f4019803b0972 0x142c28485110c1a 0x3a4475860502b6 0xc920adc53f13aa) (w 0x1814057815b09e2 0x2f2c48788a7123a 0x85422f89091456 0x72419387cb0f8a)) (q (w 0x165c488884513aa 0x241c11c855500ca 0x1c5439c853f1af2 0x641c280a3038e) (w 0x4c42be4065822a 0x137c403850b0c1a 0x3a429f8dd1000e 0x16425b40af81ae))))) (q (q (q (q (w 0x7ec0e640e9890e 0x20740c482e50572 0x9bc42c89010ef2 0xdc01f848b0072) (w 0x206c4ea812b0afa 0x235c79684df1052 0x21142cb890310a6 0x35e448389111042)) (q (w 0x171c38a87390a7e 0x1ad44dd40398bce 0x194c4d184130f7e 0x18342be803b1382) (w 0xe428585110c16 0xa1c10b80af0f96 0x1942ab85c70bce 0x1c540e380d70472))) (q (q (w 0x6430281150e72 0x23ac4ea8911108a 0x165c0518bcb120e 0xe146bc89091456) (w 0x1f7c14140398a7e 0x7f409385090a22 0x1e543cb89010afa 0xcb42f38217076a)) (q (w 0x156c2ae8a330b96 0x28ac5e588eb13aa 0x24443f283b11212 0x377c38a8739120e) (w 0x14fc2cb8d790612 0x8fc3294065870a 0x22ec15c8248815f 0x85c0468ddd046e)))) (q (q (q (w 0x2363e887ed0612 0x1de404687950655 0x7d4057885d1202 0x144430684b50f96) (w 0x240c28585090a26 0x211443885550bce 0x243c45388eb0fee 0x241c4848a2b1796)) (q (w 0x1f546e887150e72 0x19406b87d11046 0x14fc2cb83091bbe 0x35e448887e50762) (w 0x21c426e408d870a 0xec406b87db1456 0x37443e289110fca 0xc242cb8ddf00ca))) (q (q (w 0x1c5439c853f120e 0x4ae1c28d791212 0x23a0adc8dd0c21 0x25643e0893116c6) (w 0x1162047c7bd0ea2 0x25744998a0f16c6 0xad41f9808f1296 0x9a41328ddd0592)) (q (w 0x181439c832b042e 0xd1c3f28871070a 0x23e28885130612 0x8dc45d82b904d5) (w 0x23c19383c3109e 0x268c48087730ef2 0x12e4057806110ba 0x142428884670afa)))))) (q (q (q (q (q (w 0x4ac0ad84d90a16 0x2342ab87cb0a3e 0x37443ed88950f8a 0x6408a806501ae) (w 0x23ac4ea884510e2 0x28c5e5890f114e 0x1f941d889091456 0x1c5439c89071222)) (q (w 0x165c6bc83091bbe 0xe601c83850a7e 0x15f473184af1e55 0x119c3ef80bf00cb) (w 0x269c54e8a8c811b 0x2602047c991127e 0x28745508b891362 0x268a047c08f128e))) (q (q (w 0x17b40d78447125a 0x9c442a88d30bc2 0x5c189839b0726 0x234001801d002a) (w 0x137c418883b111e 0x275439c8857109a 0x172c488881f108a 0x28ac2ad855d09de)) (q (w 0x165c38a8d791212 0x20e45dc408d8a7e 0x28ec403801d002a 0x15f432680bf0262) (w 0x23428585110c1a 0x23ac4ea86ed0e72 0x28ac2ae8911108a 0x165c29f8d791212)))) (q (q (q (w 0x20c478e408d8e2a 0x142c28481908147 0x28c449885708ce 0x23400280010392) (w 0x156c2ae85cb09de 0x243c4228a2b114e 0x1c546bc89111212 0x27542cb853f0e72)) (q (w 0x268c6178986811b 0x32051c9bf132e 0x504626412b8282 0xf7411680ef001a) (w 0x261c0518c211776 0x250c4df89971346 0xc1c051c039022a 0x1984051415b8cc2))) (q (q (w 0x4540ad808c8147 0x35e2046c0390032 0xc1c04689070146 0x5fc09287f8811b) (w 0xb8c0c18c3a824b 0x9b4138823b05ce 0x7400a80171772 0x18440f281250fbe)) (q (w 0x137c784883b11ae 0x5e277885710a6 0x396464c8bb71339 0x396c088815b9a16) (w 0x142c306857d130e 0x5e2f08739002e 0x8545db840b1665 0x1a6472c8c9917be))))) (q (q (q (q (w 0x1f2400b418388be 0x21144878039022a 0x241c4ea8911103e 0x157400c85cb011a) (w 0x35e44848a2b0ab6 0x5e29f85970e2a 0x36c423388931061 0x15f4019803b0972)) (q (w 0x626000850b0a12 0x1646d8803b0af9 0x215c5658831090e 0x260a000c0010312) (w 0x62e4c789810316 0x62c18a8a591321 0x266a0c5c7090e06 0x23c0c5898d062a))) (q (q (w 0x7400a826d046a 0x184409287df001e 0x1bf41b0400f8c0a 0x1e7c20f813d152a) (w 0x28044b089830e4e 0x2642047c93b1302 0x2b2c04781831ada 0x3c30788571076)) (q (w 0x137c784885311ae 0x275445384ef0002 0x156c2f08739120e 0x2424515855d0b96) (w 0x244442287150b2e 0x60e29f8d79121e 0x23c480877314b1 0x4c42be86491346)))) (q (q (q (w 0x60c001801d002a 0x235c007860f1006 0x426f8f0910a6 0x241c4ea88a709de) (w 0x172c2ad85e10e72 0x165c4848a2b0aba 0x243c48888450e2a 0x5c4df853f1af2)) (q (w 0x172c2ad84ef0002 0x229c4848a2b0aba 0x275438a808d121e 0x35e44888845120e) (w 0x165c08a80190072 0x2872007c7390a7e 0x256c4d18653046a 0x15f44c38e5b0222))) (q (q (w 0x142c288860b0c1a 0x13bc0008017001e 0x156c2ae85cb0bc2 0x28ac4ea88eb114e) (w 0x2424483890f108a 0x1ce438a8d791222 0x6408a85970a7e 0xc544c3400f8072)) (q (w 0x3c0518997002f 0x4f40ad400f8072 0x342c4a5899d12de 0x23e54e8ac2811b) (w 0x1cbc18a8b371606 0x26344a4899b1392 0x18340008ab28147 0x20ec03241318c12)))))))) (q (q (q (q (q (q (q (w 0x456580bb1062 0x183400d81311232 0x315c79040658c12 0x8ac4c9415b9382) (w 0x1474368418398ae 0x11840c189c08317 0x28c302853f00ca 0x1ce44c3845f019a)) (q (w 0x241c4ea8911108a 0x6ac2ab890f114e 0x242451580cd0146 0x165c38a853f1af2) (w 0x28ec174857c80cb 0x390a0c8c01b0a7e 0x72410a88470dfe 0x258c6028b8f0322))) (q (q (w 0x14fc3c1818318ae 0x2340ad80d508be 0x270406680a3130e 0x1c540d5855700ca) (w 0x18142cb853f0e72 0x24245158911108a 0x28c6bc890713aa 0x1c1431a4065819a)) (q (w 0x28e37f8634811b 0x1920adc0d5112d 0x3c6c4d140658f92 0x1940668183930e) (w 0x60c4df4065937e 0x6408a80650cc2 0x3e00780cd0072 0x229c09883110249)))) (q (q (q (w 0x4963d7890080cb 0xc23187f50919 0x3c2442980651132 0x4b4306857d0002) (w 0x275448888450e72 0x172c48788a7120e 0x1c542ad855d09de 0x2424515853f0b2e)) (q (w 0x18d2032c3791af2 0x18a434c81838cde 0x1cac6858191938a 0x39842858511015e) (w 0x6fe0938bea835f 0x279a092c311024a 0xd2c2be41c78e56 0x118c00a826d091a))) (q (q (w 0x49448087df003a 0x182c4ea853f1152 0x7400a826c839b 0x71a0face690fbe) (w 0x7d411f81cd0ee6 0x215c42984df1132 0x182c4ea853f0002 0x21c439c8987035e)) (q (w 0x241c4758911108a 0x17842e5890f114e 0x156c2ae84ef08be 0x28ac29f85970e2a) (w 0x1941bc8d791212 0xadc4c44065937e 0x7c415741af931e 0x4425d41c78036))))) (q (q (q (q (w 0x6ae0d58556839b 0x6fc11e823f038e 0x21c438a83fb163e 0x15f44848a2b1222) (w 0x241c4ea8597025a 0x14fc39c83791af2 0x7f63818c5c83f7 0x28e419d833f055a)) (q (w 0x270439589a307ba 0x18140fd89870473 0x18343078065019a 0x36c20fdc9bf0c12) (w 0x90611e823b806e 0x4bc11e823b0af9 0x261a11dc82d0fa6 0x8fc246423d8072))) (q (q (w 0x223c12081f5111a 0x136c62d84671066 0x26ec6028a1e8507 0xa0c731819112d2) (w 0x14fc39c87150aea 0x211443886050b2e 0x27544848a2b1222 0x1cac1bc8d79120e)) (q (w 0x1efa0c8c01b08be 0x194435486ed184e 0x2f82143c23f015e 0x1bfc48a829f9906) (w 0xa441ea879d0c7a 0x9ac10a821d0686 0xc1c187834b05c6 0xa1c42e8d0b1202)))) (q (q (q (w 0x3344758379068e 0x1f7c22f872b0876 0x2ec3e8882b0fb6 0x181438a87830036) (w 0x244442288710032 0x165c2be812f0072 0xde46bc890713aa 0x6444e0853f0e72)) (q (w 0x64601c80190b9a 0x398410ec4610919 0x49c734857d047e 0x236411d889d000a) (w 0x1ce40c8861111ae 0xe400c85970a7e 0x2754488884510e2 0x6c1bc8d79120e))) (q (q (w 0x24bc10181748323 0x80e4a189690b7a 0x39ac15cc05300c2 0x2ec3e782bf8956) (w 0x142c0c4857d0222 0x6c0c882c389b2 0x1ce42b985530eba 0x244442285970a7e)) (q (w 0x243c453890713aa 0x19406683791af2 0x6401c800f03f6 0x6aa08ac23d022a) (w 0x165c38a89091456 0x45429f83791af2 0x4563e489bf001e 0x36c411a8239035d)))))) (q (q (q (q (q (w 0x121c25787d11056 0x8ec46b86110506 0x6464ea86050a7e 0x6440df83f30345) (w 0x3344e0801b0c0a 0x1c1418f0e8323 0x8fc2458e631cd2 0x275429f85750322)) (q (w 0xae46d841918036 0x1f3c48084ab0696 0x20ac30884db0b9a 0x1f7c3e888d710ba) (w 0x44405d812f0476 0x154c0c8857d050e 0x2754302853f0ae6 0x3344e0801b11d6))) (q (q (w 0x14fc2b985530586 0x64600d80cd13aa 0x1c9c0c1c6290305 0xbb20d1c9891402) (w 0x20bc60a83490526 0x7241208efb061e 0x22640e381f11bbe 0x2114438853f0476)) (q (w 0x6c48389d51222 0x227c10e88568357 0x6ac00281251152 0x244443889070a7e) (w 0x6442ba860b0c0e 0x243c453806503f6 0x21c442289091456 0xde46bc89071222)))) (q (q (q (w 0x1d7438a87390b2e 0x155c2f0808a835f 0x14fc4e081910f06 0x165c39c87150eba) (w 0x28ac488884510e2 0x243c45389071212 0x4540fd83791af2 0xe43c7800f00ca)) (q (w 0x22e13180550032 0x292a0c8c4ed0399 0x261c44b81c79b3e 0x1ce42be80bb025e) (w 0x19408a890713aa 0x64045860b0072 0x242451585570bc2 0x1e3c00783791af2))) (q (q (w 0x165c38a853f04c6 0x3c240c887fe839b 0x71a074c0e902b6 0xa4c425419181ca) (w 0x3bec187882f182a 0x22646ef81c90482 0x3a40c8823b055e 0x244442288710e72)) (q (w 0x243c453890713aa 0x1784045860b0c0e 0x35e44848a2b0aae 0x165c38a853f06f2) (w 0x19408a81cd0aea 0x6401c878f001e 0x2122074c26300aa 0x123425d826704ca))))) (q (q (q (q (w 0x21ec428889f0792 0x22a427b84f509da 0x3c241cc82370806 0x2f473481bf024a) (w 0x1ce4074800501aa 0x2444438890d120e 0x19408a890f114e 0x22c30586070072)) (q (w 0x35e44848a2b0aae 0x14fc3c7800f06f2 0x7342ba85970e2a 0xe44c382630032) (w 0x22d41a4400584c6 0x3a63ea8c2d04ce 0xaec1a48295034d 0xd2c480877d073a))) (q (q (w 0x1f5473680e91b62 0x1f444158007102e 0x30240d282a0824b 0x8dc1328099109e) (w 0x24043be87af06a2 0x1f6c3fb884510e2 0x85460d80968323 0x1cac183834b04d6)) (q (w 0x6cc05681f8834b 0x18fc11b82990132 0x1df41ce827104de 0x4940d289010322) (w 0x13ac23084f109e6 0x21c41bc871509be 0x3343fb881f108a 0x205c3ef855508be)))) (q (q (q (w 0x68c00d80bb000e 0x1f7c3f8882510ba 0x2ec0978e770476 0x117c00d81af0afa) (w 0x165c39c853f000a 0x241c4ea8911108a 0x7ec03283791af2 0x45402a8039001e)) (q (w 0x22c30586070f1e 0x2ba002c2630032 0xc1c0c283510f62 0x85404b83dd0686) (w 0x137c23080e904d6 0x181c06681150e56 0x7d422f808b0c16 0x2e043e8882b1b62))) (q (q (w 0x165c48389d511d6 0x8fc39c88711cd2 0xe4032801b000a 0x244442280550032) (w 0x1e3c00783791af2 0x98c01c898704c6 0x31040ad87fe812f 0x39a45c080970aae)) (q (w 0x22c3058005047e 0x1ce438a853f00ca 0x15401c80190b2e 0x28ac488884510e2) (w 0x241c47589d51212 0x1e3c00783791af2 0x395c4c4400584c6 0x22e4b08983131e))))))) (q (q (q (q (q (q (w 0x3aa04bcc291201 0x6fa04cce691882 0x1f7c11b80bd012e 0x25e441801b03ea) (w 0x2eec5818a9d1769 0x26ec18a872f0eb2 0x250c4cb89871346 0xec0198db0815b)) (q (w 0x7247368efb0afa 0xee57b833a8067 0x15401c80cd0159 0x41454e40ad84c6) (w 0x24fc4a983150352 0x121c14140bb9322 0x14fc09780010afa 0x642cb87390e2a))) (q (q (w 0x211443882630072 0x27544848a2b1222 0x35e448788a7120e 0x15cc10140e986f2) (w 0x14c030875d0aa6 0x154088834b1b62 0x35e448888450072 0x3ae13184ab06f2)) (q (w 0xf1c3cc829d052d 0x2ac6d88237109e 0x240418780eb0afa 0x217426f882b0b9a) (w 0x1f7c3e887db0f9e 0x247400c871501d2 0x211448389d51212 0xe41bc8d791222)))) (q (q (q (w 0x1ce429f859704c6 0x1f3c08882be81d7 0x3ac28581890afa 0x14fc2b9855301aa) (w 0xe42cb87390eba 0x334131801900aa 0x241c4ea8911108a 0xde46bc890f114e)) (q (w 0x35600d8555015a 0xa141c886970f31 0x216444188f70822 0x39842e6890110ba) (w 0x39a40df82370f8a 0x142c07487ff017a 0x14fc06a8e770afa 0x642cb87390e2a))) (q (q (w 0x21c413180550072 0x2754484891d1222 0x2b41bc8d79120e 0x144df801b0aaa) (w 0x22740198096817b 0x236446e882d10e6 0x6c4ea861111ae 0x136426d8461039e)) (q (w 0x1ce438a853f017a 0x98c01c80190b2e 0x21144388907000a 0x2b41bc8d791222) (w 0x270415b89ba8067 0x6ac7348097846a 0x1834307891110e2 0x4b42be80190c12))))) (q (q (q (q (w 0x241c4ea85970066 0x1ce405683791af2 0xce13180390a7e 0x171c73085e7137d) (w 0x141318019039e 0x242451580330aae 0x14fc05683791af2 0x310205ec5970e2a)) (q (w 0xe42f58e77012e 0x28ac2ab8911108a 0xcc30587151212 0x6405e850b0afa) (w 0x241c4ea859704c6 0x1ce405683791af2 0x2f600289bf0a7e 0x240c40080970131))) (q (q (w 0x183c30681fb0bd6 0x15401c8739017a 0x155c488884510e2 0x35e44848a2b0066) (w 0x1c5429f80ad06f2 0xce13180190b2e 0x1f144e08a9d177d 0x268c4cb83151776)) (q (w 0x1541bc8943130e 0x250a04bc2630072 0x2a7452f4099941e 0xc543978bbb166a) (w 0x2b64c8893f134e 0x2f64e08c11132d 0x15401c8987015a 0x1413180190c0a)))) (q (q (q (w 0x2b63e2819f019a 0x255a06ac3db1819 0x3544ab40e98416 0x261c05d872f132e) (w 0xe402a80ad0f8a 0xa1a056c0cd04c6 0xa0c30840bb8c0a 0x235c05d850b090a)) (q (w 0x155c00c87c50476 0x211462087ff0bd6 0x2e04131803900aa 0x39a448389d511d6) (w 0x24444388033047e 0x24245158739015a 0x1c5429f80971af2 0x2a412440bb8b2e))) (q (q (w 0x13ac27981c10396 0x4c41a78e630afa 0x207c00c853f025a 0x1ffc48788a70fee) (w 0xe402a88451882 0x27544758b8104c6 0x8fc7348597120e 0x1ce46bc891110e2)) (q (w 0x2a405d89c08153 0x1ffc2f587c50aae 0x8fc7348b811882 0x1ce438a853f015a) (w 0x98c02a80390b2e 0x244442288710066 0x23ac4ea89091456 0x26fc04b8d79120e)))))) (q (q (q (q (q (w 0x2f44c34005800a 0x98c00c86050072 0x385413840339346 0x25a400e83db084e) (w 0x12e420689571382 0x3a42ae817300a6 0x3ec5ac895c812f 0x15f40888127012e)) (q (w 0x4730850b0a12 0x244442280390e72 0x243c453890713aa 0x179c00c85cb0aba) (w 0x165c38a855b01d2 0x2f144d182630a7e 0xde46bc89091456 0x6fa04bc0050066))) (q (q (w 0x2a61888445038a 0x40f887f51135 0x642cb87390a7e 0x244442282630072) (w 0x243c453890713aa 0x15f405483791af2 0x1ce404b812d0c1a 0x27544888871121e)) (q (w 0x642e5855d120e 0x28ac2ad85e704c6 0xcc1bc8d791212 0x1429f85970e2a) (w 0x261c13180551286 0x3a000c2630072 0x64000800f80ca 0x600282630072)))) (q (q (q (w 0x2019c14d06b9 0x64002800f0f8a 0x213a000c2630072 0x1f2c000400587f2) (w 0x61318001022a 0x3e4c380bd1345 0x2be400ccbaf1d39 0xd0419d86f507ca)) (q (w 0x255c3aa831501f6 0x250c4c389c1132e 0x156045898c8073 0x3152032c15b0ab9) (w 0xf34521408b8eaa 0x264213845b08ae 0x25e49f894b126e 0x290a054c17f0181))) (q (q (w 0x2a146e940ad8f16 0x263c4a580bb81c2 0xdbc6ef40bd8e2a 0x3566e880c18612) (w 0x106a075c00112f1 0x41622d845d07b2 0xbbc17b8af7196d 0xf7c20d4105820a)) (q (w 0x456180845b08ba 0x1a14092c72f197d 0x10544ab4131844e 0x6166b4895682b7) (w 0x7741a083d903f9 0x18140c4c2270e5e 0x68e1fb8191819a 0x36c0ee83db12b9))))) (q (q (q (q (w 0xfdc0d180cd1296 0x250c1bd800e8347 0x92c57b400f8642 0x24240078d78834b) (w 0x14fc0d1855b1456 0x3e30285970e2a 0x106a0d1c69d0835 0x69e22b845d05ee)) (q (w 0x3c0d4c4431285 0x6be34e86368357 0x317437a87050552 0x1d54210830b08aa) (w 0x24f40d9c3010d0a 0x1ce438a893b1c3a 0x88c0d741c787ee 0x6cc4c041af8d0a))) (q (q (w 0x35e40e38dd306f6 0x6ac2ad8a2b1212 0x14fc1fb800f017a 0x18142cb87390e2a) (w 0x2f622f8130801f 0x261c0d5c0e701d1 0x71e03682608367 0x1a7414082791226)) (q (w 0xc04342841b0446 0x72622d84250842 0x3ac0c883010366 0x1a7431c4191801e) (w 0x73634282230397 0x7d61138d7515ed 0x7e6488887113dd 0xa020c8c1911381)))) (q (q (q (w 0x1a140c4822702da 0x7220b6c1050602 0x5b44c341898602 0x21c47a879882db) (w 0x182449787730112 0xc8c1e281b50c1a 0x7840748a0f041e 0x207c0c489bf0c0a)) (q (w 0x387446089231186 0x28ac484860502da 0x1ce429f85970ab6 0x3ac0c889c10e2a) (w 0x2b32044c9a3001e 0x1ee20b6c13d0866 0x2be438187090d7a 0x1cbc0ee88e30682))) (q (q (w 0x10ac4c54189844e 0x136c30841918eaa 0x1b2c31b41c989b2 0xe843de87bf0dfe) (w 0xbe41478ae11b82 0x1b413e8281049a 0x1cbc0c480ff001a 0x6263428db5044e)) (q (w 0x7ee1ee8c7114a1 0x106c0feca4308b5 0x69e0d383e107a2 0x69a101ce1d132d) (w 0x2424101421d8366 0x261c10e855b1456 0x1e0c18580eb03f6 0x165c39c87150a7e))))))))) (q (q (q (q (q (q (q (w 0x3e00780890c0a 0x117422b84171485 0x2f245218b868113 0x27020fdc08907a2) (w 0x10d467d400f801e 0xcfc10ecab70407 0x1e0c602829f0e06 0x2ec460642398e56)) (q (w 0xc5c48a423b8e56 0x3c4d1423d8e06 0xd7c0e88dee801f 0x2b34147831b0756) (w 0x14fc06a41d18eaa 0xdc2be40d58b2e 0x1a2c09242418fbe 0x9042324125844e))) (q (q (w 0x14fc1c680d10236 0x15f2120c5970e72 0x4b458f81bf1dd2 0x92673084df07f6) (w 0x99e1a1870d0c75 0xa3a141c6751af9 0xa1e21a8285885a 0x3c14ac7cb137d)) (q (w 0x1a1434c8638852f 0x28ac2ab845f053b 0xdd41138d791212 0x165c38a853f127a) (w 0xa7e1fb8297001e 0x89c1f4868b04cd 0x99e39589571356 0x1f6c45483070de1)))) (q (q (q (w 0xfa424384850686 0x1cac4ab8267044e 0x33b439c87150b9a 0x26aa133c5970a7e) (w 0x33b413381f10456 0x275414b8605132e 0x36c00d80cd120e 0x155c22f855b01a2)) (q (w 0xe346bc89091456 0x165c38a853f001e 0x91c73189b284cf 0x1f6c1fc868b1076) (w 0x377c1a983550c76 0xfa41a183070e1a 0x26744ae8121044e 0x275448888710e56))) (q (q (w 0x34422f8267120e 0x155c066801b01b6 0x35e44848a2b0ab6 0x1c5429f829f071a) (w 0x3c00085970e72 0x252a00dc3f7052e 0x33a44ae424798ae 0x33406d8a7b1606)) (q (w 0x35e44848a2b0ab6 0x6c18a8247071a 0x18142cb87150a7e 0x6e14b872b001e) (w 0x772123c4870af9 0x1824124426787d2 0x8e44b442498c1a 0x8f421a8be68473))))) (q (q (q (q (w 0x7741a08ab70e06 0x9f211ec2270e56 0x2e3c3428ab7049a 0x8f407f800d00da) (w 0x25cc3c182271b6a 0x8f621d8001133a 0x1efc731843512bd 0x25dc78586bd12f6)) (q (w 0x1e0c5c7822b156e 0x33422f813112fe 0x28ac4ea855b0aae 0xdd46bc8909120e) (w 0x165c38a853f047a 0xa5c00786050002 0x1d5400c401b8036 0x315c4e040198f06))) (q (q (w 0x6e14b86050036 0x253c49a80e71275 0x8f635487be8263 0x261a123c12f048d) (w 0x2a0c4ab429f8036 0xa741d68ed88543 0xa7c18480eb171e 0x1f9414b8783132e)) (q (w 0x28ac2ab845f1222 0x6c47f8d791212 0x14fc2cb8715001e 0x17cc273429d9382) (w 0x2b043508a710f4a 0x10c44ab842b0d76 0x28ac2ad80e7053f 0x261c1c08d791212)))) (q (q (q (w 0x1c5429f8ab117ce 0x6c14e87550b2e 0x2704302800f052e 0x367c0ee8974801f) (w 0x28544a980fb142a 0x87610e8a128037 0x2c0c00cc019156d 0xa5e3958315181a)) (q (w 0xfa414ec22715dd 0xdec5c142af8e56 0xae62cb853f19da 0x1f2c1fb8097132e) (w 0x179c2e38e610a16 0xd43ef4097801e 0x278c0b1811301be 0xdec09685970e72))) (q (q (w 0x1f5406f8158806b 0x7040df834f007e 0x204c51589d5006a 0x2444484890710e2) (w 0x1c5415c837b1af2 0xd609685970e72 0x137c45689971286 0x3c2e385e70c1a)) (q (w 0x3a01fc9bf012e 0xfe01f80978342 0x255a00dc01b137d 0x3344df897904ce) (w 0x35e44848a2b0aba 0x179c277801b06ea 0x165c38a853f1cc2 0x3c2e385e10002)))))) (q (q (q (q (q (w 0x622089c03f132e 0xa842f08979074e 0x254a0c4c0010f1e 0x40c4894d020a) (w 0x38844bc41898542 0x18143e581888343 0x154c07d81a08313 0x444000875d0ae6)) (q (w 0x1ce428585970afa 0x241c4ea89570a7e 0x62400d83751af2 0x178400082a10226) (w 0x6e4cb803f001e 0x18144df821d12d1 0x3c2f0801b0bd6 0x255c07d81848037))) (q (q (w 0xc0c348827e8227 0x26fc08988048313 0x25e44ab80fb04ce 0x1a2c13e41138002) (w 0x7c44d58083044e 0x15f411a80e50aba 0x275458f8249037e 0x242448388711456)) (q (w 0xdd41fd8d791222 0x44c2f585e90536 0x14fc4bc8997025a 0x42cb87390e2a) (w 0xfc00785c70bc2 0x2d9c4dd401b8036 0xd7c088823504a6 0x10cc514850b0a22)))) (q (q (q (w 0xfe3aa89691cc2 0x9440aa80c30309 0xc544d18bbf1712 0x204c4ea824081cb) (w 0x35e406f8911120e 0x137c072838d1dfe 0x179c01f81bd0c1a 0x1c5429f85730bd6)) (q (w 0xc5400785c70b2e 0x250c00089790036 0x3bfc2f4803e81cb 0xabc1c680cd12ae) (w 0x3944df829b052e 0x165c38a853f1286 0x3c2e385e10c0a 0x44bc801b062a))) (q (q (w 0x87c112808e807f 0x2bbc1f38018811f 0xe42f589bf0e56 0x25e401f8157011e) (w 0xd1c00786050002 0x2ca00cc01b062a 0xc541f28afb0856 0xe3477f401b8eaa)) (q (w 0xd7c128800c8073 0xaac561842b0192 0xc540dd81b90676 0x295201fc9cd0eaa) (w 0x2ce218842b15f2 0x282a01fc01b007d 0x3982064c72b1762 0x179c48184df006a))))) (q (q (q (q (w 0xae4285800f0b8e 0x6600c8986806b 0x378c08d815b1009 0x39639c838703c2) (w 0x171c730811b02b1 0x94c4dd41138bce 0xc1c3768dbb0c9a 0x4544d183bd065a)) (q (w 0x18342be89690222 0x394089850b0a22 0x1f9451589d511d6 0x242448389971026) (w 0x374c01a83871222 0x1c5429f89430352 0x6419085970e72 0x17ac4ab800112f2))) (q (q (w 0x1f2c5404019801e 0x3960a08a60806b 0xd4000811512f1 0x3c2f589570032) (w 0x666e789ba801f 0xa3a007c00f1009 0x56201ac2f105f2 0x165c39c87150242)) (q (w 0x55608d8cf28227 0x25b44d28a630019 0x2a04225418592fa 0x25c4df41a19346) (w 0x78c6f1400f801e 0x25e39c83870236 0x1f3a0dcc2f715c1 0x1cbc14e41bb803a)))) (q (q (q (w 0x10bc214828e843b 0x3e00789c08483 0x742124cbbf0ba1 0x108422a82ef05ee) (w 0x2ee38a80ba83a3 0xa5e090837b1ce1 0x26944c8823b1305 0xa7628e87b88537)) (q (w 0x1882155c4a90a36 0xabe5f38b210a42 0x103215cc42b1599 0x2f42ab42bb803a) (w 0xb4455b40bd9456 0x14cc74487a10db2 0x139a15fc72b0d3e 0x1b52161c6170c3e))) (q (q (w 0xf5455b80350d7a 0x1a7c3cf87a109f6 0xd92164c72b0f06 0x28402842e38166) (w 0xaa43d240a1849a 0x1a4417c86a10502 0xb9e5a7893c85cb 0xc0422a81a51711)) (q (w 0xc544a982e98842 0x2cc1808b4c85db 0x3344cb89871346 0x36c174893e8167) (w 0x4c4173831505da 0x3c64783f70166 0x44418a82488167 0x265c4a189870263))))))) (q (q (q (q (q (q (w 0x2efc098893e8493 0x92405941318222 0x74405684548167 0x22621083db0112) (w 0x15cc044801b0439 0x261c1fb8997033e 0x26042f589b08037 0x2262f0899112a2)) (q (w 0x2bdc0e881b908a9 0x10845c4824b020a 0x3244d240ad862a 0x178405689530bd6) (w 0x15cc00d8089130e 0x250a00dc0b307ee 0x3c00d8089852e 0x92c047803a8037))) (q (q (w 0x323a01dc3151712 0x2b607589971d86 0x2a3412889f91b65 0x265c18a80ad0222) (w 0x59c08240ad81d6 0xfa01dcbbf0076 0xfe0cf8a8101f6 0x17ac14d8e4f0581)) (q (w 0x265c01d803f12a6 0x3ac4c380ad0bc2 0x231c06680bc8077 0x1c5429f89cf191e) (w 0x41201fc5970e72 0xfc09689a3141e 0x4142f580e8807f 0x268c2f08a15137e)))) (q (q (q (w 0x76201fc00f007e 0xfc07540ad831a 0x261c007801b0076 0xc5451489688037) (w 0x4444a189970236 0xfe3aa82e28077 0x250c01d838d1ce1 0x2244c3801b001e)) (q (w 0xfc4cb403b801e 0x3ec7778a831976 0x15cc2a9897912ae 0x8ec4cb403f8eba) (w 0x39c46478375019a 0x23c1f3833c8113 0x2ce39583151586 0x25a411c82c90585))) (q (q (w 0x28ac2ad80cd017b 0xdd40968d791212 0x22408880b3132e 0x1c5429f8979137e) (w 0xec3e580010b2e 0x2264c3800f0036 0x37b41a080c30255 0x1cac18a808f0166)) (q (w 0x405e8978811f 0x89c3458d9c8167 0x1b405089ab156e 0x1574006845f0ffa) (w 0x2cc06680ef01fe 0xfc23f85e90bca 0x28ac4ea89690aee 0x4440968127025e))))) (q (q (q (q (w 0x35e47388909120e 0x1cac047899706ea 0x1c5429f8979137e 0x1f2c00085970e72) (w 0x224007801b0076 0x12040f880648077 0x17942cb87150a7e 0x178401d84ac807f)) (q (w 0x6e00d87cb0112 0x282c3ea8903137d 0xcbc24483ad003a 0xc1c37d89bb197a) (w 0x268c5ec8a2904a6 0x17841c3800112f2 0x157448887e50176 0x1ce46e989091456))) (q (q (w 0x25a438a85970a7e 0x5940f9892e8077 0x1a2c26980530102 0x62032c55d08be) (w 0x19400cc9ab090a 0x45c2bb847f0076 0x2754088811b023e 0x39c44cb88131456)) (q (w 0xa5c4888909120e 0x250c0d48dd3070e 0x14fc2b985530b82 0x165c39c87150eba) (w 0x25e400d8321001e 0x4544ab403b8002 0x2a2032cbcb01d2 0x8a404a4089861a)))) (q (q (q (w 0x138c2ae845f1a42 0xabc0d9820f02ce 0x1944df844b0342 0x39409b800d00ee) (w 0x28ac3aa813d0842 0x273c1b788c7132e 0x14fc2b981111ce2 0xc842cb87390e2a)) (q (w 0x23e00089791346 0xbdc4df8bc908a9 0x108415c80650516 0xdbc46389971456) (w 0x1ce429f8e71139e 0x44bc89a30b2e 0x39ec7104065811e 0x26aa04ac0e912ae))) (q (q (w 0x27543488577090a 0x1ce429f8bcb1172 0x28600089790b2e 0x2844df83e108a9) (w 0x1dc1108281012a 0xc74129800d1376 0x3945ee835d05ee 0x154c3aa84210572)) (q (w 0x25e44d1875d0ae6 0x1e5a04ac08f0002 0x15742bb801d0bc6 0x28cc1968bcb0ab6) (w 0x28ac4ea89bf019a 0x241c0d38e210fca 0x386c50789111212 0x265c1b78309025a)))))) (q (q (q (q (q (w 0x268c0478065012a 0x1d7429f85730aa6 0x25e42cb87390e2a 0xfac5c740658002) (w 0xae43c180e712ae 0x44bc89970222 0x157415d832e811f 0xae404182e4812b)) (q (w 0x156c2f089970222 0x26fc4848a2b011e 0x35e429f85970f96 0x39c438a800112f2) (w 0x6c01d80650702 0x25e44cb8019001e 0x27542bb847f0002 0x1ce42cb8d79120e))) (q (q (w 0x3c03283810a7e 0x3bd200cc01b0076 0x39ec04a806d0956 0x15cc2a98e21019a) (w 0x165c38a875d0a7e 0x49c74f89570542 0xf400c8309025a 0x1f9451589d50aee)) (q (w 0x244448489070222 0x1941c08d791ce2 0x1ce429f89790076 0x6c00780010b2e) (w 0x17442098a5e801f 0x270200cc11b0222 0x307c0ee400f801e 0x269453d89528037)))) (q (q (q (w 0xdec089403b9322 0x1963e2800e807b 0x36c4a480990689 0x254a00dc0cd0036) (w 0x24fc4d280db04ce 0x378a00dc0cd0036 0x23e4cb812106f6 0x78404c89bf1842)) (q (w 0x35bc4a440a18e72 0x265c61089be8153 0x2ed40a381848167 0xd144b6899b062a) (w 0xcec520821f044a 0x1bcc48d8184817b 0xc54799835f028e 0x25b44cd841d0496))) (q (q (w 0x2f605e83dd15ee 0x204c51589d50079 0x35e44888909120e 0x2a405e80c986f6) (w 0x42cb87150142 0x26fc6f5808e8143 0x1ce438a81e10132 0x35bc4cd408f8b2e)) (q (w 0x37640618184817b 0x2bdc521824b1e66 0x2f46b7821d079a 0x6c050808f0002) (w 0x3ac007860f00ca 0x6c04780a90192 0x3c075860f00ca 0x2860a3800c8037))))) (q (q (q (q (w 0x10bc1ae80c9829a 0x247c6068ab70496 0x94401941058e56 0x261c00d89a28067) (w 0x2ce06680b28037 0x2cc14b8d5f1291 0x3ac00d80cd00ca 0x23c59780bc8167)) (q (w 0x23e059806501d6 0x2f64a48deb1279 0x3142089cd6d1335 0x29643c3828f1486) (w 0x44c4df83dd1c76 0x2f408d8ce30bc2 0x3c2cb8715011e 0x6c059806501d6))) (q (q (w 0x4b47928ce2811f 0x252405483dd0132 0x2cc032808f052e 0x3ac00785970e2a) (w 0x1f1401d408f8036 0xee14b80cd01b6 0x1e8c00680c31d01 0x2a63958315179e)) (q (w 0xbc41ae8dd90141 0xcc0548ab70496 0x338c2f08e590482 0x2a608285970e2a) (w 0x92c06283ab051d 0x3a04019835d001a 0x2bbc5e7821f0482 0xce082872b062a)))) (q (q (q (w 0xf9c55b824114f9 0xce05481110066 0x9da054cdb31321 0x92c178815d00a6) (w 0x367c55b833703c6 0x233440980a9043a 0xcc4b2811b139e 0x264401d8065134a)) (q (w 0x1ce4047893f052e 0x6c075800f0b2e 0xf744df401b930e 0xee032803383ba) (w 0x38343458a430501 0x28442de808f844e 0x25a4006806d0276 0x183c3ae85730aa6))) (q (w 0xec07f80ef001e 0x2b201dc01b01d6 0xec4d140a9826a 0x2b617b84188077) (w 0x261a059ce0108ba 0x3b8076 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544992735355641897),(2,14905261980171605827628),(3,220453289377796),(7,567520080482197589),(11,12282388532),(12,5172467588787402351493090816237591),(13,45943645725843942057443380),(15,7674638256168252850309),(18,8117540287059636330629),(19,98967322140813),(25,869294245227430012),(26,12483698857),(28,2454458795566284658307629215588372),(29,36573843393999663182381108),(30,6937425968304857220526671801819156),(31,56494644222704111030465741333138128902),(32,999917878961578119),(35,113260906135695),(42,549699783753729509376062291998),(50,563016480854827093),(51,7969714099905612619911),(53,62871559003799854343397511),(58,62871559003799854209179781),(68,1072080858955935917306779172883),(69,1148555358832615596),(70,1130537662728175812),(71,905329640121639048),(74,31060344265947902211269040557008577259813835259910),(75,20106926453279003920802055338839973908),(76,106113676853272),(77,315820256148460409418912161102249963167880),(80,824246153117745284),(81,1112523264218693828),(83,136904768676053),(84,549711874266461908909560070291),(85,2804224892711754342406),(86,869299743322611871),(87,886400735498763035595321565225),(89,7121289982101303845017),(93,2454463747326589378295916654927897),(96,933443362874238885030605004807),(100,100615985488004),(106,1012748897858443669405427998741),(114,855784545856987271),(116,106113677860892),(117,756671264831758421),(118,707149264137011332),(123,73752444949314404689027219),(135,954862087519248519),(146,905331289389080724),(152,631404735070197280584585707543),(170,693273021577830175329086578713),(172,3813890259493122497546893155188301107986350100),(173,106113676853276),(182,9408663730893022814361),(193,134156258173124),(196,905316444975276168),(197,1062977069368598727),(199,77078245219249011094184093),(200,140202632208556),(202,9224371956933029240979),(205,8043649699386536173714),(209,140203638923455),(210,7121294493398921978023),(212,98966247743509),(213,7121168376110237786133),(214,93089354384378223936118804),(215,134155586609321),(217,7121253948905768001557),(221,2804229396312656855046),(223,93696104843582412694151187),(227,69519950026403262925840521),(228,1576329145188196382),(229,127556503576740),(230,13154754729),(231,16912474233),(232,5172633483635471287616457976062104),(235,77076142159802075190575246),(237,93096623153727417405054996),(238,103366241099924),(250,8560158548845311369376),(252,113944468511401592092008479),(253,1139516820879122592),(254,869299194170777760),(257,140202632143007),(262,7121298999746992775313),(269,51177630745803016331866063484804546566),(270,103366375415977),(277,1148557008100204740),(286,140202632265839),(291,846786653429897554816993255431),(299,1148544911525994671),(321,1099005315826131108),(322,1148522920018280607),(323,140200551743647),(324,77078097798422107887231133),(330,16912425025),(331,36573843389496063554936857),(334,9408965512753544028359),(335,9408979019702054871068),(336,88520953937948),(341,77078245480481431196590214),(347,17114652838),(351,9335178528760983527605),(353,140202699489439),(355,93091900318794869966807076),(362,215427259092119380839597547540),(377,106115355779217),(381,1787959290313760772),(389,1148555358832697527),(401,1148555358831640630),(404,11363464596172608667668),(409,136905640345652),(413,103366241058964),(423,11437260579666835849238),(427,6715326459403781218327),(428,17282053251296826546188019068156821526),(429,105014636109975),(430,104465886920854),(446,92363339276341),(460,37729560787595670693261832300108589219993084043286),(522,106113677893662),(524,106115691282591),(525,140200686117036),(529,7969862721992052097160),(533,140200551833772),(540,628947897897755379059177734292),(623,224306412503116),(643,1148524020133937302),(647,17114652870),(680,1044930232648499336),(684,12544200349672429617172),(687,1148524019664019609),(690,604181540181999570305777287332),(692,990910679573102740),(696,93696104730989123407880214),(700,12617996333166656798742),(703,1906764406486890619787100750528520),(708,999917878962077846),(711,7969952822025367494789),(767,138553297895580),(769,16711852233),(791,9187577555123835412633),(796,129757942939812),(799,421971237652915203154838600619451693973508),(810,77078245421935184387170482),(811,16712057063),(814,1071984270166769830),(824,1842020078028251140),(827,139104933036263),(855,3992255361775851520971020051186065608769183785),(877,11437508280944943357974),(881,157906306158329487247986210662206088093716),(888,126035018231867610875183154),(926,7748766872050519959116362566647870),(950,1121530463204868279),(951,16712007896),(952,136904768684213),(960,307037240588886133775888777220),(978,139104060407996),(980,11363577188362450542617),(991,140203706269886),(1000,213856219611140),(1001,216055242866692),(1003,1121526065158439108),(1004,124824616366432827151122451),(1005,222652312633348),(1007,224851335888900),(1008,103916332499109),(1009,3514653),(1010,3547445),(1011,124825944559043676800860182),(1026,12885926009),(1028,139104060145843),(1032,3514649),(1033,3547417),(1036,3318043),(1057,3481897),(1058,3547433),(1061,217707194990636),(1063,222105241501740),(1064,224854020571180),(1070,27381252195),(1072,2531609),(1075,2140029502323630850052),(1076,84931429423264009921380372),(1080,3547447),(1088,38083524784862568542208030),(1090,139100369068205),(1101,30830929165428868883472390),(1105,19275915537287626663686616996913905672),(1106,3481929),(1107,3514697),(1112,26296534901074886576562205),(1113,51177630745803016331848049086362189830),(1117,93696104730989123407880230),(1118,103065538357668497993728060),(1120,3514709),(1122,287233222348656069942127542292),(1125,106115020202144),(1128,972894631460675720),(1133,93694961046367352297766943),(1135,8560329705973257527465),(1136,103669742742809814099181590),(1138,93696437038111870624899103),(1139,113945538413550667857018900),(1140,99517144924307),(1141,3383655),(1143,3481959),(1149,1148518522240204950),(1154,1148547662922703024),(1157,1139528917520589001),(1161,1148547662855143593),(1162,631425893670432554441829171358),(1163,8052963399303364421297108674592772),(1168,129757942939685),(1170,3383679),(1191,810733700538114069),(1203,7895918079571503816727),(1221,1148553159809417388),(1253,117661972242521),(1255,103367511432038939215175702),(1256,106115691372716),(1257,9408812373322977894598),(1258,3383639),(1259,59489240650537402473281076778280206358),(1260,3383607),(1261,1785005566613209172068741805162504),(1262,19607897943394122334570776875350802452),(1263,314463369482712331315556114457),(1264,1071984270166614182),(1265,693272719272588296476533399572),(1266,140203706269907),(1267,139105000128732),(1268,16980336853),(1269,19608019702233996569353263451172159508),(1270,12617996333166656643094),(1271,93694961032856553415680031),(1272,1148557009039884501),(1273,2040024),(1274,9408839395470833500310),(1275,9408812373322977501337),(1277,103366367693365725098336287),(1278,762606125262424593148619759641),(1279,11363568183911840456729),(1280,130304208502836),(1281,1139546511787262172),(1282,136903761535048),(1283,119307280253000),(1284,119305065267224),(1285,1148557009576755388),(1286,8117540287063797440665),(1287,106113677860894),(1291,36573474423088291454156820),(1292,1121531562716471449),(1293,136903694819497),(1296,119307279974472),(1297,64987179143083960426365063),(1298,103669742931986839857840166),(1299,93998262389909286474366996),(1300,1148518522240098454),(1301,3416405),(1302,1049422284114690072),(1303,1139544861714432196),(1304,9003074081740625051817),(1305,11363739315200122454036),(1306,8523364151435908554902),(1307,139104933036248),(1308,1148557009576886460),(1310,12618117933655130808342),(1311,16711876809),(1312,135802303979668),(1313,106115355779241),(1314,140204444647656),(1315,7969952819276588228756),(1316,106115489931424),(1317,16980345020),(1319,136903694672053),(1320,106115624304809),(1321,968384434159108228),(1323,1148547662922252463),(1324,1139548159443738805),(1325,3088693),(1326,990910129817165977),(1327,1148522370866495638),(1330,139102919237789),(1331,9335151500565008490670),(1332,8560262140434176327816),(1333,3088695),(1334,3416373),(1335,139102516781244),(1336,139101979771037),(1337,99437395542479395497361416),(1338,2793781),(1339,1785062519713513823478733091405844),(1340,1785062519713513864012229450694676),(1342,855784546259771542),(1343,1044941227764777096),(1344,88521223381056),(1347,139104194724048),(1348,7969961814377993674887),(1349,139104194724016),(1351,2454463747326441790823180771172377),(1352,140204444647640),(1353,1144045712428294318),(1354,139104060407987),(1355,106115624149152),(1356,1139538263033618601),(1357,1071967223843987592),(1358,100615582834820),(1359,905329639316308104),(1361,1139516820409262233),(1362,972894631594893460),(1363,1099005867595538637),(1364,16711868617),(1365,1044959372659728548),(1366,93091568128783305247465492),(1367,9187586568371679437001),(1368,1148557009711120606),(1370,1098981675453817005),(1371,139100905971886),(1372,93091568025198314727579684),(1373,93696104744503220824875046),(1374,1098984424098644141),(1375,11437553318590417379366),(1376,139100905914525),(1377,1148518522441531542),(1378,3514711),(1379,93998336303003415255498774),(1380,762599173791374336295316987924),(1381,3320765255824928448516),(1383,136905574121703),(1384,106115154313373),(1385,139104933036264),(1386,103366625961301253502320695),(1387,8781695134059420057773),(1388,16712122537),(1389,136904768413877),(1390,11474298200596664598550),(1391,93694961032856003525468185),(1392,140204578291884),(1393,103669742715787666243502102),(1394,1071984268556165296),(1395,106114684543133),(1396,136905708339381),(1397,106115489980583),(1398,7646755650474334818982092440109076),(1400,1040433780048076967),(1401,11363577185613537116185),(1402,9408965512754617892927),(1403,106115557138606),(1404,103915996954781),(1406,75566055071195379098968221),(1407,9408830389920510238877),(1408,1139547610493132969),(1409,1098977826827509908),(1411,990910679572709509),(1413,1139538264241578148),(1414,2793753),(1415,103669668946824670403133460),(1416,84930876002919152781393928),(1417,1785067471473744751977227037753366),(1418,1148552611127369911),(1419,19275672138467955724196192034754838548),(1420,19275672138467955724088101795205906440),(1421,84628054247701536751951879),(1422,9224227824150620070042),(1423,93694961046367352297668639),(1424,1148557009711120574),(1425,84931318724783519685705748),(1426,93696104703966975753502742),(1427,1044959372659425413),(1428,103367511405016790554009622),(1429,693273020434118520414937350149),(1430,1148544911324610729),(1431,106115154485408),(1432,8191327264458348617881),(1435,99517748904069),(1436,93997229354213564211183636),(1437,9002984003701568995476),(1438,2576083923407838528698169916964895),(1439,130857454641328),(1440,106115020087441),(1441,2040054),(1442,16712106167),(1443,103367843513964111937658905),(1444,1022571721747150195846537592854),(1445,2039991),(1448,841837009925958029095454613524),(1449,1139547609419489461),(1450,1148524019664150688),(1451,103668635803040358059900936),(1452,140200686035104),(1453,102763306749625409193877524),(1454,16712106215),(1455,972895730301067411),(1456,2393611563733162676467502080507924),(1457,106115557081245),(1458,106115489857695),(1460,108203214755541698256355366),(1461,16712122584),(1462,106115557138609),(1463,9371765743541136334889),(1464,73753072152125359902728340),(1465,16711999704),(1466,972865490711134341),(1467,9076667379610442653856),(1468,869298094457749649),(1469,106115489849489),(1470,106115490046112),(1471,2040039),(1474,130855843995824),(1476,1148524020133937318),(1477,103366240837765),(1478,1035937876733272169),(1479,16980590780),(1480,103366241058837),(1481,7010483411371250794591),(1482,7969952822025031950489),(1483,9408911461310067622054),(1484,124807187701924),(1486,124806717800596),(1487,968391031027835033),(1488,9408965512751396298927),(1489,1062963874222170272),(1490,1130537662727880868),(1491,17282053251296826546201529867038933014),(1492,886400735498763035596462563366),(1493,9335043411426850447508),(1494,77078245228254011124416646),(1495,1108016912255041711),(1496,1148557005885464757),(1497,1107986125795221654),(1498,9076667379610442629270),(1502,1139531664621674661),(1503,1148524020133961878),(1504,1148553160883183793),(1505,846786653651258485350775316511),(1507,139101174423712),(1508,139101174472878),(1509,102763306749625409194074141),(1510,1135011022027219100),(1512,1148553160883159219),(1513,1108016365787996358),(1514,73752444949314401467441285),(1515,846786653983331405525146026057),(1517,17114800344),(1520,9408947485157673500831),(1521,3136320334185749331972),(1522,16711868629),(1523,1148557009710989502),(1524,9261373529272213880982),(1526,113945095673670252974342152),(1527,1148557008100319422),(1528,7646760601025529179849719768604697),(1529,1139544860908814523),(1530,1148557007630377119),(1531,108202698242201285109932073),(1532,9408812373322977894601),(1533,767558489734897463723628347399),(1534,7969961827575153287318),(1535,16711606441),(1536,28110846084807848009711620),(1537,9408965508355497582782),(1538,140204712566957),(1539,9408708775685859303581),(1541,8523395679932775022793),(1543,1148557008100057247),(1544,1148539963723669685),(1545,108203214755541697383784486),(1547,767558489734897463724165423142),(1553,113944505377854945593819144),(1554,20106967047813607907177487843408920584),(1557,1148545463832150192),(1560,1148524020469522608),(1561,140203236507838),(1562,130857387614409),(1563,9003002018100078477460),(1564,8560194582591139094664),(1566,421971237652915203154949267573095069171716),(1567,9002898420463094104198),(1568,89464347826474012186419205),(1569,1148555359436914878),(1570,968378385771700374),(1571,128452205509049651562856456),(1572,113945095817806883876028424),(1573,623995532318581461697774715028),(1575,9076843046387410460847),(1576,869298094457880751),(1577,7969961829224622252167),(1579,1148557008100057269),(1582,1148553159809441964),(1583,869299194304913553),(1584,14631444681),(1585,16980082875),(1586,9408979010357816631455),(1587,2941239),(1588,9408947485157740609695),(1589,1785012994253444884350391602585608),(1590,139101979713693),(1591,12953534641),(1593,1130537659036631188),(1594,9076798001593969721415),(1595,981902929958609095),(1596,117110136283270),(1597,6288096687799387791154188489515046),(1598,8523395679932774531204),(1599,1148555360443285679),(1600,140204712829133),(1601,1148555360443162783),(1602,1148554809748136137),(1603,93696104744499372198453273),(1605,421967249968927848407219898209318868238340),(1606,1148538315999994054),(1607,36573474445607390108893204),(1608,136903627546777),(1609,9187451443338951557268),(1610,7969898762884168753285),(1611,1148557009173799084),(1612,16980590812),(1613,16980345051),(1614,7969961814378463568020),(1615,140203236270257),(1616,1035941177416278153),(1617,127557309145264),(1618,74357129233564152391721113),(1619,136905574113496),(1620,16711876823),(1621,905307647540011140),(1622,136905708208329),(1623,869294245831483545),(1624,1035950523265114246),(1625,4990042280206309504225034221305990),(1627,1148524020469432480),(1628,959382182840967316),(1630,2454463747326441678224943078383636),(1632,135805256892580),(1633,1148555360443285599),(1634,16980582646),(1635,1099005867595309229),(1636,1139544860438995101),(1637,1099008067021627556),(1638,124825944730198607066185750),(1639,136905037242564),(1640,9076770979996407218326),(1641,103366958029716727928627222),(1642,990909029500231833),(1643,74357424264358147099312296),(1644,1148518522441482390),(1645,9187586561773401604248),(1646,16980582620),(1647,812120101642945084477869203464),(1648,120960709206217),(1650,136903627710645),(1651,1148557009912316094),(1653,1035925232349929606),(1654,103366404595866019574505497),(1655,9224480056519031406770),(1656,9003002018649834406021),(1657,693273020434118519865450110998),(1658,1121489227089215624),(1659,1121531560635834537),(1660,103065206037019005284663316),(1661,140202632265903),(1662,990910679573217428),(1663,8117540287063193264261),(1664,74357719601440902302261449),(1665,9408884439714182586569),(1666,140204511650014),(1667,1148536116774953113),(1668,8781695141208057897161),(1669,17114833116),(1670,762606126184779812882075762717),(1671,8523368657784919343254),(1672,1067452079008948356),(1673,1139540462862344349),(1675,1139516819939500185),(1676,7969862721992052097172),(1677,9335178535359059861661),(1678,1148557009778081980),(1679,140201625632927),(1680,140204712665261),(1681,136905708437720),(1683,16711876777),(1684,9076770979996205965462),(1685,1148554810553467081),(1686,767558489956258394258014412822),(1687,93696437024583479422345241),(1688,9002984002601856114836),(1689,9408879927867479834831),(1690,16711868569),(1691,8560262140434175819909),(1692,1121499673456427156),(1693,2089209),(1694,140204444549336),(1695,140204444418249),(1696,140204444549301),(1697,9076798002144061571207),(1698,8191327264457945718919),(1699,8191327264457945768071),(1700,2040023),(1701,1139547610493419735),(1702,9076770979996205637767),(1703,139102516682909),(1704,17114800359),(1705,693273021061321329719944331281),(1706,93091900089111838659616788),(1707,8560081976655523029127),(1708,8560262141533687939208),(1709,8818611126460476784800),(1710,930967483902603376592316440617),(1712,70126220906298579530875015),(1713,1130525566757953671),(1714,1032478869355459468289500438581),(1715,93091568025198314727579668),(1717,1062977069368484009),(1720,968373436022988947),(1721,9003002018649833898131),(1722,8560158541147924627616),(1723,1071986467646464175),(1725,117111478493331),(1727,19275591001400993670946697155134767124),(1728,140201759989950),(1729,118211795869897),(1730,767561212105432901075004178454),(1731,9076798003793396162695),(1732,1040449724912705683),(1733,17114833084),(1734,139104933036233),(1735,9187523501482879549592),(1736,7563957791726800871560),(1737,140204712566941),(1738,1148545462221480112),(1739,129757943029936),(1740,1062977069301235887),(1744,9076798003793396162710),(1745,1099008067021463748),(1746,8560239617486827618436),(1747,7969898751338826875015),(1748,1148524020133838998),(1749,1040432131183288470),(1751,1144036914724708510),(1755,1148557009710727279),(1758,84628017489329076144701465),(1759,1022566885453503851782761398294),(1760,103366643851433),(1761,127005338443912),(1762,591805464962424588981524570308),(1765,887308094182588581),(1768,1842018980395655174),(1769,113643491687322916674248729),(1770,1004424227301474462),(1771,9335178535359059845294),(1774,3456776133505964242476671934652583634553421828),(1777,20106967047813607907177487843408920596),(1778,136905573720233),(1779,136905707921577),(1780,9076667379610442653865),(1784,65289927183388373549236359),(1785,1148557009576632508),(1786,93998336402091954316001318),(1787,1098994319703179412),(1788,113945612182512014228504598),(1789,16980566204),(1790,139104932503721),(1791,1139538264241643693),(1793,118211795820692),(1794,139104999710901),(1795,140204712976574),(1796,140200484135007),(1797,1067469673342738564),(1798,106115422920873),(1799,693273020434010430175254290440),(1800,16711852185),(1801,1148524020133863584),(1803,990909030104375444),(1804,136904768659609),(1805,113643491678315717419524149),(1807,136905574121655),(1808,614082944839078682571887001748),(1809,9187541525227841986773),(1810,2941237),(1811,9408979023550479843517),(1812,1032480380512733986576573022258),(1814,93393799624234754296659988),(1815,8560262138234951377029),(1816,9372008966515296960686),(1817,954875284611965093),(1818,139101979811997),(1819,1148557009912430780),(1820,905316443633033348),(1821,9334921796642577686697),(1823,1139538263033618577),(1824,2821384590527285573202816272439180496963141652),(1826,139104933036201),(1827,139101979844796),(1828,84930285846742924660236313),(1829,995412079304810661),(1830,76473745668179870252433608),(1833,693273021577830176428195479560),(1838,118207768879236),(1841,103366958002694580072947734),(1843,3791296844209257404693797833607582357229977604),(1848,36573843389496063554945046),(1849,815248300920062088),(1850,815244451555360900),(1852,1121530462130856105),(1853,86321931657350),(1854,1144036915731349662),(1857,139104932520105),(1858,136905774579814),(1859,1906764406487444022121956890583060),(1860,1139541563179376841),(1862,7646760607675248525644175455338518),(1863,76473561164699339545084060),(1864,1044931881915957381),(1865,103367843595028905834700873),(1866,103367511432038389324652566),(1867,549710667369995835210221011076),(1870,77078245480485829779841196),(1871,93090424349583742737989661),(1872,222854899623056136557652131844),(1874,1022421581635739802),(1875,11437373172956055117849),(1876,963883583378350217),(1879,767558491468922935149192454185),(1880,71335183601388607151308932),(1881,767553956484439344097144332313),(1882,693273020434019437374643249160),(1883,604186074354930009303074308264),(1884,693273021504043199033845661704),(1885,130869466852455905547681800),(1887,1148555359906750654),(1888,1022566885453503851782761398297),(1890,73753182904654541010337960),(1891,7969961830870668173448),(1892,65287787225962336325009542),(1893,140204713124072),(1894,1108020211259728038),(1895,968378385771577497),(1896,8191327264457341788313),(1897,135802303979684),(1899,1035941177416278183),(1901,1044931881915957285),(1903,7969952812676565639318),(1904,93094261502034655320621076),(1907,143617668984422448746939432964),(1909,3456788378852681344245344732031725977282428934),(1910,990910679572783237),(1913,14647106637931078631428),(1915,693273021577830168731614085127),(1924,4575211414528572620828),(1938,16980082781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2608772 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x392019c7c50065 0x323a05ece3b13a2 0x2f44cb812d1e4a 0x283c00689bf07ba) (w 0x33407780ff00ca 0x6c075800f0066 0x1dc73a40338076 0x116c1698e7300da)) (q (w 0x29241e68af71486 0x6e075801b0066 0xce126806d04ed 0x6e4c3801b1345) (w 0x118c2ae8011096d 0x2f62318ea08077 0x39606880df0fbd 0x229c4848a2b0075))) (q (q (w 0x2174714403b921e 0x3c3e4801a81d7 0x26fc5078bc68037 0x183c3e487c51346) (w 0xc840d44105801e 0x4566e989428227 0x45e2ae8a2b1212 0x1ce438a853f0226)) (q (w 0x265a095c01b0b2e 0x4ae0958105820a 0x36ac386867b11bd 0x39c1508172826b) (w 0x6a408b413b819a 0x2b9a08bc3210e2a 0x2b2459541478602 0x5643388015003a)))) (q (q (q (w 0x165c39c8715070e 0x13bc26f85550036 0x204c007860b0c0e 0x242451589110fca) (w 0x1ce46e9890713aa 0x3c244a1801b0b2e 0x3c305860709de 0x5603281050256)) (q (w 0x6c00a80bb1285 0x41429f87390b2e 0x4160758f08802b 0x2a7c1258bc91495) (w 0x26ec24289ab0106 0x275451e8111026a 0x157450b88b908fe 0x268c4df8bc70366))) (q (q (w 0x165c38a853f0f92 0x5400d8321001e 0x45c4cb85e100ca 0x6c2cb87390a7e) (w 0x1a64393808c822f 0x26fc095cc990d0a 0x45c22f85e100ca 0x53629786c6822f)) (q (w 0x105c1478a991536 0x9fc1258bc908aa 0x12144d580830d22 0x15dc23f81351376) (w 0x323c45c811113aa 0xc045e381b30ab6 0x14fc3e489a3137e 0x1eac2cb87390e2a))))) (q (q (q (q (w 0x5400d8321001e 0x2ec4a1811700ca 0x1ce42cb801b022e 0x44bc89970a7e) (w 0x2f43ef80ea802b 0xa84710406588c6 0x2ee06685531286 0x2f401d8c010969)) (q (w 0x6ea01dc90f114e 0x3ae2ae832f09de 0x45e07380bb12f1 0x1d742b9803b01d6) (w 0x28ac3f280c10002 0x14fc305860711ca 0x44475381bf1212 0x3c3d683530aea))) (q (q (w 0x21c439c830906de 0x165c00a8e1b1222 0x156a01dc01b0e2a 0x44401d8117822e) (w 0x15cc3d683531d4e 0xdbc00087390eba 0x2424515853f0612 0x386c488887111ca)) (q (w 0x5400d87150b2e 0x13b4082403b801e 0x155409d80530976 0x229c184873901aa) (w 0x3a4c08887c5121e 0x2424515803f090a 0x30448389d515aa 0xec73881270a7e)))) (q (q (q (w 0x244443888e506de 0x3c38a85971c36 0x116201fc0150036 0xfc4a140d598de) (w 0x3a4c24280650aba 0x14fc06083090e72 0xa5c00789091456 0x386c48389d515aa)) (q (w 0x39c409385970e2a 0x5400d836f0076 0x3ac07380ba807f 0x28ac184853f0ae6) (w 0x43ae803f12f2 0x1f94484853f0182 0x3c488887111ca 0x165c38a8e1b052e))) (q (q (w 0xec73881270222 0x45c00a801b06de 0xec14b8e710222 0x24244388a2b11ca) (w 0x541b78e1b1222 0x14fc2b9800f0036 0x42cb87150eba 0x17ac1e288bc8003)) (q (w 0x36c4a1400f9796 0x2ed421c401592ae 0x2bda00dc3151606 0x2f42ae403b9bd2) (w 0xee18a803a807f 0xfa032cea904fd 0x19f4567403f9456 0x3061118b0a8177)))))) (q (q (q (q (q (w 0x63a075c0810311 0x278a082c28f15c2 0x45e29f855d161a 0x1b520aeca2519d9) (w 0x2b140ac41858d7e 0x21ac4378a2b1022 0x1a6434286368313 0x67e353828e831f)) (q (w 0x37045cc8b0b051d 0x9f414082cb156e 0x3ec57c833a8343 0x68611381a0834f) (w 0x382a0dccebb1199 0xae31d86370056 0x6ee37f87030682 0x6fe245824506b1))) (q (q (w 0x1c941a0870319ed 0x7b458c41d9844e 0x24bc07989570bd6 0x1c403d8081001a) (w 0x1c64090808f00a6 0x14fc4df89971346 0x229425c40f3819a 0x8e66348be083e3)) (q (w 0x2b1447789290e79 0x182c35585771192 0x44de423b8912 0x9266f289968483) (w 0x2ba2126c2410e4a 0x6ee34482270376 0x99e34d846d0c71 0xaa14bc5d30bf9)))) (q (q (q (w 0x26fa14dc1dd1732 0x1d244e042af8f8e 0xabc3448ae90573 0x6ea157c2411bfa) (w 0x1a4c2df41bb8e4a 0x154c2dd81ba8577 0x762160c68f0ede 0xb044a185bf01e6)) (q (w 0x154c347876f0b26 0x90415783470ae6 0x16fc54840f3849a 0x6ea126c9c103b3) (w 0x16ec50d42c18aa6 0x2ba41138ed28593 0x268c1ee82c10d26 0x261c07982af0482))) (q (q (w 0x1b6426287d681e7 0x115c3538418855f 0xd403242c18f42 0x4d418d89e10a3a) (w 0x582032c2531b56 0x1454254413580a6 0x3a9a171c4d309ae 0xb9e09082e58312)) (q (w 0x275440888c102b1 0x1ea40acc85f10ca 0xbb65c9857685d3 0xba217bc12105d1) (w 0x35fa174c0e10e3a 0x1a7436a430d8e3a 0xc4e29986d8861f 0x230c0e0887115bd))))) (q (q (q (q (w 0x14fc2ad8b61162e 0xc9608d80e10e3a 0xba6090874705d1 0x1342193c121162d) (w 0x266219bc05308fe 0xbda1a2c7430e8e 0x270217bc0e10e3a 0x1da43a483498f8e)) (q (w 0xd6634487210697 0x9021b2c69d0db1 0xd664df89a306b2 0xe461058b6308b9) (w 0x2324029852903e1 0x7c64fd827f0dae 0x1f9431b82150661 0xf1400788c30d2a))) (q (q (w 0x7c44b4400f9796 0xe4457382db05a6 0x39c0d9895708b6 0x27ea0f8c3010642) (w 0x25a41d68215161e 0xe44573845d1aea 0xc2421d871d1502 0xe4c00789568727)) (q (w 0x26ec184848503e2 0x1c7429f8943132e 0x1dbc0008a090602 0x1da437f80bb17fe) (w 0x2702007c68f0e42 0x3cc69d800f0eea 0x349a007c24106b2 0x56c22b41f19412)))) (q (q (q (w 0xeb41e283f30812 0xdb40c482e906a6 0x2ffc4cb83090242 0x9041ac871d0e7e) (w 0x3e079800f01c2 0xd661f981e108ad 0x1a2439082b90ed1 0x26fc120800f0727)) (q (w 0xaf414c8880801f 0x40f8429986aa 0x3c2cc85950482 0x18fc00984b6801f) (w 0xee41d78871114a 0x157418688c3117e 0xda4184871d14f2 0x29b45158094861b))) (q (q (w 0x743c040958e3a 0xcbc2ae855b0afa 0x29b45158ac51d3e 0x14fc1a9886b10de) (w 0x273a00ec3090e3a 0x122c589439591c2 0xda46c24397848a 0xfd4002439b8612)) (q (w 0xf4420c81fc800b 0x7f610280b307c2 0x1d1c30383fd0039 0x38b474f401d86d2) (w 0x1c340c7439d81ce 0x4f40b68a290446 0xd46cc413d8e4e 0x365a0b6c3d71582))))))) (q (q (q (q (q (q (w 0x1a640b68c63006a 0x2343cf416d8d0a 0x23639386a508da 0x10f446687e50f51) (w 0x3847438e95072a 0x484184874706fe 0x7ec3c181d0873f 0xe9e2f088a283a3)) (q (w 0x26a1d7c1210039 0x2ec4dd409b8102 0x21bc5628e630763 0x1cfc38f853f0736) (w 0x2a21dace83132e 0x255c4b4852b074e 0x1b403e800d125e 0xa8409d805300ee))) (q (q (w 0x6a407380cd0e3a 0x4440978dd109be 0x1814190853f076a 0x265c303860b0c1e) (w 0x904079800f1d06 0x2334438839a80fb 0x1f405e8247025e 0x182c06b873f0a7e)) (q (w 0x3c74189970c0e 0x40f8824101e6 0x1f607980e10482 0x391438087030195) (w 0x344ab8969031a 0x33409d807700da 0x44409681a901ce 0xc241b483fd072a)))) (q (q (q (w 0x3c1908e83132e 0x1f4079873f0482 0x2a605e830c80fb 0x7409781270aea) (w 0x3cc29f860b0c0e 0x7603e800f0f1e 0x1bc43d98647157d 0x2b143bd88711252)) (q (w 0x2b5405488cd118e 0x49c1d884850476 0x7c400e8395025e 0x924184836907fa) (w 0x1c74000853f02ae 0x3c120871f01e6 0x76a00ec07d0e7e 0x156c22f80a98bc2))) (q (q (w 0x1c7c12440d78aba 0x7600e894283b7 0x76c123c3af073d 0x1f43c780f3003a) (w 0x9041c9800f0482 0x7622f8116801f 0x2b6403ec74f132d 0x76e3ae81f0822f)) (q (w 0x231c2f28089007d 0x23140df823b119a 0x25a4096840913f6 0x14fc4ab81fd01ce) (w 0x12143a380f30e3a 0x45c0ed89431346 0xfc68b89a2807f 0xe4c38f83b11286))))) (q (q (q (q (w 0x14c10a8cf4807f 0xd540b08af3046a 0x233443888130fca 0xc24070853f0af6) (w 0x3b2a044c36d0242 0x2b422b41178d26 0x39e2056c20115ce 0x2dea0dfce1f0576)) (q (w 0x1f9449787a9075a 0x156c58b88c303da 0x7c61b680e10e3a 0x17843d183ad05ed) (w 0x14fc4b4895703e2 0x183c1b681210e8e 0x7c41f180ac83e3 0x1c7c3b486fd12d2))) (q (q (w 0x1a4c4d540ad8c1e 0xd6475340ad815a 0xba40c482d5075a 0x38438e80ad090a) (w 0x3cc1b681210e8e 0xfc3a380891346 0x45c4e0408981e6 0x154c044871f049a)) (q (w 0x26ec01f81570ae6 0x265a044c71f0176 0x55c04480ad837e 0x154c2b9871f007e) (w 0x2262dd8a3e807f 0x15ea079c2191879 0xa4c775411795c6 0x3abc137826d0806)))) (q (q (q (w 0x5ec435884100a6 0x4b40978a0f012a 0x1cfc29f8111024e 0x6fe1b5823f0612) (w 0x157400184ef1595 0x181c51580950ab6 0x2c4c08b886b0912 0x28b40df839706aa)) (q (w 0xc2439f871d0a7e 0xe1b5823f1412 0x9bc1708aa312ad 0xd544368843012b) (w 0x5dc0be811100a6 0x3340738a2d0366 0x25e411f836b0006 0xfc3ae8a090ede))) (q (q (w 0xe184873f0642 0x275447586af0aed 0x5de1b5873f13b2 0x117422b82cd14cd) (w 0xcb42ad83ad0bc2 0x2520d9c71d0e3e 0x6a4073813b00a6 0x20fc42f88b90366)) (q (w 0x2cf4088809902ee 0x25e411f836b1626 0xfc29f8003090a 0x26ea001c3090642) (w 0xe001871f16ba 0x9c204ac74b1375 0x268a09dc45d05c2 0x1d3c66240038006)))))) (q (q (q (q (q (w 0x1c7c5a2899682ef 0x348420d40038006 0x3b2a0dfc7bd0367 0x7620f8c75d145a) (w 0x154c4a581f10956 0x766001871f0ae6 0x32da0f8c6cd1781 0x255469083e30416)) (q (w 0x8ee51b85bb1366 0x9263a480891365 0x4b44b7423b8476 0xa9c22b8b130832) (w 0x82c184823f0f42 0x2dbc24283e31546 0x3a144bf895d133a 0x331437e87490e9e))) (q (q (w 0x1c7c29f80e70476 0x28da11dc321007e 0x926124875d140e 0x116c4ea82cf05d9) (w 0x2f24196841910be 0x81416083ad07c2 0x2c4c088812d12de 0x2dbc2428309047e)) (q (w 0x1d3c742897f133a 0x331437e87330e92 0x14fc0ec823b0492 0x1c74190803f0e3e) (w 0x14845f341d98006 0x331211dc7830f76 0xc0ec89a70e92 0x7666fd8cc48007)))) (q (q (q (w 0x1a045008eb70fad 0x1bfc0ec83e107ba 0xfc38f878f198a 0x1b62001c9a30006) (w 0xe0c4bc41d985fa 0x38438e82e68493 0x204c1328160849b 0x56408b88cd15e6)) (q (w 0x14fc0908309139e 0x273a150c0e10e3a 0xe6440541b98372 0x85c132885102c2) (w 0x100c203835515e6 0xc24126818902b2 0x1c7439f853f0242 0x1cfc4cb82a101c2))) (q (q (w 0x116c1e882f2849b 0xa8620f820716f2 0x45a153c377132d 0x48411f8b610dc2) (w 0x1d3c12642bb8a7e 0xfc0018249198a 0x278a126c03f12f2 0x24bc0f0805d1622)) (q (w 0x183c4b48b410582 0x178406682150576 0xf7452c8d39067a 0x1c7c4dd8987047e) (w 0x10241ca42bb8e7e 0x1bf415d42c18c1e 0xc03e874b0e06 0xc153824d198a))))) (q (q (q (q (w 0xfc4bc8cc50e9e 0xd7c5758cd68007 0x1f60d688b2807f 0xe00182b91989) (w 0x268a0d6c7e50651 0x1c746b240038006 0xa9e350841a849b 0xae6001866515a5)) (q (w 0x372a15dc71f1c99 0x1f5c31b83e107ba 0x1bf438f8699171e 0x16ec15d42cf8dfe) (w 0x199413182ce85cf 0x19941738938859f 0x1a6418082ae85d3 0x15cc2a985bf055f))) (q (q (w 0xba4173876f0dfe 0x19942a9876f059e 0xb9e15c86ff0006 0x191422b81e105a9) (w 0x3a9c1aa83ad07e6 0xdb40c48159065a 0x38438e81210612 0x1dbc15782ba85ab)) (q (w 0x154c16a8973055f 0x2543a787330dfe 0xae417382cf0cca 0x38144b840958006) (w 0x19942a982af0dfa 0xb3c04a86ff0006 0x8ca001c2b90006 0xc4d140958552)))) (q (q (q (w 0xabe09682c08007 0x372c23e83e11c8d 0x19bc31a8637005a 0xae631487270d32) (w 0xb344428c63051d 0xb061ee845708ba 0x1c9c31a846d1d1d 0xc2415742cf8d32)) (q (w 0xb9e001824085ab 0x1b4a174c0031379 0x327c35a8e07054e 0xb3e31482ce854f) (w 0xbb623a82310c75 0x8c4179ce4708f9 0x1ce41b782d4861b 0x139c29786d886b3))) (q (q (w 0x18d43c28c6f08da 0x2f2435c8a8a8727 0xe663328a8a872f 0x31ba1cfc38512f1) (w 0x2a8c16743a798c6 0xae44a183a70cca 0xb3e17385530642 0xe6663786b90731)) (q (w 0xb3c1d7c3d11792 0xd644cb42cf85ce 0x5a403243b18132 0xec4129827f0106) (w 0xe5c180857308ba 0xba44a182cf0602 0x9fa129c2e70cca 0x1c141c942cf9486)))))))) (q (q (q (q (q (q (q (w 0x1a643938b8f18c6 0x94e12989ba8727 0xec633283930571 0xec21dacc6f072d) (w 0xe4c4d943af875e 0x196a153c665054e 0x18a44d987510d86 0x290c578827f0106)) (q (w 0xa9c1f083d11792 0xc843328553075e 0x2f246378a56854f 0x199434c8b8f07a2) (w 0x94c15389c50f06 0x2612129c2e71286 0xe4c31b8635061a 0x154c39386290d32))) (q (q (w 0xa9e12982e70cca 0x199415383d10769 0x19941c942a785ce 0xa9c4d6898907ba) (w 0xc32129c25305ce 0xae431b863507ba 0x2e3439386290d32 0xbcc31a42a78cca)) (q (w 0x18a40c786990452 0x19942a982b98e4e 0xc3633282b885e7 0x83c27d85190a75) (w 0x292c22e86d90da6 0xbcc4a283010d32 0x154c25582a70cca 0xe5e180839685e7)))) (q (q (q (w 0xd640b4835d1331 0xb6c4e282cf08b6 0x25ac36986bd05ae 0xc040fe8bc90d32) (w 0xf741cb89451312 0x12ac15382f307a2 0xb9c332855304a6 0xe4c4d741fd85d2)) (q (w 0xe00189af0d06 0x25da129c3931281 0x13ec36c42e78726 0x1c9c34c8a4b1d1e) (w 0x154c1808aa305e7 0x4332825305ce 0x7f400180010cd2 0xb3c16b86d28007))) (q (q (w 0x25e44d580830d32 0x2f24000866518de 0x19a4001894307a2 0xe0fe82e90002) (w 0xba4129c6670001 0xe4a001c1fd0006 0x37d41aa41fd8d06 0x26aa173c6e10dba)) (q (w 0x106406a435983fa 0xf441cc89ba8727 0x19a41ac80011792 0x4844cb43978002) (w 0x2bcc14c8ea68733 0x1ce40ac818905ee 0xc24090837b0e2a 0x74141405580aa))))) (q (q (q (q (w 0x3a9c39382150382 0x1c544c789c515e6 0x34743de401d86f6 0x3a9c19283f30bc2) (w 0x6cc62141c18f06 0x743c181c11312 0x1e3c0ac818900aa 0xdec30287150e72)) (q (w 0x261a00ec0030242 0x28f446687e50f52 0x2d5c51e40558242 0x9fc0f0811100a6) (w 0xb5c4cb8bc714fa 0x15434c86d305b6 0x1564a780010cca 0x261c1bd873905ed))) (q (q (w 0x3a4406489688383 0x265c4e8824b14fa 0x199402a860f0382 0x218419440558002) (w 0x25e452180548193 0xf441f083ad1792 0x1561cb83dd07c6 0x275440888c10079)) (q (w 0xf63d4885f10ca 0xf741f1894f130e 0x1af464b41c1875a 0xa664bf89730507) (w 0xbde36986bd1381 0x56419443258d32 0x44438a8739070e 0xc920acc9d114fa)))) (q (q (q (w 0x2f240e082991486 0xf841cb80010cca 0xba41ac805507a2 0x12c450b40558006) (w 0xdec00081b90966 0x1eb417241b98242 0x1c5439f80e10372 0x2f220e0c12106f6)) (q (w 0xa6615c86d30d72 0x1e3c4c48a010602 0x1a6414c42b98cca 0x26ea14cc3011332) (w 0x7844f5811100ca 0x15cc2a9829903f6 0x199c00086650e7e 0x154c2558001054e))) (q (q (w 0x2f2435c89ba80cb 0x1a6420a86d305e6 0x183c180829903f6 0xe1c07081c100ca) (w 0x199433382a70572 0xc2a982e90002 0xa6a032c0550956 0x154c15381c1844e)) (q (w 0x19941ee872b0956 0x15403282e90002 0x1ce400e81b880cb 0xa9c33382b901c2) (w 0x12ac03282e90002 0x76001855300aa 0xc3414c81d11389 0x55c2b9801d0cca)))))) (q (q (q (q (q (w 0x19415386670006 0xba400080550956 0x38401e401d8aa6 0x5641258eda807b) (w 0x2f24521803d0532 0x741d683e107a2 0x199400182b901c2 0x15425582a70cce)) (q (w 0xe2a982e90002 0xc39583dd0381 0xba40008665054e 0x268c2a980550956) (w 0x7608881de8007 0x1b6201ec36f1acd 0x17cc3d140558d3e 0x1a8415286d280cb))) (q (q (w 0x1bd40cb85de82b3 0x1adc68041b98df2 0x77e16586d283a3 0xa6656083eb0505) (w 0x18da0efc2d703bd 0x1bfc5c78ec50552 0x1a0434c87270dfa 0xa9e0f789568537)) (q (w 0x1e0c51c8c831581 0x331215cc6990e4e 0xa8c31b42cb8536 0xb2c4de42e59d8a) (w 0x18dc7238e3285d3 0x1c7c5c787050fae 0x332a179c6810d32 0x2484720430d8cde)))) (q (q (q (w 0x1c7404686a509fe 0x67e3c3819e811b 0x1e7a192c2c3181d 0x3b121cbc6a50bf6) (w 0x38da1d7c79f0e0a 0x67c3d243b18d4e 0xed6560819f8f46 0xfb21dbc74317ad)) (q (w 0xc2474f43b98742 0x61e2e78186877f 0x9ba1e3c2170655 0x1c7c6f9405980b2) (w 0xf262d68b3084df 0x3322133c68304cd 0x1c5c70d43cb8e5e 0xfae2d68ec687af))) (q (q (w 0xe6a0c7c727031d 0x1cbc176439b8e82 0xf638b803c85db 0x7421f6c759189d) (w 0x1c9c1cb41d18cf2 0xfde30e8c64872f 0x3a721ffc7230c5d 0x1c5c6ae44078eaa)) (q (w 0x10361bb8eb28817 0x2ba207c7451d5d 0x2be408240af8e8a 0x10462d28a8e820b) (w 0x2fc2209c71d15d9 0x167c01c44298e8e 0x4c63d581308073 0xaea059c2050165))))) (q (q (q (q (w 0x1d1c15742bb8d02 0xb5639f82d4855f 0x702173c74505cd 0x16644f541c18e5e) (w 0xa262138288885b 0x6204bc0d9012d 0x1d1c08b4019868e 0xe563a38394822f)) (q (w 0x3902079c36b01e5 0x1d1c6ee442f8e3a 0x10e65f18e66886b 0x2aa207c36b081d) (w 0x167c04b4037806e 0x663d58018812f 0x10e2055c7350229 0x1d2c33b41158e32))) (q (q (w 0x10f60318e528873 0xaee66286ff0575 0x34ec4e044438956 0x1b44168828e888b) (w 0xfa463184478db2 0x255c34c85391c7e 0x278c0f981ef125e 0x8fc1a7886f1022)) (q (w 0xdc409083fd1376 0x265c21c86870006 0x37fc22343719356 0x1dba21cc7050a5e) (w 0x112e34684479412 0xba4222817706e2 0xaee2a982ba82ef 0xaea0bbc97902ee)))) (q (q (q (w 0x110c0bb43718956 0x3b2c4e041778aa6 0x3e332800e8887 0x110e00181770886) (w 0x1c7c2b985530159 0x28243b640ad82ae 0x3c38f80ad132e 0x261a056c00302ee)) (q (w 0x91e001878f048e 0x91c001800f088d 0x37f40bb8443015a 0x3b82056c37102ee) (w 0xa6c51b417794da 0x2ba123c0ad0b26 0x1dc21b8c34f18ce 0x16542c989ab0d0e))) (q (q (w 0x250a123c0ad048e 0x16540ed44438b32 0x2b612380ad0b32 0x26f20edc4ff0f3d) (w 0xda41ca40ad815a 0x91e18483fb025a 0x19421cac683145d 0x7bc0af444798ce)) (q (w 0x11863f3880a88a7 0x10e2231c3dd03f9 0x139c5c7869918c6 0x541f48c6d14ca) (w 0x1bb458944398d1a 0x576090874702ba 0x10e6056843905d1 0x541f4855305e5))))))) (q (q (q (q (q (q (w 0x224056843905d2 0xbce2ca89aa85d3 0xba64de82e90575 0x10e670382d3056d) (w 0x17f416685d30f7d 0x1a6434182bf0da6 0x2adc35e8d931932 0x2e9a15fc783171e)) (q (w 0x2b2232c23f0cd6 0xaec17482c90352 0x68423a8e388353 0x2b4066812511d2) (w 0xba40d48003001e 0x12ac0dd400f9356 0xba40d48553001e 0x3c2c98d26801f))) (q (q (w 0x26ea007c9bd05d2 0x381a056c9790cd2 0x2702092cc050856 0x433282e5120a) (w 0x18a434c8727001e 0xafc33689aa8343 0x154c0d089c112f2 0x4056800f0002)) (q (w 0x1c341b041a1801e 0x1f240d041a98dfe 0x68600785970006 0x18a418682a91d89) (w 0xafe3e489c08577 0xc3415b82731225 0x6844e086990e4e 0x3c2cb80030f92)))) (q (q (q (w 0x4f400a808c84e7 0x28e419282991356 0x26ec4e086670f06 0x1c9c00086650a7e) (w 0xe0413981a10d32 0x4f600785970006 0x117c1958a750aad 0x1c9c0c78635042a)) (q (w 0xe744ab42e58d32 0xeb417286ff0572 0x342c51c83090bc2 0x14fc09e89c1132e) (w 0x1c9c00086650e2a 0xc1c081a10d32 0x154209ec00f0b2e 0x2f9c4a1842b0106))) (q (q (w 0x17f440985d302aa 0x10bc04688c3042a 0x17844ab80e70ab6 0x28e43aa82991356) (w 0x25a433387831a16 0x14fc2a989bb1382 0x1c9c00086650e2a 0xe0413981a10d32)) (q (w 0x4f400785970006 0x24541d08be6811b 0xeb417286050dfe 0x28e418482470bc2) (w 0x27044cb89691a16 0x14fc1c0813d011a 0x10ec00086650e2a 0x68400785970006))))) (q (q (q (q (w 0x1f244c386990e4e 0x23600785970006 0x1a64000866505ed 0x2e3c1ea8035156e) (w 0x3c113818f0e0a 0xc3e481a1011a 0xa3a001c00f0b2e 0x3e3958ab717e6)) (q (w 0x15a2046c5f91a25 0x4f623d8b270052 0x2aaa0aac30706cd 0xa3a0c7c6290ce6) (w 0x14042b341a1859a 0xecc1e0884e848f 0x1b7c770826e84e7 0x181430b857b09ce))) (q (q (w 0x25a44e08ce70476 0x3a9c1cd88db07e6 0x202c53689d913aa 0xc240908747101a) (w 0xae623b84e684df 0x17e43c2854915f9 0x85e10b843485cb 0x85a174c1f31aa5)) (q (w 0xa6453842178612 0xbde235856e8533 0x1882192c12106ad 0x1421abc4e109c6) (w 0xe7624f86630a4a 0x3c607881010019 0xe4a097c12f17f5 0x1e8c3d287870d42)))) (q (q (q (w 0x34c07187da8727 0x1c9c18640d384e6 0x1e74228818481c7 0x368c55242739792) (w 0x1ca434c84710d06 0xece1ff876e861b 0x1ca42f785490acd 0x8ee0d9823a8783)) (q (w 0x1b521eac23f1b7d 0x218401e43ff8a2e 0x374a217c36f02be 0xc24334823f1bf2) (w 0x20c54f443586de 0x27b436f832c88cf 0x202c53689d50af6 0x2f1a235c15f101a))) (q (q (w 0x19bc15d447d840a 0x8041c942bb8d32 0xd7a1c9c7290bf2 0xf5a240c7010e1e) (w 0xf520fcc36f03f2 0x47c03e43d5825a 0x1f9406c8de301b2 0x1f638b87651222)) (q (w 0x15e41ea848512ed 0x10d208fc9d5025a 0x2b744f743d58242 0x116a243c409025a) (w 0x1d92246c41918de 0x18f2173c2e71d1a 0xb4c21b449f8aca 0xf8420d8e26886f)))))) (q (q (q (q (q (w 0x12b41d8841a895b 0xa9436a43b18e92 0x12c628b84af8d42 0x21a2259c36b12f1) (w 0x11ae235815f0dca 0x2aba25ac4ad1b15 0x3240b244bb8d1a 0x346a064c3bb01b2)) (q (w 0x1f5a0b2c7290bf2 0x1bfc34c8cdd0ac6 0x13662dc8d268777 0x392226dca730971) (w 0x28c25d44dd8dbe 0x1e1415c44df88e2 0xae2095cc990256 0x333c35b85631936))) (q (q (w 0x138e65386990cae 0x2c4c1aa86eb088d 0x13a62da8a1a888f 0x311a1d9c5b90765) (w 0x58c4ed880f087e 0x1bbc223443f86ee 0x1a6426f415d82ba 0x1a041dd8cc489bf)) (q (w 0x2e8a1ddc9a316a6 0xa3c0d98d8104e6 0x28e42f783d109ce 0x1ca46408d211a16) (w 0x26aa0d9c9c10d32 0x13b63b282738b36 0x12140308c490ec9 0x14c44d5892f0b36)))) (q (q (q (w 0x1afc36a85290a5e 0x13be2f785f509ce 0x15e44cb81111769 0x26ac242860f023e) (w 0x1f404c411f93aa 0x25a420c845b03c2 0x166c3b28907023e 0xebc37e86831356)) (q (w 0x1a6439f8c99152a 0x261c38b839f12f2 0xf4463783e1075a 0xad415d80ad1376) (w 0x26ec05684ef1792 0xf4415d8bc918de 0x255c4bc873f0e52 0x1c5c1cf8699011a))) (q (q (w 0x337c4dd407d930e 0x24bc294866f00c2 0x1aa410786d50da6 0x183c04b87b31286) (w 0x19b42cd87170e7e 0x107c7538996823f 0x229c08f89690132 0x241c4878871124a)) (q (w 0x11743b283f31222 0x166c336877308aa 0x1f41ac8b8f074e 0x25e44ab839f0e2e) (w 0x23439f8987137a 0x148436a407d8d32 0x2f246378184811b 0x1f40d9411f87a2))))) (q (q (q (q (w 0x325c2588ab080fb 0x22c20c2c6bb0eaa 0x347c36a896905c2 0x13b20d9c6bb1b02) (w 0x5644ec8683120e 0x6cc1f983b91576 0x1aec0c28997047e 0x255c27389bb015a)) (q (w 0x2e3c2fc85ef0576 0x1e0c64086991a16 0x1ce438b87c91382 0x26f44bc89a3073e) (w 0x1f603e8729130e 0x25a4497841918bd 0x58a0acc1e303da 0x40c19f41b383da))) (q (q (w 0x26ec24284da856b 0x1b54090866f0a52 0x314435f89970da6 0xe3c1168159051e) (w 0xad44a18063093e 0x1c243c285f509ce 0x292c2cd866d0e0a 0xd645c783a718c6)) (q (w 0xf2c4ab872907ba 0x187c10141598d32 0x1b54298892e8407 0x221c22482e105d6) (w 0x7941fd8b1f13b2 0x265c11f820312d2 0x1af421c81851376 0x17bc1d68ab709ce)))) (q (q (q (w 0x27046408d0b1472 0x5644d187c90716 0x26f44bc89570d32 0x1f603e83cb0e52) (w 0x347a0accbc9033d 0x14bc26a4185884e 0x17bc2fa84e6833f 0xa3a095c12b03cb)) (q (w 0x1e1c06080351b32 0x30634286990e0a 0xad61808d991791 0x1b4c6c083a10069) (w 0x1f244e086bb0da2 0x3045c782b51346 0x26f434c86850256 0x36401e403580fa))) (q (q (w 0xe7e307848680fb 0x5721d7c4a70a4d 0x57611f84850242 0x8f21eac59f07a9) (w 0x241c2148b4907e6 0x30c086441f8242 0x10e65138ea68853 0x7bc06c826f02bd)) (q (w 0x10f2137c12106e6 0xeec165443d9646 0x30415a8b8e8597 0x268c66e81e50596) (w 0x322060c6810d32 0x7bc0318639042a 0x1d9c4a185930ac6 0x261c14d837d1432))))))))) (q (q (q (q (q (q (q (q (w 0x25e406086810d32 0x1ca466e85f912ae 0x26ec7118ca68193 0x18c090843f047e) (w 0x250c4cb859d03de 0x255c06483b315b6 0x1ca44bc8cdd0bf2 0x30434086991356)) (q (w 0x27641cd40c9806a 0x1d240af89c11016 0xdcc090826f01b2 0x2c044c3426f83de) (w 0x255c2ce826f84de 0x13644cb816d1286 0x3040648de50256 0x26ac01a87290d02))) (q (q (w 0x1bfc34c87d68193 0x3242388687155e 0x26ea064c0350e52 0x1ca44bc866b09c6) (w 0xad40b6812a856b 0x4ac13789568257 0x38644a1859d0182 0xd415a8bff132e)) (q (w 0x26aa060c0c90cca 0x32433280c109be 0x398a01ac0350e52 0x1d1c0ae40c18dde) (w 0x26d2064c66b0b3a 0x15e201ac003006a 0x107c4ea812b8c0a 0x36320aec121120e)))) (q (q (q (w 0x80c142416d8e9e 0xfcc70442039a3e 0xa161f1839284df 0x1c141f083dd1d89) (w 0xad634c8c991496 0xb2e23885b70acd 0x3bca1bec1e108b5 0x11c42684393824e)) (q (w 0x1a2c55543bb8d16 0x77e0ef8a9e883f 0x27546df86450af1 0x121e0808da4887f) (w 0x2bfa1cdc1210735 0x11426644a78a92 0xdec0af44b189ae 0x378a26cc59f0242))) (q (q (w 0x194a26dc38701b2 0xd364758b49069a 0x3a20bc4171639 0x18f2007cab7177a) (w 0xa3a26fc23108f6 0x1e2c1f6865915ae 0x327c75f87050f12 0x12ea1f6c4210d6a)) (q (w 0x1a046a544bb8e46 0x13b6611876489c7 0x161a277c6b717a5 0x2ab42ad44f18df2) (w 0x11541d58c6e89e7 0x13de11b8ee689eb 0x121e2b484870acd 0xd521b3c14506cd))))) (q (q (q (q (w 0x33c06e84f705f6 0x96a17dc36d0612 0x96e32d8659009e 0x2f0a284c7411a5d) (w 0x2f2a288c7410c1e 0x144e38c80e719f2 0x129228cc1191bc5 0x7b4276451f9a86)) (q (w 0xf843d2452580ba 0x1bcc76645278d42 0x25e38b80968a53 0x14ae2268a7d1791) (w 0x3ad2296c51d0da9 0x1c2c331455180ba 0x22ea2aac7570b0e 0x1d4c558456394d6))) (q (q (w 0x15be3798a028acb 0x378a278c6f309e1 0x1a0c26a45758b4a 0x16e637e8be88b2f) (w 0x188a2dec5a50ec9 0x171e2c4858d0bb2 0x1f2253c5f1094d 0x440af407d878a)) (q (w 0xbfc05b401182c6 0x148c05240b78a72 0x10620eac1d505ff 0x13c15b452387c2) (w 0xf0c1e345c98a1e 0x8c45ce8b26878f 0x2b841d186548b97 0x116c22b82a5051e)))) (q (q (q (w 0x31ba2e6c42104ae 0x335c22d85cf8636 0x10e618484388ba3 0x29b44ea89ff1cc5) (w 0x364229880d1016 0x2c5a229c37f0b3a 0x55c22185eb0a7e 0x17b63478a7e8bcb)) (q (w 0x1c8431d8d110fad 0x1a6407145fb8d02 0xf24658858c81c7 0x16b42a3875b028a) (w 0x182633487648c0f 0x34b22b8c36f0ae1 0x1cc42b3460b8612 0x16ee2dd8a908c1b))) (q (q (w 0xe84145842507dd 0x187e080856c8c23 0xc545df804b1711 0x144e1e285128097) (w 0x38c224dc49b09dd 0xa2e14582a3055a 0x10f2277c23f1649 0x1214223443d8612)) (q (w 0x58a223c747047e 0x15e02b824508c2 0x91628e85210b11 0x11862fb85f109cd) (w 0x189e03185a709d9 0x3da317c5a71ba5 0xf1419440f78e62 0x152c07b432981b2)))))) (q (q (q (q (q (w 0x142e285889a81ef 0x35a234c4eb08d1 0xc0413c40d78e3a 0x11ce239861e89d7) (w 0x3230fc5f10ad5 0xc4a063c029018e 0x4e42c643138d46 0x138427286008273)) (q (w 0x3e607c81748c6f 0x15231fc2db051d 0x2408640558a6e 0xcce1998d228a6f) (w 0x1b6436b82b10c7d 0x1874144463f8742 0x173e2e784548c8b 0x19261058b550721))) (q (q (w 0x2d8a326c5af1435 0x2b9c1008b6505ea 0x1a0c2998ca28403 0x9ac10a82668ca3) (w 0xe9a329c65105c2 0x32a1d3c2f51792 0x1d5c24d431f863e 0x195634d81828937)) (q (w 0x195e6468d870949 0x19662a385ad0b0d 0x329220fc229083d 0x19862d8865b8eb6) (w 0x128e28785c90945 0x274a338c75518b9 0x1a740c1467793ca 0x1a1e5e481fc8cfb)))) (q (q (q (w 0x6fa11dc7530475 0x14040ed41bf8ea6 0x76e37c8585099e 0x36ba349c0791955) (w 0xc14106469589c2 0x1aec30c8564841b 0x126e337849a8acb 0x1a5e2c8816b0b0d)) (q (w 0x343a351c75318b9 0x52c1b146a58942 0xeea355c75b063a 0x2f521ddc0710926) (w 0x40401246ad8202 0x14de0058536804b 0x11a625c8469096d 0x309223bc477186d))) (q (q (w 0xb6c55844b780c6 0x12e63c187bd1bae 0x1d543e1870906bd 0x108e09f84228d5f) (w 0x6861d082a50341 0x34a42c684c31941 0x130e3e389a2854b 0x2ad2358c72f198d)) (q (w 0x1ade39789d115ee 0x7ae49781eb12d1 0x14da013c0270a09 0x15242b685670be2) (w 0x1cb4238867c8a0b 0x1b1e06c8e0e8cfb 0x1a640c18e4b01c5 0x60e3968cee81c7))))) (q (q (q (q (w 0xd3a365c3871d71 0x14fc0908599158e 0x75616c81d48d9b 0x26f205dc71f0175) (w 0x1cb416546dd84e6 0x3261bb80c88597 0x172a26fc72f09bd 0x1d6c1b3410b8216)) (q (w 0x4e62a7813886cf 0xaea2e5c41d0d6d 0x1d1c1ea42bb8e4e 0x4be3a3812e87ab) (w 0xfb2304c7370c11 0x1c542de43ed8eaa 0xf1e38d83c68b7b 0x37c231fc1a10c7d))) (q (q (w 0x186433b46b78282 0x1b2e2d286ca8cef 0x10e221ac7450869 0x1cbc24f443986da) (w 0xb9e3a282e6893f 0xd3226dc71709b5 0x1cb4243434d8e8a 0x15d638a8574890f)) (q (w 0x1792223c66b088d 0x47402b45e581b6 0x47638381da80af 0x6220edc36b042d) (w 0x20c04741898b32 0xc240c48354842f 0x1a6c013826686d7 0xd9617e8364804f)))) (q (q (q (w 0x1e345b18197082d 0x19562368654882f 0xcb2275c22709d5 0x1b96184836d0e36) (w 0x9aa373c9d106bd 0x16844d5426b982e 0x1c6c1e289fc8dd3 0x1c7e5d28b8e8de3)) (q (w 0x1d9239fc7270d32 0x35ca3a0c7150b42 0x8fc285474b81ea 0x33b42bd85e70bc6) (w 0x27542ad812f06aa 0x20344058a2b13b2 0x4843a385990a7e 0x142e07083090e32))) (q (q (w 0x16e02d80df02c1 0x29c22bdc0351371 0x6bc14745e3875a 0x13c20d7c70d0636) (w 0x9745c4451f8a3e 0x17360a085cd16ee 0x10f207cc07901f1 0x23ac4eb443d8b3a)) (q (w 0x1824488890710e2 0x1d6639b8669047e 0x2cb2048c091016d 0x2de18089130346) (w 0x1d0c090823f06d5 0x99457941a38e3a 0x233440987e502c2 0x48407089cf022e))))))) (q (q (q (q (q (q (w 0x45e18487470a7e 0xc545df816b0b99 0xdae3a78adb149e 0xe0e38e8383162d) (w 0x17363c486170f79 0x185e070811b0859 0x28ca36fc6df1999 0xdbc38b8ab901a6)) (q (w 0x96e337825a81a7 0x37da3b6c6f518e5 0x150c05e47718df2 0x2f62ac855b0a82) (w 0x15060a185b11b4d 0xd4a0d7c6fb035d 0x1d1c4ec89d51652 0x11e623c85688a87))) (q (q (w 0x147a37dcbaf19ad 0x1fc764451f8df2 0x8c555407f892e 0x1aa3b9c70b1b4a) (w 0x30aa035c3050a72 0x309233dc3010cf6 0x116a3bbc05f03ce 0x9aa3bcc45716da)) (q (w 0x9ae11b8871108a 0x1a643bdc11f0f41 0x1dfe5ac89868efb 0x39c3c0c3c50079) (w 0x1ad4314825a8f1b 0x2bdc4c3425b8ea2 0x158e2b183d68f23 0x194a3c9ce0d130d)))) (q (q (q (w 0xf744c346539086 0x1e5601a89be87bb 0x276448786db0ec9 0x1b6e39d880b1022) (w 0x24341aa86e10ec9 0x9b441f884313b2 0x1b7c40546e18e76 0x1b7e2cf8163184a)) (q (w 0x6a352c1430d49 0x1c941b5816b02de 0x6e3a78de7165e 0x29221b5ca0513e5) (w 0x21c4206897903ea 0x4b43078cd3119a 0x26dc4dd8969136a 0x2d643928b5d1382))) (q (q (w 0x232c3bc841907e6 0x1a342c98943132e 0x26ac51f85af0b6a 0x7d61b58987165e) (w 0x2a7c2f682d30fc1 0x11741d0863f0996 0x1a341808a1b08b6 0x2c846ad8e36881b)) (q (w 0xec63a483b1095a 0x2a9455580290bf5 0x17b62da868d08e2 0x17ee37888610d8d) (w 0x10842e8cbcd0ba1 0x1d245688b7d07da 0x1d74225894087db 0x68e07081a28897))))) (q (q (q (q (w 0x24ba3cbcbdb1381 0x25a40f380530122 0xa2462e8dbd02c2 0x144c302850b12ae) (w 0x48429f8117137e 0x26dc3a483b101c2 0x16bc4e089b512f2 0xdb420687970b26)) (q (w 0x24622589ab0612 0x26ac3468c851381 0x2461b581f50122 0x384c2108d510ba1) (w 0x1d241d88ad116fa 0xfb208bc9b31326 0x265c206868d02da 0xc8404881171382))) (q (q (w 0x2d2c4cb409183ea 0x17b40d189b4822f 0xc845b586ff0e02 0x26ea0b6c9790492) (w 0x32a44db816d16e6 0x3405c87d282db 0x14e40358075104a 0x17449781f7060a)) (q (w 0x16c6de8ef702c2 0x26fc289850b12ae 0x384001853f12d2 0x26dc4da812105aa) (w 0x5b42c985af0b6a 0x92408b830912f2 0x7d4225843b081a 0x16e4d5809106d6)))) (q (q (q (w 0x3632035c2d304c1 0x267203ac3210536 0x17ac0ad850b0c1e 0x1664216815f0706) (w 0xe640f080e10a7e 0x25e44db805b136a 0x34ec5548733137e 0x2d2c39086030ed2)) (q (w 0x26ac03a82490d1a 0x26d41b685e480eb 0x7844cb89b70732 0x277c0ad40918e36) (w 0x2444cb89b503c2 0x1b640a686d28123 0x13a45a580908173 0x24650d85930c9a))) (q (q (w 0x1b6405c84cb03bd 0x26fc05d86990602 0x1a3402d87ab0122 0x11144d580751436) (w 0x294203ac36b0896 0x183c4bc89690832 0x14fc58b8b6106ee 0xddc11389788123)) (q (w 0x17ac0ad860f085a 0xcf4066828b0122 0x24638c81e1067e 0xddc029808f12f1) (w 0x255c2f585e51632 0xe6404883db002a 0x112c29f8719132e 0x28fc2c98d4103c2)))))) (q (q (q (q (q (w 0x1c945ae8adb068a 0x26fc3468ae90e06 0x35044e08603136a 0x26ac4c380350d1a) (w 0x16e03a836b00b6 0x26da048cd491351 0x261c02d809119ca 0x654529405b80ea)) (q (w 0x19da03ac7890c26 0x184c6d04091848a 0x124c26640bb8ea6 0x106c57083aa829b) (w 0x694275416d851e 0xfe2e7803e832b 0x68e39c87371371 0x104a0d2c2fd0625))) (q (q (w 0x2cbc4c341df81c2 0x7de608898683eb 0x19bc34c83a70db1 0x6560ca821c848b) (w 0x11545288c9f19d5 0x92629c8b84843b 0x312c4db80011369 0x8440b3816b028a)) (q (w 0x2b438385db0492 0x1af412b8bad162a 0xf6c57b803b08a2 0x12c5c481d3043a) (w 0x10845ac8c11177e 0x73c18a89c10eaa 0x261c23189871356 0x1074343403b9356)))) (q (q (q (w 0xd44db404b9356 0x1bfc38686fa83a7 0x1a6415d8ec50da6 0xc844d586830e4e) (w 0xbd41f0804b0076 0x842025c3591792 0x3ac74880710142 0x14ac12582cf08ce)) (q (w 0xbd4025869103f6 0xd641f18bc907a2 0xc4db404b9356 0x3ae1a489a28143) (w 0x261a0fdc7e50651 0x118423c421d95d2 0x2844da424989ce 0x95e392876a8143))) (q (q (w 0x1b5a144c13f17f9 0x152430f428b8a62 0xaee10a8ab88537 0x259a167c0430cb9) (w 0x186455842d38242 0xdb44ee42d58d82 0x177c062800c8627 0x16c4cf40c599e2)) (q (w 0x57c43086e4862b 0x7140c3434986da 0x76c48b85450fb2 0xbec40c843d0432) (w 0x27542ce884b109e 0x27641aa82371d4e 0xdb418481210e8e 0x13c414e851e830f))))) (q (q (q (q (w 0x2d444df41c58dea 0xf6c4c341db8006 0xa761d98986846f 0x18644e9851d1561) (w 0x11ec59d42fb8ea6 0xdde09f8d1886b3 0x32e21c1c5f719c1 0xbdc2e1439981fa)) (q (w 0x1cec28c42f79a62 0xec65c889868757 0x121a1d9c48f0511 0x261a1edc5b708e2) (w 0x1c6c6b341098212 0x1af46bb87ba87db 0x1eec25783b8881b 0x187411c43b98f06))) (q (q (w 0x3ee07d89868473 0x10f627286130cad 0x173218cc319130d 0x19d40e044338866) (w 0xf961f289868383 0x261a10fc21f130d 0xd044c3433d867a 0xcfe19f89868683)) (q (w 0x261a1e6c3cd130d 0x40c4c343d987b2 0xd0e1a189868207 0x43219dc33b130d) (w 0x1cbc4c3410d8642 0x3be07789868897 0x261a07fc0ff130d 0x1cac4c344638e4a)))) (q (q (q (w 0x121e398898688f3 0x261a19cc339130d 0xc841f84225844a 0xcd619a898687e3) (w 0x261a18bc317130d 0x89c4c343d387a6 0x8b61168986844f 0x8ca118c231130d)) (q (w 0xfa44c342338642 0xf9e1f3898687d3 0x261a247ca0d130d 0x2efc4c344939196) (w 0x13a65c58986895f 0x261a275cb95130d 0x2adc4c344f1973e 0x14665d889868a17))) (q (q (w 0x261a28fcac3130d 0x2cdc4c3452b9766 0x170e5cc89868b5f 0x2f322e7cb9d130d) (w 0x31144c345d18642 0x179662b89868bb7 0x261a2f6cc05130d 0x163c4c343f787ee)) (q (w 0x187e64a89868b1f 0x261a326ccd5130d 0x30fc4c341dd83ba 0x1a1e52c89868caf) (w 0x261a346cd71130d 0xc846d246e59922 0x1c8652e89868df7 0x261a392ca41130d)))))))) (q (q (q (q (q (q (q (w 0x31e44c343cb8796 0x43e190810e8e57 0x261a397ccd9130d 0x23c4c34731995e) (w 0x4c60988986811f 0x261a082c105130d 0x6ec4c341a7834e 0xbb617689868377)) (q (w 0x261a092c125130d 0x3c4c3449f893e 0x137e26f8986801f 0x261a085c10b130d) (w 0xc842144769949e 0x183630689868853 0x261a04ac3210129 0x172c4c340f781ee))) (q (q (w 0x9e19080268b97 0x1412358c6b1130d 0xc8429b45058642 0x1dae3b689868a6f) (w 0x261a3b6c3210ee5 0x6544c347718ee2 0xb061608986832b 0x261a3b9c779130d)) (q (w 0x6c4c34217842e 0x95e12b89868037 0xf6a3bccabd130d 0xc841dc43db8642) (w 0x7060e089868643 0x106a1dcc3091a19 0x1e4c52147798ef2 0x1004202884e8f2f)))) (q (q (q (w 0x1c3ed88070266 0x4ce02f86c6800f 0x3ca202c2150e7d 0x13e431c40f38806) (w 0x1c42201c69b0db2 0x67227cc78b062e 0x173c31d46c78bae 0x184422882de8b9f)) (q (w 0x3b42146c28d07de 0xd6c3e142df8c3a 0x340c360867f0aaa 0x161c38587070b12) (w 0x1f6a1adc4950eae 0x2fe202cc4f700b2 0x2c1a1f7c5470b52 0x1bb45fb44f78202))) (q (q (w 0x241c43888eb06a2 0x83c3bf45559222 0x1e2430987b88c23 0xdbc1aa467f8ea6) (w 0x7f44df46c18612 0x26fa3c5c9a31356 0x192c63d47998006 0x1c0c1a0464b88fe)) (q (w 0x1d142aa47a38de6 0x8f40574555847e 0x241c2aa88eb07e6 0x1e9e210845a847b) (w 0x1c745368a2b09e5 0xd540e188ba89e7 0x71c13c41c38612 0x1a0c31a41c78502))))) (q (q (q (q (w 0x30c23d6c46d0d36 0xab411947af8602 0x33043eb8c930052 0x1ec63b386ff0e02) (w 0x11523d9ca9d095d 0x2e8422a47c185ea 0x135a3e6c41b051e 0xca3e7c68318c2)) (q (w 0x6c3b44033844e 0x2c840d086d28037 0xfe528803e8343 0x8bc31e82b3005d) (w 0x1a4c2db88d0805f 0x13ec300422f9af6 0xf6e34183da8567 0x13ec3b4c52f09cd))) (q (q (w 0xf6c11785490fab 0x13f428a84e687b7 0x1cb43458a3109a6 0x152438585b708e2) (w 0xf6c1178d7b0d26 0xf6c3ea864c87b7 0x3582117c549045e 0x32ac26b43db8ce6)) (q (w 0x13ac16487b08c9b 0x1a0c2db822f0e5a 0x26fa164c9bd08e2 0x17bc2338673900a) (w 0x193429784fb09ce 0xb2c6bd872d08e6 0x1a0c269804f045e 0xb2423885b700de)))) (q (q (q (w 0x217c4ec86c08d17 0x25a411f803d025a 0x268c6d481d7132e 0xf143e287cb1382) (w 0x25e44df89bb12ae 0x1240d1868b136e 0x17bc24b804d009e 0x139c1ed84d30bae)) (q (w 0x2a94066839900de 0x193429782cb09f6 0x35ec39684730d06 0x16dc11784eb0592) (w 0x8bc239800d08e2 0x1363968d7b0b6e 0x26fc02d8d2b01d5 0x68e39684ab137a))) (q (q (w 0x1f2c18483231381 0x167c1c385fb0f8a 0x26fc4ab892f1286 0x10a42c481a3136e) (w 0x17bc2ea8aa50042 0x14bc27385490ba6 0x133402984fb0a72 0x1a0c026847109a6)) (q (w 0x242c1e084e68347 0x27020ebcd8308e2 0x31c3e281830ea2 0x18042a485d5154a) (w 0x18dc254818f0caa 0x74c0d1872d137e 0x843b68aa4818f 0x2702010c47100f6)))))) (q (q (q (q (q (w 0x151c4fa807b8f8a 0xa8c13a82328307 0x174c30082670ca2 0x1a0c01084290306) (w 0x1340eb89bf1c06 0x30c0c1422f818e 0x19fc03d40c39c06 0x3401486390d92)) (q (w 0x135c15985d30186 0x380c0eb89bf045e 0x30e3418471018e 0x30c34180a71379) (w 0x30e06189bc814f 0x130428e8a870c6d 0x30c5bf82e30952 0x1a0c23881a3014e))) (q (q (w 0x1c2c3d68600814f 0x14dc2828aa5061a 0x134238872d014e 0x152c09e810c814f) (w 0x29c2b385690e16 0x1a0c02684710e5a 0x1c46ac84e6814f 0x152437d800d0f5a)) (q (w 0x159c776874b0e16 0x29c34184710e5a 0x3429783ba8187 0x11c42a584e70df6) (w 0x14bc0a640c78d06 0x3d4006410d89ce 0x17c408680c7154a 0x1a0c05380c30bee)))) (q (q (q (w 0x843e740f588e2 0x29c06185f101ea 0x32010c68308e2 0xa6c385810d05da) (w 0x1cb40848a47154a 0x11c401080f70d06 0x8407b800c814f 0x14cc25840c388e2)) (q (w 0x1c2c2c740f5821a 0x3d4061410985da 0x1a0c010810908e2 0x27040e789bc8187) (w 0x4361c7897881eb 0x26da09ec07b137d 0xb4c4ca414d8b3e 0xf0407a4183864a))) (q (q (w 0x30c39686ff0ece 0x19ca07ac4710d06 0x1b2431c822d18ba 0x1d9c07a89bd0f72) (w 0x174c1e0872d0dfe 0x12c42a4860d0baa 0x3dc08480c3001a 0x3d623886830042)) (q (w 0x68e24b804109a5 0x75e24c82cf07b5 0x25e405687130a49 0x4344df8957125e) (w 0x75c4a1814d045f 0x180c39981a3137a 0x89c19a86c90e22 0x14e407a8aab0c6a))))) (q (q (q (q (w 0x3342e985d50962 0xf040068aa50c1a 0x29c08480c30a92 0x11c4396802101ee) (w 0x28a010c683009a 0x28e3df8c5d0d92 0x139a053c43f1015 0x17c44ab40c38a92)) (q (w 0x250c06680d91c2e 0x23c4d140f5809a 0x265a07bc387071a 0xeb440587af087e) (w 0x46c235815f1bc6 0x1814161896903ce 0x23c20d80f50146 0x1f2c28789a31376))) (q (q (w 0x1cb40e680f7027a 0x12fc2c9868308e2 0x139c02689430996 0x26dc39c8539125e) (w 0x16a40e989bf0e26 0x84299852f0186 0x129c0f38968811f 0x26fc389822f09da)) (q (w 0x24bc4bc805d021a 0x4840d940a3815a 0xec2f8899712ae 0x28c06680f51c2e) (w 0x26ec30489111026 0x4f43e5850f1346 0x139c25f85930956 0x26fc38989b70e72)))) (q (q (q (w 0x17408685a903a6 0x250c29c892f12f2 0x84299852f0186 0xd2202ec08f009a) (w 0x64235408f8242 0x265c04581af0c0a 0x268c1478793011e 0x24bc04d89688033)) (q (w 0x640f081ed03c6 0x1344a18593078a 0x1e4c33d85a9136e 0xc0436b86bd051e) (w 0x268c23881cd0d06 0x29c1d540198042 0x177c0f084d90c0a 0x25a40c18459132e))) (q (q (w 0x129c5b18417032e 0x3d400c89570be2 0x1af41478793070e 0x106c33d86d71376) (w 0x1f2c3c489a30602 0x1742c98683027a 0x1c4c4db804d1286 0x842d481d3137e)) (q (w 0x4f200cc471039a 0x1f2c4d183011b2a 0x16a40e989bf0d06 0x2f044d1408b8042) (w 0x26e35d87cb1b2a 0x16a40e989bf0d06 0x35ac4d140a78042 0x22c273869b0f96))))))) (q (q (q (q (q (w 0x26fc02e86830032 0x6601085a903a6 0x1eb420f80c7044d 0x6438585491556) (w 0x1ea00cc6830e5a 0x26ec1ea8997080e 0x13440e8851b0a3a 0x1db43d684e7005e)) (q (w 0x1c2c2a485610df6 0x11c439687010e0e 0x26fc4db805d0d06 0x644bc85a903a6) (w 0xbe02680211286 0x27041ea8191132d 0x146c24887c51376 0x1a74119802309a2))) (q (q (w 0x25e402e868308e2 0x26fc02689430032 0x842d489b703a6 0x8c0c584d08117) (w 0x8ca063c68308e2 0x1a0c04580c703b2 0x643e589a300ba 0x842d481d3137e)) (q (w 0x255c0fd89108117 0x9c4dd85f70c12 0x164c238872d0caa 0x74c4df871300ba) (w 0x6408689790b52 0x9e02680211286 0x385c08383650465 0x1f9419489570be2)))) (q (q (q (w 0x1a0c4dd86091222 0x268c4bc871300ba 0x250c00c810d0f96 0x74c4df802f009a) (w 0x9c27385930b52 0x31e0458021042a 0x17543e28d051381 0x8cc0148e170ba6)) (q (w 0x9c27380c70cfa 0x74c4df82150116 0xbc01080190b52 0x134402482aa804f) (w 0x7840298305016a 0xe46f181611346 0x1c4c4db87390236 0x25a2014c1d3137e))) (q (q (w 0x28c21580290b9a 0x204c05689b70e72 0x25e44dd86091222 0x74c4df8713021a) (w 0xbc02e80f5027a 0x1a7455587051982 0x265c34184710c72 0x63c4dd89b707aa)) (q (w 0x250c00c8979004e 0x164c2d481d3009a 0x74c0e740298042 0xe601085a9005f) (w 0x1aec045c42b0f75 0xa427380391382 0x1c1434e83d5132e 0x99c55586391376))))) (q (w 0x11c40138cc1031e 0x25e42d489b70d06 0x13401089430032 0x1e243d684e6804f) (w 0x298e0a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,1819489987813892140),(3,1744443222983347055652775141621764),(7,1139531663682084916),(8,84628054252200188107210757),(10,85772108210197),(11,12282388532),(12,117111478624377),(13,1121502422369509428),(14,8191210140077751648279),(15,7674638256168252850309),(16,14497259721),(18,8117540287059971874949),(19,117111478231093),(20,1148555910065012937),(21,73753035303672658330419349),(23,14362337401),(25,6494042136799553314868),(26,2072663),(27,342312608973602825),(29,869295341517209652),(30,11363739317949035880468),(31,9076834018295018913975),(32,999917878961578119),(35,113260906135695),(37,1139516820878729288),(38,14295834777),(42,1139538262832316561),(43,19608202243916197124102777795615334407),(44,4516303814306330282024668053373694130427936772),(45,16711688264),(46,117112015757433),(50,9335178535358992711837),(51,7969714099905612619911),(53,1035932929870848134),(58,631415919036265033522105000068),(61,17046675577),(62,93091900341310668878880793),(63,534855084150575985353580265617),(68,16711753881),(69,9408965512754617573548),(70,1062972121566273712),(71,2535519104199723463555937063870484),(72,9408812373322776494230),(74,851272699623800885),(75,36573843357952170841579545),(76,106113676853272),(77,77078097843465801480249465),(80,16980295892),(83,9408947480212086005881),(84,93096623045584401499332628),(85,113644635425997230235648053),(86,126455112474729),(87,108202919607636518030991401),(89,869298093518217369),(91,140203236270249),(92,76775497453693314379677870),(93,1148538315999994006),(94,6896306495139223013308140112478214),(96,103366958002694579468787734),(97,117112150016204),(98,41543324325933788479261859339272626310),(100,3800421132487614603289),(105,762607636235218156049880293382),(106,869299194305134752),(107,6896781912773572838824723540779028),(113,9335151506614537322696),(114,1842018978516606982),(116,106113677860892),(117,17047224445),(118,707149264137011332),(119,84122639949876),(120,117108257235078),(121,6287861432944607357505312550699014),(124,65289410570969868984828037),(125,86321931657268),(127,84122639835188),(129,117108257234996),(130,9408623198495705374772),(133,127557644099636),(134,92367097372697),(135,954848892909838389),(137,83568588398613),(138,56494725339962520523142921374530584580),(139,2039862),(142,5132001816271321206376814469521544),(143,9335115465172194959549),(146,1148557008704036916),(149,12618577297518587592726),(151,93694961005834405560000519),(152,77075773193358563994927127),(153,693273021061321341265084882961),(154,84629862177247793858658324),(156,9076770979995400216723),(157,6004071144361475550670806034186248),(158,17047715961),(163,106114214781085),(170,9076653868810755031091),(172,1139544860908855470),(173,106113676853276),(174,62645041573335752944782996772183531545),(178,1139548158973976733),(182,77076142290419659933319322),(187,126037490086533300331364372),(194,140201625657503),(195,562165745724079615216536714058404626399257),(196,6308121575646999736722299201699860),(200,140202632208556),(202,1044941228704342068),(205,8043649699386536173714),(207,8560262141533687955592),(208,77078356160950272977076413),(210,1044947826982265005),(211,783716505653289012),(212,124807321936022),(213,7121168376110237786133),(214,15975150614599996571668),(220,9039904516195933970589),(221,1121512868870955060),(223,9408979025751449460929),(224,8523350635138596020276),(225,767558489734897465372694536219),(226,631423778013390785985061249224),(227,574473698178451860764287598745),(228,1576329145188196382),(229,127556503576740),(231,16912474233),(232,1108012517094449353),(233,2072790),(234,122608365469839),(237,102762974703728482190598164),(238,103365435621428),(239,933434598162037657476048125977),(242,139103053717710),(245,86871082803233),(248,1148553160547639473),(250,106115154313268),(251,1148539963723669556),(252,299612924825390811113144623135),(254,139101711376572),(256,12953313437),(257,140201625485471),(262,869299194304897169),(267,905329639316201524),(269,51177630745803016331866063484804546566),(270,136905708339252),(271,95119098552372),(274,92919806599220),(275,11342749748),(277,1148557008100204740),(278,11611185204),(280,11074052148),(281,774711505958502453),(283,106115556941876),(284,1148553159339507871),(285,1148557007630491841),(286,7647099837095935669056811355791401),(288,136346421878869),(290,139103724765377),(291,73753219744093997557760205),(292,65894427121817113412665477),(294,1032478869355378396349382189109),(297,544992185599828041),(299,136905708208180),(301,1148544910787723432),(307,13758963876),(309,8782575543664582236356120462827556),(311,140195182403647),(313,109959283679319),(321,1148557005482746028),(322,1139527816666407069),(323,140200551743647),(324,7969961827575153287321),(325,1071984268555976849),(326,42374254122180900571708623038769758350),(330,16912425025),(331,1004424227167240348),(332,1148557006959206557),(333,9002997515050206601364),(334,136903493099572),(335,9408979019702054871068),(336,1139516820879040657),(338,609136927743874817037295599753),(339,85766269313049),(343,314463369556634417250026536991),(346,9335151507164225872040),(347,17114652838),(348,119861063303365),(349,93093376058321316486766645),(351,17046642753),(352,139101174235188),(353,140202699489439),(355,93091900318794869966807076),(362,9408979023553030185167),(367,9408812373322172194969),(370,9335052420825128099997),(371,2454443940286366640565195148410902),(372,693273021061361875310730199057),(374,1044959371853865012),(377,109957136179285),(379,5030641762943601775363404497879188),(381,9408979007059281985743),(383,1004398385019617423),(389,1148555358832697527),(391,130855843791021),(393,2393542229418190921537392270819348),(394,136902620020800),(395,12550823988),(396,12013690932),(399,7748474768760792842387),(400,5172640920948773853858716319973429),(403,157906306158334445960426050175500414033940),(409,1121531561642000436),(410,98417364869172),(411,8560226109437797523465),(412,134701248585780),(413,103365100077108),(414,1098981675118133300),(415,1098981675118002228),(416,1098976176620339252),(417,9002857882567748780084),(418,126456051982423),(421,1121530463204122689),(422,8376907544552654404374835960995895),(423,11437260579666835849238),(427,122609909473438),(428,9002984003701568602245),(429,77077544396112542662516937),(430,104465886920854),(435,7932955736241568268441),(437,16711360584),(440,18278994567678179608431527191204118550),(443,7969961819875954598036),(446,106115624206369),(449,968391031631978653),(456,869291496783978649),(457,1787976884513071108),(458,1139544861311574212),(459,139104999809181),(461,93696436884977388666396697),(462,609136323133350497794323972231),(463,314463369556566863255616004127),(467,16980123825),(469,20106926453279002777112930517992546324),(471,4827783005190447967763901656973446),(472,103365099290645),(473,7969961827575354613913),(474,1139544860908699805),(475,103366958029716727928602697),(476,762606126184779812882210005021),(479,93090424349583742872231965),(483,93091900048575593386975273),(484,999917329071923353),(485,139102516387892),(486,106115557187636),(489,103916399468596),(491,13872496536165005320245),(492,106115557072948),(494,139101174472756),(498,103915459944500),(499,139100905906228),(500,139100905775156),(501,968391028141875336),(502,93091900066591641499508756),(503,1148536116775346377),(504,9298010295745312423989),(507,1148557007630098484),(511,1071986468653228208),(513,127557107581092),(514,139101375791141),(517,113643491687314119574593577),(518,9408965512754483560623),(519,11437445230550093045801),(520,299617156656046268773577433113),(521,933434598162037657476048125972),(522,106113677893662),(524,106115691282591),(525,140200686117036),(529,7969961819875954598024),(533,140200551833772),(534,2393557092255555536847344857432084),(535,2454389457624683023001919437324308),(537,1148553159608033439),(538,299612622593791787319033012246),(539,7084410014100092149918),(540,287228385538451353318900047892),(542,77078097834465200302645448),(545,83568857112661),(546,2039934),(547,2089306092919866334079714331009046),(549,2007092),(553,255041944922882352690147565590),(560,121510330744989),(561,16712114228),(562,2089306092920198452038083394478102),(563,905329639316308121),(564,6653432566578523140752670048976900),(565,15620214017937585642841472216059789332),(569,73752444949314405024342149),(571,9003002018100078551188),(572,16980549684),(574,1139516820879040665),(576,116011228913830),(579,16443416628),(582,869296994207924383),(583,8117540287063797211188),(585,106114483224628),(589,15503909071),(591,584376011005927966967048994868),(593,1148544912935469256),(595,1148538315798208669),(598,1148557009710751933),(599,1148524020133707828),(601,92362802389045),(602,140204713099457),(603,164716274055689075976225277806899823321110),(604,9408979023553902657756),(605,136905708183753),(609,12885942397),(621,2454463747326441646688199405412374),(622,84931355762405548220669977),(623,1062973771168653364),(625,139104932790487),(628,103363288014900),(631,767558491468895913001538101270),(632,968391031027605556),(633,1032469801304868081667202785300),(634,9224241336049080877210),(635,990910679572750469),(636,77078097897519442973646900),(643,1148524020133937302),(644,11437553313092724842521),(645,139100905914420),(647,17114652870),(648,103367843441905418388299807),(649,309511609325692409056575504413),(652,1148557005885464628),(655,1148518521837371444),(657,1139516821416157343),(659,139102986444973),(660,134702926586022),(661,1107986125392363572),(662,1062963875161890992),(667,702645114753835061),(672,968384431541919879),(673,1022565072027804383796517068822),(680,693273020434064476669653205009),(682,933438225492831272879184601129),(684,12544200349672429617172),(687,1148524019664019609),(689,2454463747326441687233791936340006),(690,140204712845519),(692,990910679573102740),(695,139104798736604),(696,93696215663658443332821014),(698,2454463747326330979734555761754132),(700,12617996333166656798742),(701,139103657705574),(703,1906764406486890619787100750528520),(708,999917878962077846),(715,972891882211819656),(727,97866468073524),(732,1130522268155822230),(733,1148554810553344153),(734,113643491687322916472946713),(737,124807187562548),(739,628947896864841306368397000854),(740,17114652807),(741,106115691372596),(742,1148553159608090783),(743,9003056050846957731892),(744,1135011021691519029),(749,968378385771446324),(753,139101979516989),(754,1148557008100057140),(758,140204712501300),(767,138553297895580),(769,16711852233),(771,69521167687169556727668870),(772,113643491678315167663718441),(773,93696104730988573517619222),(776,1148524018120400948),(779,2393557092255555536858890199359513),(783,7969898751338826735668),(787,20106967047813607353775170580394483732),(791,113643491687322915667615769),(795,138553297854620),(796,129757942939812),(799,127557309030589),(802,9408947481310657765533),(804,1148524019664003225),(805,51512088066452581575586299112174583863),(808,13758963888),(809,128455932404405274193240102),(810,134155922415817),(811,9002898420460879396916),(812,9076798001594171441305),(813,8191327264458147291289),(814,1071984270166769830),(816,8191322758109136871577),(824,1148539963723669676),(825,16913006713),(827,9408911453064871403718),(831,140203706245335),(835,1139548159443738676),(838,968358592548855860),(841,110511187443849),(842,139652943683742),(843,74357129229057803179794585),(849,1148539965200146604),(850,8523368657784918974599),(853,118209782268051),(854,73752444949314401802985605),(855,9408911456361728368806),(856,127558516842548),(859,7969961814378463568007),(864,93696215663654594907783190),(867,995397782834741403),(869,84629271867924987003453448),(870,2393539760489989256428764312944665),(877,695758875921746175213257023510),(878,136352864346199),(879,20106967018100024612885836525474070536),(880,20106683024740006256422222077475602440),(881,157906306158329487247986210662206088093716),(882,136903627317300),(883,9076667379610442629286),(884,109959283679317),(888,93091900048575593386844185),(911,9335151509361638473892),(912,990910129816936500),(914,135802303709236),(917,117107988676660),(919,1148518521434718260),(920,869292595154722868),(926,7748766872050519959116362566647870),(927,139101375791268),(928,113643491687322916473086008),(940,2454458795264053126837832065032214),(948,119860794851529),(949,137999716352052),(951,16712007896),(952,116009483796532),(953,106115624075316),(955,164716274055689075976225277801401795395601),(956,9408938462016641056820),(957,76473782561670215486791873),(958,9335178535358254670017),(959,140200685862964),(960,93091900341310668878880788),(965,103362415099968),(966,93091900341327161687711773),(968,106115557081140),(970,1015895),(971,106114751733812),(972,8322211925),(977,135800693096500),(978,139104060407996),(979,1148524020133920928),(980,11363577188362450542617),(982,134155586871497),(985,9408708772935536508980),(991,140203706269886),(992,106115624304815),(998,77078245480461088486539436),(999,981903479513055368),(1000,213856219611140),(1001,216055242866692),(1005,222652312633348),(1009,3514653),(1010,3547445),(1026,12885926009),(1028,139104060145843),(1032,3514649),(1033,3547417),(1058,3547433),(1061,217707194990636),(1063,222105241501740),(1075,2140029502323630850052),(1080,3547447),(1107,3514697),(1139,113945538413550667857018900),(1141,3383655),(1143,3481959),(1149,1148518522240204950),(1157,1139528917520589001),(1162,631425893670432554441829171358),(1221,1148553159809417388),(1253,117661972242521),(1256,106115691372716),(1258,3383639),(1260,3383607),(1261,1785005566613209172068741805162504),(1267,139105000128732),(1268,16980336853),(1270,12617996333166656643094),(1272,1148557009039884501),(1274,9408839395470833500310),(1275,9408812373322977501337),(1282,136903761535048),(1285,1148557009576755388),(1287,106113677860894),(1292,1121531562716471449),(1296,119307279974472),(1297,64987179143083960426365063),(1301,3416405),(1305,11363739315200122454036),(1306,8523364151435908554902),(1314,140204444647656),(1317,16980345020),(1321,968384434159108228),(1325,3088693),(1327,1148522370866495638),(1332,8560262140434176327816),(1334,3416373),(1335,139102516781244),(1339,1785062519713513823478733091405844),(1343,1044941227764777096),(1344,88521223381056),(1348,7969961814377993674887),(1352,140204444647640),(1353,1144045712428294318),(1355,106115624149152),(1359,905329639316308104),(1361,1139516820409262233),(1363,1099005867595538637),(1372,93091568025198314727579684),(1376,139100905914525),(1378,3514711),(1392,140204578291884),(1394,1071984268556165296),(1401,11363577185613537116185),(1402,9408965512754617892927),(1418,1148552611127369911),(1421,84628054247701536751951879),(1436,93997229354213564211183636),(1438,2576083923407838528698169916964895),(1439,130857454641328),(1441,2040054),(1443,103367843513964111937658905),(1444,1022571721747150195846537592854),(1445,2039991),(1450,1148524019664150688),(1453,102763306749625409193877524),(1455,972895730301067411),(1457,106115557081245),(1460,108203214755541698256355366),(1464,73753072152125359902728340),(1466,972865490711134341),(1469,106115489849489),(1471,2040039),(1478,1035937876733272169),(1479,16980590780),(1483,9408911461310067622054),(1492,886400735498763035596462563366),(1493,9335043411426850447508),(1498,9076667379610442629270),(1504,1148553160883183793),(1507,139101174423712),(1508,139101174472878),(1509,102763306749625409194074141),(1512,1148553160883159219),(1517,17114800344),(1522,16711868629),(1526,113945095673670252974342152),(1527,1148557008100319422),(1530,1148557007630377119),(1531,108202698242201285109932073),(1537,9408965508355497582782),(1539,9408708775685859303581),(1541,8523395679932775022793),(1545,108203214755541697383784486),(1554,20106967047813607907177487843408920584),(1561,140203236507838),(1562,130857387614409),(1564,8560194582591139094664),(1568,89464347826474012186419205),(1569,1148555359436914878),(1573,623995532318581461697774715028),(1577,7969961829224622252167),(1582,1148553159809441964),(1584,14631444681),(1585,16980082875),(1589,1785012994253444884350391602585608),(1591,12953534641),(1594,9076798001593969721415),(1595,981902929958609095),(1598,8523395679932774531204),(1599,1148555360443285679),(1600,140204712829133),(1601,1148555360443162783),(1603,93696104744499372198453273),(1605,421967249968927848407219898209318868238340),(1606,1148538315999994054),(1612,16980590812),(1614,7969961814378463568020),(1615,140203236270257),(1620,16711876823),(1622,136905708208329),(1625,4990042280206309504225034221305990),(1630,2454463747326441678224943078383636),(1632,135805256892580),(1633,1148555360443285599),(1640,9076770979996407218326),(1641,103366958029716727928627222),(1645,9187586561773401604248),(1651,1148557009912316094),(1656,9003002018649834406021),(1657,693273020434118519865450110998),(1661,140202632265903),(1662,990910679573217428),(1663,8117540287063193264261),(1665,9408884439714182586569),(1666,140204511650014),(1667,1148536116774953113),(1668,8781695141208057897161),(1669,17114833116),(1679,140201625632927),(1683,16711876777),(1684,9076770979996205965462),(1688,9002984002601856114836),(1689,9408879927867479834831),(1690,16711868569),(1691,8560262140434175819909),(1693,2089209),(1694,140204444549336),(1695,140204444418249),(1697,9076798002144061571207),(1698,8191327264457945718919),(1699,8191327264457945768071),(1700,2040023),(1702,9076770979996205637767),(1703,139102516682909),(1706,93091900089111838659616788),(1707,8560081976655523029127),(1713,1130525566757953671),(1717,1062977069368484009),(1728,140201759989950),(1732,1040449724912705683),(1733,17114833084),(1735,9187523501482879549592),(1736,7563957791726800871560),(1738,1148545462221480112),(1748,1148524020133838998),(1755,1148557009710727279),(1759,1022566885453503851782761398294),(1761,127005338443912),(1762,591805464962424588981524570308),(1769,113643491687322916674248729),(1770,1004424227301474462),(1785,1148557009576632508),(1796,140200484135007),(1800,16711852185),(1810,2941237),(1815,8560262138234951377029),(1818,139101979811997),(1826,139104933036201),(1827,139101979844796),(1838,118207768879236),(1841,103366958002694580072947734),(1853,86321931657350),(1854,1144036915731349662),(1860,1139541563179376841),(1863,76473561164699339545084060),(1867,549710667369995835210221011076),(1871,93090424349583742737989661),(1874,1022421581635739802),(1880,71335183601388607151308932),(1887,1148555359906750654),(1888,1022566885453503851782761398297),(1895,968378385771577497),(1899,1035941177416278183),(1903,7969952812676565639318),(1938,16980082781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2608772 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26fc255803b1009 0x9c01085a903a6 0x181457a834e8073 0xb9c76088710d52) (w 0x182411f8911120e 0x4344bc89bb015a 0xc6438840a38242 0x172417680c3001a)) (q (w 0xa405186290caa 0x1cb401c8997014e 0x1344a185930d06 0x74c4df8713136e) (w 0x9c00c80210b52 0x1d6419b86e0804f 0x26ec0568121047e 0x1d543a88215132e))) (q (q (w 0x1742c980271982 0x74c4df8713136e 0x6408689790b52 0x1a0c02680211286) (w 0x74c4df807b08e2 0x26f400cc0210b52 0xd0a010c0210b6a 0x1cb46984027845a)) (q (w 0x1762d584e28073 0x39c74f86ef01ad 0x29e206850a8147 0x166406d81ef064d) (w 0x30e3cc85eb0a7e 0x1c7a063c7e50771 0x106423c86a7045a 0x296c51940d787ba)))) (q (q (q (w 0x117c39f40db87ae 0x3de2f0855901eb 0x42623c83dd067d 0xfe41fa8059109d) (w 0x27c298801e80b3 0x4361138978803f 0x53627084e50bf9 0x8dc1e686c70d19)) (q (w 0x1c842438657001a 0x40c2d6837709e2 0x1c941ee860082bf 0x1140208cd10ba6) (w 0x40c0a181791dbe 0x1c8427884ff0b5a 0x10423d815e8083 0x25e2020c9b709e2))) (q (q (w 0x31fc03d415f8502 0x11344df86e5137a 0x1c2419d83dd0f22 0x5f42d782310e06) (w 0x1b944de418381fe 0x16320c7c7c50317 0xb44252845b02d2 0x106c3dd86c50d86)) (q (w 0x1e444df818f1382 0x1dac3d183dd07b2 0x8c27480790ee2 0x16ba011c0ff0306) (w 0x3fc35e87bb0e12 0xf6420d87910ea6 0x60e16b87ba82d3 0x5a40cbc2310675))))) (q (q (q (q (w 0xf740cb416981fe 0x5a44e081cf01fe 0x26dc01185b3137a 0x5a6225833e8047) (w 0x26fc3e2877f1381 0x3bc18c8109032f 0x4f20d1c023001a 0xf340ce85dd0d46)) (q (w 0x2a04102816907b2 0x424346843b0346 0x26dc00680ef0632 0x8e4db818b0046) (w 0x358a084c7c51379 0x12745258b8f1cfa 0xa5c343418b8f56 0x62c2c485b90d2a))) (q (q (w 0x63c4df83dd0f56 0x81421d8a810286 0x140427e84ce8317 0x1e442268c7e831f) (w 0x6743bc84f4833b 0x16e42c686f90e1e 0x270405d819b0ea6 0x67600581430316)) (q (w 0xcf415187c102d9 0x31ba0d1c6f50e12 0x11540d184f5062e 0x1e4435e828c8347) (w 0x10ec54083dd07b2 0xde42aa8740835f 0x9da0d9c6670e76 0x113c0d98979043e)))) (q (q (q (w 0x6bc0d183f30836 0x13c02489ab1376 0x11fc24b84a1008a 0x2ec4cb819b033a) (w 0x2c0c589c10f66 0x1b944de81430012 0x1044da89b70046 0x11622681dc8017)) (q (w 0x8fc024cbed0e81 0x13e4bc837900c2 0x83c49789b5008a 0x1cec226833b042a) (w 0x294385839c808b 0x1440ea82d90d2e 0x1220c5c4a10286 0x9544bc837900c2))) (q (q (w 0x26ec0c58049846a 0x83c4978205008a 0x113419d82150e4a 0x26d437289bd0e76) (w 0x62e0e08978808b 0x66e333866d1376 0x1140cec5cb132d 0x1b944de844d0336)) (q (w 0x26dc2d880230082 0x2c0b8816f1442 0x854113804e808b 0x13e333873b0676) (w 0x8540d1c76b0f75 0x2444422826d0d7a 0xde4030823f0e82 0x25e2030c6670e76)))))) (q (q (q (q (q (w 0x27043a980610066 0x1e4422889bf0f8a 0x24bc4dd804f07ba 0x50c2ed8997041e) (w 0x2702019c6e5137a 0x1443e282dd172e 0xf743c889bf04b2 0x1bdc386833e809f)) (q (w 0x198c16e80a480c3 0x1840248051073a 0x814027833b042a 0x12639d820f125e) (w 0x66c4bc8dc30f21 0x1d5c25080490cda 0x1142ed89970066 0x16c4510816f02e2))) (q (q (w 0x1b944de81430016 0x26dc0118041136a 0x115c1ee81968017 0x1172019c6e5137a) (w 0x17a401b40458f2e 0x85405e855d04da 0x112c19f833d019a 0x244442285a10e2a)) (q (w 0xde3a089091456 0x1bbc01b873112ad 0xd3c1a880bf060e 0x1d04241891110e2) (w 0x25e41bc823f0366 0x15044d58031008a 0x1b944de873b07e6 0x9c41708390806f)))) (q (q (q (w 0x69c0b9821500a6 0x4ea022c14301f6 0x1260a1817300a6 0x2d6c2f0800f137d) (w 0xea4388853d0ab6 0xcd4314822d051e 0x85402480cd0672 0x28ac3ab85a10e2a)) (q (w 0x211402289571212 0x15044d587411222 0xaa007c6e5137a 0xcec2e1844b0cde) (w 0x26ec39d8379001e 0x15044d5819b006e 0x26d401986e5137a 0xcc01b89bb0316))) (q (q (w 0x26f42a089ab0336 0x1172007c9b50dca 0x674019800f059a 0x104011800b0066) (w 0x106c03d400f936e 0x3c1ee83d9137e 0x1b944de800b0066 0xc641a0400b936e)) (q (w 0x8e1078066801f 0xae37a8709067d 0x5a418b822d0f99 0xce19d802b0e4a) (w 0xce01981091381 0xac0198b8f137d 0x14ea015c7251686 0x1af459f86d71b02))))) (q (q (q (q (w 0x1e44332861118de 0x2c4de80010836 0x34ec01583cd07b2 0x26f423185ba8067) (w 0x1e2475f80ac806f 0x1af467d8621042e 0x157c00585730f22 0xf6420d86651b2a)) (q (w 0xcc01b800118de 0xce01583cd0016 0x14ec01bc0211369 0x1af459f86d71b02) (w 0xf643c8841b0c22 0xf3463780330056 0x123c4da40418056 0x188429d85d90992))) (q (q (w 0x1161ab8d811baa 0x1b5431687a30345 0x184435e8cfb008a 0x2c2b987910836) (w 0x104019802b07b2 0xac1e68c6f0abe 0x10602686dc8067 0x1232022c23f05cd)) (q (w 0x81401583cd07b2 0xcc1ee813c8093 0x644d5402b8056 0xac4de4019936a) (w 0x11940dd8978809f 0x14fc2ca8409025a 0x265c4da89691376 0x16c044829d1382)))) (q (q (q (w 0xcc024804f16fe 0x65405640498016 0x26f2027c0010cca 0x6e01580490036) (w 0xae255836b1379 0x2c01586690001 0x6c08189b512f2 0x40c4da402b842e)) (q (w 0x5bc3bf40498036 0x124c20c40519522 0x183c4b48a0f0ee6 0x76c45c89d5076e) (w 0x6c07d80cd12ae 0xbcc3cc87190a7e 0x2c1b5802b0092 0x6c02889c080c3))) (q (q (w 0x29fa028c06108c6 0x2e34030c06d044e 0x26bc00680010cca 0x6c07780ff0016) (w 0x144024802b0c82 0xac12989bc8057 0xae005804900a2 0x19b4006806112f1)) (q (w 0x199400d80ef01fe 0xae01589ba80a3 0x1264030c50f0279 0xe015800b0006) (w 0x26aa033c06d12f1 0x3fc00680510006 0x9044de801b01de 0xaa001c0490016))))))) (q (q (q (q (q (q (w 0x71a001c00316fe 0x190c39e401b842a 0x93447789290c8e 0x2cf446388c9158a) (w 0x14fc288860f0812 0xae24287470612 0xc0419885d10035 0x230c3f280b30d1e)) (q (w 0x255c1e280e703b6 0x26ec0158969028e 0xd1c3c7871d16fe 0x1dd400181170612) (w 0x2814693401b888a 0x8044ab401b8036 0x1114157802b92d2 0x14fc00d84b30a26))) (q (q (w 0x6e00181170612 0x6e00d859506d5 0x6c024cd35136d 0x6c3cc80488037) (w 0x25e200dce11136a 0x36a44cb40498d12 0x340a187531a9a 0x113c549830e80a3)) (q (w 0x265c1ae89d1083a 0x1a54529853b02f6 0x350c6a68cd11a52 0x340a1802300a2) (w 0x265a028c42307d6 0x3435280510eb6 0x9f44bc405187d6 0x1ee00d89bc80db)))) (q (q (q (w 0x27d46b189e70279 0x226396807b0286 0x214043824310cd 0x6d40c0817f0386) (w 0xae42b385e10362 0x217c43289d90fc6 0xf143c080bb0c32 0x78401889bf027a)) (q (w 0xdbc39d8179019a 0x3a40ab80990006 0x5ec4dd8023125e 0x27c2011c6a50286) (w 0x186427381e5048e 0x1bf43be40318176 0x27a43118d290a2e 0x50c21180230062))) (q (q (w 0x8e028807b0e5a 0x224042c1e50279 0x1ec01189f51a8a 0x2a5c4bc40238286) (w 0x6c4de80030816 0x121403089ba80f7 0x26ea030c78f08fe 0x3cc4e08c33047a)) (q (w 0x11a4132856307e6 0x181409387d1111e 0x86403085770afa 0x229c48389d50cda) (w 0x2444438812f121e 0xc2439d859b0816 0x31041c9408786de 0x2b92044c23f088e))))) (q (q (q (q (w 0x143c35a84a3193e 0x7e44b440998cde 0x327c22c8c0707e6 0x2a0404489bb027a) (w 0x61c42589571286 0xb1c4d180d3075a 0x1f2c519826b1572 0x2114336878f0e2e)) (q (w 0xf1c438812f120e 0x166c20589110fca 0x2261b783090e76 0x3cc4d180991381) (w 0x994134856300b2 0x223c5fb84691376 0x1bac2a287d100c2 0xf1c0448219010e))) (q (q (w 0x1f9447588a7025e 0x241c4878871108a 0x166c000840b1222 0xdbc184873b0ae6) (w 0x139a02cc66d0956 0x18624d866f167e 0x116c1b081450421 0x1ad433f8060810f)) (q (w 0x2dc12d4061993e 0xa2044c4250842 0x18433780991a06 0x2243dd87050dea) (w 0x31ba014c6b50ea2 0x18636c87a10f0e 0x32f42d385a50031 0xc244e0873501b2)))) (q (q (q (w 0x31c00c4089932e 0x119c4bc80af11e6 0x265c1b787171356 0x3ac204cc0891286) (w 0x100c34c82b503ca 0x12940048d57012a 0x2244a180990956 0xf4463783dd075a)) (q (w 0xb5c35483e312ae 0x2f2435c89bb0d7e 0x130454f408988fe 0x2b44d586991ad6) (w 0x26ec16b80890cce 0xd72044cbc90d72 0x12c25584a502a6 0xb6c16b81d30112))) (q (q (w 0x2565e486b90d7e 0x1e1430a85370189 0x79439484e71756 0x26d44d5890b0a8e) (w 0x32f42de862f0b26 0x250c4ab80d903a6 0x175c00e842e8133 0x1854497879f03da)) (q (w 0x169427385390f0a 0x6439386511ad6 0x199c05689ab0d32 0x1afc4dd80990cca) (w 0xdec39d81d30d72 0xc2416882db05ba 0x14244b48a6d1212 0x36401e885f13b2)))))) (q (q (q (q (q (w 0x27041d683e312ae 0x664a1899707ba 0x1a4c0e88a6909cd 0x7633c870b0bb2) (w 0x47204cc1450a3d 0x4e42c685330d26 0x323433b875309ce 0x11fc32586a91382)) (q (w 0x1bb45fb864f0f92 0x1cec0e983fb06a2 0x23b4435823f06f2 0x1d4c256878a814b) (w 0x2c20784091382 0x74c3c780a51346 0x2884088886b1356 0x2e01a81191286))) (q (q (w 0x270432787531b6d 0xd541f984090dda 0x1cec0e9800b069e 0x23b4435823f06f2) (w 0x186c30a84e68017 0x1efc30c8248814b 0x106c22c40ad8cfe 0x25a40f489428167)) (q (w 0x2f61538942816f 0x142a05fc1f31285 0x3161f382bf0506 0x3160628d8b057d) (w 0x12d2063c7270729 0x1a444bc40d38ea6 0x3be722897881d3 0x351a079c5b10765)))) (q (q (q (w 0x1d5421940fb8c36 0x2fe05f892e81ff 0x15c2084c1ab0005 0x41c12441178e76) (w 0x4763a882d4820f 0xefa093c7530879 0x18641ad412f86d2 0x51e2db84728277)) (q (w 0x31fa0b4c73b0d81 0x1c9c071416f884a 0x5c63c181be81c7 0xee200bc0170dcd) (w 0x1d4c11c41738e3a 0x60623a87ce82ff 0x173a045c7550115 0xdcc06141878896))) (q (q (w 0x62e3a386cc8187 0x1fa0cac3790eb1 0x1bcc0e2407f8b62 0x15e3a28056832f) (w 0xeaa0cdc7390dbd 0xe3c313419d86f6 0x69e2d387768347 0x25e20d5c2f912f1)) (q (w 0x87c4bc41af8442 0x6ce17789788363 0x25e20dac30112f1 0x19d44bc41bb8d0a) (w 0x7061818978837f 0x25e20e1c2f112f1 0x2044bc41c584ea 0x20e04189788103))))) (q (q (q (q (w 0x25e203bc07712f1 0x1a44bc407380e6 0x1c6038897880d3 0x25e20e3c22512f1) (w 0x93c4bc41cd8496 0x7461118978839f 0x25e20eac22912f1 0x9e44bc41d784a2)) (q (w 0x76e13b897883b3 0x25e20eec27f12f1 0x98c12f41ef84f6 0x7e6131825c83e7) (w 0xab40fdc2630465 0x772102c63b0c6a 0x7440e54211836a 0x16c404184d28397))) (q (q (w 0x20c07484d2842f 0x1aa4570808a843f 0x886210803e8117 0x88e3aa8bd106bd) (w 0x45a112c1b50c91 0x1d2412b42278812 0x8be396863c8453 0xd3a118c04919b5)) (q (w 0x3a40af423384de 0x584009832e8473 0xf8c032401381ba 0x70c14740658f0a) (w 0xef46aa41ab8356 0x20c07484d48387 0x2dd435b80ec8483 0x3b60a2820b193a)))) (q (q (q (w 0x1dc0bc81011369 0x19c0114243828a 0x151c3038243048f 0x14454480f08487) (w 0x34a40f28cf10ad6 0x1ca44cb875b028a 0x89c4cb40518a8e 0x38ba113c111028a)) (q (w 0x92633c84950b62 0x397451a801d18f9 0x1d5c24a8d890492 0x326409e401d8b62) (w 0x39742c485b91cfa 0x90410f852f08ea 0x87e2d881bd0f56 0xeb41f1817312ad))) (q (q (w 0x1f143e489a30f16 0x103c4358a6d027a 0x1eac1b78409043e 0x26d400e89bb0956) (w 0x1a4c0cf401d809a 0x1d6c0a28b5f0b8e 0x1eac341801d132e 0x1e9a00ec5b1037a)) (q (w 0x67e3e589a3036a 0x26da10fc46119fd 0x169c4d5859f0706 0x1d2124c5a5136a) (w 0xfbc10f8c8d0be2 0x1d412484e680eb 0x26d44db89ab07de 0x164c2d2859f0b4e)))))))) (q (q (q (q (q (q (q (w 0x87e01489a280eb 0x1344a142498f96 0x10c40fc424b80ea 0x362418e86ab14be) (w 0x1e4041806f001a 0xc7a126c14502f2 0x6ac36c41938326 0x3974006854f0326)) (q (w 0x135c73d846f0a02 0x20c5348533092e 0x31dc09c424f81d2 0x1d4c72e800d0176) (w 0x31dc630824084a3 0xb6016806c84a7 0x7ba036c6cf0cfd 0xb426b806d03aa))) (q (q (w 0x3a4041825104a6 0x250c12589cb049e 0x902016c59300ea 0x50c24b80bb0ed2) (w 0x250c2c9824f005a 0xb612589cb00ea 0x14bc09c86930b2d 0x1b63a984e718ee)) (q (w 0x1ef435483f306e1 0x19a41bc823f0cfe 0x4440a289bb132e 0x184c3c4847f092a) (w 0x7563a98c8d0176 0x75472e80790301 0xde4334865280f3 0x31bc2014181847e)))) (q (q (q (w 0x340d2819303f6 0xcc0ba80f9054a 0x1d4c1fd89a31502 0x161424b8e7b092a) (w 0x26fa019c61d12d2 0x1f2c17584490bc6 0x103c00189a303d6 0x1fc497861d0066)) (q (w 0x60444483791286 0x5e2019c4951376 0xcc2c5854f0d26 0x125c73d80790ea6) (w 0x26ec0c0886d1286 0xa643394033892a 0xcc4cb807f81da 0x8242a040339286))) (q (q (w 0x3b420682fe81db 0x133c237800d1446 0x16242dc8693031e 0x1e401982df0272) (w 0xb40ea806d0a66 0x1d4c03a89430b26 0x1eb2016c24b1396 0x1634019c6f90e16)) (q (w 0x1e612780790ea6 0x125c24a807f03e5 0x139a03cc24f00f2 0x1fe4fb80f30a9a) (w 0x98403586bd1805 0x1e246a68495028a 0x153464680bb0c26 0x1d4c016807900da))))) (q (q (q (q (w 0x250c2c9824b1396 0x6e421b402d80ea 0xa6c01481451886 0x17c405d86130f12) (w 0x1b607e8d07024e 0x196c72e806b0159 0x186469486bb1a66 0x151c6a6806d09ce)) (q (w 0xd62035c0fd0ea6 0x34a46998e5d032e 0x3f43a985470c32 0x1b64da8943136e) (w 0x1b427382b7024d 0x26d44a189b700d6 0x26dc07e85470072 0x9cc2d089b51286))) (q (q (w 0x164c03a802d1356 0x26f42c98bda805b 0x26f2016c02d00d7 0x164c656406d9a7e) (w 0x31dc04884e680eb 0x2f6c4de40798176 0x1b603689aa8123 0xbec056cc8109cd)) (q (w 0x3b62a387cb137e 0xc40f284f71cb9 0x151c396823b02e2 0x189410240319346) (w 0x34a447582b917ee 0x4043c08e5d10be 0xc44df8c4b019a 0x26dc2a3812701da)))) (q (q (q (w 0x164c50c89bd0dba 0x1cb4320802d12ae 0x1d4c36e89b681e7 0x12ac07980f98e92) (w 0xc462540f38cd6 0x33440a180f10e5a 0x26f407680f308fe 0x1b744db81270a8e)) (q (w 0x190401680f91432 0xa52018c5930956 0x1cb415c85670bea 0x36a44d184e70a8e) (w 0x5143038d291a9a 0x26f42a38031132e 0x286436e89b7024e 0x164c255864101f2))) (q (q (w 0x282c17d81e48063 0xeb41e289bf0e52 0xa5410f40f38a8e 0x1ca40f2856a81fb) (w 0x34cc35280f101fa 0x26dc2a380311376 0x3e450c89bd0dba 0x2862018c5930956)) (q (w 0x1344d540f98e92 0x2ba018c03102e3 0x265c35483ed1c4a 0x268c0f88da90daa) (w 0x1a6c2b384fb0f96 0x34a423f84e70572 0x3c472e8d4d19a2 0x49c62580cd0202)))))) (q (q (q (q (q (w 0x19944dd804d0e5a 0x151c3a983850062 0x164c016895701e6 0x2be4df8249137e) (w 0x1a940f280f10ad5 0x3ce39485471a66 0x33c472e80bb0571 0x1ca42b281e50ace)) (q (w 0x2be2c98547015e 0x1e2428381671895 0x40637a87070e12 0x26dc0b3c04d04e5) (w 0x26f2057c0af02eb 0xc605780310d02 0xa52057c1751379 0x75409340f381e6))) (q (q (w 0x792093c5471896 0x1c8407981270aca 0xc4d184870206 0x26f40ba8229137a) (w 0xb42c980310452 0x2dfc12489bc8063 0x19e435a8e8881e7 0x49e27d87a48207)) (q (w 0x139c0798103137d 0x16844d581d50276 0x164c5bf89bd1396 0x37ca079c031136a) (w 0x19a4393800b02ee 0x218a081c30906f2 0x40c4df878d0ca6 0x8fc4d586690e2a)))) (q (q (q (w 0x268c00180e706f2 0x21ac536878c8207 0x44411d8169137e 0x27da09dc07909ce) (w 0x4ec08189690066 0x26ac0ea89a30006 0x1fa081c9bb047e 0x29a019c9f70066)) (q (w 0x1e0c6f985330d3e 0x1594273407f88f2 0x2c536812f00fe 0xcc4b487cb137e) (w 0x1d4c4dd86690206 0x37ca005c9ab03aa 0x1f2c37c89bf0a32 0x1cbc29581f91a9a))) (q (q (w 0x265c0a280790ea6 0x1fe38580c68067 0x1edc1b3870d018d 0x1fc629866103f2) (w 0x37cc3cf832109fe 0x14cc34f840d0876 0x1d4c3c1814500f2 0xcc3e589bf0e4e)) (q (w 0x60c0fc4033932e 0x141c1268709021e 0x268c00184211b52 0x2c4cb81450066) (w 0x272c2d087531356 0x26d401689570b26 0x2e03580f30062 0x294a018c0491a79))))) (q (q (q (q (w 0x153c34980791a6e 0x27dc09f82df1356 0x1dbc4de89cb0b42 0x26f2019c5530b26) (w 0xcc02480e90dd2 0x341c05740338016 0x1ae4b48033136a 0x1ac03fc04901f1)) (q (w 0x25a401989b50016 0x1ae01889bc8067 0x26fa03fc07f1379 0x164c3e580ed13d2) (w 0x13403f8273136e 0xe4273407f8016 0x26ea01cc0bb1a52 0x26f43a280a796fe))) (q (q (w 0x217c4ec811706a6 0x4bc1fd83690612 0x2be0888145132e 0xc600585930061) (w 0x135c02385030161 0x138407481c103ba 0x1e40bd82130a6a 0x16844d580478106)) (q (w 0x2c2c98031137a 0x26d405781bd0876 0x1fc01689570066 0x84c0e0815e8063) (w 0x11c72e861f038e 0x16844d5808301d2 0xb42c98229137a 0x26d401981bd0876)))) (q (q (q (w 0xc6018800b00fe 0x1fc01889cb00d5 0x36a2018c00b0b26 0x272a019c14103ae) (w 0x6c4de89b70082 0x1e2020c0311346 0x109413081a50286 0x11e01484210836)) (q (w 0x21c534849704c1 0xfc430983a309ce 0xaa410785d10d46 0x11c22a845b095a) (w 0x3a46ca81dd02be 0xa43a980030106 0x982023c1b50abe 0x6ec0ee406b9a9a))) (q (q (w 0x115425685d100d6 0x90c2a381b50ea6 0x11c4d585a1136a 0x164c020800b005a) (w 0x6c4de80030052 0x3203cc0311346 0x1ac0ed81af0046 0xfac03c841b084a)) (q (w 0x90c2a381b50ea6 0x11c4d585a1136a 0x2c00d89bd005a 0x268c01485930082) (w 0x32cc668406b8062 0x1dc0338e5d00f3 0x16844da854700d6 0x164c01480471356))))))) (q (q (q (q (q (q (w 0x6c4de800b005a 0x1043a980311346 0xb601089aa8017 0x164c4d585a70121) (w 0xc6010800b1286 0x26d42d285a300d9 0x164c00589430062 0x1d3403a89aa8017)) (q (w 0x168c0ab8443136e 0xc601b85a5137a 0x16744de8ca9136d 0x164c01889ab0b4e) (w 0x159c2fa813c8063 0x185430d80a50572 0x6c4de800b0b26 0xc44a189a30a8e))) (q (q (w 0x12c09e40378e5a 0x2c00d89bd0956 0x10601889431346 0x151c0048a890045) (w 0x1ae73e8cfc8047 0x34a401180f106ee 0x16844da85470792 0x1d6c0a280411356)) (q (w 0x6c4de800b0b26 0x8e4d180311286 0x164c72e806b1d2d 0x10607885470016) (w 0x164c02080850049 0x26ac2d089b50016 0xc44a1801b137a 0x1ca409e40259346)))) (q (q (q (w 0x151c00585930d5a 0x6c4de85a1136a 0x1064d180311286 0x32c5c783a50d8d) (w 0x1bf4381856b1896 0x3476f8d290de6 0x9427280411cba 0x26d407883770a8e)) (q (w 0x6c4de89ab0b42 0x164c4d180311286 0xfac23d800c804b 0x15a439486368083) (w 0x82c2a380410ada 0x16844da80f102fa 0xc44a1801b137a 0x15aa020c5931346))) (q (q (w 0x94020872d010a 0x3c42a3800b0b26 0x26f44d585a1136a 0xc44a189a30036) (w 0x1061138968804b 0x79434c856f1a85 0x25a407d813d006e 0x26d42a380250016)) (q (w 0x26f44d585930b42 0x268c01889430036 0x35140f2856e806f 0xffa035c5471a86) (w 0xe9c03586230a42 0x151c123406b8d32 0x27a403540098012 0x9401b81bd027a))))) (q (q (q (q (w 0x164c4d585a1136a 0x250c00d89bd0016 0x292012c9a30062 0x74341896914d2) (w 0x26f4001800b1382 0x162403789a30036 0x250c0a18025092e 0x38ba01bc5930062)) (q (w 0x9401889430b26 0x2c00e89c080d7 0x268c00d89bd0006 0x760188943004a) (w 0x744b487ad0149 0x162409c86f30dfe 0x164c0358e5d001a 0xdc01280311286))) (q (q (w 0xde3418024803b 0x1a641d380890da5 0x7409e872703fa 0x94011800b006e) (w 0xc44a1801b137a 0x59c4e5401d9346 0x6c4de801d136e 0x764d180311286)) (q (w 0x8e00589c10f92 0x26fc2c984e303a5 0x10ec2618023137a 0x2e00589c1003a) (w 0x130a00ec54700f1 0x1243b740238876 0xd740e6828e804b 0xc647d842b0636)))) (q (q (q (w 0x1e5400d8d3b01d5 0xde0b889b48037 0xdd41b780031345 0x26f42b9802e80d7) (w 0x74c07e402f8036 0x26f401789c10ae6 0x2ea40b8406d8036 0x26f400089b50e72)) (q (w 0x404661406f8036 0x1d54088816b0af2 0x57c03b800c80eb 0xc428382a9063a) (w 0xfc019848500ea 0x265c5408755036a 0x241c1eb840b00f6 0x2ea447888eb158a))) (q (q (w 0x2c02689ab0cce 0x26f42b981d30e72 0x10ec01789c10036 0x6b203ac9bb0006) (w 0x141a03cc8c30ec6 0x2da41db407f863a 0x1f0c3028037090a 0x1c2411a806f0d52)) (q (w 0x1d5421085071b52 0x401789c10e72 0x241c47589d50cd2 0x2c00183850c12) (w 0x26fc389806d1376 0x6c4de857303a6 0x13402c89aa806f 0x26d40888037132e)))))) (q (q (q (q (q (w 0x26ec00186690002 0x15cc0e989bf00da 0x40202cc01b137a 0x1eec22d864902d6) (w 0x26d403786a91782 0x241c47586690002 0xbc4e084210eaa 0x1642778997006e)) (q (w 0x2c304891110e2 0x15cc0e989bf0e26 0xc03689bb070a 0x1be00d89bd0e72) (w 0x2d2430286a90d5d 0x51c4d584850af2 0x1bc11a84810a52 0xdc0a08137001a))) (q (q (w 0x16427789970842 0x241c4da887113aa 0x19a430480011222 0x1c4c39c800b070a) (w 0x26f42b981d3137e 0xc01789c10036 0x76a01bc06d1376 0x5ac0da821116e2)) (q (w 0x1aa45a4890700f6 0x3424280770446 0x3c408881371356 0x36a42408529009a) (w 0x1ce400584210066 0x1b44dd802f1382 0x26f400089b5006e 0x38242bc40598036)))) (q (q (q (w 0x1ce41a983f3069a 0xc24035802f1382 0x241c4ea891110e2 0x2c00d89bd07ae) (w 0x1b44dd84850006 0x1ee0da855e80df 0x26ac037812d12d2 0x26d402c8997009a)) (q (w 0x270400d89bd0002 0x16611a8037005e 0x199c4d580830421 0x26f411a80590cca) (w 0xdc03689bb0036 0xf14073807880b3 0x14fc4ab82151796 0x6d44da864902be))) (q (q (w 0x26fc0058665009a 0x15cc00d89bd03a6 0x20c001802f1382 0x1344da4079806e) (w 0x26f44d580790002 0x304c195404d8036 0x244448387e511d6 0xaa404540798eca)) (q (w 0x108401f81cd00ea 0x1e41b789970eaa 0x2c0ee815f042a 0x121402c87130e72) (w 0x1343338001136a 0x255c1e2806d1376 0xbc4e080370c92 0x26f40e989bf0006))))) (q (q (q (q (w 0x6ea01fc5730036 0x4dc03f4059806e 0x265c096806e80eb 0x19c03b800d00ea) (w 0x1ec4b48059007e 0x199c01b802f1382 0x26f403689bb009a 0x201401b81b50036)) (q (w 0x6c4de81d3137e 0x1241a5401b8ae6 0x26f41bf838908c6 0x1e5400d8943071a) (w 0xde0248a44805f 0xfe4dd86670059 0x79425c86130159 0x9244df811d009b))) (q (q (w 0x1663a9872d007e 0x1a7c36881a1024d 0x341435a861309ce 0x19e08e87830ea2) (w 0x199412489bf03a6 0x12f4262858680db 0x2fbc115863f00df 0x159427382970a9a)) (q (w 0x1a640d086bd1582 0x134203ccd8b0ea6 0x8ac0e284d70b02 0x14cc236865104ce) (w 0x1b6203ccd0b00f2 0x74434e863900de 0x139c2a686130d46 0x26c4d181b50ca2)))) (q (q (q (w 0x1d4c03c89bf0f96 0x199c4d586690cca 0x29da037c06d1376 0x85408683090226) (w 0x2c22f84c702be 0x18d203cc01b0a7e 0x1bcc37f87bf0d92 0x1e40e58c5d0836)) (q (w 0x139c3c4830b132e 0x1ee0da8d950ca2 0x5b42ef83cf0bfd 0x1c0c038800d0332) (w 0x11d462e815f0e02 0x371434e8633051e 0x1ec36b86d90d7a 0x6c2e081d3136a))) (q (q (w 0x139c3c4875d136e 0x1c60da8d950ca2 0x185c1d181e10165 0x1ed427c89690e22) (w 0xa3c30282c30bb2 0x18ac4da80710f12 0xfc27386310d3a 0x250c1248d950d7a)) (q (w 0xd400d89bf027a 0x1d7c3b186650ae6 0x1bc09e40358a02 0xd44db80210d32) (w 0x199436c86d71346 0x16602c806e806b 0x1f244df89c103a6 0x6d401a806f8f96))))))))) (q (q (q (q (q (q (q (q (w 0x4f201ac06f1346 0x19a44dd806d048a 0x4f203fc06f1346 0x1fc0da86d90d32) (w 0x20e332806f1346 0x26dc6e2801b0b81 0x20c0368059007e 0x1fc0da80350dae)) (q (w 0x1bc4d186650eba 0x3340868186806b 0x46c0f3842d0c2e 0x1814161894312d2) (w 0x26dc4da80710036 0x19940368059007e 0x1bc4d1875f0ec6 0xd429c892f0a66))) (q (q (w 0x25410b801880e3 0x1c9c0fe86d30172 0x74c0da86650d32 0x31a03fc4ab0096) (w 0x2f243d040838c52 0x25a2042c6c90d72 0x541f984190dc6 0x7942eb89b51d4a)) (q (w 0xa3c5e481590bc2 0x1b4c32e86a1039e 0x1944ab81ed010a 0x1e140da800b0dee) (w 0x2ce40b440659286 0x16444ab811103da 0x26d408985d30be6 0x2f2439484790f4a)))) (q (q (q (w 0x8d40e786c9010a 0x250c032865f1a12 0x1fc3ab8495042e 0x12c3c2854d132e) (w 0x2c038813d03a6 0x268c3b187610cca 0x14cc27384ab00de 0xd429c892f0a5e)) (q (w 0x1b4041813c80cb 0x19603286691376 0x1e1439380851869 0x26ec036813d03a6) (w 0x139c03789a30cd2 0x1c601a852f0a66 0x1e1460585d31931 0x14cc27381d30a9a))) (q (q (w 0x162203fc13d0a5e 0x2e42e980191cba 0x1a640fe8c990da6 0x12c3c2807f08ea) (w 0x12ac332813d03a6 0x12f4297853309ce 0x6d401a8065098a 0x6603789a300e2)) (q (w 0x25a402781e70c2d 0x250c30282c3132e 0x26d400d807b00f2 0x1b402c803f136e) (w 0x19403881b50032 0xd42998539125e 0x268c3af87630cca 0x1e14042401980de))))) (q (q (q (q (w 0x126c55386d309ce 0x74c12286990e4e 0x26ec0368629027a 0x26ac3368667036a) (w 0x1bc4d186650032 0x32f408881548033 0xf8c4ab80d919e6 0x24444098387075a)) (q (w 0x255a01ac00b1ba6 0x34c0e9403f872e 0x784066819c809f 0xd4c18382c1067e) (w 0x1cec3b2891110e2 0x4641ee847906f6 0x58c031810c80b3 0x1c1438481e3093e))) (q (q (w 0x1a645258b8f12ae 0x1c544da878b0796 0x1b6c02c878f0016 0x10ec00584090232) (w 0x7f202cc3dd06f6 0x1454296406587ba 0x53c0a4800c80db 0x1bf4382859109be)) (q (w 0xe9c5c781e500da 0x25a41ee86991496 0x1be0e9854700b2 0x74c0378a6f0149) (w 0x1be02c896907ba 0x35c0d181e101a9 0x1e1c27d80610376 0x391c3d087a5002a)))) (q (q (q (w 0x11e40ab869f1c6a 0x1b2030c71507ba 0x1e1c2c384e718de 0x1e8437e87070f0a) (w 0x184052869900e3 0x26ac03789b50b8a 0xf7402c896900ca 0x55c0e9875d08f2)) (q (w 0x3dc3d240598e76 0x2bcc1d682150d32 0x28ac3f280e10f52 0x2c05589111212) (w 0x7a030c05902ae 0x524497800d040e 0x26ac2c88133029e 0x1c463785a900da))) (q (q (w 0x79437e8787014a 0x2c3d287a10bea 0xa144ab87290a8e 0x36401e83ad0d32) (w 0x1844da828512ae 0x204c3f2850912d2 0x164055891110e2 0x2c1bd804f1382)) (q (w 0x7e0ab81d30032 0x204c09982a1125d 0x12c4ab80ab1222 0x2c5fa82851382) (w 0x13e1c3815703a6 0x36401a81a30399 0x255c20e873503c6 0xf8c5e489c10096)))))) (q (q (q (q (q (w 0x1c5c0e9875b095a 0x14c40468590806b 0x149c35081e500da 0x4440da845513a2) (w 0x4cc67981a3125e 0x1c5c3ad81e301b2 0xd40e98547070e 0x204c39a804f12d2)) (q (w 0x55c00580ab1222 0x1646a7895680b3 0x7945054059932e 0x12a030c7290aca) (w 0xd403089c100b2 0x265c0e9804f12d2 0x156410a80f4806b 0x28ac070800b03be))) (q (q (w 0x2c0558f251212 0x2702027c38702ae 0x26d402780599b16 0x13e00c801f006a) (w 0x117c3f280a909e5 0x2ac20889111212 0xeb425689c10e6a 0xd44da80e1009e)) (q (w 0x55c00c800b070e 0x74c00f89970eb6 0xe9c2e58454806b 0x7c4cb803507ba) (w 0xd62d68050803f 0xd8c34a8ed70b21 0x2024747814d0e0e 0x1c9c52580e3171e)))) (q (q (q (w 0x2a0425580350d32 0x11f40a28bc70096 0x74c21d83470eb6 0x104c7238404809f) (w 0x2c4da8e8f01ce 0x292c2f087270d32 0x294020405192ae 0x17d40f280711a52)) (q (w 0x1a6400181d30b5a 0x1c1c37e8a4b0e4e 0x2a8c0284041971e 0x1ac00183a70082) (w 0x21c43d5804f132e 0x13c4cb83d71222 0xc00c800b0f56 0x10602c801f1286))) (q (q (w 0x1962027c7530959 0x794036877b0a2e 0x16b42b5879d0f36 0x3344da85470e52) (w 0x24443f2803d02e6 0x74c005806b07ae 0xf8c4ab83ad0006 0x102a028cbc905ea)) (q (w 0xc1c0e6838511ce 0x26d45da81091d9e 0x5145e3804b083a 0x2c0288997006a) (w 0x2f241d680030e2e 0x13c4e0873507c2 0x89c2c4403583a6 0x47c144851712d2))))) (q (q (q (q (w 0x15ac3ce81e500da 0x5cc06689b50b5a 0x244443887e5007a 0x1d6c4cb806b07ae) (w 0x270401a86f30e02 0x2f244ab82f5009e 0xc02083ad07c6 0x2c0e9801f1286)) (q (w 0x6d40ed401f8032 0xd542778077046a 0xc18481111cba 0x11c004801c806b) (w 0x151c2d680388013 0xbd45aa401d8ea6 0x39c084895716c6 0x85401a801d136a))) (q (q (w 0x1f9401e832b019a 0xc241eb891110e2 0x1cdc389800b00d6 0xc1d680291376) (w 0x26d415c822e803b 0x24443f2832d0212 0xc39b800b0eca 0x141c18384210352)) (q (w 0x1dc0dd815e806b 0xd41c28033001a 0x186422d82a90562 0xc2c637828f0c26) (w 0x141c384831b02de 0x265c03a81450842 0x26ec3898003003a 0x761d687530052)))) (q (q (q (w 0xce196830714bd 0xd621083ad01c2 0x11da019c4210065 0x1e2430c84e70bee) (w 0x2d8c0b78cfb0dea 0xcc06680d912ae 0xeb43a98035136a 0x364449740358842)) (q (w 0x1b2c0f081e700a6 0x41c4da80e10aea 0x1e2430c858309ce 0x2d8c17a816f19f6) (w 0x344b48cf312ae 0x4440a5815302a2 0x244440987e5006a 0x1c4c00583871ba6))) (q (q (w 0x1d4c01489bb0e6e 0xd6210801d1286 0x4440e6838f096d 0x12bc3c8801703c2) (w 0xd401d83d903ea 0x26ec39b87130016 0x744a187530052 0x26ac03181ba806b)) (q (w 0x544da8c4b0b52 0x6746128b3f019a 0x1bd4383811909ce 0x25a4309861903c6) (w 0x31bc4ab816f0d7a 0x8dc3c8817f0d46 0x1c4c00583d9079a 0x1d4c01489bb0e6e))))))) (q (q (q (q (q (q (w 0x250c01a899706f6 0x6ea01cc9bf003a 0x139c08c8b3f086a 0x5fc3c4861912d2) (w 0x10940b786bd19f6 0x255c5b183df05ea 0x24443f2803900fa 0xd44cb837b0eca)) (q (w 0x1c4c005801d1286 0xa44dd8737137e 0xaec0f7401d8ea6 0x14c64580e90786) (w 0x309420089ab019e 0x78420a81a7033a 0xaf41068459125e 0x4c1f981b5046a))) (q (q (w 0x1c4c305843502d2 0x255c40988710e6e 0xf5c48887e50de2 0x4e184836f0016) (w 0x4c08c864512d1 0xa44dd86f112ae 0x1f941b783090ea6 0xd600583d71222)) (q (w 0x36a01cc7530c89 0xf1c00382191882 0xdbc184823f081e 0x24443f2884510e2) (w 0x1e091812907ae 0x2c01c8969044a 0x250c2b980291376 0x25a400380088073)))) (q (q (q (w 0x1e344da85ad1a0e 0x26ec088803912ae 0x1f943a985730052 0x250c00583d71222) (w 0xfcc0da8454800f 0xd4003811709de 0xf5c1b7891110e2 0xa44dd87370016)) (q (w 0x6c41d8819c800f 0x109c20d81e112d2 0x2c0da84550efe 0x1f4a004c0031286) (w 0x23e40f080111636 0xfcc5e086b308b2 0x1aa428682c50622 0x6540228355069e))) (q (q (w 0x1d94488881310e2 0x4611f873706f6 0x1ef411e870718e9 0x4644b4861d084e) (w 0x1d9400480110222 0x1c001894306f6 0x26ec39b87130016 0x265a001c7530052)) (q (w 0x1d4c00e80030442 0x882001c029137e 0x36fa003c0290eaa 0x8fc02288710466) (w 0x1d940048911120e 0x265c090837b0026 0x1cdc389800b000e 0x6c4a180291376))))) (q (q (q (q (w 0x26242802c800f 0x2c1bd876502ba 0xa44dd87370e26 0x6c4a18001136a) (w 0x73400b4011937e 0x26aa009c3d90f22 0xcac24282150472 0x66c4f6857900a6)) (q (w 0x19c401886050222 0x24443f28387036a 0x1cdc6e9890713aa 0x250c00580291376) (w 0x44401940178036 0xf7c4ab80d909b6 0x374c48887e5002e 0x67c0f08013070e))) (q (q (w 0x26ec39b87130016 0xeb400d89430052 0x444cb8755000e 0x26fc3e28003136e) (w 0x4e00f813d0032 0x398c27386511355 0x1bbc0c280ff0222 0x36437889690066)) (q (w 0xbf41ef8957012e 0x24443f28007075a 0x26ec304890713aa 0x250c1c7800b0052) (w 0x15e200bc7130036 0xbda004c00b0012 0x1af40b78b150e0e 0xb0c4ab85f716c6)))) (q (q (q (w 0xcc4b480cd01b2 0x181400481110236 0x26d43ae80170ce2 0x1d5400383ad0002) (w 0x241c4ea89110fca 0x2c01489bb0c12 0x26dc00d8943071e 0x121409540018e26)) (q (w 0x401d81f70262 0xe3c304890713aa 0x250c00889970026 0x26ec00189b70036) (w 0x4f438987c50052 0x2c21d801f137e 0x542ba40018032 0x2e3c64083e9136a))) (q (q (w 0x74c2b2878309ce 0x1144cb400382ae 0x184c33f81910d52 0x74c00587370006) (w 0x1cec00140078bda 0x1ad4092867f132e 0xe0e980071376 0xc08c80c5132d)) (q (w 0xfdc4b4838b03d2 0x1032001c9bf03a6 0x37cc3cf850b09f6 0x1e23c87830d3e) (w 0x24545f783a118c5 0x26400384e70c26 0xfdc2f680031286 0x74c3a985651346)))))) (q (q (q (q (q (w 0x17bc4da4003937e 0x265c14f8d0b0146 0x21c43f28a2b081e 0x26ec30489111212) (w 0x19fc5f78d0507e6 0x1e0c0e9800b0c26 0x28a004c7170716 0x244448487e51456)) (q (w 0x1c5c1c5800b0c12 0x26ec33780668023 0x139c64089b50022 0xfc0e985650012) (w 0x268c001800909ce 0x26fc0e985650f06 0x260df80668007 0x1d4c2b287290099))) (q (q (w 0x255c35e8ac08023 0x362c05181bb0342 0x24243f28a2b0d32 0x1c5c1c087651222) (w 0x1cdc3a989a30016 0x26d400180091376 0xe4df81d30022 0x179448a83a11b15)) (q (w 0x1c273861317de 0x15943a9800307ee 0x1f244df89c103a6 0x6400089a30f96) (w 0xe01089b28003 0x139a003c01b136d 0x27c27340098b9a 0x1e00389428023)))) (q (q (q (w 0x9a009c3170679 0x139a00ac44b07ca 0x634006401784ce 0x24c0348073036e) (w 0x660e08d910bee 0x7fc6c880110169 0x4429884e68023 0x460ff81c11b22)) (q (w 0xcb200dcd491379 0x202c53689d50182 0x2f2200ec161101a 0x7e22b845b0366) (w 0x7e00f852316f5 0x26f45bf801b0af5 0x9e4de8b7f1386 0xff43028ce71381))) (q (q (w 0xc4c23589bf07e6 0x1d0c0058121011e 0xa60178b7f1376 0x2692018c1d3137d) (w 0x6c4db403383a6 0xe625585be806b 0x58201dc16512b1 0x12142ce801d09ba)) (q (w 0x81c00f401d8242 0x24bc4df89a312d2 0x16741cf801d00be 0x7601a8027090a) (w 0x6c00fc1d31335 0x1d3c66d401d803a 0xce00d8032807b 0x80437e816512d9))))) (q (q (q (q (w 0x12ac4ab80330462 0x36400d89bd02ae 0xd4242859d073e 0x3bc37e81648067) (w 0xcc4cd899112a2 0x6c01e801d01b2 0x12ac4de804902ae 0x16fc012401d804e)) (q (w 0x265c0908312804f 0x2dfc01a83450b3a 0x270a01fc3f3137a 0x5944a8403b8076) (w 0x36401d80331336 0x115437e81e1007e 0x2dfc0da823108ba 0x55c02484ab007a))) (q (q (w 0x26f400e83ad0036 0xdb400f401d9346 0x124255803d003a 0x764de801b02ae) (w 0x1c8c00fc0371381 0x12ac013801d137a 0x7600d89bd02ae 0x16c4cf80211341)) (q (w 0x764de801d0067 0xdf201dc0a71379 0x1c6c21c808f07e6 0xf140ad845c807f) (w 0x3640154041875a 0x12141cf8041007e 0x6d401a859d0076 0x124255803d132e)))) (q (q (q (w 0x130c00d89bd02ae 0xac1b689968057 0x55c00d84ab007a 0x26f401989bd0092) (w 0x7c4de401d803a 0x6c25580270e46 0x9e00e89bd02ae 0x26844d387490975)) (q (w 0x74013805b133e 0xe4012401d937a 0x26f40ab801b00b6 0x7600e89a30aa6) (w 0x1a435f8531075d 0xed400884e7013a 0x17e40e0805505ca 0x25a44978605137e))) (q (q (w 0xba42bc87c712ae 0x12ac2428453168e 0x4841bf80490036 0x2c5bf89bb1022) (w 0xd41cd886f158a 0xb44de8723003a 0x6c0184025936a 0x129c09a8010804f)) (q (w 0x2f405b80bf1022 0x55c0e1808f10ca 0xae1de812106fe 0x142a1885f0435) (w 0xc2402b84850242 0x44497400586fe 0x18142bf805300be 0x4625382871316)))))))) (q (q (q (q (w 0x221c19582930891 0xfec43589d914da 0xa440088969190e 0xdfc02b87db000a) (w 0x33c06e81210612 0x1624280d912ae 0x6427386bb0515 0x2dc05f84a70382)) (q (w 0x26ec4ab800503c2 0x1d2401580cd01b2 0xd1402481571382 0x1c6c4de8b7f006a) (w 0xc002c01d077a 0x1d2425d89aa8007 0x26d44de80050006 0x2c4cb8025004e))) (q (q (w 0xa2001c9bd1696 0x1c744cb84390882 0x743cc83bd01c2 0x2d2c00189bd006a) (w 0x3244cb4003937a 0xe01a80030076 0x26f4001805b1345 0x28430189aa800b)) (q (w 0x1400187c7137e 0x26f4222801b137a 0x6c00389bd1696 0x34d44de40038002) (w 0x3c00640058002 0x7640af80430e56 0x112c0dd81b50216 0xcca006c003021a)))) (q (w 0x44e385ab0e9a 0x44de400f8006 0xc4007805d0023 0x26dc5f28010801f) (w 0x44225801e8033 0x3e00787c70006 0x7600c8573000d 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121),(1,53),(2,1761433),(3,1753112),(4,9408947476363593891999),(5,89),(6,14295769128),(7,14294720552),(8,248),(9,1098981675722113076),(10,801735851965055028),(11,119860593500324),(12,1744982),(13,1761400),(14,1744920),(16,1745097),(17,8523849793),(22,1744968),(23,5839003705),(27,140204444647464),(45,16711688264),(64,110510650499112),(91,86871619674145),(95,83572547919905),(97,35062058885134777674080281),(100,3800421132487614603289),(114,1842018978516606982),(130,9408623198495705374772),(134,11073388584),(138,56494725339962520523142921374530584580),(175,1044931881580167208),(196,6308121575646999736722299201699860),(197,215427259092146402988661194777),(213,12483698728),(228,1576329145188196382),(236,1044931881714614312),(257,140201625485471),(270,136905708339252),(278,11611185204),(323,140200551743647),(394,136902620020800),(423,11437260579666835849238),(489,103916399468596),(549,2007092),(680,693273020434064476669653205009),(742,1148553159608090783),(856,127558516842548),(972,8322211925),(982,134155586871497),(1032,3514649),(1261,1785005566613209172068741805162504),(1301,3416405),(1378,3514711),(1445,2039991),(1471,2040039),(1564,8560194582591139094664),(1589,1785012994253444884350391602585608),(1601,1148555360443162783),(1641,103366958029716727928627222),(1679,140201625632927),(1735,9187523501482879549592)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2608772 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x3c00e80c90059 0x445bf89bb0032 0x344d1400f932e 0x1c06489ba801b) (w 0x2dfc0108315001a 0x3c00c85730022 0x2d2c008400d932e 0x52006c00d001f)) (q (w 0x4600186b10e1a 0x1ac414382030011 0x26001844b0f5a 0x4e00183d30025) (w 0x2408287051905 0x1d346c740098006 0x26da00ac003043a 0xc22540198f32))) (q (q (w 0x7e001822c803b 0x1a001c0030219 0x6a002c943000a 0x2dc63540078002) (w 0xdcc005815712d2 0x121404089aa8037 0x8d44ed818b017e 0xff40af81d900a6)) (q (w 0xdc00989c10356 0x26d40ab801d0006 0x26ec340800b001a 0xe017812116fe) (w 0x347c2e6801f002d 0xfcc1fd89690012 0x24ba009c7490d02 0x1544029845f1872)))) (q (q (q (w 0x179c0e4801b0aae 0x4408a88dd0012 0x37c06880e519a6 0x28ac4088ac5019a) (w 0x62423f84890916 0xd3c0c5886b10de 0x8c4e087490026 0xc11f80c91356)) (q (w 0x2c01780c312ae 0x2dfc4dd87450d02 0x26d429f81210e32 0x12ac00a4003801a) (w 0x26dc00189a300b6 0x26f434080070032 0x55c00689b50002 0x78997000a))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h64 h81 h92 h112 h114 h120
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have good : Claims4 f s2608772 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3415,(R u1 Z3 1),(R u1 Z3 1)⟩,Z806,Z1565,(R Z2379 u112 112)⟩,⟨⟨Z186,Z3610,Z186,Z186⟩,(R Z1041 u92 92),Z1770,(R u120 (R u114 Z2684 114) 120)⟩,⟨⟨Z500,Z3833,Z500,Z500⟩,(R u120 Z1226 120),(R u101 Z1937 101),(R u121 Z2937 121)⟩,⟨⟨Z621,Z4034,Z621,Z621⟩,Z1407,Z2201,(R Z3129 u53 53)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R u65 Z63 65),(R u65 Z63 65)⟩,Z921,Z1586,(R Z2430 u112 112)⟩,⟨⟨Z343,Z3651,Z343,Z343⟩,Z1102,Z1811,(R u120 Z2794 120)⟩,⟨⟨Z522,Z3876,Z522,Z522⟩,Z1288,(R u101 Z1998 101),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z678,Z4068,Z678,Z678⟩,(R u85 Z1475 85),Z2237,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3509,(R u65 Z116 65),(R u65 Z116 65)⟩,Z946,(R u64 Z1616 64),Z2594⟩,⟨⟨Z429,Z3713,Z429,Z429⟩,(R u21 Z1142 21),Z1851,Z2849⟩,⟨⟨Z546,Z3928,Z546,Z546⟩,(R Z1338 u92 92),(R u57 Z2070 57),(R u57 Z3012 57)⟩,⟨⟨Z734,(R (R Z4140 u48 48) u112 112),Z734,Z734⟩,Z1517,(R Z2272 u112 112),(R Z3262 u128 128)⟩⟩,⟨⟨⟨Z160,Z3564,Z160,Z160⟩,(R Z988 u81 81),Z1723,Z2645⟩,⟨⟨Z475,Z3765,Z475,Z475⟩,Z1182,(R u101 Z1889 101),(R u57 Z2918 57)⟩,⟨⟨Z589,Z3964,Z589,Z589⟩,(R Z1390 u92 92),Z2147,(R u64 Z3063 64)⟩,⟨Z777,Z1541,Z2329,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3428,(R u65 Z19 65),(R u65 Z19 65)⟩,Z814,Z1572,Z2395⟩,⟨⟨Z262,Z3617,Z262,Z262⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1782,(R u114 Z2688 114)⟩,⟨⟨Z504,Z3859,Z504,Z504⟩,(R u57 Z1239 57),(R u37 Z1960 37),(R u121 Z2941 121)⟩,⟨⟨(R Z643 u5 5),Z4043,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1411,Z2218,(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3475,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u114 Z925 114),Z1591,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z370,Z3661,Z370,Z370⟩,(R u85 Z1107 85),(R Z1817 u97 97),Z2806⟩,⟨⟨Z529,Z3885,Z529,Z529⟩,Z1309,Z2011,(R u121 Z2978 121)⟩,⟨⟨Z687,Z4104,Z687,Z687⟩,(R u85 Z1488 85),Z2251,(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3519,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z962 u17 17),Z1627,Z2610⟩,⟨⟨(R u65 Z443 65),Z3721,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1154,Z1861,(R u120 Z2888 120)⟩,⟨⟨Z551,Z3938,Z551,Z551⟩,Z1353,(R u121 Z2096 121),(R u121 Z3026 121)⟩,⟨⟨Z743,Z4167,Z743,Z743⟩,Z1523,(R u37 Z2284 37),(R u64 Z3271 64)⟩⟩,⟨⟨⟨Z173,Z3572,Z173,Z173⟩,Z1001,(R (R Z1737 u33 33) u50 50),Z2656⟩,⟨⟨Z479,Z3774,Z479,Z479⟩,Z1194,Z1905,(R u57 Z2925 57)⟩,⟨⟨Z596,(R (R Z3972 u48 48) u112 112),Z596,Z596⟩,Z1395,Z2165,(R (R Z3100 u92 92) u128 128)⟩,⟨Z783,Z1545,Z2347,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3437,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z825 u112 112),Z1577,(R Z2406 u48 48)⟩,⟨⟨Z287,Z3637,Z287,Z287⟩,Z1076,Z1797,(R u120 Z2692 120)⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,(R u57 Z1251 57),(R u37 Z1972 37),(R u121 Z2945 121)⟩,⟨⟨Z648,Z4050,Z648,Z648⟩,(R u21 Z1449 21),Z2222,(R u64 Z3161 64)⟩⟩,⟨⟨⟨Z88,Z3495,Z88,Z88⟩,(R u114 Z929 114),Z1597,(R u114 Z2584 114)⟩,⟨⟨Z402,Z3668,Z402,Z402⟩,(R u85 Z1111 85),Z1828,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z533,Z3911,Z533,Z533⟩,Z1313,(R u120 Z2047 120),(R u121 Z2982 121)⟩,⟨⟨Z694,Z4112,Z694,Z694⟩,Z1503,Z2258,Z3231⟩⟩,⟨⟨⟨Z139,Z3525,Z139,Z139⟩,Z970,Z1646,Z2618⟩,⟨⟨Z463,Z3743,Z463,Z463⟩,(R u85 Z1159 85),Z1867,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z557,Z3945,Z557,Z557⟩,Z1363,(R u121 Z2109 121),(R u121 Z3036 121)⟩,⟨Z751,Z1530,(R u37 Z2296 37),Z3318⟩⟩,⟨⟨⟨Z177,Z3579,Z177,Z177⟩,Z1015,(R u114 Z1752 114),(R u114 Z2675 114)⟩,⟨⟨Z489,Z3791,Z489,Z489⟩,(R u120 Z1215 120),(R u37 Z1911 37),(R u57 Z2929 57)⟩,⟨⟨Z609,Z4017,Z609,Z609⟩,Z1399,Z2169,(R (R Z3104 u92 92) u128 128)⟩,⟨Z791,Z1551,Z2362,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3447,(R u1 Z43 1),(R u1 Z43 1)⟩,Z897,Z1582,Z2425⟩,⟨⟨(R Z326 u5 5),Z3644,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1081 21),Z1801,(R u120 (R u114 Z2790 114) 120)⟩,⟨⟨Z518,Z3871,Z518,Z518⟩,(R u121 Z1271 121),(R u101 Z1987 101),(R u57 Z2952 57)⟩,⟨⟨Z663,Z4058,Z663,Z663⟩,(R u21 Z1462 21),Z2227,Z3183⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3503,(R u1 Z101 1),(R u1 Z101 1)⟩,Z942,Z1603,(R u114 Z2590 114)⟩,⟨⟨Z406,Z3707,Z406,Z406⟩,(R u21 Z1131 21),Z1843,(R u120 Z2839 120)⟩,⟨⟨Z542,Z3922,Z542,Z542⟩,Z1334,(R u120 Z2056 120),(R u57 Z3002 57)⟩,⟨⟨Z720,Z4126,Z720,Z720⟩,Z1511,Z2265,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z151,Z3543,Z151,Z151⟩,Z981,(R Z1656 u128 128),Z2641⟩,⟨⟨Z471,Z3754,Z471,Z471⟩,(R u85 Z1169 85),(R u37 Z1873 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z566,Z3954,Z566,Z566⟩,Z1367,Z2139,(R u121 Z3040 121)⟩,⟨Z772,Z1537,(R u101 Z2313 101),Z3323⟩⟩,⟨⟨⟨Z182,Z3602,Z182,Z182⟩,(R Z1037 u92 92),Z1756,(R u120 Z2679 120)⟩,⟨⟨Z496,Z3820,Z496,Z496⟩,(R u120 Z1221 120),(R u101 Z1932 101),(R u121 Z2933 121)⟩,⟨⟨(R Z615 u92 92),(R (R Z4025 u48 48) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1403,Z2192,(R u57 Z3112 57)⟩,⟨(R Z802 u48 48),Z1558,Z2374,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3424,(R u1 Z5 1),(R u1 Z5 1)⟩,Z808,Z1566,(R Z2381 u112 112)⟩,⟨⟨Z187,Z3612,Z187,Z187⟩,(R u21 Z1044 21),Z1771,(R u120 (R u114 Z2685 114) 120)⟩,⟨⟨Z501,Z3835,Z501,Z501⟩,(R u120 Z1227 120),(R u101 Z1938 101),(R u121 Z2938 121)⟩,⟨⟨Z622,Z4035,Z622,Z622⟩,Z1408,Z2203,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3469,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u114 Z922 114),Z1587,(R Z2432 u112 112)⟩,⟨⟨Z346,Z3653,Z346,Z346⟩,(R u85 Z1103 85),(R Z1813 u97 97),(R u120 Z2795 120)⟩,⟨⟨Z524,Z3878,Z524,Z524⟩,Z1294,(R u101 Z1999 101),(R u121 Z2975 121)⟩,⟨⟨Z681,(R (R Z4070 u48 48) u112 112),Z681,Z681⟩,(R u85 Z1478 85),Z2238,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3512,(R u65 Z117 65),(R u65 Z117 65)⟩,Z954,Z1620,Z2598⟩,⟨⟨(R u65 Z434 65),Z3715,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1143 21),Z1854,Z2850⟩,⟨⟨Z547,(R (R Z3931 u48 48) u112 112),Z547,Z547⟩,Z1339,(R u57 Z2074 57),(R u57 Z3013 57)⟩,⟨⟨Z736,Z4152,Z736,Z736⟩,Z1518,(R Z2274 u112 112),Z3263⟩⟩,⟨⟨⟨Z161,Z3568,Z161,Z161⟩,Z989,Z1727,Z2646⟩,⟨⟨Z476,Z3767,Z476,Z476⟩,Z1187,(R u101 Z1891 101),(R u57 Z2921 57)⟩,⟨⟨Z590,Z3965,Z590,Z590⟩,(R Z1391 u92 92),Z2154,(R u64 Z3070 64)⟩,⟨Z778,Z1542,Z2335,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,(R u65 Z25 65),(R u65 Z25 65)⟩,Z815,Z1573,Z2399⟩,⟨⟨(R Z270 u5 5),Z3619,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1060 85),Z1785,(R u114 Z2689 114)⟩,⟨⟨Z505,Z3861,Z505,Z505⟩,(R u57 Z1242 57),(R u37 Z1969 37),(R u121 Z2942 121)⟩,⟨⟨(R Z644 u5 5),Z4047,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1412,Z2219,(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,(R u65 Z70 65),(R u65 Z70 65)⟩,Z926,Z1592,(R u114 Z2573 114)⟩,⟨⟨Z375,Z3663,Z375,Z375⟩,(R u85 Z1108 85),Z1818,Z2823⟩,⟨⟨Z530,Z3892,Z530,Z530⟩,Z1310,Z2024,(R u121 Z2979 121)⟩,⟨⟨Z689,(R (R Z4105 u48 48) u112 112),Z689,Z689⟩,Z1496,Z2252,Z3211⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3521,(R u65 Z128 65),(R u65 Z128 65)⟩,Z967,Z1634,Z2613⟩,⟨⟨Z455,Z3722,Z455,Z455⟩,(R u85 Z1156 85),Z1862,(R u120 Z2889 120)⟩,⟨⟨Z554,Z3939,Z554,Z554⟩,Z1355,(R u121 Z2100 121),(R u121 Z3027 121)⟩,⟨Z744,Z1524,(R u37 Z2287 37),(R u64 Z3277 64)⟩⟩,⟨⟨⟨Z174,Z3574,Z174,Z174⟩,Z1011,Z1749,Z2657⟩,⟨⟨Z480,Z3784,Z480,Z480⟩,Z1199,(R u37 Z1906 37),(R u57 Z2926 57)⟩,⟨⟨Z598,Z3974,Z598,Z598⟩,Z1396,Z2166,(R (R Z3101 u92 92) u128 128)⟩,⟨Z785,Z1546,Z2348,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3439,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z827 u112 112),Z1578,Z2420⟩,⟨⟨Z288,Z3639,Z288,Z288⟩,(R u21 Z1077 21),Z1798,Z2693⟩,⟨⟨Z513,Z3866,Z513,Z513⟩,(R Z1256 u17 17),(R u37 Z1973 37),(R u57 Z2947 57)⟩,⟨⟨Z650,Z4053,Z650,Z650⟩,(R u21 Z1452 21),Z2223,(R u64 Z3162 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3496,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z930 u81 81),Z1598,(R u114 Z2586 114)⟩,⟨⟨Z403,Z3670,Z403,Z403⟩,(R u85 Z1112 85),Z1834,(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z534,Z3917,Z534,Z534⟩,Z1314,(R u120 Z2049 120),Z2999⟩,⟨⟨Z695,Z4113,Z695,Z695⟩,Z1506,Z2259,Z3237⟩⟩,⟨⟨⟨Z141,Z3528,Z141,Z141⟩,Z971,(R Z1653 u92 92),Z2619⟩,⟨⟨Z465,Z3746,Z465,Z465⟩,(R u85 Z1166 85),Z1868,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z558,Z3946,Z558,Z558⟩,Z1364,Z2117,(R u121 Z3037 121)⟩,⟨Z757,Z1532,(R u101 Z2304 101),Z3319⟩⟩,⟨⟨⟨Z179,Z3589,Z179,Z179⟩,Z1016,Z1753,(R u114 Z2676 114)⟩,⟨⟨Z491,Z3792,Z491,Z491⟩,Z1216,(R u37 Z1912 37),(R u121 Z2930 121)⟩,⟨⟨(R Z612 u92 92),Z4018,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1400,Z2170,Z3105⟩,⟨Z794,Z1553,Z2365,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3449,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z906 u17 17) u50 50),Z1583,Z2426⟩,⟨⟨Z331,Z3645,Z331,Z331⟩,(R u21 Z1082 21),Z1808,(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨Z519,Z3872,Z519,Z519⟩,(R u121 Z1274 121),(R u101 Z1995 101),(R u57 Z2953 57)⟩,⟨⟨(R Z666 u69 69),Z4063,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u21 Z1464 21),Z2231,Z3194⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,(R u1 Z102 1),(R u1 Z102 1)⟩,Z943,Z1606,(R u114 Z2591 114)⟩,⟨⟨(R u1 Z408 1),Z3708,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1133 21),Z1844,(R u120 Z2840 120)⟩,⟨⟨Z543,Z3923,Z543,Z543⟩,(R Z1335 u92 92),(R Z2059 u112 112),(R u57 Z3003 57)⟩,⟨⟨Z723,(R (R Z4134 u48 48) u112 112),Z723,Z723⟩,Z1512,Z2269,(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z155,Z3545,Z155,Z155⟩,(R Z983 u81 81),(R (R Z1657 u92 92) u128 128),Z2642⟩,⟨⟨Z472,Z3756,Z472,Z472⟩,(R u85 Z1170 85),(R u37 Z1875 37),(R u57 Z2914 57)⟩,⟨⟨Z567,Z3959,Z567,Z567⟩,Z1384,Z2140,(R u121 Z3041 121)⟩,⟨Z773,Z1538,(R u101 Z2316 101),Z3325⟩⟩,⟨⟨⟨Z183,Z3604,Z183,Z183⟩,Z1038,(R u114 Z1758 114),(R u120 Z2680 120)⟩,⟨⟨Z497,Z3823,Z497,Z497⟩,Z1222,(R u101 Z1933 101),(R u121 Z2934 121)⟩,⟨⟨(R Z616 u92 92),Z4027,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1404,Z2193,(R u57 Z3117 57)⟩,⟨(R Z803 u48 48),Z1559,Z2375,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3425,(R u1 Z9 1),(R u1 Z9 1)⟩,Z809,Z1570,Z2382⟩,⟨⟨Z258,Z3613,Z258,Z258⟩,(R u21 Z1046 21),Z1773,(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨Z502,Z3854,Z502,Z502⟩,(R u120 Z1228 120),Z1957,(R u121 Z2939 121)⟩,⟨⟨(R Z640 u5 5),Z4038,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1409,Z2207,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3470,(R u65 Z65 65),(R u65 Z65 65)⟩,Z923,Z1588,Z2488⟩,⟨⟨(R Z350 u69 69),Z3656,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1104 85),(R Z1814 u97 97),(R u114 Z2796 114)⟩,⟨⟨Z525,Z3880,Z525,Z525⟩,Z1296,(R u101 Z2000 101),(R u121 Z2976 121)⟩,⟨⟨Z683,Z4077,Z683,Z683⟩,(R u85 Z1481 85),Z2239,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3515,(R u65 Z118 65),(R u65 Z118 65)⟩,Z956,(R u64 Z1621 64),Z2604⟩,⟨⟨(R u65 Z437 65),Z3716,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1144 21),Z1855,Z2852⟩,⟨⟨Z548,Z3933,Z548,Z548⟩,(R Z1340 u92 92),(R u57 Z2080 57),(R u57 Z3014 57)⟩,⟨⟨Z740,Z4153,Z740,Z740⟩,Z1519,(R Z2275 u112 112),(R u64 Z3265 64)⟩⟩,⟨⟨⟨Z163,Z3569,Z163,Z163⟩,Z992,Z1730,Z2647⟩,⟨⟨Z477,Z3769,Z477,Z477⟩,Z1188,(R u101 Z1895 101),(R u57 Z2922 57)⟩,⟨⟨Z591,Z3966,Z591,Z591⟩,(R Z1392 u92 92),Z2161,Z3076⟩,⟨Z780,Z1543,Z2336,Z3339⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3433,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z817,Z1575,Z2400⟩,⟨⟨(R Z272 u5 5),Z3620,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1066 85),(R Z1788 u33 33),(R u120 Z2690 120)⟩,⟨⟨Z506,Z3862,Z506,Z506⟩,(R u57 Z1245 57),(R u37 Z1970 37),(R u121 Z2943 121)⟩,⟨⟨Z645,Z4048,Z645,Z645⟩,Z1413,Z2220,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3489,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u114 Z927 114),Z1595,(R u114 Z2580 114)⟩,⟨⟨Z376,Z3665,Z376,Z376⟩,(R u85 Z1109 85),Z1819,Z2824⟩,⟨⟨Z531,Z3897,Z531,Z531⟩,Z1311,(R (R Z2035 u48 48) u56 56),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z690,Z4107,Z690,Z690⟩,Z1500,Z2253,(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3522,(R u65 Z129 65),(R u65 Z129 65)⟩,Z968,Z1635,Z2615⟩,⟨⟨Z459,Z3724,Z459,Z459⟩,(R u85 Z1157 85),Z1865,(R u120 Z2892 120)⟩,⟨⟨Z555,Z3943,Z555,Z555⟩,Z1358,(R u121 Z2102 121),(R u121 Z3028 121)⟩,⟨Z745,Z1527,(R u37 Z2290 37),(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩⟩,⟨⟨⟨Z175,Z3577,Z175,Z175⟩,Z1013,(R u114 Z1750 114),Z2667⟩,⟨⟨Z486,Z3786,Z486,Z486⟩,(R Z1206 u56 56),(R u37 Z1907 37),(R u57 Z2927 57)⟩,⟨⟨Z602,Z3979,Z602,Z602⟩,Z1397,Z2167,(R Z3102 u92 92)⟩,⟨Z788,Z1547,(R Z2353 u48 48),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3445,(R u1 Z39 1),(R u1 Z39 1)⟩,Z883,Z1579,Z2421⟩,⟨⟨(R Z297 u69 69),Z3641,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1078 21),Z1799,Z2753⟩,⟨⟨Z515,Z3868,Z515,Z515⟩,(R u121 Z1265 121),(R u101 Z1985 101),(R u57 Z2949 57)⟩,⟨⟨Z651,Z4055,Z651,Z651⟩,(R u21 Z1456 21),Z2225,Z3168⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,(R u1 Z91 1),(R u1 Z91 1)⟩,Z936,Z1599,(R u114 Z2588 114)⟩,⟨⟨Z404,Z3689,Z404,Z404⟩,Z1129,Z1839,(R u120 Z2837 120)⟩,⟨⟨Z539,Z3918,Z539,Z539⟩,Z1322,Z2050,(R u57 Z3000 57)⟩,⟨⟨Z697,(R (R Z4115 u48 48) u112 112),Z697,Z697⟩,Z1507,Z2263,Z3254⟩⟩,⟨⟨⟨Z149,Z3531,Z149,Z149⟩,Z972,(R (R Z1654 u92 92) u128 128),Z2627⟩,⟨⟨Z466,Z3749,Z466,Z466⟩,(R u85 Z1167 85),Z1869,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z560,Z3949,Z560,Z560⟩,Z1365,Z2135,(R u121 Z3038 121)⟩,⟨Z770,Z1533,(R u101 Z2310 101),Z3321⟩⟩,⟨⟨⟨Z180,Z3598,Z180,Z180⟩,Z1027,(R u114 Z1754 114),(R u114 Z2677 114)⟩,⟨⟨Z492,Z3810,Z492,Z492⟩,(R u120 Z1217 120),(R u37 Z1913 37),(R u121 Z2931 121)⟩,⟨⟨Z613,Z4019,Z613,Z613⟩,Z1401,Z2188,(R u57 Z3106 57)⟩,⟨(R Z800 u48 48),Z1554,Z2372,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3456,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z908 u17 17) u50 50),Z1584,Z2427⟩,⟨⟨Z334,Z3647,Z334,Z334⟩,(R u21 Z1083 21),Z1809,(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z520,Z3874,Z520,Z520⟩,(R u121 Z1277 121),(R u101 Z1996 101),(R u57 Z2956 57)⟩,⟨⟨(R Z668 u69 69),Z4064,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u21 Z1467 21),Z2232,Z3204⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3506,(R u1 Z103 1),(R u1 Z103 1)⟩,Z944,Z1609,(R u114 Z2592 114)⟩,⟨⟨(R u1 Z414 1),Z3710,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1140 21),Z1845,(R u120 Z2841 120)⟩,⟨⟨Z544,Z3924,Z544,Z544⟩,(R Z1336 u92 92),Z2064,(R u57 Z3010 57)⟩,⟨⟨Z724,(R (R Z4138 u48 48) u112 112),Z724,Z724⟩,Z1513,(R Z2270 u112 112),(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z158,Z3560,Z158,Z158⟩,(R Z985 u81 81),(R (R Z1658 u92 92) u128 128),Z2643⟩,⟨⟨Z473,Z3757,Z473,Z473⟩,(R u85 Z1171 85),(R u37 Z1879 37),(R u57 Z2916 57)⟩,⟨⟨Z587,Z3960,Z587,Z587⟩,(R Z1388 u92 92),Z2141,Z3052⟩,⟨Z775,Z1539,(R u101 Z2317 101),Z3326⟩⟩,⟨⟨⟨Z184,Z3608,Z184,Z184⟩,(R Z1039 u92 92),(R Z1760 u97 97),Z2682⟩,⟨⟨Z498,Z3825,Z498,Z498⟩,(R u120 Z1223 120),(R u101 Z1934 101),(R u121 Z2935 121)⟩,⟨⟨(R Z617 u92 92),Z4032,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1405,Z2194,(R u57 Z3118 57)⟩,⟨Z804,Z1560,(R Z2377 u112 112),Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3427,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z811,Z1571,Z2394⟩,⟨⟨Z261,Z3614,Z261,Z261⟩,(R u21 Z1050 21),Z1774,(R u114 Z2687 114)⟩,⟨⟨Z503,Z3858,Z503,Z503⟩,Z1235,(R u37 Z1959 37),(R u121 Z2940 121)⟩,⟨⟨(R Z642 u5 5),(R (R Z4041 u48 48) u112 112),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1410,Z2217,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3471,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u114 Z924 114),Z1589,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53)⟩,⟨⟨(R Z352 u69 69),Z3658,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1106 85),(R Z1815 u97 97),(R u114 Z2797 114)⟩,⟨⟨Z528,Z3881,Z528,Z528⟩,Z1305,Z2009,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z684,Z4078,Z684,Z684⟩,(R u85 Z1487 85),Z2243,Z3209⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3517,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z959 u17 17),(R u64 Z1626 64),Z2607⟩,⟨⟨(R u65 Z440 65),Z3718,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1145 21),Z1857,(R Z2858 u117 117)⟩,⟨⟨Z550,Z3937,Z550,Z550⟩,Z1341,(R u121 Z2093 121),(R u57 Z3015 57)⟩,⟨⟨Z741,Z4165,Z741,Z741⟩,Z1520,(R u37 Z2278 37),(R u64 Z3268 64)⟩⟩,⟨⟨⟨Z172,Z3570,Z172,Z172⟩,Z995,(R (R Z1735 u33 33) u50 50),Z2655⟩,⟨⟨Z478,Z3773,Z478,Z478⟩,Z1193,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2923 57)⟩,⟨⟨Z592,Z3971,Z592,Z592⟩,Z1393,Z2164,(R Z3099 u128 128)⟩,⟨Z782,Z1544,Z2346,Z3341⟩⟩⟩,⟨⟨⟨⟨Z35,Z3436,Z35,Z35⟩,Z820,Z1576,Z2401⟩,⟨⟨Z284,Z3632,Z284,Z284⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1796,(R u120 Z2691 120)⟩,⟨⟨Z510,Z3863,Z510,Z510⟩,(R u57 Z1248 57),(R u37 Z1971 37),(R u121 Z2944 121)⟩,⟨⟨Z647,Z4049,Z647,Z647⟩,Z1414,Z2221,Z3158⟩⟩,⟨⟨⟨Z87,Z3491,Z87,Z87⟩,(R u114 Z928 114),Z1596,(R u114 Z2583 114)⟩,⟨⟨Z377,Z3666,Z377,Z377⟩,(R u85 Z1110 85),Z1822,(R (R Z2827 u53 53) u56 56)⟩,⟨⟨Z532,(R (R Z3909 u48 48) u112 112),Z532,Z532⟩,Z1312,(R u120 Z2043 120),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z692,Z4111,Z692,Z692⟩,Z1501,Z2257,Z3227⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3524,(R u65 Z130 65),(R u65 Z130 65)⟩,Z969,Z1640,Z2616⟩,⟨⟨Z462,Z3742,Z462,Z462⟩,(R u85 Z1158 85),Z1866,(R u120 Z2895 120)⟩,⟨⟨Z556,Z3944,Z556,Z556⟩,Z1362,(R u121 Z2106 121),(R u121 Z3029 121)⟩,⟨Z748,Z1529,(R u37 Z2291 37),Z3317⟩⟩,⟨⟨⟨Z176,Z3578,Z176,Z176⟩,Z1014,Z1751,(R u120 (R u114 Z2674 114) 120)⟩,⟨⟨Z488,Z3789,Z488,Z488⟩,Z1213,(R u37 Z1910 37),(R u57 Z2928 57)⟩,⟨⟨Z604,Z3980,Z604,Z604⟩,Z1398,Z2168,(R (R Z3103 u92 92) u128 128)⟩,⟨Z789,Z1550,Z2361,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3446,(R u1 Z42 1),(R u1 Z42 1)⟩,Z894,Z1580,Z2424⟩,⟨⟨(R Z323 u5 5),Z3642,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1080 21),Z1800,(R (R (R Z2776 u50 50) u53 53) u56 56)⟩,⟨⟨Z516,Z3870,Z516,Z516⟩,(R u121 Z1268 121),(R u101 Z1986 101),(R u57 Z2950 57)⟩,⟨⟨Z654,(R (R Z4056 u48 48) u112 112),Z654,Z654⟩,(R u21 Z1461 21),Z2226,(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3501,(R u1 Z92 1),(R u1 Z92 1)⟩,Z941,Z1600,(R u114 Z2589 114)⟩,⟨⟨Z405,Z3690,Z405,Z405⟩,(R u21 Z1130 21),Z1842,(R u120 Z2838 120)⟩,⟨⟨Z541,Z3919,Z541,Z541⟩,Z1331,(R u120 Z2053 120),(R u57 Z3001 57)⟩,⟨⟨Z719,(R (R Z4124 u48 48) u112 112),Z719,Z719⟩,Z1510,Z2264,Z3257⟩⟩,⟨⟨⟨Z150,Z3534,Z150,Z150⟩,Z980,(R (R Z1655 u92 92) u128 128),Z2630⟩,⟨⟨Z469,Z3752,Z469,Z469⟩,(R u85 Z1168 85),Z1870,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z565,(R (R Z3952 u48 48) u112 112),Z565,Z565⟩,Z1366,Z2138,(R u121 Z3039 121)⟩,⟨Z771,Z1536,(R u101 Z2311 101),Z3322⟩⟩,⟨⟨⟨Z181,Z3601,Z181,Z181⟩,(R Z1036 u92 92),(R u114 Z1755 114),(R u120 Z2678 120)⟩,⟨⟨Z495,Z3813,Z495,Z495⟩,Z1219,(R u37 Z1914 37),(R u121 Z2932 121)⟩,⟨⟨(R Z614 u92 92),Z4022,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1402,Z2191,(R u57 Z3111 57)⟩,⟨(R Z801 u48 48),Z1556,Z2373,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3458,(R u65 Z62 65),(R u65 Z62 65)⟩,Z920,Z1585,Z2428⟩,⟨⟨Z335,Z3649,Z335,Z335⟩,(R u21 Z1084 21),Z1810,(R u120 Z2793 120)⟩,⟨⟨Z521,Z3875,Z521,Z521⟩,(R u121 Z1280 121),(R u101 Z1997 101),(R u121 Z2973 121)⟩,⟨⟨Z671,Z4067,Z671,Z671⟩,Z1470,Z2233,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3508,(R u1 Z104 1),(R u1 Z104 1)⟩,Z945,(R u64 Z1615 64),(R u114 Z2593 114)⟩,⟨⟨(R u1 Z420 1),Z3712,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1141 21),Z1849,(R u120 Z2842 120)⟩,⟨⟨Z545,Z3925,Z545,Z545⟩,(R Z1337 u92 92),(R u57 Z2067 57),(R u57 Z3011 57)⟩,⟨⟨Z731,(R (R Z4139 u48 48) u112 112),Z731,Z731⟩,Z1514,(R Z2271 u112 112),(R Z3261 u128 128)⟩⟩,⟨⟨⟨Z159,Z3563,Z159,Z159⟩,(R Z986 u81 81),Z1712,Z2644⟩,⟨⟨Z474,Z3763,Z474,Z474⟩,Z1180,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2917 57)⟩,⟨⟨Z588,Z3963,Z588,Z588⟩,(R Z1389 u92 92),Z2143,(R u64 Z3057 64)⟩,⟨Z776,Z1540,Z2325,Z3327⟩⟩,⟨⟨⟨Z185,Z3609,Z185,Z185⟩,(R Z1040 u92 92),Z1765,Z2683⟩,⟨⟨Z499,Z3830,Z499,Z499⟩,(R u120 Z1224 120),(R u101 Z1936 101),(R u121 Z2936 121)⟩,⟨⟨Z619,Z4033,Z619,Z619⟩,Z1406,Z2195,(R u57 Z3124 57)⟩,⟨Z805,Z1561,(R Z2378 u112 112),Z3412⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
