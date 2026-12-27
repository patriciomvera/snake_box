import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2569932 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1433773) (lf 1513271052884099088) (lf 3408201)) (node (lf 86321394720901) (lf 132503030833297) (lf 7315726405) (lf 3539325)) (node (lf 7896026205551489900678) (lf 105565801365676) (lf 140203907735783) (lf 109961766567966)) (node (lf 1335331) (lf 4899512325) (lf 3227907) (lf 12214689846))) (node (node (lf 4630683653) (lf 15906250925) (lf 186922480205844) (lf 3473749)) (node (lf 7674638247921714299016) (lf 33538661720085) (lf 108203214782563847118798886) (lf 9664225296)) (node (lf 120407194837147) (lf 69823216672815) (lf 13577312604388730732592) (lf 1335363)) (node (lf 88253503491431971867082756) (lf 7896134315035445444742) (lf 3424537) (lf 14362001475))) (node (node (lf 11208302727) (lf 12819243183) (lf 1761433) (lf 3506533)) (node (lf 3556941829) (lf 104465886920854) (lf 62129454243881) (lf 10201096216)) (node (lf 122606352326807) (lf 140200551866551) (lf 811091) (lf 11274715176)) (node (lf 127005338443943) (lf 1679555) (lf 3522857) (lf 13422649416))) (node (node (lf 40134926016521) (lf 62126769446957) (lf 140202833862871) (lf 3506545)) (node (lf 47832447049751) (lf 4228358203) (lf 7584194605) (lf 1278019)) (node (lf 88521357631633) (lf 106115691421873) (lf 892989) (lf 1597492)) (node (lf 89464347826474012186542088) (lf 7449731143) (lf 3359031) (lf 15772467302)))) (node (node (node (lf 1597573) (lf 1925295) (lf 123709085573265) (lf 3539273)) (node (lf 112710479093893) (lf 132504104607889) (lf 1603340847951921220) (lf 3441023)) (node (lf 10330320810210796666888) (lf 35738356244511) (lf 140203907735727) (lf 10604077086)) (node (lf 811043) (lf 1630279) (lf 3350935) (lf 12885450816))) (node (node (lf 11074084997) (lf 12684992653) (lf 12618104422856248672326) (lf 3408215)) (node (lf 1204243) (lf 11363464594523139899412) (lf 108203214782563297027211302) (lf 15033565200)) (node (lf 6936696433977169445004) (lf 96114251527134608856825886) (lf 132507124990128) (lf 14362632278)) (node (lf 30239724216359) (lf 40136939708425) (lf 3195163) (lf 15435874371))) (node (node (lf 11208417415) (lf 16040452263) (lf 123159665246360) (lf 3424615)) (node (lf 17044108140563) (lf 104465886920854) (lf 7047028777) (lf 15033630744)) (node (lf 122608365592719) (lf 140200551833759) (lf 8523800679) (lf 13087604776)) (node (lf 127005875364007) (lf 1925327) (lf 3309867) (lf 15034138710))) (node (node (lf 110510650499207) (lf 62126769446929) (lf 122610245099679) (lf 3506547)) (node (lf 100615985504407) (lf 12819325083) (lf 130307833036972) (lf 15436316774)) (node (lf 123705863954585) (lf 106115624206496) (lf 14093884496544902529086) (lf 15435874356)) (node (lf 92919941079177) (lf 100949364644900102929432590) (lf 3522871) (lf 16108052592)))) (node (node (node (lf 1335443) (lf 4094042157) (lf 132505178579089) (lf 3260747)) (node (lf 87420906365063) (lf 3557187603) (lf 1603340847951675428) (lf 83572547584016)) (node (lf 10330428900450345582600) (lf 69823350956087) (lf 9372026984762365821102) (lf 11274616867)) (node (lf 29140078370853) (lf 47833655336967) (lf 3383707) (lf 15033958464))) (node (node (lf 1105927) (lf 3288719399) (lf 12618104422856248573974) (lf 3539287)) (node (lf 10403111059) (lf 30239992635415) (lf 130857387475110) (lf 10470227992)) (node (lf 846763051944411276) (lf 140200686117051) (lf 132506990543024) (lf 15436374118)) (node (lf 56628540153895) (lf 12101532530700077023240) (lf 3211559) (lf 1925315))) (node (node (lf 1122313) (lf 1450033) (lf 69825364418639) (lf 3309929)) (node (lf 30238650343447) (lf 35737953558569) (lf 893035) (lf 131951596797976)) (node (lf 8191210140627843104910) (lf 1581121) (lf 7986798647) (lf 126455112319016)) (node (lf 8486322024707295297670) (lf 15906513101) (lf 3211569) (lf 131955757547606))) (node (node (lf 110510650499205) (lf 106114751783057) (lf 140202699514015) (lf 3187075)) (node (lf 118209782145171) (lf 4362575931) (lf 62129856897071) (lf 17046929534)) (node (lf 106113677893785) (lf 581699) (lf 17114710238) (lf 17046683700)) (node (lf 792726454291169416) (lf 16040714439) (lf 3375425) (lf 792726454291169416)))) (node (node (node (lf 1409359877) (lf 7315365933) (lf 679955) (lf 3178833)) (node (lf 927837191354310790) (lf 31339638579237) (lf 61029942616103) (lf 10939924496)) (node (lf 720660063086346376) (lf 34638576148511) (lf 13577312605488510992464) (lf 12214255651)) (node (lf 2751766533) (lf 98531217785703672605851654) (lf 3522835) (lf 131954281152576))) (node (node (lf 2617434119) (lf 7449468967) (lf 122609976533143) (lf 3375461)) (node (lf 3556941843) (lf 93696104703966975552176150) (lf 7584161895) (lf 92369177608216)) (node (lf 34636831121435) (lf 106115691307167) (lf 974899) (lf 16107044899)) (node (lf 88858040197222780681601030) (lf 14027399305) (lf 3375401) (lf 17047249022))) (node (node (lf 22541666164741) (lf 62125695688721) (lf 1576312102153994270) (lf 3408241)) (node (lf 47832447000599) (lf 35737953542169) (lf 1941739) (lf 11275567144)) (node (lf 35736342749209) (lf 11806208975238779568160) (lf 8523833403) (lf 139649252048936)) (node (lf 31338833174537) (lf 5436465223) (lf 3424565) (lf 1925344))) (node (node (lf 110512261177481) (lf 97318390276241) (lf 7315726435) (lf 3416479)) (node (lf 118209782145159) (lf 4362575917) (lf 69826438291535) (lf 100066161770526)) (node (lf 123708011454621) (lf 1630403) (lf 140203706269886) (lf 109963377180726)) (node (lf 385069) (lf 16040714383) (lf 3547567) (lf 385069))))) (node (node (node (node (lf 1106053) (lf 1532077) (lf 132505178595529) (lf 3424585)) (node (lf 95118293082253) (lf 106114751733905) (lf 7315726373) (lf 3359103)) (node (lf 1253401) (lf 103916332482716) (lf 132507192058063) (lf 117658348077086)) (node (lf 303139) (lf 565253) (lf 3252619) (lf 15772074038))) (node (node (lf 4630814725) (lf 12684992677) (lf 1761367) (lf 3490133)) (node (lf 7674638256168252850316) (lf 11363464596172608782372) (lf 108202919607636519910162470) (lf 13087408144)) (node (lf 102814874558611) (lf 69823216672799) (lf 132507192107217) (lf 13422362659)) (node (lf 95119098552453) (lf 8486430125394151096454) (lf 3473689) (lf 14362894422))) (node (node (lf 13355786375) (lf 16040468655) (lf 1843401) (lf 3539301)) (node (lf 86321931657349) (lf 12752183462) (lf 57731273269289) (lf 13087473688)) (node (lf 105014032031895) (lf 140200551866527) (lf 811059) (lf 100066832859176)) (node (lf 100616656707719) (lf 1925325) (lf 3195179) (lf 15772221512))) (node (node (lf 40134926082057) (lf 35737416572945) (lf 140202833862863) (lf 3539313)) (node (lf 47832446984199) (lf 94905178124558541550665754) (lf 7584194605) (lf 13423050824)) (node (lf 106113677910173) (lf 869299194305052832) (lf 208915397443644) (lf 13422362676)) (node (lf 89464347826477860678582280) (lf 5302181903) (lf 3408183) (lf 131956831289446)))) (node (node (node (lf 1204359) (lf 1925307) (lf 132505178595473) (lf 3162443)) (node (lf 112711552966797) (lf 8855234388183685070992) (lf 1603340847951921188) (lf 3473791)) (node (lf 10330428900450345598996) (lf 69823350956091) (lf 140203773452495) (lf 15771877406)) (node (lf 1351843) (lf 47834058006599) (lf 3449251) (lf 13087801408))) (node (node (lf 10000375941) (lf 15906349229) (lf 12617996332616565440534) (lf 3424599)) (node (lf 1543675923) (lf 11363464596172608667668) (lf 131407143297191) (lf 126453501706256)) (node (lf 720662262378037388) (lf 96114251522628260181950494) (lf 1085498367919390896) (lf 1835043)) (node (lf 25841275035655) (lf 12101532530700077023300) (lf 3211553) (lf 15436636262))) (node (node (lf 13355901063) (lf 12819226767) (lf 14967070875) (lf 3457383)) (node (lf 30238247673875) (lf 35737953558581) (lf 62129453998121) (lf 126454038577176)) (node (lf 7010483411371519295630) (lf 140200551768223) (lf 8523800663) (lf 109962437656616)) (node (lf 127005875298439) (lf 1794243) (lf 3326251) (lf 126458199326806))) (node (node (lf 92919001325703) (lf 91882494582086001678942224) (lf 140202699612319) (lf 3539315)) (node (lf 100615582834823) (lf 104466222637210) (lf 1957999) (lf 1278059)) (node (lf 106113677910161) (lf 106115489988768) (lf 14093884496544902398014) (lf 876596)) (node (lf 97318121824393) (lf 14027448519) (lf 3391803) (lf 17046683755)))) (node (node (node (lf 1597587) (lf 7315267629) (lf 132505178546321) (lf 3293515)) (node (lf 96217938927759) (lf 3959873587) (lf 1892455) (lf 10470162448)) (node (lf 10805780631) (lf 35738356146207) (lf 9372022478413690945710) (lf 11275624488)) (node (lf 3020234789) (lf 56630687948871) (lf 3227913) (lf 126456722931776))) (node (node (lf 1543577607) (lf 4228259887) (lf 14967038151) (lf 3211615)) (node (lf 1220629) (lf 93694038668630720082395158) (lf 15503769766) (lf 86871619387416)) (node (lf 846764701413179532) (lf 106115691372719) (lf 1007735) (lf 1925155)) (node (lf 56627600613383) (lf 12101532530700077006856) (lf 3227943) (lf 16107044931))) (node (node (lf 22541666164743) (lf 35737416622121) (lf 52232641437727) (lf 3211631)) (node (lf 47830836387863) (lf 35737953558553) (lf 909419) (lf 139648178307096)) (node (lf 8191210140627843072142) (lf 35738356260913) (lf 7986667575) (lf 11275165736)) (node (lf 1384489) (lf 15906480325) (lf 3309875) (lf 139652339056726))) (node (node (lf 92919001325701) (lf 132504104607919) (lf 15101321377) (lf 3219847)) (node (lf 100615985488007) (lf 4094124085) (lf 69826572574799) (lf 10940039198)) (node (lf 123705863938201) (lf 680003) (lf 17114710206) (lf 105565330604086)) (node (lf 92919873962120) (lf 13893165199) (lf 3408193) (lf 92919873962120)))) (node (node (node (lf 2483101701) (lf 90673421238059478307602444) (lf 5839151123) (lf 3375445)) (node (lf 82209907429036952849072136) (lf 29140480991253) (lf 57731273252903) (lf 92368640737296)) (node (lf 155033153003538) (lf 69823216705591) (lf 13577312605488510992432) (lf 12215148598)) (node (lf 29140078338053) (lf 127008023060679) (lf 3211543) (lf 139650862661696))) (node (node (lf 4764917767) (lf 7449600047) (lf 122060220711062) (lf 3391845)) (node (lf 29138736029701) (lf 93696104730989123407757334) (lf 7047274569) (lf 10200973336)) (node (lf 52231030448159) (lf 140200686117039) (lf 1007715) (lf 16107462768)) (node (lf 88859811084653856798556166) (lf 936859236700815496) (lf 3408169) (lf 117661166649416))) (node (node (lf 40133852209157) (lf 35737416605737) (lf 1576329145188204574) (lf 3441009)) (node (lf 47830836371475) (lf 31339638497305) (lf 1958123) (lf 1278004)) (node (lf 35736342700049) (lf 11806208975238779502624) (lf 1007725) (lf 12214255668)) (node (lf 89462576903014139050622984) (lf 6376005711) (lf 3473717) (lf 16107962480))) (node (node (lf 110512261243017) (lf 132503030833321) (lf 7047241765) (lf 3441021)) (node (lf 7895918115861830975622) (lf 4094074925) (lf 69826438291503) (lf 105563719991326)) (node (lf 123708011454617) (lf 1613893) (lf 3162371) (lf 117659958689846)) (node (lf 483375) (lf 1712209) (lf 3227975) (lf 483375))))) (node (node (node (node (lf 1204357) (lf 1925293) (lf 114912858284177) (lf 3457353)) (node (lf 112710479126669) (lf 132504104607913) (lf 7046996005) (lf 3383707)) (node (lf 18143619768329) (lf 1564735) (lf 132507192058031) (lf 15033679902)) (node (lf 319523) (lf 112713432342661) (lf 3293443) (lf 131953610063926))) (node (node (lf 9463472261) (lf 11611185293) (lf 65427317907527) (lf 3539285)) (node (lf 7674638256168252850312) (lf 11363464596172608782356) (lf 108203214755541699262988326) (lf 109960827043856)) (node (lf 981886983952621714) (lf 69823216607263) (lf 132507192107185) (lf 13423108168)) (node (lf 94569074278532) (lf 8486466157489704943750) (lf 3490073) (lf 1835075))) (node (node (lf 11208351879) (lf 12819226791) (lf 1843353) (lf 3359079)) (node (lf 83572884127876) (lf 12752183446) (lf 7584161865) (lf 109961363914776)) (node (lf 122606218076311) (lf 105015642808479) (lf 679987) (lf 105564391079976)) (node (lf 127005875314855) (lf 1695939) (lf 3244331) (lf 131954818023496))) (node (node (lf 79791760605864921497911300) (lf 62126769446953) (lf 123710025097375) (lf 3359091)) (node (lf 84022336846697872777953286) (lf 12819341499) (lf 892973) (lf 14362574934)) (node (lf 123705863954589) (lf 106115624304816) (lf 2089087) (lf 14362001460)) (node (lf 89464347826477860678565896) (lf 7449862223) (lf 3424567) (lf 139653412798566)))) (node (node (node (lf 1335431) (lf 1053944579064430754) (lf 132505178579145) (lf 3195211)) (node (lf 1171471) (lf 3691421747) (lf 1603338648525766692) (lf 3506559)) (node (lf 10330428896601853558792) (lf 35738356211759) (lf 140203773452463) (lf 131951999451166)) (node (lf 1368227) (lf 56630151028807) (lf 3514795) (lf 109964048269376))) (node (node (lf 11074183301) (lf 15906218125) (lf 12618104422856248672278) (lf 3473751)) (node (lf 82814444134824463330082835) (lf 1499191) (lf 15973802182) (lf 15771762704)) (node (lf 846764701413228692) (lf 106115691405495) (lf 1085498367919390896) (lf 1835171)) (node (lf 56628003282983) (lf 99135754491495030974873608) (lf 3277089) (lf 1925187))) (node (node (lf 13356032135) (lf 16040583343) (lf 14899962010) (lf 3506535)) (node (lf 47830433718291) (lf 31339772813353) (lf 13282160193960348811304) (lf 10201423896)) (node (lf 8191075032088930599054) (lf 9371810785588751548590) (lf 8523800631) (lf 117659019165736)) (node (lf 6715398561535624495238) (lf 1925339) (lf 3457325) (lf 14362173526))) (node (node (lf 110512261111943) (lf 106114751783081) (lf 122609976598687) (lf 3252619)) (node (lf 118209782161559) (lf 1548349) (lf 69826572574823) (lf 1925276)) (node (lf 123705863954577) (lf 1597507) (lf 115457101795695841518534718) (lf 1925172)) (node (lf 792726454291169416) (lf 16040730831) (lf 3277119) (lf 17047576702)))) (node (node (node (lf 873787397950718084) (lf 4094009381) (lf 132506252353681) (lf 3342667)) (node (lf 113810124972175) (lf 3691405331) (lf 57731273482279) (lf 86871082516496)) (node (lf 10268893321) (lf 69823350956079) (lf 1974385) (lf 426019)) (node (lf 29139809902597) (lf 47834057990151) (lf 3178765) (lf 12885778496))) (node (node (lf 2617319431) (lf 7449485359) (lf 14967038103) (lf 3318163)) (node (lf 29138736029715) (lf 93696104730989123407855654) (lf 130857387475110) (lf 10200834072)) (node (lf 1302559) (lf 106115691372703) (lf 974947) (lf 1335403)) (node (lf 56628540203047) (lf 14027399367) (lf 3309863) (lf 16107724912))) (node (node (lf 40133852209159) (lf 62125695688745) (lf 69825364418591) (lf 3285391)) (node (lf 30238247673863) (lf 31339772715033) (lf 876643) (lf 10604478494)) (node (lf 1318945) (lf 96716463925156082222497824) (lf 1040507) (lf 15771959336)) (node (lf 26940786663461) (lf 15906480269) (lf 3375413) (lf 15436873830))) (node (node (lf 110512261111941) (lf 132503030849681) (lf 123709957996704) (lf 3375485)) (node (lf 118208171532423) (lf 35738221977645) (lf 69826572574767) (lf 92369580261406)) (node (lf 106113677893777) (lf 811075) (lf 17114579134) (lf 12214362166)) (node (lf 96768366002312) (lf 16040845519) (lf 3440961) (lf 96768366002312)))) (node (node (node (lf 4630585349) (lf 11879686309) (lf 679957) (lf 3391829)) (node (lf 6493974569610265067656) (lf 33538930286629) (lf 61029808365607) (lf 9664102416)) (node (lf 87421711769747) (lf 69823216705567) (lf 111225344864161882050265136) (lf 12885426211)) (node (lf 3557138469) (lf 127007083520135) (lf 3375385) (lf 13422362691))) (node (node (lf 4765048839) (lf 91277957943850287122137102) (lf 1843415) (lf 3424613)) (node (lf 1677893637) (lf 93696104730988573316399126) (lf 7047274537) (lf 100065759117336)) (node (lf 88521357615255) (lf 140200686117023) (lf 1007699) (lf 17046683683)) (node (lf 88859811120685952352403462) (lf 181426532761666) (lf 3457321) (lf 15034024008))) (node (node (lf 22541666230281) (lf 62125695672361) (lf 140202833862875) (lf 3457393)) (node (lf 47832446984211) (lf 35737953443865) (lf 1941613) (lf 12215091254)) (node (lf 1297071879269629968) (lf 11806208975238511067168) (lf 8255283261) (lf 12885426228)) (node (lf 89464347826477860678582308) (lf 7449747535) (lf 3506485) (lf 17047486590))) (node (node (lf 7379382255801213173892) (lf 106114751766673) (lf 7315677221) (lf 3473789)) (node (lf 7896026205551489900690) (lf 106115557187741) (lf 61029808201775) (lf 10603749406)) (node (lf 123708011454609) (lf 598085) (lf 3187075) (lf 15033876534)) (node (lf 876603) (lf 62127843434569) (lf 3342663) (lf 876603))))) (node (node (node (node (lf 1335429) (lf 1532079) (lf 132506252353743) (lf 3490121)) (node (lf 95118293049477) (lf 132503030800529) (lf 7315431461) (lf 3408255)) (node (lf 31337759301641) (lf 35738356244535) (lf 140203907735759) (lf 126454441230366)) (node (lf 417827) (lf 109964384813188) (lf 3326211) (lf 139650191573046))) (node (node (lf 10000343173) (lf 15906218149) (lf 52232641372183) (lf 3359063)) (node (lf 7674638256168252833928) (lf 11363446580124630417428) (lf 108203214782563847118569510) (lf 117657408552976)) (node (lf 88521223348365) (lf 96111964126363120197550110) (lf 132507124990160) (lf 14362001443)) (node (lf 1368103) (lf 1646665) (lf 3522841) (lf 1835203))) (node (node (lf 13355835527) (lf 11745419407) (lf 1646745) (lf 3408231)) (node (lf 1237015) (lf 12282282134) (lf 7584161833) (lf 117657945423896)) (node (lf 122606218043535) (lf 140200551833775) (lf 13651140118577370775602) (lf 11274838056)) (node (lf 127004935774343) (lf 1794255) (lf 3260715) (lf 139651399532616))) (node (node (lf 92918464454791) (lf 62125695639569) (lf 140202833862815) (lf 3391859)) (node (lf 100615582834835) (lf 12685107355) (lf 132507057627309) (lf 1835164)) (node (lf 106113677910169) (lf 106115624304800) (lf 14093884496544902529118) (lf 1835060)) (node (lf 97318121824421) (lf 7449731087) (lf 3506487) (lf 16107044971)))) (node (node (node (lf 1597575) (lf 1417261) (lf 132506252353741) (lf 3244363)) (node (lf 43433863667727) (lf 3959857203) (lf 1603340847549022244) (lf 3539327)) (node (lf 10330428900450345598984) (lf 35738356211743) (lf 8855513644349823500462) (lf 139648580960286)) (node (lf 1351717) (lf 56630687899719) (lf 3547567) (lf 117660629778496))) (node (node (lf 13221666949) (lf 1433647) (lf 12618104419007622332438) (lf 3490135)) (node (lf 10134659219) (lf 34638307680295) (lf 15973802150) (lf 139647641436176)) (node (lf 846764701413228684) (lf 106115691405471) (lf 132507124760752) (lf 15435874339)) (node (lf 30239321546759) (lf 12101532526851584983048) (lf 3309861) (lf 1597547))) (node (node (lf 7305658333200028598407) (lf 16040452239) (lf 1826911) (lf 3539303)) (node (lf 17044108140551) (lf 31339772813337) (lf 1925227) (lf 15771828248)) (node (lf 8191210140627843104918) (lf 9371810785588751483038) (lf 7986798679) (lf 15033761832)) (node (lf 8486285992611741450374) (lf 1053962173398220994) (lf 3440943) (lf 15772336214))) (node (node (lf 92918464454789) (lf 132503030849705) (lf 140202699579551) (lf 3449251)) (node (lf 100615985488019) (lf 35738222026805) (lf 62129856897103) (lf 16107405424)) (node (lf 123708011454623) (lf 565315) (lf 140203773386943) (lf 16107044916)) (node (lf 96768366002340) (lf 14966972615) (lf 3350935) (lf 139654083887216)))) (node (node (node (lf 1089541) (lf 7315234853) (lf 712787) (lf 3359055)) (node (lf 927837190414786694) (lf 92484965266054652776169490) (lf 61029942616135) (lf 9663963152)) (node (lf 10805780617) (lf 69823350956063) (lf 62129856946257) (lf 1335348)) (node (lf 3557105701) (lf 56630687883271) (lf 3522833) (lf 15772155968))) (node (node (lf 4764803079) (lf 4228243495) (lf 14430036119) (lf 3514795)) (node (lf 1677893651) (lf 93696104730989123407855638) (lf 130857387475110) (lf 10939990040)) (node (lf 18144022454295) (lf 140200686117047) (lf 974931) (lf 1925283)) (node (lf 56628540137479) (lf 13490512009) (lf 3326247) (lf 17046683715))) (node (node (lf 40134925950983) (lf 62126769446959) (lf 69825364353055) (lf 3375473)) (node (lf 47830433718279) (lf 35737953542185) (lf 1007723) (lf 1277987)) (node (lf 18144022437905) (lf 11806208975238779568176) (lf 1007675) (lf 131952670539816)) (node (lf 22542605918217) (lf 1062963875027648652) (lf 3391797) (lf 1835115))) (node (node (lf 92919001391241) (lf 106114751766697) (lf 843875) (lf 3391869)) (node (lf 118209782210711) (lf 4362575925) (lf 62129856700463) (lf 10603626526)) (node (lf 123705863938193) (lf 1614019) (lf 140203706269886) (lf 13087719478)) (node (lf 96768365985928) (lf 14966972559) (lf 3522881) (lf 96768365985928)))) (node (node (node (lf 2483200005) (lf 12685025453) (lf 565269) (lf 3424597)) (node (lf 7674566190327676371080) (lf 31339638464533) (lf 108203214782563847118798918) (lf 100065222246416)) (node (lf 102815008792731) (lf 34638307647519) (lf 13577312605488242360368) (lf 12886237248)) (node (lf 3557072901) (lf 127008023044231) (lf 3408153) (lf 13423370312))) (node (node (lf 9597689991) (lf 11879702695) (lf 1761481) (lf 3457381)) (node (lf 3556974613) (lf 105015642742935) (lf 62129454243913) (lf 105563317338136)) (node (lf 105014166282391) (lf 105015911309471) (lf 1007667) (lf 17046986878)) (node (lf 100617059377319) (lf 1695949) (lf 3506473) (lf 126457259802696))) (node (node (lf 40133852274697) (lf 35737416605713) (lf 123710025195679) (lf 3482023)) (node (lf 47830836371463) (lf 1531963) (lf 925805) (lf 12886179904)) (node (lf 88521357631641) (lf 11806208974138999439392) (lf 1007677) (lf 548916)) (node (lf 89464347790445215167578120) (lf 6375989319) (lf 3522869) (lf 15435915366))) (node (node (lf 147335631970308) (lf 132504104607917) (lf 6644342821) (lf 3506557)) (node (lf 7896026202252887867526) (lf 106115557073053) (lf 110620845065368920025317422) (lf 13087522846)) (node (lf 8264866511433774596240) (lf 4899512325) (lf 3195139) (lf 126456051843126)) (node (lf 10994736881380318609442) (lf 62127843385361) (lf 3375433) (lf 10994736881380318609442))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8c3f8c5550ad5 0x105c21647f38a9a 0x88c11281288feb 0xcc419d820c8253) (w 0x1fde33c863a844b 0x10ae21885370855 0xa34218c0bf0549 0x1fee34286268ff3)) (q (w 0x1a142f047fd8bfe 0xadc400c59d0fff 0x2fc401c28d0216 0x201e33c8676900b) (w 0x42a404c24f012d 0x13b42b4480b81b2 0x203e3fd859c901b 0x179c2b5853f056d))) (q (q (w 0x18bc2c5858d0d12 0x117c1e7458b8c56 0x1514216458d88ca 0xa3415b48118a72) (w 0x1a14341481381c2 0x10ba40bc675102b 0x206620b855301c2 0x38422a858b0859)) (q (w 0x196240dc54d082e 0xce4106481d900e 0x11dc24f481f865e 0x111c22287bc9043) (w 0x1b1422186c89047 0x1a1430d48259046 0x19e42f948278c4e 0x20ae339860c9053)))) (q (q (q (w 0x20b60bd81670e09 0x151a413c8270841 0x832332c5910cca 0x19bc2ec482f8696) (w 0x20c619e85748bb3 0x197c316483388de 0x1ffc2ea48358c96 0x20e61a482c0906f)) (q (w 0xb1241dc5410919 0x19e430e483d8692 0x21060e284b2907f 0x1dca421c8290bad) (w 0x187a422c79b107a 0x14f42b3461f8cde 0x15aa424c429108f 0x71c027484b8622))) (q (q (w 0x213634285f0809f 0x3922d4c6730b51 0x1ffc2f840e58b36 0x52e0af814a8b37) (w 0x213e2fa85d90555 0x9dc106435586aa 0x17862f082b490a3 0x1914429c6850cad)) (q (w 0x172431a861290ab 0x212242bc1ff077a 0x172a1f1c3e307ce 0x54a1f3c1ff0b12) (w 0x150c24645cb867a 0x216610e820c9093 0x177242dc6790bad 0x217e311885d8c6e))))) (q (q (q (q (w 0xb2c430c421054e 0x197c3104863851a 0x123421088658c7e 0x21a61a0820c90cf) (w 0x188a426c84d0d05 0xa140fb486b8c6e 0x5cc0b8879090db 0x5cc0af870490df)) (q (w 0x21c6342864482bf 0x21d625288738c72 0x7fa43bc5450841 0x214c34145c98b92) (w 0x7d2429c5690d07 0x4840a64879838e 0x21f6142836890f7 0x172e0b784670b95))) (q (q (w 0x1bce37986ff0029 0x1bfe0fb82270a51 0x3ae07580e70029 0x1e1a43fc28503e9) (w 0xd62075c7b901d6 0x176433d459b8b36 0x2206337867a8bb3 0xad2441c6590a41)) (q (w 0x20a433b48858622 0x20a633c85ba8cef 0x20ac32948878bae 0x18aa27fc4ff077a) (w 0x222634486538cde 0x19bc301488b8852 0x1a2433785e4911b 0x223e03086908bcb)))) (q (q (q (w 0x1714448c66d0b01 0x224430748938002 0xa8a448c3bd0002 0x19e43004895851a) (w 0xa3415a48978c3a 0x123244dc2cb1133 0xba41a6489d832e 0x161a1a6c153029a)) (q (w 0x150424445878b12 0x18be31b862e8b13 0x65c0ee489f8bce 0x65c264848c9143) (w 0x229619683669147 0x10a2453c37d0f19 0x137c3c248a98aa6 0x22a620b88a89157))) (q (q (w 0x22b6152884306b1 0x22be29782210a4d 0x204a219c4330ae1 0x22bc27448138aa6) (w 0x19dc2b148b18a4e 0x22ce44f82b88cef 0x22d606c828d0856 0x16fc45bc6370c0d)) (q (w 0x169e2c785a69173 0xdac1b482ff103d 0x160400048bb82c6 0x16442f045818b06) (w 0x16461be87c68b07 0x18722f0c197054d 0xfec29348299052 0x14bc1e884e88a4f)))))) (q (q (q (q (q (w 0x13241d743d18a52 0x22fe08f814e917b 0x22f2460c4df0f89 0xdf43b148bd80c6) (w 0x23161be87789187 0x1702463c37d0e95 0x23260f185c18b1e 0x8322f4c58f0bd1)) (q (w 0xa3415348cb8382 0x177a466c0bf059e 0x224c0ff458f8b1e 0x41608283ae9127) (w 0xad22e2c5c503fd 0x14ec24442b58a86 0x234603183ae919f 0x1972307c60f0779))) (q (q (w 0x13141d5465d8cbe 0x48422648d386fa 0x175c33c859e889b 0x23563fb86008baf) (w 0x235e16c82d30eb5 0x235c3b982cf0eb9 0x236e05f82a691b3 0x153406883231009)) (q (w 0x181632f860491bb 0x2fc36d48df8b46 0x225e44b842091c3 0x1a6a471c5f506b9) (w 0x15aa472c06300be 0x20fc2cf48e78a7e 0x2475c42111d3 0x17522bdc57d0af6)))) (q (q (q (w 0x197c2de457d8ff6 0x10ba476c5a30b7b 0x36440588ef901e 0x10ba478c4170aa6) (w 0x36414688f39166 0xcdc2b948f58aa6 0x23e62c788da91ef 0x1dc247dc2cf0ee1)) (q (w 0x19bc2d048fd85b6 0x42c47fc5f50b43 0x154c18782ba9203 0xaec29c82b29207) (w 0xaee06986f88567 0x22d2482c5d7054d 0x151421748b58aa6 0x242626f8562920f))) (q (q (w 0x782485c0c70589 0x28a486c1970992 0x2174152490f8106 0x237c087485d8b4a) (w 0x244e14080a29223 0x18c45e88b91219 0x15e61a185789173 0x124248ac6850bfd)) (q (w 0x206a48bc6370c82 0x154c479481b8646 0x138c17d856291e7 0x246e32984289233) (w 0x20ae1de882b0c65 0xd7a48ec247012d 0x227c217491f84c6 0xaf62a982bd1243))))) (q (q (q (q (w 0x1f72491c1970e99 0xfbc1d04925888a 0xde421984470ae2 0x23d2493c04d124a) (w 0x20dc15248f5882e 0x118623085709253 0x22bc1aa82650fb5 0xb6c0cb82f702b2)) (q (w 0x1d3c3c88705041a 0x71419b83490682 0x1f641228305031a 0x1df416788b486ab) (w 0x1f243b380bf06aa 0xe9c1da8443104a 0x15c422783ef0742 0xe240d384330ae6))) (q (q (w 0xd56255804d06f2 0xe2421e88f50fa5 0x1b4c3ee87870ee2 0x12ac4938355034e) (w 0xd54369878711f6 0x22e21dac4ab124e 0x23f422187c706fa 0xed40e287590ee2)) (q (w 0x249c1aa86d30fba 0xd562558389034e 0x18e21afc90106bd 0xc5c2b543b58d0a) (w 0x3a4162443388aa 0x22d62a1848a915f 0x177c31e88b9854e 0x1a0433d85f90cde)))) (q (q (q (w 0x150c20f82a68bbf 0x175431c848b0922 0x23d626f84c7032e 0xaf619180e10579) (w 0x78a47dc2470131 0x240626588fd80c6 0x249e16a82db0eb5 0x15b2429c8530a35)) (q (w 0x127a2b6c49f0a76 0x892495c42f0a82 0x24b61b3836b04fa 0x159a497c0930149) (w 0x1a0c28f493189da 0x19bc34449338ace 0x1400180fa926b 0x24e6161875a926f))) (q (q (w 0xd9c121821f0515 0x18041d9428b86d2 0x2206440863c9277 0x24fe248893d8ac6) (w 0x25061b481790605 0x10824a1c43d0ec9 0x1a9241dc37d1076 0x19324a2c06300ba)) (q (w 0xbfc10649478c6e 0x1db436d894985fa 0x119c2ba494b831a 0x252e16d894a929b) (w 0x81c11f82451281 0x1fc24a0c94b0402 0x1fd4315866f0d12 0x1dc406984550a96))))))) (q (q (q (q (q (q (w 0xc1419a83370dee 0x252e0bc86da8c57 0xb6c4a0862b06ce 0x253e45384209283) (w 0x10ba422c8450df5 0x181a4a8c4a7106a 0x34c4224607928e 0x5e41b54845818e)) (q (w 0x254e33c8646928f 0x2556025804d058d 0x215a4abc8d5075d 0x250a4acc4f909f6) (w 0x250a315c9390c56 0x18ac16d89271282 0x18ae16a82db124e 0x196a493c7fd075d))) (q (q (w 0x192428d89418cde 0xb6c315875c92b7 0xc6c19088568c57 0x159c1ed84e312bb) (w 0x1a2428f851b0ad2 0x1924342866f0cae 0x15540d884a70c8a 0x1282271c4ed0a92)) (q (w 0x13b426f895b92b6 0x11543f9495f88ee 0x258622286be8fe7 0x191c1d781d90949) (w 0x228c31d86790c02 0x153c35d847706fa 0x209436384c3071e 0x25220ecc445087a)))) (q (q (q (w 0x228e1b4836b0666 0x9cc10689491149 0x18f2452c8a304fe 0x2194244463d8cde) (w 0x24d649a864892c7 0x1bda499c5551265 0x16363b0876d0b1a 0xd9c1b5827f103d)) (q (w 0x192e32f864a92cb 0x108230ec9530c39 0x254e1d384171186 0x1b2a0ecc62b03b1) (w 0x18ac0ec8967888a 0x13ac1c484b683b3 0xeb44b4c1a7096f 0x1841ff81df0a3a))) (q (q (w 0xdf426f893e875b 0x137c48b86228a3b 0x69c06382c68c47 0x1a0e3418520922f) (w 0x180a49fc65f0c7d 0xecc29086039282 0xda24a0c06107fe 0x9f440f496b847e)) (q (w 0x242a4b6c36706d6 0xba4106490b860a 0x25be0bc86b085d3 0x9f41b3824105d1) (w 0x2cc0bc88a3025a 0xeb421086b10d22 0x16ec30086590c42 0x18ec31f86790cbe))))) (q (q (q (q (w 0x1b3c35b84df0922 0xba61be84c9032e 0xcb4199827f0419 0x12ca1d6c36706d6) (w 0xeb231dc1a70712 0x105c17486d112de 0x1adc21e88250d8e 0x1aec16686bd0d9e)) (q (w 0xd840e482c285d3 0x1ac40bc88a31292 0xb3435e86cf0d6e 0x111435f82e90d76) (w 0x8320ecc62b03b2 0x47c17542e9865a 0x18fe44487f4823f 0x1f124b8c3370585))) (q (q (w 0x189a4b9c7d1071e 0x10bc24683b5876a 0x189e23b838f06fa 0x1fca42cc24110b1) (w 0x154c07084550c7e 0x1fce02184b28c7f 0x24bac3ff0765 0x1841d945878b0e)) (q (w 0xbb4182836692ef 0xccc4b582c292f3 0x25ee0e582c692d7 0x54a4bec38f094d) (w 0x24405240938126 0x142428081ce92ff 0x21a24c0c5730586 0x9241614347868e)))) (q (q (q (w 0x147c30183b090d3 0x12824c1c3ff09da 0x17e42fb498588ee 0x261e11f82c08bef) (w 0x12924c4c3ff0a41 0x10b24c5c38f08ee 0x155422a84331112 0x153c4c5498d8a96)) (q (w 0x1a4413386d09317 0x40400580fc931f 0x5bc40f83688017 0x191448a83ae81fb) (w 0x1082080c98b06fa 0xea421046238c46 0x191633786488753 0xc0a324c3ff0d21))) (q (q (w 0xda2181c201040e 0x10a2337c333130e 0x115448d4915871e 0xb74315491b8d12) (w 0x1afa315c4450d76 0x18ac16d82d712de 0x228c3584987888a 0x76412886cf130e)) (q (w 0xb5c35f82cd0d7a 0x766315844505b6 0xb6c315c4450d6d 0x10ca0ecc1d90e2e) (w 0x20bc2ba44338aaa 0x15d22bcc5010af2 0x1fc2417c20d0686 0xfe4404498788aa)))))) (q (q (q (q (q (w 0x23ee02288fa9013 0x144a48ec0451239 0xde41d2451389b6 0x143e26d850e874b) (w 0xe821d1c3790745 0xddc1c343a186f2 0x7360c681cc86ef 0x73a0e8c18d03a1)) (q (w 0x136c28841cf831a 0x13a626c84e8870f 0x21620d2c18b0349 0x6140dc45118316) (w 0x6f60c281bc8373 0xa5a0ddc1850375 0xdc41cc4297830e 0x6860c181a08733))) (q (q (w 0x21e23fcc2cf0ff1 0x1cfc075485980da 0x21e625d898a81d7 0x212a4c5c5491019) (w 0x1534442484b8a9a 0x240e0708902910b 0x261a219c54b0865 0x15342c549878a96)) (q (w 0x1bfe13d86fe8b17 0x211246ec2cf11b9 0x5ac4b6484581b2 0x257e25c895e82d7) (w 0xf8a402c2cf1009 0x153c4a843e388a2 0x15b62a4856c92a3 0x14724a0c2671281)))) (q (q (q (w 0x134c4ac451d898a 0x25b625f898292b3 0x138a313c54f0c4d 0x161400044e38982) (w 0x62bf80008b0b 0x7fa056c5990159 0x171c0ff457f8b86 0x86e2e6821a83ff)) (q (w 0xa5a11ec5cf0479 0x17ac17142978ba6 0x166630583bc85c7 0xef22e1c60d0779) (w 0x184c1de45c78c22 0xef630a83bc8b9b 0x151a1f4c61707d1 0x19ac2a345cf8cce))) (q (q (w 0x151e33485468ba7 0xb8a1f4c68507d1 0x19e42e742e38cf2 0x86e32f821a8b9f) (w 0x165a2d2c6370b49 0x17e405645978bf2 0x16663388598815b 0x15fa000c6730001)) (q (w 0x19cc2e1457f8ce6 0x164e33685928b87 0x17ea2d9c66d0b65 0x19540ff45eb8cda) (w 0x171e32a85c683ff 0x17322c2c6350b09 0x17bc2db45cd8c6a 0x17be3d880148b6f))))) (q (q (q (q (w 0x521e2c3c50029 0xdb400a45f98f5e 0xde61bc801486db 0x521e0c3c10029) (w 0x1d2400a43cb8796 0x182e3cf80148bf7 0x52306c78b0029 0x1ed400a46118f72)) (q (w 0x18563d180148c27 0x5230bc7770029 0x1b0c00a46358f56 0x19563d380148c6f) (w 0x5232fc7610029 0x4c1e740158d46 0x2600483ce8027 0x17ba007c00f079d))) (q (q (w 0x1cd42fc43cf8e6e 0xdb6390836c8bdf 0x182a2fcc7130bf5 0x1c7c30645fb8e4a) (w 0x183639f86108c17 0x1852308c73b0c25 0x1c6c30b46138e52 0x185e39886348c2b)) (q (w 0x195231ac6b70c6d 0x1c5c32f46378e5a 0x5634c80148cab 0xf8a32fc54912bd) (w 0x132c4a043e38a96 0x189e25d86268ccf 0x1242334c1971171 0x2124151466b832e)))) (q (q (q (w 0xa3c449466d832e 0xa940ca86718522 0x1fdc33646738556 0x1fdc245466d90b6) (w 0x18f445a82a28cf3 0x158c340867b0b1e 0x1a160cb84c709be 0x1a6618780e1056d)) (q (w 0x1a3c351c5e9056d 0x7cc10e81a48d87 0xb120e3c1c710b2 0x137c4c4471f868e) (w 0x84c42b472184d2 0x1da239bc48b09a2 0x173239fc763071e 0x13b43b4474988a6))) (q (q (w 0x24a440947618ede 0x1dde18782cb051a 0x12ba3c5c58b0fe9 0x24fc245479f838a) (w 0x1a14151853b0bb6 0x1e8e26f8197098e 0xd9c138827d05d1 0x14fc3d142e986d6)) (q (w 0x106444846858d0a 0x20fc43b82a48833 0x6cc44947a390b6 0x9c410647a7835a) (w 0x32c2c0427d84fa 0x1ebe0d889848f57 0x1ec6275844f0ae1 0xada3dac5a70cc5)))))))) (q (q (q (q (q (q (q (w 0xcd416247b9852a 0x1e1c19e86f89093 0xcd419b870e90b3 0x324085485990b2) (w 0x13ac28f4877816e 0x180e30183b29123 0x22d6031837d0765 0x29a45cc1af0571)) (q (w 0x25fa038c08100e2 0x13b424f494180d2 0xc742b5495f88ee 0x60c0c4848a92ff) (w 0x1eae06a87aa9307 0xada07cc0f90c19 0x1554484498981a2 0xca40ff85ec9323))) (q (q (w 0x8d42b4432985c2 0x8424849938466 0x16662cc8618932b 0x186611982310565) (w 0x26124cbc03b0949 0x127a4ccc2350462 0xe44cb499b87ca 0x2676280852e932f)) (q (w 0x26524cfc4770911 0xcdc1b249958332 0x268e03183b09343 0x26962ad847d0cc9) (w 0x792467c8cf0ac5 0x7924d3c19900b2 0x26ae08889a991da 0x26b626884d50911)))) (q (q (q (w 0x17224d7c5590ad1 0x184a4d8c25304b6 0x1f3c0098009001e 0xcae2f6832a9367) (w 0x26d62d085f506b1 0x1eba47fc8ff0221 0x8942ba49b78aa2 0x26ee1c083ae9373)) (q (w 0x12224dec1b103c1 0xf8425248819102 0x154423b84bd0f5e 0x14042b847af8362) (w 0x270647f835c937f 0x15d24e1c5e90c9d 0x19dc1ac49c58696 0x43c40082b28cef))) (q (q (w 0x160e2c185b89003 0x1fc24e3c54d0ad1 0x3dc41e49c9902a 0x78c476810e9397) (w 0x9fc139820c91db 0x273e0ba836a939b 0x274606383890875 0x274e2f887ff056d)) (q (w 0x12cc25682490399 0x16862d088e2839b 0x193a471c8150ad1 0x15542b349d58b4e) (w 0x8341a1857293af 0x22c24ecc28104ea 0xd2c2b949db8a0e 0x24404e49dd8a12))))) (q (q (q (q (w 0x27664ec852e93bf 0x266a4f0c0d10e05 0x6dc15c499b871a 0xf741ec849e93c7) (w 0x69c12881f493cb 0x167c08549e780a2 0x34418782b293d3 0x12b41aa84ae93d7)) (q (w 0xbdc2b149ed8aca 0xfbc21c83a093df 0x140447b44398096 0x27ce06382c093e3) (w 0x53c0a6824b012d 0x17c2125c3c708be 0xe921adc35b1392 0x155442943c787de))) (q (q (w 0x14621f7c4ed09be 0x1c82429c62d0cba 0x15a2301c3ff0c06 0x25b24e4c62f0d1a) (w 0x1043f949f5871e 0x92425581ce8fe7 0xe3424f44ab809a 0x3843fa49f789de)) (q (w 0x27ee3fd87f493f3 0x1fdc210829f0919 0x152c3f849fd907e 0x2806222874e93ff) (w 0x17e2434c24d10d1 0x1fd2501c0ef01e6 0xb643a04a058a9e 0x28261fa850e940f)))) (q (q (q (w 0x73a0e4c1c912e1 0x9f445d4a0b8092 0xf8c1f44a0d85fa 0x20543fd84f30716) (w 0xfa641a849e87c7 0x15244984a0f8856 0x5d413e836a9263 0x284641a84a484fb)) (q (w 0x25220b5ca0d02d5 0xcf41b385770486 0x1d12506c8bb02c6 0xdf44334a07940e) (w 0x285623b84bb1427 0x19d250bc05f12e9 0x21c44954a1991c6 0x5e436c492b8ff6))) (q (q (w 0x17fc1d84a1b8e9e 0xecc4468688943b 0x17c1ff84c50fe2 0x9f4452869b0eae) (w 0xdf436c817905fe 0xcdc3ac83050e9e 0xccc3aa832d041a 0x1ae43a082cf0e86)) (q (w 0x1d2a50fc7131402 0x287e3a78a1f0886 0x1d32510c9350ad1 0x1bd422a8a23887a) (w 0x1d0c19b8759066a 0x280435c8741059e 0x108250fca1f0e9e 0x152c511496392c6)))))) (q (q (q (q (q (w 0x1d0c19b8759143e 0x280435c874f059e 0xa744674a1f8e82 0x21ac49f867f0922) (w 0x41c217429d8c42 0x20240a84107875e 0x115417384ad0dea 0xa240e78389089e)) (q (w 0x25ac21787f5139a 0x286c3fd836706d2 0x10843ac861b0a96 0x31c024837d1302) (w 0x1c4c3aa82c50586 0x110c3a58a1f017e 0x1d0c21e874d082e 0x1ae43a0874f059e))) (q (q (w 0xa7421041519402 0x2fc1be84df098a 0x1d3420b84430e96 0x1ae43a0874f087a) (w 0x5460a887571402 0x18843fd8605020d 0x41e20b84210c36 0x280435c8151140d)) (q (w 0x11dc25c848a82a3 0x5040a2812a853b 0xb9e06c842e828b 0x1082404c2f70d09) (w 0x217c152496b817e 0x280628485769303 0x15da503c41508e9 0x15da50fc50708c6)))) (q (q (q (w 0x11c42bb4a2388ce 0x1a8c31844718a0e 0x28962c786428d47 0x289e217880f0215) (w 0x28a633285d50549 0x344515c2cf056d 0x274c1ac4a2d851a 0x28c62aa884a945f)) (q (w 0x2422519c605075d 0xa342e74a3585ee 0x28b61918a2c946f 0x25aa51cc2f70ff1) (w 0x1d7c4b5c36f06e6 0x24c251dc629107e 0xb2c1524a3d8aaa 0x5641ac4a3f851a))) (q (q (w 0xdcc475810a9483 0x9141b448eb86de 0x26042104a4383de 0x291618882b69303) (w 0xb9a2fac88d0be9 0x1e8436085531476 0xdcc1b8843d088a 0xbdc15147758eea)) (q (w 0x104404280a69477 0x1dd63ba87a4810b 0x11d2523c1c503e5 0x173a524c44f07f6) (w 0x11143d24a4b8536 0x293e0e282c6949b 0x202a528c07503e5 0x101c4ed480b817e))))) (q (q (q (q (w 0x204415c49db877e 0xe7c048804e94a7 0x2461218386809f 0x7d21c3c26d10a1) (w 0xeba1cfc1c104de 0x214643c838f03ae 0x42225ac5010969 0x8e40dc4a5580a2)) (q (w 0x27da52bc49f094a 0x3042c349f7897e 0x4c31a4a598172 0x296e3678009001e) (w 0x3642a98811056d 0x7b252ec7fb0ffe 0xa9252fc02d004e 0x9e40f846718ce2))) (q (q (w 0x143a0f8c06f0346 0x28ea530c24f07f2 0x1fd251dc183030e 0x384531c5e70c5e) (w 0x2422532c5531026 0x11143954a678d02 0x189e20b862694d3 0x27024dac9b50215)) (q (w 0x270616e805d04c6 0x28605281270141 0x3ea093c37d0919 0x10b2058c1c30162) (w 0x1740884847908e 0x59e0b3836694d7 0x15a2027c067009d 0x18a41734a6d8bca)))) (q (q (q (w 0x19e42dd4a6f8b9e 0x260e26f89828cf3 0x21f234bc05d0d2d 0xfc41d0487d866e) (w 0xb6451d4a71895e 0x14044f64a3b8e2a 0xaa42ae848e94e7 0x18842c78665127e)) (q (w 0x61c21086250c36 0x61e38a81890306 0xdf439184430e55 0x1c5405f8417030e) (w 0x1ad20c3ca690d6a 0x44c0ba81df0d2e 0x25241b2836704a2 0x260c32185c10dae))) (q (q (w 0xb0c0e28711098e 0x1ccc0c08185058a 0x1c6419b81c90306 0x1cbc2a5873d0aa6) (w 0x1ce2089c1870a9e 0x154c38c811313e2 0x152c39e854f0e5e 0x111c35a4113830e)) (q (w 0x1a04391858f1476 0x60c17b89090a3a 0x44c38e85330e2a 0x152c39e8a730e72) (w 0x44e0c3854f0e5e 0x1cac089843d0e4d 0x6061f685128227 0x24c20c1c5290a62))))))) (q (q (q (q (q (q (w 0x29343604185926a 0x27aa0c4c96b030f 0x3d402741c985a6 0x3d626883bc809f) (w 0x1a620efc4b912bd 0x131439042a98aa6 0xb9e2a982e687db 0x276a2aec2cf1015)) (q (w 0xc0e346978792 0x1a6626488b4838f 0x61a35ac26d1485 0x153c49546c191d6) (w 0x1c460ad89c08daf 0xf8a301c4c50c05 0x154c52943e388a2 0x1c662a588468e2b))) (q (q (w 0x77a38ec4bd136d 0x1b40e341df8a92 0xf8e1fe83e2838f 0x1b12390c4771139) (w 0x1082391c945111e 0x1ec421447279496 0x191c314838f093e 0x142c23185708e57)) (q (w 0x2ac4cb889288c7 0xa9c151823305c2 0x163c44c82b903ba 0x154414685e90b82) (w 0xa8a119c1130362 0x163c11981dd0422 0x8460d8828d0b82 0x266411d858303b9)))) (q (q (q (w 0x1c740d88551097a 0x265c05585848467 0xa9c24682b90042 0x16e442d87f70ffe) (w 0xab43ba828d0b76 0x12f40cb855108ee 0xa9a285c1130362 0xa342c782110032)) (q (w 0x1cda108c2ad0eea 0x7840ee82110c86 0xab43ba85c90a16 0x11dc0d884bd0f5e) (w 0x134c0cb828d0466 0x174a119c1130e3a 0x8cc08985570832 0x844321848b0426))) (q (q (w 0x134c3d782ad0eea 0x78401b81dd0e3a 0x15440d884bd094a 0x217c155421188ee) (w 0x160e30e88788a17 0x18763ff87fb0e29 0x1c5620d80cd085d 0x123238ec54f071e)) (q (w 0x15d2397c2a7144a 0x203c3fa47338692 0xad425047378216 0x1ce61c7849e856b) (w 0x364086473d88ee 0x1ec601a81b88f5f 0x116e2e1863308b5 0x10ba2e1c7b70fd6))))) (q (q (q (q (w 0xae2319c54f071e 0x523dbc0dd052a 0x1ab400780090026 0x1ab62078474802b) (w 0x25c2160c3350581 0x1fdc33447eb838a 0xa344e983568cd3 0xe62405c3110a9a)) (q (w 0x114442b45fd8bfa 0x17dc1ab48478226 0x10c2449c681111f 0x5640874431851e) (w 0x44c271489d81a6 0x22d6089895889c7 0x1e9a339c1130ce5 0x44c2bd47a78226))) (q (q (w 0x608980008af7 0x161a20cc1130831 0x44c2c045878226 0x161608985848b03) (w 0xf9a2e4c1130b91 0x44c2e243e78226 0x15fe089857e8b8b 0x215a0ffc11303fd)) (q (w 0x44c4d848578226 0xca6089832891d7 0x25723d5c1130f55 0x44c338492b8226) (w 0x44e0898a588ce3 0x29024a2c3fb0a61 0x14e44734959862e 0x16142da81ba91cf)))) (q (q (q (w 0x257e16b815092bb 0xef2076c0ed149d 0x16cc0dc496b8226 0x11dc50949838b8a) (w 0x2400786369363 0xef24dbc7d90026 0xe2c1d549c18b0e 0x251e4a4894693a7)) (q (w 0x13ec1908a6d1131 0xa40f744fb836a 0x1924362402983ea 0x63446546498da2) (w 0x255c24448cb8962 0x39600080e492af 0x5644edc0d30e6d 0xb3c06c82b693d7))) (q (q (w 0x10b2509c28d0aa6 0x28ee2a5845501a6 0xcdc19a87ed0e16 0x17a43fd8a130f06) (w 0x290618286250c36 0x2904521c37d0841 0x11143e18a5b017e 0xf341e483c30886)) (q (w 0x1f6421e87cf082e 0x10c1d04a4d8eda 0x29660cb81e494a7 0x136c257804d0959) (w 0x183c2f58398809b 0x17ae0d888988733 0xf241e18445136d 0x15544064a69879a)))))) (q (q (q (q (q (w 0x29b60ab810e901b 0x43253ac0bf0219 0x15cc3f64a778b4e 0x293426d857294f3) (w 0xc6c10c823294f7 0x152414685eb0546 0x16e443887ff10b6 0x65c2dd87f70916)) (q (w 0xb122dcc4bd08ee 0x824505c2c31416 0x772526c493149a 0x1e0c0d882cd0b72) (w 0x9443b68197149a 0x29ec3f68755097a 0x85417083e683bb 0x27dc11b848b077a))) (q (q (w 0x11dc32f84df1212 0x15542a487ad099e 0x21c440a8569097e 0x196432b87f7100e) (w 0x152425f83ff0a3e 0x26da170c55509da 0xb843e184cf8886 0x9441e683c90786)) (q (w 0xf341e48283002a 0x77414287e90786 0xaaa00aca7b0fda 0x10f43ec41dd8046) (w 0x12b402683a105c3 0x543f083c909b6 0xf0e22187d8802b 0x36430e4015802a)))) (q (q (q (w 0x17f62c385fc879b 0x27de15c854505cd 0x542526c0dd0859 0x11c1a64a7b83b2) (w 0x136c3cf434d8096 0x10f422183a08f3f 0x136c02684ad14fb 0x122a026c7d90792)) (q (w 0x118210ac2150432 0x2fc4f5421989b6 0x1f3c38584450d9e 0x8643b6844f08ce) (w 0x1e5c26d87d90ae2 0xb843e74219802a 0x1f8410c854f05c3 0xb643674219809a))) (q (q (w 0x1f643cb84450eda 0x86600a82190793 0x4b2230c7a30c8d 0xf3c376812f0056) (w 0x3bc079813f0286 0xb0c1638301069e 0x4be1058209040a 0x1fe4102c84306ad)) (q (w 0xb4c128876d05ee 0xfba1e7c0150f2e 0xc441e743ef8972 0x1fb43cb812f0f06) (w 0x3d2097c0150432 0x158c0db84f90226 0x201c44d8569054a 0x17cc3ff881510b6))))) (q (q (q (q (w 0xb2c14683570be2 0xbdc2aa85490622 0xb1c074834e879f 0x82610582090586) (w 0x9443d683cf0ed9 0x1343f080150f2e 0x4bc36782090f06 0x4be10c87ed002a)) (q (w 0x82614782910f4d 0xb0a105c37d0e41 0xd244a64219860a 0x1c2e0b68474869f) (w 0x27ca3d6c0f70875 0x13c442b47ed860a 0xdf4230887889e3 0x4bc0d3804d0fc2))) (q (q (w 0x543cb82f705b2 0x29a4367876d017e 0x541e187c2802b 0xb7447e401585c2) (w 0xa744398232809b 0x1a1417d82f3032e 0x166c509412f89be 0xc141888a788467)) (q (w 0x29041b442e189b6 0xdf4376842102f2 0x1f3c20b876d017e 0x1f64221843d0f86) (w 0xf0e00a8a690d9e 0x284c1be87a30bc5 0x1f3c3b682f7017e 0x1f64221843d0f86)))) (q (q (q (w 0x1e5c1708a690d9e 0x105c4b142e18786 0x1f0c3e780bf06fa 0x1114221843d0d9e) (w 0x1f8425c84770fb2 0xbdc34287550f3e 0x137c3b683c30f2e 0x136c00a85290fd2)) (q (w 0x56170878309b2 0x5600a83c30791 0x28d2170c26110ad 0x203434388070aaa) (w 0x16142da43c38622 0x41a230ca570793 0xd4c4c5410786fa 0x195c34589090a36))) (q (q (w 0x191c438864b100e 0x13662aa84ed09be 0x136e16c80bf0f45 0x166e24488d50755) (w 0x1b0a270c4e110ad 0x364518858b1022 0x24c22c5c54b0622 0x1ce2361c5491116)) (q (w 0x1b0c34485410c8a 0xe3c27685491262 0x1bb60cb82a28d9f 0x24223aac5490785) (w 0x21341ab476d9126 0xe8a3c1c549101a 0xc145094047808e 0x1e7e3d585c48f2f))))))))) (q (q (q (q (q (q (q (q (w 0xa8a065c0cb0215 0xdf43d147c3851e 0x96c0f247cf817e 0x166420041938326) (w 0x100622883bc84b7 0x16022ccc23907cd 0x161a3ecc5c5035e 0x158a3f0c0cd01ae)) (q (w 0x215c3f4c55705e6 0xdc01a89f69087 0x15fc2d8489381b2 0xc2c2e448d58376) (w 0x105429648fd862a 0x24c607185808a5b 0x8ee11b823b0941 0xd5c44c81d50545))) (q (q (w 0x7562fb85e90b1e 0x4324c5c0c10b01 0x147a029c05301ae 0x161a4f9c3e507b6) (w 0xe5c21749f781c6 0x29063f08587146b 0x54c0228247039d 0x119c0b288390692)) (q (w 0x10a41f089d6808b 0x119c503424788a2 0x79411881bc9073 0x1740f241bd83c2) (w 0x281e01e81e08463 0x158a534c1a70965 0x5e43824a798aae 0x161414b4a7f82c6)))) (q (q (q (w 0xbd40ce82aa852f 0xdfc1c589c09503 0xccc0c6820c9507 0x5416282c7065a) (w 0x6400f81e4950b 0x135c26a8664950f 0xf641f085189513 0x64417a82aa87c3)) (q (w 0x15662ac897e9517 0x25fe12e82550b89 0x17123e1c2f30f85 0x2a0a184c3090626) (w 0x37c0894a838722 0x105c54183bd085e 0x5a436a4a8d8172 0x281e01b8a0682d3))) (q (q (w 0x10bc01c803303c1 0x6341614a07940e 0x2a4619b8574951f 0x2a4e1c88057075d) (w 0x1ee254ac1b1094d 0x5411247b981ba 0x83600a820c844b 0x22ea40fc015103d)) (q (w 0x541e848bb802a 0x252600a894887a3 0x228a458c0151161 0x544b248a3802a) (w 0x15e600a857892cb 0xd1a288c0150a21 0x541d64347802a 0x3f600a80fc875b))))) (q (q (q (q (w 0x1c7a417c015105d 0x54004471f802a 0xba600a82e88013 0x3a496c0151259) (w 0x54009400f802a 0x26e600a89b88027 0x27624e6c0151399 0x5445249d9802a)) (q (w 0x5ae00a816a914b 0x9f2506c0151419 0x541c3427d802a 0x251e00a8946870f) (w 0x39200ac0151195 0x1aca055c1870156 0x39641686c902de 0x232e0b8817b0dcd))) (q (q (w 0x116a54bc0090ca9 0xc342e44a9987be 0x215c18c845a9537 0xc8442343199256) (w 0xf7c1ed83aa9257 0x1b9c0b786d4953b 0x3c54b46d594fe 0x9dc1124a978026)) (q (w 0x116a54fc36706d6 0x2a8629d899b9336 0x2a8e112838706d1 0xdac1b3832d070d) (w 0x27764ee882e954b 0x122a500c34b1401 0xd2c1064aa788ee 0x1d6c05f86bc8697)))) (q (q (q (w 0xb0c09e80b09553 0x2c638f820d05d6 0x4f635980bf0ded 0x1d9a175c99714ad) (w 0x10ba555c6c9017e 0x11dc2464aad8722 0x15dc5308152955f 0x2ace47086b09563)) (q (w 0x1b9a55ac0e31559 0x22420afc15f02d2 0xa425883fb04a2 0x1ac20b4c1c50776) (w 0x7d2448c6dd05ce 0x137c2484ab7850e 0xbf417f8aa29573 0xdc0324aa3953e))) (q (q (w 0x4340ab837d0706 0x164c069810b085e 0x105c210860f08b6 0x9bc13d820c80cb) (w 0x5940bc86fa8b27 0x1b7455187729577 0x2ab255ec71b0e86 0x26944674aad81be)) (q (w 0xd1419f820c957f 0x295e23b8a56868b 0xd9413682770161 0x30405540b1866e) (w 0x1dcc0bc8abc8157 0x6741514abd8efa 0x2af436e42f585ea 0x2b0623f8664957b)))))) (q (q (q (q (q (w 0x31c42288590589 0x9ec2944ac381a6 0xcb410645018a02 0x2b1611b81ba865b) (w 0xdac563c277103d 0xccc196416782ce 0xcce26e8956865b 0x18da564c37f1381)) (q (w 0x161a565c0ef01e6 0xeba566c0b7017a 0x57c08c40338066 0x85c15141198166) (w 0xd1445f820c82bf 0x2b3e4c98356842f 0x146a568c2851175 0x1d40b44ad389ea))) (q (q (w 0x3bc21786350712 0x25ac2104169818e 0xe3c493842895ab 0x17f61f085fc95af) (w 0x228c56cc26d1291 0x2b6e0b88aa5954a 0x4aa56ec4450ecd 0xb0c1a28143010e)) (q (w 0x21e07980ef0caa 0x50e319883510f1 0x1d8a56fc4430ec6 0x2b7c3b44ae18886) (w 0x31c04381a7038a 0x2b8e0b28717082e 0x1002572c1430ed1 0x1d7c20b8ae50fc2)))) (q (q (q (w 0xb1c0d38ae1017a 0x2b7435d8ae3149e 0x29c42594ae58166 0x2b9e30083ae94e3) (w 0x2b7437b8ae51565 0x1dc2572c76708aa 0x20d431947338e66 0x1da439f854f1042)) (q (w 0x25542594ae9874e 0xe9c5748aeb94e2 0xafc2758aed8846 0x105c06385750ae2) (w 0x50a2b8c4430ec6 0x293c1638769034e 0x2bbe22286bb01a6 0x1bdc22187630ae2))) (q (q (w 0x1cce20b87330ee2 0x2bce2278af18ece 0x2b8c37b4ae595ca 0x2bd620b80c7131a) (w 0x110c329873f0851 0xb1418289ff0d12 0x105c57a854b149e 0x1b6c3b38ae50166)) (q (w 0x1541e487b093ff 0x153c0a18ad70472 0x21043af876915d2 0x10e435d80b7017a) (w 0x74c20b80c7088a 0x105c5778763055a 0x110c37b88c30ec6 0x8e63b8873308ce))))) (q (q (q (q (w 0x1d9a399ca730edd 0x8e657289ff0472 0x1d9c3d8c1791549 0x27fe38b86db0eba) (w 0x34c4c642398472 0xdf402f860295cb 0x129e49a84a68c07 0xc04111821f03dd)) (q (w 0x1d9a180c2bf05ca 0x110c3b34adf95be 0x2b7c3b44ae98ec6 0xc0449c81a7038a) (w 0x31c1a882ad082e 0x21e09f80868603 0x263437b8ae30ecd 0x263404386f6827f))) (q (q (w 0x1c5c15684171272 0x110c4614087818e 0x18a441f87670842 0x2bc256fc417140a) (w 0x2b7c3b484af0ade 0x2bcc3b882ad1272 0x21e0638239010e 0x4fe0638417027d)) (q (w 0x1da409f8af315bd 0x31c11c8087038a 0x29c43b08aec810f 0x297c52885930ec6) (w 0xd1419f80c50346 0x263437b80e901e6 0x1c5c15684231272 0x21c20b80af018e)))) (q (q (q (w 0x113c2b88766818b 0xde406180fa81d3 0x2b7c3b4884112aa 0x108c49c834901d2) (w 0x2bc0638717055a 0x21c11c80c50ee2 0x1dbc08f8592818b 0x1da412887170cbe)) (q (w 0x31c0748ade827f 0x7dc09f87710ed2 0x9c061802d126e 0x70c0e282bf0caa) (w 0x21c05780c5034e 0xb611c84230602 0xb1a043c91b0865 0x160c4a9402d805a))) (q (q (w 0x69c11c876915d2 0x27fc36d802d038a 0x2be40e8908805b 0x18bc2108ab51599) (w 0x178c2f3883f0802 0x1e455b40c3882e 0x3a628284ae818b 0x22dc3fa8a9d08b5)) (q (w 0x2ae431c86410ff6 0x48c106413f86fa 0xf9442982e68247 0x8e622d83df07b6) (w 0xd7444e89e71205 0x18c42f8859d0bd2 0xb4c06c87f514ba 0xb9a15fc159061e))))))) (q (q (q (q (q (q (w 0xe2c50e43019422 0x5d41b1433f87c6 0xd8e28689ec86bb 0x29ba1f1c63f0e0d) (w 0x14362a586d10aaa 0x77c32385550b9d 0x143623b854b0a1a 0x149a2b7c1a703e5)) (q (w 0xe3c39e83ab09d6 0x15c64c98ad28a4f 0x1aea2c1ca770c61 0x30c159459395ba) (w 0x154c16983110b16 0xbf436d465f81b2 0x9dc1c3881f06ce 0x69c32f875d02de))) (q (q (w 0x1bdc38b81f303ee 0x90c1a6473d8c7e 0x29c425984af03ea 0x1b6c0d3844f02ca) (w 0xd44169865f0b16 0x1bdc3b187750846 0xd363ad87710c7e 0x5bc07e822306d5)) (q (w 0x29c400181a48ec3 0x1d840f3881d843a 0x189c3b4834d0eba 0x1dd4211873d031e) (w 0x36446187630e2e 0x1d6c3b8863f0dee 0x255c272884683cf 0x1d8c3b4873f036a)))) (q (q (q (w 0xd343f98a70869b 0x30c15b85430526 0xc4432f858b034e 0x154c3ba842305a6) (w 0x1d8c016875b01b2 0x249c31940c380a2 0xd363b187690e7e 0x1fcc53881eb1175)) (q (w 0x30c3ae834d0db6 0x18fc37b81e700a2 0x36438b84230ee2 0x230c016875b0b26) (w 0x63c2b740c3882e 0x50e20b86270286 0x17a430e81c90471 0x36420b86630cae))) (q (q (w 0x4fa0f3c2d309be 0x2940c788fb026a 0x146412883fb03ee 0x154c0d381e70a36) (w 0x7d209fc4df01b2 0x4fa11cc1f3103a 0x180c36d869d02ee 0x1d9c016875b0eea)) (q (w 0x17c4468974827f 0xa0c28d869d0cb6 0x2384311456f84a2 0x15bc0fb8947031e) (w 0x137c11c813f0eba 0x27b4231876f09d6 0x50c3b48a7306c6 0x164c06c87170846))))) (q (q (q (q (w 0x1d8c461802d0eb6 0x1d9c0618565082e 0x119c15f86f6827f 0x5dc1fd8475089e) (w 0x79c36d869d0a32 0x1d6c2a987750c06 0x137c3b38565005a 0x1d744a386da8287)) (q (w 0x29c40d381eb0286 0x27b43f9876f09d6 0x1441a68a7306c6 0x1c5c21180c3027e) (w 0xb43ad859301b2 0x1d9c20b87631186 0x1a72016c7670886 0x114c4e040c382d6))) (q (q (w 0x43400e8420827f 0x79e2d0810e8287 0x1bda0f5c92705cd 0x27144174239929a) (w 0x192c346856c857f 0x13e4214862d0c5e 0x2baa1a6c39308a2 0x91407444f9838a)) (q (w 0x3a60bc894906d2 0x252417f850907a1 0x18a441f87268adf 0xdf420b86330c4e) (w 0xa6c246459388ee 0x20fc3fb85cf0842 0x63c08989b0891b 0x27940d381f3077a)))) (q (q (q (w 0xeac43c899700a2 0x12343008647075e 0x105c23b8593071e 0x218a2d0c37d005a) (w 0xef42c08113033e 0x222445446038c1e 0x1876228838b1462 0xa442288a4101e9)) (q (w 0x186c0cf89a50fea 0x108443389630c52 0x11dc2aa8417091a 0x121c4f74627817e) (w 0x18a42c788070556 0xe6232fc2f70c62 0x1fd42178451006e 0x105c2cf8629021a))) (q (q (w 0xe2c4458a308e4f 0x374071860308a2 0x2b3a39ec37d082e 0x67c33887f3862a) (w 0x18942c782ab1502 0x10843d185f30d0e 0xe4405c89c0903b 0x1974217842107c2)) (q (w 0x19ec33e87fb0c3e 0x1474484819f0cea 0x214e20b84df06fa 0x10bc1f083911381) (w 0x18e43fb87fb0cb2 0x258c24480b90182 0x105c1be88530a76 0xf84032485389be)))))) (q (q (q (q (q (w 0x1694435842f0fea 0x176c2ee87fb0cba 0x17f2431c2a50baa 0x11dc01e80b90182) (w 0x197415c82a5085e 0x17a42c787fb0cca 0x242434086750cfa 0x17f614684df082e)) (q (w 0x1fd418683e10631 0x196415b82f5085e 0x1fdc2f4858f0ff6 0x105c24486430c72) (w 0x17f429d828d09be 0x116a445c2f710a6 0x10bc3fa88fb87c2 0x17542ed87fb0cba))) (q (q (w 0x222c20f8777054a 0xa3426f82f7082e 0xe2c45b88d29117 0x1224301864107fa) (w 0x240e26f841706fa 0x10bc3fa815911f5 0x169c3fd865d0216 0x105c34086750cfa)) (q (w 0x27bc29f886291f7 0xbdc0e9841711f6 0x146a431c02d017e 0x1f8412b83bd09ee) (w 0x19740cf819d0ce2 0x1a0433e85df0b1e 0x95c56944f781ae 0x215c1ca84289237)))) (q (q (q (w 0xa3c48d8671108e 0x1540864395854a 0x20742cf892781ae 0xb6420b837d0f9e) (w 0x1e8c3138726926f 0x293c0e381688c4f 0xa74362837b0d96 0x137c20b851d1572)) (q (w 0x19ec31e86750ff6 0x1554484867d0cba 0x2b0421041698da6 0x1acc0b4829f0532) (w 0x19ec40a861f0866 0x1af42aa89090cea 0x105c16c82cb0da6 0xe4401941c785ee))) (q (q (w 0xdf4429873d0156 0x19ec30f8189111a 0x19d440a8433017e 0x1b2a019c2f71212) (w 0xa6c332884108ee 0x10bc35e838902d2 0x19d43fd84170bfa 0x242433d861f0312)) (q (w 0x77c3654169817e 0x1af40558a4f0076 0xa6606380bf0da6 0x22141e180e312b9) (w 0x5a414c828d0537 0x10cc48d86b30066 0x2fc05c80c10da6 0x17a40e384df03a6))))) (q (q (q (q (w 0x19d440a88710d02 0x187c0c4867d0cba 0xb417b89090cf6 0x1b4c27b88fa82d3) (w 0x10845408383072a 0x187c32e818902d2 0x19ec33e858f0ff6 0x105c48486810cea)) (q (w 0xb40e384df05ee 0x1fe441b8a1282d3 0x1fbc36887850622 0xa3414d85fc8313) (w 0x2e40608aa90066 0x17a42a5877503a6 0x19f432e891b0d02 0xb417b85551212))) (q (q (w 0x67c1ca403389be 0x197401985df1502 0x19d433e858f0ff6 0x152c2aa89090d02) (w 0x1dd401682f7082e 0x18a451a403389be 0x152c20b87a3103a 0x77a0e3c2d9017e)) (q (w 0xe4c5074299871e 0x254214dc54b08a2 0xff428b8ad5006a 0x27bc20f83ab075e) (w 0x18a4403883f071e 0x105c319862d0c0a 0x10bc54c87f4853f 0x145e0e28a708787)))) (q (q (q (w 0x6c3d1859f0219 0xd14162401b8046 0x1f744c687048047 0x154c165888a8a3b) (w 0x158a30fc77d0fb6 0x201c2e782a308fa 0x1cf43de463d90b6 0x9440d381f500f6)) (q (w 0x178c1ab8885056e 0x1554188863d0be6 0x1f742a982cb051a 0x61c17b84170efa) (w 0x1804469407b8206 0x180c31e83fd0716 0x105c481837d0a76 0xa34165855305ee))) (q (q (w 0x374301c0e3104a 0xb43be87db0c3e 0x42a30fc103030e 0x261233dc2ab0bae) (w 0x20de45a881d9442 0x69c1828345041e 0x28a414782c7058a 0x2b943ea870508ee)) (q (w 0xbdc3ee8a4f0aaa 0x221616c872d0f4a 0xb0a032c3df00c9 0xd42524347868e) (w 0x1814325853b075e 0x2ab406f862d053e 0xeaa14fc38f082e 0x114c1fe84290ffa)))))))) (q (q (q (q (q (q (q (w 0x107c14f8587077a 0x30405c838f082e 0x234e11f81d0853f 0x13b41c786d71439) (w 0xc94279885691f7 0x24644c385670ab2 0x18a431788070d1a 0xc962aa84550fea)) (q (w 0x215a279c2cf0bf9 0x13ec27684770536 0x34c192429b8aaa 0x233423f8420864b) (w 0x1c9c42d883f0b9e 0xb3c05f84170536 0x13cc17d82f3051a 0xfa214dc55501b2))) (q (q (w 0x18f42f143e98a76 0x152c17b8417056e 0xc4414682cb0aaa 0x15662a5873c89e7) (w 0x164c244c55b0911 0x18a43fb847706fa 0x2b522b3c4170c66 0x20fc3178a8d155a)) (q (w 0x29942f185e708a6 0x105c3bb830f1026 0x22fa2c9c2cb05ee 0x6741ca45fd8686) (w 0x177c32f858f0cba 0x242431386810cfa 0x2fc17b841709be 0x177c00d855505b2)))) (q (q (q (w 0xbdc26f890909ee 0x6e2aa82d9017e 0x293c0e280f314e1 0x15542d086cb072b) (w 0x61c41286d30a96 0x1a8449b44f78846 0x144a2efc54b017e 0x119421c88691082)) (q (w 0x105414384750a5e 0xc5412f88468873 0x26d41af87370616 0x177c0ad86c104bf) (w 0x18f62a580bf05b2 0x1a863c485a10f25 0x145c35082f70c79 0x108c06380f30872))) (q (q (w 0x110c22284f7005a 0xd6221cc5550a96 0x18f60ad805f11fe 0x20c23a81490145) (w 0xb6431e85df082a 0x8c350827b05ee 0x111427b80bf149e 0x15542a5802d0886)) (q (w 0x63421c82c5060a 0x16020a4c439058e 0xe5c514860f0522 0x1efc21784770726) (w 0x189c28b83830cbe 0x105c21180c701e6 0x1e742aa854b017e 0x10e601682d905ee))))) (q (q (q (q (w 0x11dc514828f106d 0xc141a287bf041e 0xb1452781a7031a 0xbdc16c8439058e) (w 0x15540a4879d0f1a 0x13dc05f84170a96 0x5260168443088a 0x137429383950fc9)) (q (w 0x191c29c854312c6 0xb6426d89810c02 0x1e6c2c887c705ee 0x83e05f84170846) (w 0x1b841cac2f7126d 0x15542a580bf0dbe 0x10e6371802d041e 0x111427b820f0292))) (q (q (w 0x13ca0a4c02d0886 0xb435e86bf0ab2 0xe52107c8250eea 0x2fc2aa854b0eea) (w 0x284c49587f4872b 0x17a43fd82f305f6 0x229c312861b1302 0x2fc2a58417129e)) (q (w 0xb41d380d9051a 0x23643ba83950ee6 0x524222820f005a 0x13de06c84f2872b) (w 0x13dc2efc4430ef1 0x18f6221878c8c4f 0xb410783950c4e 0x170a107c149088a)))) (q (q (q (w 0x1fec17387f507be 0x154c06c87f90baa 0x1b4c3cd878705ee 0x105c09a8149041e) (w 0x1b2a0a4c445005a 0x31c2d0820f949e 0x1afc35986c5131a 0x15542a58417030e)) (q (w 0x2b9437e8936872b 0x15542a5841705ee 0x27ec30d45c3817e 0x1bec4a780d308aa) (w 0x2fc2a584170b86 0x1e3457287008b87 0xb420b83950b86 0x56426d89e8872b))) (q (q (w 0x2fc17b82d901a6 0x1b4c3cd870f0b22 0x11140168443072a 0x1acc07084f2872b) (w 0x1be2279c6bd0d7e 0x170e20b84f715ca 0xc8c409845514c5 0x170c3b986fb01b2)) (q (w 0x13ce2a584f311b2 0x2fc2e1c2f70eed 0x1b4c3cd87870e1e 0xb40a4839509e6) (w 0x8a40954149888a 0x26044ee80b3025a 0x1a5c52d837d0242 0xb2c23386ad0d6e)))))) (q (q (q (q (q (w 0x1af435882f7051a 0x111420b802d069e 0x52422286bf104a 0x1dfc28085788257) (w 0x150c4b184dd0a4e 0x260430086470a72 0x2fc20b88c50f9e 0xd3c233871b074e)) (q (w 0x15e61be89808a03 0x105c2808627851a 0x1fd2280c02d017e 0x169443582e700ca) (w 0x1962ea85dd0ff6 0x1de42a980d90ff2 0x74c20b82f70a02 0x2fc1a787750aca))) (q (q (w 0x15e2280c443005a 0x1a8614680bf082e 0x3642b389bf0f25 0x14043c687730aa6) (w 0xd3c09588d90886 0x4ae0a4802d08ce 0x1cac2d087f70911 0x1b2c1be854f08ee)) (q (w 0x105c2218a730d8a 0x524280c187088a 0x1bf60ac810a8d83 0x1f3c2b3859f0e0e) (w 0x1c9e16c82f7017e 0x1f3c39ec64710f1 0x34c1638707034e 0x14e42bc4813818e)))) (q (q (q (w 0x2fc20b88130e4e 0x29022bcc2d905ee 0xef415283830522 0x114c42d87a30ff6) (w 0x1cdc393c59f0b3a 0x34c0ac854f0216 0x15e43ce87010f7e 0x2fc20b82f705b2)) (q (w 0x153c2b34579805a 0x211439bc78d0f26 0xb42218a730af2 0x1b0409581490aca) (w 0x167c46284da9027 0x1be406981590216 0x20de05f83a70d42 0x177c3bb84430e01))) (q (q (w 0x211617b8837017e 0x3642b38a730f25 0x1dcc31e802d0aa6 0x1b0440988d9108a) (w 0x4ae01681490256 0x1ac40b2839509e5 0x4ac222802d0da6 0x52422184388293)) (q (w 0x1bc221cc12b02ca 0x52421c86dd09ee 0x1b7c0958165005a 0x1c3a21cc12b02ca) (w 0x13cc3cd87870b86 0x52405f8439072a 0x14040a4c445005a 0x15742eb87f8872b))))) (q (q (q (q (w 0x1b7c17b86dd0873 0x13ce0aa834f02ca 0x14062218a730af1 0x140441b84390bbd) (w 0x10e601682f705b2 0x34c2218a730e6d 0xe5427984390df6 0xb409581550292)) (q (w 0x149c26e89628257 0x15540b4414988ee 0x258422286d10da6 0x152c22286d2872b) (w 0x83a1cac12b072a 0x1acc429829f018e 0xbdc0c386d10d8a 0xd3c2218445005a))) (q (q (w 0x24fc33f8abe841f 0x186c310886b0a86 0xdf4210862312c6 0x111436886c509be) (w 0xbdc2218417041e 0x2204484420f805a 0x1b4436284df06fa 0x14d417b8443088a)) (q (w 0x2584016820f0a66 0xca107c12b072a 0x1b4436986bd0596 0x1dfa14fc02d088a) (w 0x222a1cac54f0aa6 0x154c2b281870c06 0xb436880b90596 0x26041be88248873)))) (q (q (q (w 0x1af4165828d0872 0x105c17b829f088a 0x14408c429f805a 0x258221cc96312ae) (w 0x83e095820f053e 0xa7e40c889f0551 0x1ecc3f78555126d 0x258a154c2f7017e)) (q (w 0x137c1be81690a76 0x2fc08182a9082e 0x31c2b34169805a 0xb42bc87e3107a) (w 0x291c52988408553 0x219c0c782a908c6 0x108c1be89810a86 0xbdc22180bf082e))) (q (q (w 0x2602154c02d05b2 0x137c1be89630a86 0x105c0b482a908c7 0xb6417b80bf0256) (w 0x1c020b4c02d041e 0x1f1c06380d3107a 0x1f14460801b10c6 0x110c09581690f3a)) (q (w 0x6e016820f05b2 0x164427c834f0af1 0x6c29c854b1302 0x105c21182f705b2) (w 0x110c016820f017e 0x11dc27c87928037 0x1e6445384df12c6 0x105c21184430036))))))) (q (q (q (q (q (q (w 0xb410780bf0256 0x118c35087848037 0x25320b4c0bf082e 0x175438687ff0f2e) (w 0x6243c287f90eee 0x177a0c4c0bf0206 0xcc26f886301b2 0x1dd408181690312)) (q (w 0x299a019c02d05ee 0x154c15287850b1e 0xbdc01985390a66 0xb9a019c02d017e) (w 0x1fec15c81698c76 0x1e4c312861b0bd2 0x105c1d38567129e 0x3641468553017e))) (q (q (w 0x154c20b80648313 0x62431e406581b2 0x83c46c80330ee6 0x6e016801b0256) (w 0xce0ac830f1009 0x61c2aa85a10fa9 0x153c3f2412b8fba 0x1232095c12b0a96)) (q (w 0x11dc39587f70912 0x13e409587d50a9e 0x105c21183a706fa 0x20d44c2412b805a) (w 0x113c27581a7140a 0x15d42b982c3018e 0x6262a78349107a 0x4ae00d812b1049)))) (q (q (q (w 0x40c21183a70891 0x29042008810841f 0x2b2c0e380170cbe 0x1c141488885018e) (w 0x1f742aa8ae51452 0xb6417b80bf082e 0x11dc2a7802d0f4a 0x27ac393810a838f)) (q (w 0x62438280d302b2 0x2fc20b854f038e 0xb43d282d905ee 0x2b2c0d183448313) (w 0x1cb452780c70a3a 0x68c1a085108347 0xb0c1db8a4703ea 0x6243ea81c51082))) (q (q (w 0x1e4420b820f0f7a 0x2a82095c01b0256 0x18042ff848d10e2 0x46402883af15ae) (w 0x11dc06385591302 0xe3c165828d0b26 0x1df43ea837d0ace 0x1dd420b86c90f7a)) (q (w 0x6261ca802d05ee 0x6260c484470d91 0x1ec2b28a730c3d 0x1ee0c4802d0d92) (w 0x1df427b80650ff1 0xbdc03d80bf11b2 0x1dd400d802d03a6 0x6e00d87910256))))) (q (q (q (q (w 0x1ee39887b10dd1 0x111435b87b10d61 0x232c55286e68257 0x4ae09586c90e5a) (w 0x59e0b38ad91175 0x62639883e30dd2 0x6243f28aa30dd1 0x1b2c398877f02f6)) (q (w 0xdaa0bdc12b0faa 0x47a074c17901d2 0x9dc1c3881f05fa 0x18fc359811f9176) (w 0x2a8a0c4c6b70d62 0x71e35881a382f2 0x1adc35e81890da6 0x9341e8420f888a))) (q (q (w 0xdac17f89490553 0xa1446586e706d2 0x20b40b342c38e5a 0x1cb431f86e70e0a) (w 0x21bc4a48a9e82cf 0xd8c373834186a2 0x1b243be81670fba 0x5ec095820f0e5a)) (q (w 0x258c0d18ab282cf 0x1b4428684df0da6 0xe3c1be8477082e 0x2b44358417b8d6e) (w 0xa3407086b302f6 0x4ac22286b70d7a 0x5ee0b3854f0ace 0x1f6a107c37d0871)))) (q (q (q (w 0x38410784df0586 0x31c0bd86c90efa 0x4ac20b838f0ace 0x4ae0b384770a9e) (w 0x1f1c0b3c1a30dc5 0xb4095882482f7 0x29cc3c3412b8036 0x2512161c77f041f)) (q (w 0x9b41b4436389ba 0x1bfa1a0c3410676 0xf8e29783d10772 0x2a4447b81bf1411) (w 0x13e403d440192e2 0xda410082a880f7 0xae2154c179128e 0xb3c1c4843994d2))) (q (q (w 0x1ba4448828d01b2 0x18942f481030dba 0x7ba231c61b0ff6 0x118a244c18b031a) (w 0xdf4210854b00f6 0x108c22480bf082e 0x1122246c103074e 0xe9c03dc42300f6)) (q (w 0x154c23144f38206 0x108424684f30586 0x123605f841706fa 0xaa4246854f0291) (w 0x108c14284490912 0x186c43883a70206 0xdf421086210c0a 0x1c320a4c0bf082e)))))) (q (q (q (q (q (w 0x69c26f88ab0582 0x258c17380c701a6 0x11dc1c7856710f2 0x186c43887fb0a9e) (w 0x2fc20b837d0842 0x1ee081807a8583 0x284c37c83250f09 0xbf41b38305065e)) (q (w 0x69217ec54b0eea 0x91435a832f8052 0xe1c4a383690402 0x152c231817905fa) (w 0xbf631285e9082e 0x8dc09d82fb0651 0x15743fc87f50572 0xa3406c82cf1426))) (q (q (w 0x163c2d385e90aa6 0x4ee30d87fb0c4a 0x74c09d8abd0f0d 0xb405f84170842) (w 0x63453887308277 0x1ec09d82fd001a 0x10840a482c10892 0x105c21183a706fa)) (q (w 0x2fc081801b06a2 0x144a03dc02d0256 0x14a42988869080e 0x1ef415486e28293) (w 0x7d2154c2850912 0xb060e28841076e 0xdac382815511b9 0x1df437389491176)))) (q (q (q (w 0x29cc28287dd0582 0xbf622182850912 0x34c4c289d50211 0x55453f8051034e) (w 0x1b9c1d681f703de 0x14c4274822b044e 0x159428983bf0806 0x13ac1428489017e)) (q (w 0x1b9a194c7d50a9e 0x1f7443e80b11292 0x40c21188690652 0xa141f182fd0912) (w 0x5541b540b18886 0x1674176855d0653 0x2fc20b86651452 0x1fe21c3c2cf051a))) (q (q (w 0xe1c2aa80650abe 0x11dc058877d059e 0x1e9417e87d50a9e 0xa14154844307c6) (w 0x4ac05f801b03a6 0x1b8a058c07b005a 0xa6a154c7250f62 0x154c0bd87c50f3a)) (q (w 0x1ef439282a90ef2 0x1ec095801b005a 0x1b54552417b8162 0x1cb42a583250dce) (w 0x1002154c7db0f4a 0xaa615487dd0fd6 0x154c3ed87a50535 0x5542ce855c8537))))) (q (q (w 0x11fc2af8a9f0cca 0x4ec3fc88cd05da 0xb3c14d80650fba 0xaa43be8553051a) (w 0x5ec221872d0f4a 0x74c20b807b0162 0x4ac05f801b06a2 0x177c3be401b805a)) (w 0x1ee0b8834080cb 0x2c61cb83931381 0x1fd2095c0950149 0x13b8d46)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(5,963870386419859607),(7,119860593524871),(9,119860593524883),(10,8781690619463803961513),(13,92915846938711),(17,824253300681728150),(20,96768366002309),(22,761166618121920564),(25,35665710003088261539635222),(34,631418941572030865646854316182),(35,1035941177416278159),(38,732891938021772498227228360729),(39,8523364128893101547655),(41,84628017358716988490416135),(50,12214403126),(56,62871559003799854209179781),(61,9408708765239559299225),(66,72845344589573134576918664),(67,38387748596224124007227423),(72,1144046262788145329),(73,67102393539577835217404049),(80,62870636581021727692275848),(85,16322454054790491575328774),(86,130869245464505973024653331),(87,202868083531836),(88,32040334640919061970698244),(97,7121172883013231869968),(98,1085478022457639057),(101,84626873656075871068520467),(114,106113676853272),(116,72846304040959492431823005),(117,9371635123209427206198),(118,1040449723704877209),(122,224307687571522),(124,76774722469722402436710526),(126,8301904124665948029087),(128,31435871731112847163572232),(130,812120100536059364813488463895),(131,292185284552721995319728087060),(137,1842008535035191302),(140,689133215486820373),(143,869287647687991453),(145,6420241645857810899091),(147,1603338648525807652),(148,6383316631413488566420),(149,62871780364728738858016904),(151,4169428062209994825769),(157,292182262238123411454174838806),(158,86871619387413),(159,262472003526747189166020280324),(161,841883854546949854386505023493),(162,8227964015537009361036),(164,76775681939148451595346096),(165,57429843203460139597349006),(168,11274756136),(175,93091309770781282659614765),(179,77077322936091818874650696),(180,103371680364671099499503641),(181,869283799195951249),(192,1144045712428376238),(193,9372031486712457068718),(194,13245334269153927553118),(195,548888),(196,58336906480519739695620120),(201,89464347867014655639887880),(208,10773132750418941878276),(209,9408852893622244491421),(210,11544076420),(220,10846928735012546469894),(221,10847144907794660253702),(222,49187399129987718734583325122975825926),(227,77077322904553426873679896),(228,11437274089914821238809),(230,1040440377788924038),(231,1035923583082487942),(232,1035927981531652230),(234,71946858757142748189193566066825379881),(236,15099961385),(238,93089834031255385895239685),(239,1612358493171146822),(243,160950945523554989120541605896),(245,2109586025132282222282367259844616),(248,779215655408902277),(255,1806001728584532012),(258,11400380605617169432624),(260,2150190453584401461496005454520324),(261,13134550211472195493929),(262,102266259734690),(263,1085494516004143158),(264,59488956659650241290534362150435323908),(266,1603338648525709357),(267,4503148070659668846165739286274198),(268,12282282047),(269,128452353101016640017170444),(274,1148524020670759074),(280,732891937394506634678811959313),(281,1764730586463366491866564361715737),(284,1148541612788711454),(285,108203214755541699262930991),(286,126941269622481847775969294),(291,115465033918165533218979919),(293,557139212270719285252192338054),(301,4132548098606896791568),(303,11601985134574935487739152617723066275580096970769),(318,7121289991447286882449),(325,72544367589844176610787472),(331,163425616602537183589726994436),(332,13208440776058034905161),(334,1603343596999467044),(335,26296719413553269683142687),(345,11437260579666835849238),(346,59489240650539215899052608955766726694),(349,6715326459403781218327),(350,314463067140644518311135330335),(351,1148539962314211487),(352,1040442027123540137),(353,1085467574210969654),(368,279806488290705078612448911406),(369,126035017979635242799349786),(371,12617964804669589348377),(372,7121289989798019465361),(373,59488916131983744046680402108340305943),(378,11363487114170745634861),(384,19608222563471558884526942178773352473),(385,12685009052),(388,14610298723676822274079),(396,262472003194705813433917751340),(404,106115489988641),(405,120897230824728158263427102),(406,869299743725289634),(407,792728103759954085),(409,71632692176327010542977032),(415,314470925970205327583498280968),(418,860288145685758111),(419,1148518521837502626),(421,9408699767386824523935),(422,314472437127551907312496664638),(423,140202833535135),(426,127006949040254),(429,314472436758445875307093557280),(430,7121298999746992775313),(431,160950341060645181805954252820),(433,132502963200081),(438,80273342496835),(443,13423386756),(444,896305396087570564),(458,126456051982423),(460,32040297706899067997011974),(463,1085494515534733448),(464,963883583378350214),(465,1035941177416278150),(466,1035945575865442438),(468,12544155305428878786569),(470,8892199941622461644960),(474,2924887),(478,224307486244930),(480,923326993851793540),(481,6936896081005993981052673585299478),(482,932334193106534532),(483,1035950524204638342),(484,1328598175166021636),(485,986377388634980484),(486,124825059254940277282226201),(487,38387195099316973690331184),(488,132507124498604),(496,13577312604388730724423),(499,1842030525603495980),(500,103669927462481820430164038),(502,1657386790178791441),(503,4686004481607575519280),(524,3911083585280879411204),(533,1540282755446259734),(536,11363464597822077575193),(537,1720444882482896927),(540,767592647128460624007325433878),(550,122060488827037),(557,4649056940367345631262),(560,3991994021096221501340137090413146846458331140),(568,1148550410023714975),(580,11812544675),(595,115759001155155279460483110),(597,131404995559591),(602,1148550411634393254),(603,127004733988935),(615,119860593524937),(620,13245334264205521248321),(621,15384890837986582110233),(624,34156176271745788752117806),(625,2576145826152975204138546903777321),(628,15906472108),(632,279808000481163905360227418156),(635,4685864843627626668057),(636,1040449175090028713),(637,314473646569880338961296433199),(639,33854018603831621241552942),(645,12580949705037439074324),(647,1080995317645164718),(649,1144045712428351662),(651,8523359642337515217030),(662,8892402629996791070865),(675,15790962431127678763058),(686,10330568524685056933913),(694,7748766872050519959116362566647870),(695,77077913200374781635215517),(696,7748791630851748451635522859499567),(701,1751936540138848260),(702,2810165),(703,1769972931565568044),(704,1787965337157812228),(705,12654718649889257062408),(706,1823994134176776196),(707,1842008532686258180),(708,1603340847951798340),(709,38386863152499239160307737),(710,1013432525395492894),(711,3547445),(712,139651399532613),(715,3547409),(716,15089936610131060293671),(717,32644834493759068150743108),(722,3514649),(723,3547417),(724,3219739),(729,3252519),(731,3350823),(732,89767428043282490084204585),(734,3481897),(736,3547433),(738,1783483730447679532),(739,220459195547714),(740,1819512527466643500),(741,9408852893621573304462),(742,222658218803266),(743,15385134061506068627506),(745,15938536383717355175986),(747,2531609),(748,3121461),(751,123707272527926),(752,11363446580124630458388),(754,3137847),(756,3547447),(757,767558491468922935149192454185),(759,80273342496875),(762,2695489),(763,3547457),(764,756685010740740136),(765,900800198816596040),(766,77077212197062438848536726),(770,3481929),(771,2941257),(773,864771401797632064),(774,1143994578694602878),(775,217710416478274),(776,1080944183911415920),(777,963850593599782998),(778,819735405523927094),(779,1035908187637710950),(780,11437233557518913232918),(782,4685864851325416120375),(787,24785672796981427335241748),(789,15100829720),(791,3514711),(793,12618036865013211799574),(794,684627416702812184),(795,123155101302916),(797,15502729255),(798,123707943616576),(799,69824827285535),(802,3449191),(804,8855337958878606925848),(805,3481959),(809,3449175),(810,80273342496820),(814,3481969),(818,15237560108916392214578),(819,4169450589554852831249),(820,1032535084037082600784714342420),(821,13134568226420125245481),(822,126034353923870186818412585),(823,869295345141809302),(824,419245489656327940694835022079388746301444),(825,419245489656327940694835022079390155702278),(827,36876222287734175758221344),(828,1337628469937061924),(829,148569731631237256790002548756),(833,14130714926600017281072),(834,508939747000229929),(843,140203907621071),(844,1477224663141916697),(854,1085491220154261664),(865,314473646385412919117069566022),(871,314473646385417427664969064521),(874,12953329694),(875,124825649627337670324174870),(886,11363464596172608782377),(889,711649014467035166),(894,84627205701972247712022548),(895,1085498363691212936),(901,1013431975908991121),(904,2398355975300804935697),(906,12618104419006816657427),(908,115465033918161135642271766),(910,12618036865012607426579),(911,1148518521837469846),(912,13134550211471859949609),(913,900803498021822473),(919,257521149362949080337843781652),(921,140203235606580),(924,886400735498763035597200875593),(926,1873554075674026022),(927,1035937871297044532),(932,14942340133497879412767),(938,4685981958109330333749),(944,8301904124665478267039),(950,36876406755174912853737520),(954,1491011),(955,26296534923593984560586772),(961,314470925933212750347397169200),(965,314472436758544954498627330070),(975,2150098843603716468584700197396484),(977,15384890835237534605332),(979,2150190453584585897409895756611588),(981,14647012062339038109700),(982,999917328065290399),(983,84628017358724685071810568),(984,8301904128514037399709),(986,3023129),(987,93696104843579114092019731),(988,93696104843582412694151187),(993,1387141124581662756),(999,15384913353235671457817),(1004,17613609726801645310645872814238875652),(1008,15089828501747556081668),(1012,208914457518133),(1014,100616454529047),(1016,1720444884563509310),(1017,7748672788607977055102741042888751),(1018,1540295950055694358),(1019,3416421),(1020,1387141674270367769),(1021,3383639),(1022,2810185),(1023,3383607),(1024,153521491862174761383691993096),(1025,2393477854722759352341153754300436),(1026,35665599322623819349434390),(1027,3416445),(1028,508942495779299369),(1029,314456417236916848212872396822),(1030,14093884494345543671870),(1031,2810137),(1032,1540282755446104086),(1034,3383679),(1035,3137917),(1037,572004985190408223),(1038,314473646569911890550188392486),(1039,869299742987010207),(1040,13208400242012188368966),(1041,1253448),(1042,589848),(1043,188571747647508),(1044,2793769),(1045,192971404853314),(1047,9408839372378203242655),(1048,140202632290463),(1049,140202162528415),(1052,9408924968807864459409),(1053,13135613061534010605588),(1054,140200014766230),(1055,3416405),(1056,127006882062505),(1057,940867074765079664595852181548),(1059,314468810017979600957679714348),(1060,106115154305174),(1061,14093884496543291547703),(1062,3137857),(1063,11843079942089057009684),(1064,7261914758208940952346296815263781),(1066,3023207),(1067,3911061060685136248876),(1068,869299739899117598),(1069,3416373),(1070,10367340416192292995092),(1071,2793781),(1072,24785488311524642127118356),(1074,2924885),(1075,3837364165179609481236),(1076,16040517807),(1077,3514709),(1078,1085473624411111560),(1080,3383655),(1081,2941285),(1082,107900983300638041969311782),(1083,10330428900450748276755),(1084,1612345297286537254),(1085,67103463383179566070808718),(1086,9408924951217222000800),(1087,1085473624411127944),(1089,15348200035464847687728),(1091,2531625),(1092,3137879),(1094,3449161),(1095,15975173135897138233392),(1097,6937351642939749885092600892956679),(1098,11363464596172743024676),(1099,180875166253076),(1100,93696104730989123407880230),(1101,93696104744503220824875046),(1102,84628017399257631876653064),(1104,89464347826480609927438374),(1105,7121267467951591915677),(1106,8892199938872273272989),(1107,109964048244800),(1108,1540282755446259767),(1110,160950945671164982053786877972),(1111,104465886863513),(1112,132507124760780),(1113,103669742715787666243502102),(1114,4685972950910142726188),(1115,3514697),(1116,767558489734897463723628347399),(1117,869291495978688669),(1118,12101392913613734617113),(1121,13422338100),(1122,109963377156150),(1123,109962437632040),(1124,130870057148278909912268808),(1125,12953329817),(1126,1387138925356941337),(1127,14021128836867210903612),(1128,99135754459968184181399577),(1129,1035927981732978822),(1130,262474118076930293647676858374),(1131,100059920670745),(1132,105565330546713),(1133,11363446580124630417433),(1134,4685720721840937361433),(1135,2695449),(1136,10469187605),(1137,15237582629114894729278),(1138,756683907134595081),(1139,1720444882952634419),(1140,2793753),(1141,14905446628855839596585),(1142,2109509262572796326225276819390472),(1143,10367601642015057035286),(1144,26296719373020321737285652),(1145,215426352397754669868924583958),(1146,1855545172642144297),(1147,140203706032311),(1148,15975132598552018321433),(1149,2576145825548512370900123770863624),(1150,14905541226988472623148),(1152,732894658104826098746225115161),(1154,10367322400144314630164),(1155,12618104419006816870422),(1156,208915397484604),(1157,12281438231),(1158,89463204128348039465451528),(1159,62870636653085369849487502),(1160,12138209819673881657352),(1161,72845455256526777146785932),(1162,103367511472574634396368969),(1163,12281241623),(1164,1711434936193818669),(1166,113260906021007),(1167,96716463916146682937737233),(1168,11474406286437630132246),(1169,963862685005815845),(1170,17046904958),(1171,84628017435286428492922887),(1172,11474145060614866092052),(1174,9408708775684919787665),(1175,62870636662092569238446216),(1176,119989097627488584571437060),(1177,314472437459624835183314337840),(1178,3137895),(1181,15348159487672958091272),(1182,196271013724220),(1183,3481957),(1184,62871559003799854343397511),(1185,15100198964),(1187,8301904124666082246813),(1188,869298643609600157),(1189,123708011454516),(1191,12544686795606588915732),(1193,1531271706961149972),(1194,13356163207),(1195,32644834493755219658702856),(1196,96718751334932021088870425),(1197,2393604140929220610521119093817382),(1198,252559716987521837668862312452),(1199,92363339276341),(1200,123707943551000),(1202,8892199941621052342431),(1203,126458937524248),(1204,127001042673703),(1205,3911061060684800499718),(1206,314470925933248783541657018376),(1207,1013416029836214296),(1208,140200686051494),(1209,8855401035659521876039),(1211,99135754491495030840434705),(1212,106113610014781),(1213,127005875159175),(1214,886400735498763035596462563366),(1215,14610330271413866733609),(1217,262460819745340580137078677510),(1218,13208400242012188368934),(1220,767558489956262898957153460249),(1221,14647012061239258005510),(1222,4685864852974146412566),(1223,8855121781692070961176),(1224,208915733028924),(1226,13134568226418313043973),(1227,108203214755541699262603271),(1228,13208400238713585934383),(1229,487305287165304300059648064112083654426654),(1230,1148550411634475184),(1231,1603340847951962180),(1232,1148524020469522608),(1233,99135754491495030974652441),(1235,89464347826477860678475781),(1236,84930876002923001273417736),(1237,2109509262572796317218077564633096),(1238,195720251244612),(1239,14093884494345342009403),(1241,981902380337037398),(1242,160950945671164970507236982804),(1243,123159933731020),(1244,1148539963723579554),(1245,12101532526851584491525),(1246,732891939128536614101445804040),(1247,140203907670238),(1248,3911061060682451566596),(1249,2941239),(1251,14093884496544365264951),(1252,12655038458795557503038),(1253,140202162446495),(1254,1085473625552068770),(1255,869298093987963025),(1256,122060219670551),(1257,99135754523024077261185092),(1259,1720444884563640414),(1260,77077913403047209287803025),(1261,292182262238096376660660264980),(1262,9408924967159402348703),(1263,53198639737299335484866695),(1264,7895918079571503816727),(1265,767558491468895913001336619015),(1266,108203214755541699263078479),(1271,1711434935858372661),(1272,1148550411634352311),(1273,13577312602189103489072),(1274,314470925933311835585707646984),(1275,123615875086332472095555588),(1276,12618104422856248451103),(1278,126034354058990271072772149),(1280,1148550411030225055),(1281,6752265023136403062824),(1282,1540287703718486038),(1283,56830500705233119013845760232084766727),(1285,1035932380182200488),(1286,9408839382822892593309),(1288,103669742931986839857840166),(1289,11437373172956055117849),(1290,463915846495141908),(1291,99136086640974748669124625),(1292,14056991008397483425854),(1293,106114147688488),(1295,1148550411231813822),(1297,1148548761964232863),(1298,2924853),(1299,2393539759583294864682998514761748),(1300,2474746155116483258299711521964052),(1301,767558489956258394258014412822),(1302,93696437024583479422345241),(1303,2393485284176568275008928950255638),(1304,1720444882952658999),(1305,15680200877151237996552),(1307,126035018231857714196570165),(1308,1387144423049437209),(1309,12618144951404268347417),(1310,1720444884228038750),(1311,11363487116369903132692),(1312,67963718160773255194799747774682382340),(1313,186922480246804),(1314,767561212105432901075004178454),(1315,1040432130579267720),(1316,123705796321361),(1317,1032478869355378394698168442901),(1318,103367511432038389123571731),(1319,127005875314838),(1321,963883583378350217),(1322,10330793692020162609172),(1323,7261830582517546880682897036345350),(1324,89464347826480609927438344),(1325,981897982155882520),(1328,131957436235919),(1333,84626873593025476285333521),(1334,84626873547985631519580168),(1336,1040449175089889414),(1337,17114734823),(1338,10330428911995217690632),(1340,208914457526331),(1341,15100870713),(1342,123708884181126),(1344,11363487114170745593876),(1345,32039744282058308683579410),(1346,106115154411670),(1347,89464347826477860678443013),(1348,1860051524471373874),(1349,93089686439286747905204244),(1351,12752183459),(1352,140202632290487),(1353,99135754523020228232028167),(1354,886400735498763035595321565225),(1355,119860593524788),(1357,122105418783589787358388268),(1359,9408708775685389566112),(1363,1603340847951962148),(1364,100065759117333),(1365,15033630741),(1366,103367511400510442348732423),(1367,1603338648861311012),(1368,631421964071222995437049077910),(1369,10470227989),(1370,103367511400510442348929031),(1372,1603343596730744868),(1373,1013398437381013534),(1377,55313005218724215127220247),(1378,10847144917140509089798),(1379,7121303497298836471967),(1380,32039412240663882198302726),(1381,1008906932516479108),(1382,1842008533156143110),(1384,8892199931175691870365),(1389,7121267464103301193881),(1390,1253428),(1392,15100084276),(1394,4685864852974146412569),(1395,15348159483824466067464),(1396,589876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569932,get4 s2569932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ee0db839711e5 0xa6e14682cb1489 0xb22154c3071535 0xfa421442c9868a) (w 0x152c276838f0d86 0xc1e06986fc85fb 0x22ec192cac706cd 0xc941b5434182c6)) (q (w 0x22cc216432582de 0x5ee071817a870f 0x5421f1c8650cd5 0x160c3fa43e985b6) (w 0x118e4d4810c8803 0x4ea23fc36f1591 0xaaa246c4550646 0x153c39c44f38b1e))) (q (q (w 0x1236070848c8a03 0x124259450d851a 0x2400785fa8a23 0x149e203851d8026) (w 0xaaa299ca370ed5 0x121415545358bae 0x18a42c784858f46 0x9d449745398c62)) (q (w 0x156625e8aa68a77 0x22ba2afc84d11cd 0xd0c1a54567868a 0xd2e39183ae8687) (w 0x35c2288acd01e9 0x54e1a281528af3 0x160e2dd8629140d 0x8e6182830f0471)))) (q (q (q (w 0x13c22c9c54f1229 0x64415144f189de 0x170e10282aa8b43 0x4922afc55f1159) (w 0x12f439041258896 0x180e2a987b68897 0x1ee230fc16d1071 0xb5c54546238aa6)) (q (w 0xa6e2a6829a8cbf 0xfba20cc3730831 0x12e426c43ef8a92 0x1a862a4880c89b3) (w 0x17aa105c4c90415 0x154454a45eb8aa2 0x1ad60bc88a48d47 0x2aa360c5531569))) (q (q (w 0x62c3b040ab817e 0x1bf6165880a8317 0x16e2097c2cd025d 0x153427d45b9859a) (w 0x1c861b8839889f7 0x1382393c3711505 0xdc405844e189a2 0xce06880328163)) (q (w 0x12321a6c5490699 0x152c286448d8aa6 0x13c626984f08a1b 0x162a119c2cf0465) (w 0x154c44942d385a6 0x1b3e25f86ce8b17 0xbf2395c2ad1585 0xff419f42fd897e))))) (q (q (q (q (w 0xe1e2a98386867f 0x214209dc5530275 0x65c10847378976 0x1ce62a78a408423) (w 0x20223b0c54b0f15 0xb342f5479785ae 0x1cae2b2872a8bd7 0x1eba108c2cd0421)) (q (w 0x130c3f147af80c6 0x12e400d47b78996 0x1fae262801a8f73 0x20260ad805f0221) (w 0x84643885bd0421 0x1e8a405c0b10949 0x4ea406c6870706 0xa3418780e10596))) (q (q (w 0xd1404982168277 0x85e4e184a48127 0x23ca1a2c55f06b1 0x3642a983010a86) (w 0x1740ad81e68603 0x1026204847483cf 0x95e130825707cd 0x1832130c4970851)) (q (w 0x294c00a455f81e6 0x561038505073e 0x19c2103c1c5068d 0xe7e54082ab033e) (w 0x215a306c85b0cd1 0x634163466984a6 0x2102011c0231027 0x69228bc5170096)))) (q (q (q (w 0x20660f78029044e 0x8320ffc1ff0655 0xde442042418482 0x20b6111820c8657) (w 0xd1241ac2910549 0xa3c1524345862e 0x10ac25b8718906f 0x8ca25bc7fb102a)) (q (w 0x12da119c30f02b2 0x36415d430f818e 0x106e20d8a4c8577 0x12de19081a91131) (w 0x22e2030c06103c5 0x221c15541e381c6 0x814376483983ca 0x211642e810a840b))) (q (q (w 0x216c3fd88110549 0x2146085859f0b3a 0x1aca0a8c2cd02a1 0xec2429c0e101b2) (w 0x150410b485d9222 0x1cc210bc8f30572 0x151410b486394e6 0x6c443c43018602)) (q (w 0x220648b887890df 0xc02428c0d310a1 0xc060d8838f01b2 0x1eba442c9291425) (w 0x13043df4887920a 0xc02445c7b70f8a 0x1e2a180c4c30aa6 0x8323c5c32301c2)))))) (q (q (q (q (q (w 0xdcc214427584ea 0x14f417e437186e2 0x1643f042fd8d9e 0xdc420d89f686e7) (w 0x13bc1c9882086e3 0x10b401d87208837 0x5541b4403b8852 0x37606e89308d9f)) (q (w 0x109e1c484270871 0x10e605d80b50b0d 0x157a095c4050255 0xe3c468440581de) (w 0x224606c829a8abf 0x221e4c3c905d5 0x26ea201c403081a 0x1c74230489380b6))) (q (q (w 0xe5c36b4461871e 0x113c2c9489f81ae 0x8c613382309157 0x11863fd887108c1) (w 0x67c2bf82ef0545 0xbd40dd895d0b62 0x226c31182b701c6 0xb2c14685e90b1e)) (q (w 0x22b60bb84748377 0x12ca459c94906c9 0xbdc33b439b8736 0x1cbc2a288669173) (w 0x22fe0cb84c906fa 0xdf45218865133d 0x23461be89ac9183 0x22e60ac83171171)))) (q (q (q (w 0x22ca473c0f71091 0x1f62459c1bf050a 0x61c4e041a98352 0x23fe40b89908fb3) (w 0x240e26f84c70a35 0x140c21b89550741 0xe8625784b3058e 0x153419081b51039)) (q (w 0xfdc01f8096903b 0x25e08a814f0296 0x27e208ac54d1459 0x290a0a5c54d08aa) (w 0xfde20b814f90d6 0x1242482c4671419 0x217c5214911898e 0x245e3fb899e922b))) (q (q (w 0x267a48dc37d12ad 0x1c8c3a5492986fa 0x17453648e591ca 0x104c14080a69257) (w 0x24a41da8592925f 0xbec2d043b5882e 0xc442aa876c8b43 0x5c60b888a48edb)) (q (w 0x5e4498c94906cd 0x247e0ad891e926f 0x24e6275844f13ad 0xbac32688b71125) (w 0x221614688848c9b 0x224e45f85411485 0x1cb2244c2850911 0x289409349458886))))) (q (q (q (q (w 0x2546222872c929b 0x17ae2f589c310dd 0x146a4a8c9510d6d 0x34538495589e2) (w 0x20ac22c4963831a 0x27941c683aa88b3 0x25d61ef88569057 0xe8a4c0c0b91315)) (q (w 0x1fb436b43a387d6 0xfae40a84ed0d42 0x224a36bc31b135d 0x8442ed47ed817e) (w 0xb9a108c28d0baa 0xe3c48d457d8afa 0x11dc031843d0e52 0x1c00885fb12a2))) (q (q (w 0x10f44b14893801a 0xf861f088429237 0x1314449891b0e61 0x1cb426f89450bf6) (w 0x1cc600680070022 0x29c405f88c10c2d 0x6342118417005a 0x3400385fb0e6a)) (q (w 0x10f4309418d8022 0x1cb426f84c5031a 0x3400389450bf6 0x1cc4389862b0022) (w 0x2bc28d418d8e5a 0x137c25c84ed0aaa 0x18ae0ad8a6a815f 0x26da389c0f70125)))) (q (q (q (w 0xf041e283cb087a 0xbdc5174731831a 0x2f42c24735851a 0x20a43f64893816e) (w 0x20a603183e9121a 0x28aa460c06314e9 0xf14267491b851a 0x14740c683cb0782)) (q (w 0x6341e083c50796 0x1ebc4748a42899f 0x6c2fc451d882e 0x124415088ce8bf3) (w 0x20fc3fb88071486 0x111452d42a186fa 0x26dc320814f017e 0x17e41be84c50cd6))) (q (q (w 0x105c32a85ef098a 0x1cc44d984df099e 0x6341e583c50782 0xf0616d88c0829f) (w 0x21e2c4ed0a01 0x15f43fc43cb816a 0x2fc4284491882e 0x1542a78460899f)) (q (w 0x89c0c1446180b6 0x221a0c1c201043a 0x9c44a4457d851a 0x6c41c7821684e3) (w 0x14fc48445ef8aa6 0x163c33e82a30bf3 0x137c14e8643127e 0x19f603189bc853b))))))) (q (q (q (q (q (q (w 0x1cc602a8039021d 0x73207cc0f101f1 0x11dc39745118a22 0xe7403483ba90a3) (w 0xe761ef872080d3 0x21d2428c19710a1 0x12f423b844b0362 0x112c1c082108897)) (q (w 0xe062a8828d0dda 0x1fec1e6863b0855 0x25e41f743cd81b2 0x205c35040af815e) (w 0xda417683050ac6 0x137c057825106d6 0x205435040af8aaa 0x112e2758a2287df))) (q (q (w 0x15ca04cc24f0131 0x1a0c2b5424f8516 0xd9c1b5830504a2 0x136626c81de8517) (w 0xad2126c24d0419 0x22f215ac5e90c8a 0x11dc26184a50c0e 0x101c2078a968ad7)) (q (w 0x66405e89aa8c0f 0x1dbc4a580ae8c77 0x1d6c35a86da8d07 0x29ec22187630602) (w 0x111435d87170e82 0xb425d87628ddb 0x1da240bc76b0886 0x1da440b86ed0d06)))) (q (q (q (w 0x1b6a341c43d0eca 0x8ac12640c38186 0x93617285310a5e 0x1dac21e802d0ec9) (w 0x29cc40b87688ddb 0x1b6a40bc43d0eca 0x205c3b8868301d2 0x1bb4262876f050a)) (q (w 0x282a376c71714f6 0x1bb43b343038606 0x137c25c899e8ddb 0x364395875a902f) (w 0x1bb63768ae88e57 0xda443ac1790ecd 0x90e19d85730486 0x24b437b892b0d39))) (q (q (w 0x68c0bc89050e82 0x1fd431885a70ece 0x1c5c12189490dda 0xd443b286bb0e56) (w 0xcdc43a83668ae7 0x90c4a485530eb6 0x188c2c348758e2e 0x18ec3ff81af077a)) (q (w 0x174263859d1002 0x1a743b781571256 0x2734229874104a2 0x1bdc0d1894704fa) (w 0x1d9c3ad83050662 0x113c5488575141a 0x1aec39588750ae6 0x1bb41a8876b0ebe))))) (q (q (q (q (w 0x1c5c3b282431292 0x19e44d341af95ba 0x29cc3b441998332 0x9f621e87668487) (w 0x1a220d7c6db035e 0x15342b4868f056a 0x13e425d8768856b 0xbfc28283d08663)) (q (w 0x9cc4a443d19292 0x9c4174457392ca 0xc3c33a42719146 0x252448482c5047e) (w 0x8fe2aa82ed06c2 0x8fc14583ff15c1 0x131c26f82710d3a 0x1ad445187410ede))) (q (q (w 0x152c2aa87170f62 0x1dc434186db02f2 0x1dba11fc767035e 0xbb44a4890904e6) (w 0xc1445d880706ce 0x1fd43b086f70c52 0x8fc3ad80d90f16 0x152c2aa86ed0e2e)) (q (w 0x111435d81af0ee2 0x8fe3b386db02f2 0x1d9c38b86b50eb5 0xdf433380c28517) (w 0x8fc22a86f70e2e 0x1dc426f827d0eca 0xb43a040c3835e 0x110c3b184c50186)))) (q (q (q (w 0x9f43b287670ed6 0xe4456640c38ede 0xef4145851d03d6 0x1d7c26480630db6) (w 0x114435d86ed0ed6 0x230c20b8763088a 0x9f43b2823f0886 0x1d9c0d787710186)) (q (w 0x1d0456886da83d7 0x115437b871703d6 0x30c13e8765047e 0x262061c1af0ee2) (w 0x1542c0409987f2 0xc444e341af80b6 0x81e10e820683d7 0x1c4a10ec99713c5))) (q (q (w 0x3c4163423f82c2 0x9f6144852c81e3 0xfb426f89170cb1 0x215428c428b8976) (w 0x7140f882c8861f 0xd864e883ae83e3 0x233a1f6c1af0c1d 0x290a1fcc7f7100e)) (q (w 0x20fc1be84df0b12 0x173447e451d8fee 0x20544eb856908a2 0x14b62aa854b0baa) (w 0x90205dc0bb0795 0x43210fc2e5043e 0x1504397424191ca 0x16260a786108797)))))) (q (q (q (q (q (w 0x212a0c6c18d0e75 0x22b2308c8a91112 0x2b1415c4623882a 0x84c2b1463b856e) (w 0x1082109c2f906ae 0x2484159450b8a16 0x63233cc41701b2 0x12240c6468390c6)) (q (w 0xc0616a83008913 0x12da36bc54d0dad 0x154c0f144b7859a 0x106e2a7841a83c7) (w 0x1fb236dc2dd123d 0x74c41446ed85b6 0x157e261855e8e27 0x9321e2c4bf0789))) (q (q (w 0xb74315421f843e 0x24e0b08092849b 0xdc216ec2d50f5d 0xb3c44243718aa6) (w 0xe0616683808c57 0x214233ec4c30cf9 0x1c0f8472b897a 0x1cee25f88fa83e3)) (q (w 0x520f3c26303cd 0xb5c10240158402 0x17be26185ee840b 0x90210ec5510439) (w 0x153c10b42418206 0x11860318460842f 0x6ea212c425084d 0x14cc3c041bb8aa6)))) (q (q (q (w 0x7ba213c4d709aa 0x59409e4533850a 0x9844eb413d9566 0xa5c54483bc84c3) (w 0x35c06680d90fc2 0x134426b81fd13de 0x25620fec7e1077a 0x2b3214bc433109a)) (q (w 0x356088810f01aa 0x1542c38acd0195 0xf5a02dc0d500b6 0xa92045c08b09ce) (w 0x392065c28d059e 0x1cba06ac1030c7e 0x784108801d0032 0xa340d885b9112a))) (q (q (w 0xc6200ec19708ee 0xae421683df046e 0x1ffc3fd82e71426 0x39606c8553051a) (w 0xb9c21681b10739 0x1ffc3fd81e30572 0x3642a984170b3a 0xf7c1cc410f851a)) (q (w 0xae4173842d0362 0x105c3ce87ff0ff6 0x43c029828d0aa6 0xe6605f80d90f82) (w 0x2fc1cc85d50bc1 0xe742164399851a 0xe7606c855305ce 0x6a273c3990ec5))))) (q (q (q (q (w 0x1c940b345b98936 0x12644e482e682cf 0x43224cc5530936 0x139a24dc059017a) (w 0x65c33d463f85aa 0x5643b180bf05ee 0x1d2c53d870101a6 0x1e3435a86e28cf7)) (q (w 0x1c9427387790cf6 0x1de233dca7b0e96 0x139e53d874b09ce 0x1f1c273834f0cf5) (w 0xadc4bc82a489cf 0x237c086467b851a 0x18ca397c05f142e 0x290a3c5c417104e))) (q (q (w 0x2fc52147af882e 0x1fb62648a588f63 0x105c319880f0781 0x105c44b855e9003) (w 0x18942a188f8901f 0x2fc0cb86ed117e 0x20fc3fb883a8ddb 0x21842a18866904f)) (q (w 0x71416083a09053 0xa40c181a49077 0xa614289710a66 0x2332299c083125d) (w 0x169c2c7810d03ae 0x2fc3fa83870c62 0xa342a9841701b2 0x8461c18210870f)))) (q (q (q (w 0x15d2127c337049d 0x2fc4ed446b88d6 0x213641f87ae9097 0x21460e983e90dd9) (w 0xdcc08848558eca 0xf5427443738216 0x29ec3b3422d845a 0x111435d43d583a6)) (q (w 0x196c44687670d32 0x148626f84c70a42 0x20c11781230ca9 0x4cc1f380310102) (w 0xbc417c8581025a 0x2dc30783bd05da 0x147446780b3132a 0x1dac38b87f7100e))) (q (q (w 0xc626f84c70ebe 0x13445e89691205 0x131c2dd86010cb2 0x5dc018412384ca) (w 0x1aec091851d11c2 0xffc3b3869d088a 0x1d8c461852107fa 0x1d9c2218265098e)) (q (w 0x152c12340318ed2 0xc4061875c8247 0xe3c46189568063 0xe9c23b843d0eca) (w 0xc43af84f0825b 0x8be32189288267 0x69c2fb821906ad 0x170448081b10eb6)))))))) (q (q (q (q (q (q (q (w 0x1aec26384df045e 0x9941ea8ae915ba 0x86601880c30eba 0x195c3fd871d1285) (w 0xbc409987a71206 0x170448081930432 0x2ba40318767045e 0x30c3ae82650332)) (q (w 0xc423b8add0d76 0x1dac26383d509be 0x2f43d340318ebe 0x4ce272856b016e) (w 0x1cfc096854f101e 0x10f43b28a730ed2 0x18c264875f0ed6 0xc43b783a71186))) (q (q (w 0x203c0998956825b 0xe9c3af876b1186 0x153c23b80630992 0x250c24983a70e7e) (w 0x1340c986688267 0x18c264868f0b82 0xfdc2df8192809b 0x15a4566831510ae)) (q (w 0x13ac0d3804d077a 0x18c26484ad0966 0x1dac1c883890aaa 0x7f2026c7690ebe) (w 0x1fec4a9842f017a 0x18042ff883f100e 0x230c3af804d117a 0x1362a58417074e)))) (q (q (q (w 0x114445e87fd0851 0x105c2a5804d0716 0x4cc461843d0eca 0x30c3ae812d0ee2) (w 0x26fc3b8404d874e 0x10ac217844f0a96 0x13ac2aa81ea825b 0x12d425881338ee2)) (q (w 0x18a4343842f0712 0x223a0c9c0c30eba 0x10bc24786310ac2 0x18ec1c581a10a86) (w 0xef40fc830d0c32 0x2b344ae85af0b6a 0x254c05b80bd1126 0xe9c3af876b1186))) (q (q (w 0x2f606c80c30eba 0x154c061875d11ae 0x18c42f484930eb6 0x14bc4ce81328333) (w 0x1a743b38415050e 0x1a340cc873102b6 0x235c318862f0b4e 0x1fdc41f80c30eba)) (q (w 0x154c06c81a70326 0x17a405e41338eb6 0x13ac2aa81eb0d1e 0xe2425a84b10ee2) (w 0x235c099842f0d82 0x20fc24980c30eba 0x3640d381930fee 0xada05ec75b0aa6))))) (q (q (q (q (w 0x154c3ff87fb120e 0xb42628ae08267 0xc63b580310e82 0x17a424b868f03d5) (w 0x105c24c82b30cf2 0x64e188855301b2 0x13341c88acd07ed 0x179c1de85cd0ca2)) (q (w 0xf405e87208333 0x74c3af81990566 0xc4406c84170ede 0x64c3b482d308a2) (w 0xb43ad88d70aaa 0x2f6061875d0ed6 0xef40f582930b31 0x17a43468213056e))) (q (q (w 0x18c431785f10cea 0x2f409681330cf2 0xc4422881930ed2 0x1dbc3af855505a6) (w 0x1dac01684170062 0x364061875d11ae 0x1d6c2a984450d76 0x1dc40188732817b)) (q (w 0x224c0a1412d817a 0x84c2e285c90b02 0x173c14a8293055e 0x20fc0db81b5092a) (w 0x112c2544133900e 0x72418285430dee 0xada0a1c2b30572 0x50c099853f0472)))) (q (q (q (w 0x169c325812d0ed2 0x18a431685f70bd2 0x105c3af82e70c62 0x1d7446b876b005a) (w 0x111435d80d90186 0x2f43b8875b0aa6 0x90c1c78ae8825b 0x1dc409680310ede)) (q (w 0xcc457440bd817a 0x1dac01680bd0886 0x15e433b40bd8846 0x98c0f3871106b6) (w 0xbc42a5855502b6 0xa0413a412d8616 0x13ac50c8a788267 0x4cc298852f09ba))) (q (q (w 0xc2c096869d082a 0x1d7c38b82df05e2 0xc43b784450d76 0x155405e8a7b0e82) (w 0x1342a580c30eba 0x111435d8a730ee2 0x29ec3a080310ede 0x23443d404d817a)) (q (w 0x238409e86f70b1a 0x93444e809b018e 0x98c2d3859710ba 0x268c34e860902b6) (w 0xfec20a840f0c0e 0xe9c39f86bb00c6 0x2272046c7690986 0x11d204dc0d311de)))))) (q (q (q (q (q (w 0x17fc09e87fb1156 0x230c04d855f101e 0x30c3ae8417011a 0x111435d806314f6) (w 0xe9c39f80bd0e82 0x1dbc02687690a9e 0x1d9c4a18ae90062 0x13604189128063)) (q (w 0x23614484131281 0x68c04dc271049d 0x10602081d0817b 0x2522023c3f3008d) (w 0x91c01d40c38672 0x4b62b988ba8077 0x1caa099c4430f89 0x50e14685e10422))) (q (q (w 0xb3c2a980d90cf5 0x66609987da8327 0x21fc43682451059 0xdac172821f0772) (w 0x686142848906d2 0xc0a0dbc0bf0285 0xeb40e4c9f1066e 0x14cc35441e7914a)) (q (w 0x434382815700a2 0x1b9c41889b90aba 0x3641c3844f021e 0x1f743a787c9017e) (w 0x110c21f872d0fae 0x139a0fec2cf0342 0x1f1c21e87bb02ce 0x66441281fd0f7a)))) (q (q (q (w 0x21f40e441fd8062 0x1f1c3bc88a5075a 0x2a3c0f341c98e4a 0x79e03281a1066e) (w 0x79c108c4430fb9 0x7260cc81fd0392 0x110c39688a50dcd 0x7f60cc806503cf)) (q (w 0x16ac31b80a90001 0xa24209808d00e2 0x43402e86a902ba 0x1b9c24d855d00a6) (w 0x143405f8705021e 0x1d3c21f87c901b2 0x1dd40fe84430fae 0xd440d083e903ce))) (q (q (w 0x7240188199104a 0x1c0409686e2811b 0x1c9421e87bb0a1a 0xc40cc8825059e) (w 0x68604687bd0392 0x6843bc88a50dc5 0x2360cc808d0e4a 0x23437181790f79)) (q (w 0x1c0c0b186e48333 0x29cc3e941a1822a 0x50c3ff87cb0342 0xa3446d80bf0baa) (w 0x6861f4877b1246 0x105c2ae8a89021d 0x15742ce8553051a 0x2340d083e902aa))))) (q (q (q (q (w 0x1df40bc86dc821f 0x66421f808d021e 0x1f72087c08d1436 0x204422784551522) (w 0x167442d87fb0bc2 0x1b54069810b0b3e 0xfa43e480bf02aa 0x43c221843f0e9e)) (q (w 0x1c0a087c08d0332 0x1dec37288dd02c6 0x237436a41a182aa 0x21b20e4c06502aa) (w 0x18c40c185a714aa 0x11544598a05065a 0x1f5436a86e701a6 0x15942448155017e))) (q (q (w 0x110c3e484430052 0x1bfc2744029887e 0x79e20683b90a46 0xa140e482c10051) (w 0x1b40d2886c8053 0xa404641c98006 0x5fa014c199021e 0x2a444a482c50282)) (q (w 0x1b40e889a1066e 0xeea036c44300f2 0x13a40e483c707a6 0x1b443682271372) (w 0x79c40c852f0492 0x29cc21f8489050a 0x2524235817e80db 0x8940d283650806)))) (q (q (q (w 0x201403241418826 0x1f2415d8395060a 0x88c4d08365067a 0xee4284886d0282) (w 0x29cc03685310a52 0x122421f80290422 0x6640878443050a 0xa604681551046)) (q (w 0xa435881790d91 0xa60188823011a 0x2343ed81790ddd 0x117c226406d8052) (w 0x43e289852e811b 0x13ca0a0c0bf0061 0x13141f1417f832e 0x1d3c3d784df06fa))) (q (q (w 0x10c20ccc7bd0f92 0x14fc4f741a585de 0x79e1f88a7c8393 0x291a0fec5d913dd) (w 0xfc41db8091040e 0x63442084af0582 0x10dc28b4091838a 0x2460488841149e)) (q (w 0x251c36e42078efa 0x1943f5877a8427 0x1e143c08207087a 0x231421040918122) (w 0x249c1cf42079552 0x87e3cb80308433 0xc2111c601142d 0x244032874310a2))))))) (q (q (q (q (q (q (w 0x1af4222877c845f 0x19fc467422f845e 0x8e6310886b127e 0x1fb2121c37d0f5e) (w 0x9c42e08723131e 0x19ac35f864302f2 0x29ec0c680310f2e 0xdf426f86b9098e)) (q (w 0x110c41284450d62 0x90a122c22f0122 0x10f43a5874d098a 0xa92121c4df0886) (w 0xbdc2a2853d03fa 0xdf411c8a428493 0xa9211cc4df098a 0x163c33f81c98392))) (q (q (w 0x93617b862510d6 0x1e5c17b80bf0485 0x1a940bc8270849f 0x16ec11884430f1a) (w 0x131c0cb88510c1a 0x24453d822f031a 0x14744414275817e 0x1d2c34d84c507fe)) (q (w 0x228c22182e904a2 0xbb413a874502f2 0x8bc26f824f031a 0x93e12280bf0122) (w 0x29ec12786850485 0x90e12280bf0122 0xc205ec1790179 0x110c37142438486)))) (q (q (q (w 0xc436c8851049f 0x90e04882450486 0x1b42122c8510f19 0x1f144288275888a) (w 0x90c22187570062 0xa263ed82438122 0x1c0214ac8510dc5 0x150441442af90a2)) (q (w 0xff44e942b3917e 0x6645498113077a 0x190445b84410f92 0x1e941d3837d1572) (w 0x1d3c0cb84c70fae 0x9c20ccc0311046 0x1aa4373817582ea 0xfa430685bb0462))) (q (q (w 0x1e440cc86c91556 0x131c0c6879709be 0x8bc3a78031032e 0x24604882430512) (w 0x1bb40ccc43f0f79 0x1b22117c1d312be 0x1b6a117c22f0882 0x74c4af80bf109e)) (q (w 0x1aa417b88250463 0xb22121c7bd0826 0x8b4041852b0956 0x1cb403880a71596) (w 0x48c307407182c2 0x2a4164858106aa 0x1e9439683791596 0xea054c4170fae))))) (q (q (q (q (w 0x24c1aa844f0a96 0x1f7201dc4930592 0x51c217854b13ba 0x20404f803b018e) (w 0xe2403882810152 0x1f5c3be872d0776 0x1ef40488069082e 0x8dc0ff403b82c2)) (q (w 0x15542e181db0436 0x12043f489ef11d6 0x16d42ca81bd00fe 0x43406685850af6) (w 0x14c382803b00a2 0x16f42d28681060e 0xdec1c187fb102a 0x176c2ee858f0dce))) (q (q (w 0xaac28586a90baa 0xbdc41280bf0462 0x1f5c3d28493082e 0x1f2412181d312be) (w 0xee0488197045e 0x44c2a582470779 0x1a1c5398a930fba 0x142c33686010c52)) (q (w 0x1e9420b837d05ee 0x74c4af81970fae 0x8bc3e4803b0992 0x5c4373403b8122) (w 0x1e4401488510d92 0x1cb404885150076 0x7c4195403b8efa 0x1c14354804f01ee)))) (q (q (q (w 0x17cc2cf89591012 0x1b2455582d90f9e 0xe6c3de404f8e5a 0x71407880ed009e) (w 0x13e53987dd05ee 0x2aac16c815b04bd 0xbdc3eb87a50d92 0x31435484470a96)) (q (w 0x29cc3ee81c50f7a 0x13c52780c70f92 0xec3a7877d0122 0x1a41d3851680d3) (w 0xec3a7804f149e 0x20ea027c0910efa 0x1d3c0278791050a 0xc43be80910076))) (q (q (w 0xefc20388b08077 0x244256804f94fa 0x1c614a86b080d3 0x51203fc2450d7d) (w 0x59400486ad0112 0x1c40184081811a 0x1c6436340718886 0x169c3fd8815021a)) (q (w 0x27bc39186810cea 0x51c26e85250142 0x103c35683d7089e 0x2cc015802f004e) (w 0x594040807f0012 0x140c03886b5011a 0x10f407d806909d6 0x1406384450886)))))) (q (q (q (q (q (w 0x15540ec8003000e 0x1b1a015c0910062 0x13a017c7bb10a2 0xac0e6804f83ce) (w 0xae0e980030122 0x55420a844f08e9 0x1fec08582410fea 0x152c312861b0b4e)) (q (w 0x1d2c3a680bf0f5e 0x10f427c8a7b0d72 0x31c01884450886 0x3fa015c0910056) (w 0x140158445087a 0x83c048402b8006 0x110c1d040718056 0x2065398759038a))) (q (q (w 0x1c6038802b0122 0x2263e388510da5 0x1c453984450886 0xae048802b0062) (w 0x1e6c17b8535060d 0x1c3c05f885100da 0x10140cb87d30da6 0x29cc0ec80f901d6)) (q (w 0xc401585150102 0x2243ac40718122 0x124c03882c28103 0x12c02740718122) (w 0x6c241850a8097 0x2aa446c82f7049a 0x231410385110062 0x1e043b984430096)))) (q (q (q (w 0x13e35e8091082e 0x13c0b7812d0db9 0x24438d877b0016 0x111401d843d0076) (w 0x263435f400b8076 0x3bc35886b30d6a 0x13e20b80c70c6a 0x1c0203fc07f0e89)) (q (w 0x105c4c686f50e26 0x1ad438986d88113 0x1454044807f0052 0x1c4c2fd40898886) (w 0x13c04480ef1406 0x1d32027c443018e 0x69c0e5804f005e 0x10f428b89630966))) (q (q (w 0xc422284430096 0x24401580710016 0x5fc347400b8076 0x212403f82f70ad2) (w 0x2fc2aa82c5060a 0x22406982ae8057 0xe840d38a7b0056 0x152c4bd806909d6)) (q (w 0x204c5278081005e 0x2c222843d14e6 0x24401d80310886 0x15a433686868057) (w 0x1ac435a86bf05ee 0xac41284c906fa 0xc1453d802f0a96 0x293c0408555058a))))) (q (q (q (q (w 0x111421e8a731026 0x1a427580310886 0xec048800b12f6 0x1ebc471861a8057) (w 0x1ae43a5854b017e 0x1554275802b0e9a 0xb140408069060a 0x110c21e8a4f12f6)) (q (w 0xc4005844514e6 0xd12005c0910076 0x110c01d402b82b2 0xbdc3f98218805f) (w 0x1e043ba877311b2 0x12e2a585550062 0x1c6c20380150425 0x14141094015850a))) (q (q (w 0xa1400a871b0a5e 0x169c2c788150096 0x1ebc312861b0bee 0x1d0c161843d0ef6) (w 0x124c0188aa910a2 0x2c01787790206 0x1af200ac03b0122 0xec0058015088a)) (q (w 0x5617b80308017 0xdf426481970565 0xecc1288362805f 0x6454389950042) (w 0x21543a640198992 0x1e6c0bc81928043 0x179c2ee87f905ee 0x1b4c05f83f70de2)))) (q (q (q (w 0x1f1c01887dd088a 0xee3e9800b0422 0x16941ce858b0219 0x17542ee87ff0ff6) (w 0x105c06c80bf0ff2 0x392025c2f70596 0xf042be859d0322 0x36420b82ad0eea)) (q (w 0x92411c404f817e 0x1a605f84df05ee 0xee3ee843d0075 0x1c60e0826d03dd) (w 0x65c2f08a251571 0xde01b839c80ff 0xaa4071801f0b09 0x180c15182a505ea))) (q (q (w 0x17a42c7889b0572 0xb2c14682ad0eea 0x2464421401f8aa6 0x22622287c88103) (w 0xf4437340918d8e 0x3543ed828506d6 0x24e0058489088a 0x1b4414280e90d61)) (q (w 0x24e24480930d92 0x1faa04fc1890015 0x24c050c8250fae 0x24401d809f088a) (w 0x1b2403d86e68127 0x27c22281c6813f 0x1b1a049c0930912 0x1fcc0dd409f888a))))))))) (q (q (q (q (q (q (q (q (w 0x28dc2e985f30d0e 0x154c14682ad0eea 0x155417b82cb082e 0x7f444a40a98622) (w 0x1554054847b08f2 0x1aca054c2f70596 0x26fc22784670276 0x314054803a818b)) (q (w 0x1b3435f86d10036 0xc40e98493088a 0x316049809f0016 0x74c24980a90035) (w 0x29cc01d800b0fae 0x1f243c880310fb6 0x25aa049c093018a 0xa7c3bb84530722))) (q (q (w 0xa3415687750276 0x2843e440a98596 0x131441240a18126 0x31622286cd0036) (w 0x27a071c4450d61 0x24e04980a1018a 0x24c04fc43d0d91 0x3161f284fe8143)) (q (w 0x24e04984410141 0x137c28e841d0541 0x26044bf40a1898a 0x6a448688a100ae) (w 0x17042c785a10f86 0x244405c80c10c86 0xab43ba84df00fe 0x13240cb837d051a)))) (q (q (q (w 0x27e220809e80ff 0x1434373812d0e09 0xc401d815101aa 0x356396800b14e6) (w 0x1d3c018815100fd 0x3543ed800b0fae 0x27c3e480930d92 0x4b435940d5904a)) (q (w 0x5e4539803b0a1a 0x29ec018802f1566 0x2c35b80930d72 0xc2074c4450d8e) (w 0x1ae407486d100fe 0x2c22288250d9a 0x24c06a8a7b013e 0x1fc00a86be80ff))) (q (q (w 0x25dc2fa8356813f 0xfec20a869104c6 0x643d740d583b2 0x1fdc329888d06e2) (w 0x1a241de85c1107e 0x1d841c5868f0d0e 0x11d422786111462 0x1acc358816501aa)) (q (w 0x1b1c264837d1036 0xab43ba843d104a 0xc4436481d90d9a 0x29cc01d40198aaa) (w 0x2c04f801901ab 0x1fc35f80930d72 0x6410f86d08033 0x1fc04986b90d7e))))) (q (q (q (q (w 0xc4422287908033 0x1f6a04fc00b0076 0x1e443a78a73043e 0x6404f844501d3) (w 0x1f6a04fc09300fe 0x158433340eb94e6 0x24c03f80e881db 0x1fc00a879081d3)) (q (w 0x1d3c16882650eda 0x1fc3c8800b0126 0x752078c0e90076 0x81207cc28d05a2) (w 0x15a41f284ff04a6 0xa3407c868f1462 0xab43ba84930062 0x24c3a787d7013e))) (q (q (w 0x1e442aa800b0a9a 0x3c4074803b00fe 0x1fe03f8791002a 0x1fa049c21510ad) (w 0x278200cc019088a 0x17940f5407f81b2 0x2c18880d4813f 0x3a6376874e81ab)) (q (w 0x3c60cf83cb10c1 0x3e62f385a50219 0x1ef207dc2cf1005 0xd446a40e981d2) (w 0x246c08685e1046e 0x18c42f485a70b1e 0x10bc47982fb05e6 0x36405f84170922)))) (q (q (q (w 0xa343e487d70aa6 0x27c14d4035859e 0x1354514409f8aaa 0x2fc025841709ae) (w 0x3fe2a982cf051a 0x17543ff84250799 0xb3c14684910ff2 0x78c3eb839c8227)) (q (w 0x1ffc167828d082e 0x1f2446685d50ff6 0x110c00c800b0926 0xc40cb83a7087e) (w 0x2c0b480188277 0x67417988d4828b 0x16c405d82a70196 0x163c509863b046e))) (q (q (w 0x124c0a286310bd2 0xb3c14682ad0eea 0x3642a9813b0062 0xd205dc00b0032) (w 0x10fc22180190926 0x18a201ac00b0062 0xf40a280bb084e 0x2c1568553006a)) (q (w 0x10fc22187c88177 0x109c01b810c8277 0x154c16782ad017e 0x179c2d2862f01b2) (w 0xd405d82b90bc6 0x124c09d855301b2 0x2c01882cf051a 0x4ea01ac3a70032)))))) (q (q (q (q (q (w 0x4b201ac035082e 0x31c21d403782c6 0x9b419780708177 0xca2038c2010382) (w 0x10f43de412d85da 0x10f4074413b806a 0x6401a800b059e 0xa0c4e740e98062)) (q (w 0x29cc05087da828b 0x43446e859f0076 0x514354805f02ae 0x25241a0870501a2) (w 0x10f424480710dce 0x4ec00582cf01d2 0x3a600c8031017e 0x28c43f980c503d5))) (q (q (w 0xb3c03487da818b 0x1ef400c800b0062 0x31209dc791006a 0x14543e785f30d0e) (w 0xec2a685550276 0xb3c15687750926 0xd43de80190016 0xc43c882f70fae)) (q (w 0xb3c03480ea818b 0xd43de80190016 0x10f43c880c50062 0x131439740c581d2) (w 0xd0435387d100fe 0x251c4a48283050a 0x21541be874d00e2 0x1b94394800b059e)))) (q (q (q (w 0x1eec00c8031017e 0xea074c035018a 0x14bc4ce84eb0ad2 0x14f4143841501aa) (w 0x290c3a687d10a6e 0x2024353885500d2 0x177440a85a510d6 0xb3c05f87f90baa)) (q (w 0xd43dd80190016 0xc4074878f05ee 0x176406540d5818a 0x3543e440e98ac6) (w 0x206c38440c5818a 0x5e454f83250076 0xbb417b87950dd6 0x640058031059e))) (q (q (w 0x175c06540d5818a 0xc92065c2cf0216 0x6a038c0711292 0x3ae26280c50fae) (w 0x44c30d82fb01c9 0x1dd405f84171486 0x6400582cf055a 0x44a072c031018a)) (q (w 0xc400580e501aa 0x640628515031a 0x1d4c07240d581d6 0x6416786ed01aa) (w 0xe6206ac0310016 0x18fc00540e5859e 0x35406280350032 0x2c249804a81d7))))) (q (q (q (q (w 0x1f0406280310032 0x1c02089c03501aa 0x59c038803b1036 0xb3c089878d0dc6) (w 0x2c00c80c50062 0x3ac3a58515031a 0x3543de80d5006a 0x57c2b14071806a)) (q (w 0xea421740d585f6 0x169c314886b021a 0x105c2e985cf0a8e 0xb3c14684d5017e) (w 0xc400580d90aa6 0x2352075c019018a 0x1fe418d832105f6 0x179c2ee8a130572))) (q (q (w 0xb74086805507ee 0x154c167828d0926 0x314018800b01b2 0x2fc2aa80eb0032) (w 0xee01d80190062 0x167c41f80bf0f5d 0x31400c80310076 0x156167804e8077)) (q (w 0x1f04036804b0f19 0x6400584930076 0x1c406280350062 0x1e62075ca730077) (w 0x17743fc82f70346 0x2fc02783f70eae 0x3ac3f387db0dde 0x2c00c80c5059e)))) (q (q (q (w 0xec341803100e2 0x29cc3e2400b8926 0xd4038803b0016 0x3fc2dc82b88017) (w 0x12442ea87ff1512 0x154c14682f70ff2 0x1b431e841701b2 0x121200cc0310a2a)) (q (w 0x1c04183859f10b6 0xb6400c8779069e 0x1eec00d82f7017e 0x110c41287c10f1a) (w 0xc428a806d087a 0x10f43dc87ba8033 0x1f1400587bf0f82 0x28f200cc4430032))) (q (q (w 0x2034058403591fe 0xa4429c842904c2 0x1efc01a87c68077 0x110c22780190016) (w 0xf8200ac0150266 0x1dd426f81df103a 0x1a2432284ed055a 0x155448c868b0cba)) (q (w 0x12e451e8687100e 0xfe420f82a4809f 0x1d54018407190b6 0x1e340bc80ae8163) (w 0x2c3df824f002a 0x4cc00c84430f8e 0x11dc01d8a28802b 0x1d8c16c80bf05ee))))))) (q (q (q (q (q (q (w 0x1eec20b801b0aaa 0x1b143c68549087a 0x110c3e087bf0f8e 0x5428a844500da) (w 0x5600c800b089e 0x23423a86ad0a4d 0x2b9438086e302ca 0x5428a806d0f1a)) (q (w 0x10f43dd8417104a 0x1ee200ac0190f8e 0x1f1400587bf0f82 0x5621e87bb002a) (w 0x17e403840198886 0x1cd201dc4df100e 0x11437a40718622 0x11600580c701a6))) (q (q (w 0x114217884d0c51 0x1d441c784170a9e 0x11635c81410016 0xe8a046c43d0e9d) (w 0x20c487809d0086 0x2c3a84043808e 0x27623782be808f 0x11aa062c71d07d9)) (q (w 0x15c404040eb8692 0x1fc41f2845881ff 0x24c2089c5550ad2 0x64415541338cde) (w 0xae425b879e8277 0x3e415c4141851a 0x226418d814081f3 0x5060ca8191059e)))) (q (q (q (w 0x143a0a2c1971199 0x67414e414790d2 0x1174311415f85f6 0x216c40381c882cf) (w 0x5be036879882d3 0xad20bfc1650d59 0x6c412e82550632 0x1144276855509c6)) (q (w 0x4dc09c82b68313 0x4e600587ca826f 0xa2a0c6c27306c9 0x68c372419386fa) (w 0x6a620c87b08347 0x1ca41d381a30891 0x22436380290042 0x1dea010c7d10f1e))) (q (q (w 0x32a014c2bb00fe 0x1a0448c41a381b2 0x6ee2aa858f0a5a 0x1c2a0dec03d1305) (w 0x2fc40441c1882a 0x71e1fe8518838b 0x11a0e4c7b50221 0xfb2023c74b0976)) (q (w 0x1ebc1d7882b016e 0x18b441f86050c96 0xe3c23b854f0c52 0x16dc3268738816f) (w 0x1143ac8451077a 0x10a431987150e86 0xe3c35c80b705ce 0x1d2c4638047088a))))) (q (q (q (q (w 0x153c20b87470ea6 0x1d34005875108ee 0x1b643a78443011a 0x11e2328408808b) (w 0x543a581b70f7d 0x1f0200ac00b059e 0x6140ef408d91a2 0x6164b780ae816f)) (q (w 0x61436886b50d61 0x1b2435b800b0d96 0xea0c2c3370da6 0x12ec494403b85ee) (w 0x183c4c087a2836f 0x194c214838b0e4e 0x1a1c34480df01b6 0xbdc2198455131a))) (q (q (w 0x11f44f741cb882e 0x216c4038a37112a 0x73620b82f70aaa 0x178c14d80dd0c1d) (w 0x189c30e80c1039a 0x211206ec41705ee 0xf41d741cd817e 0x7560fb8044807b)) (q (w 0x1120edc4530e09 0x11143ea406b80d6 0x110c3ea41e38016 0x5442f741e78f7e) (w 0x38403d828d008a 0x7ae01887050dce 0x15d40f8c33d088a 0x7c20fbc10312a2)))) (q (q (q (w 0x208c0f1810312a2 0x1edc0d8806083e3 0xdc02281510d52 0x1b9c0f5807b02d6) (w 0x7c41b48251088a 0x113c2c986310b82 0x2c4a8803103ee 0x208c0f184170206)) (q (w 0x2b6c04d40619196 0x25443be86e702e2 0x18422288cb0206 0x5c405787da80c3) (w 0x1f543be86e70fba 0x2c4a888cb088a 0x11203dc0610206 0x184492409b8d0a))) (q (q (w 0x127424a856c80c3 0x18bc51b864b0d1a 0xc8c15e86290c5a 0xa3420b814b08aa) (w 0x1f6a057c38f0aa6 0x1f5401b801b097e 0x1c1437387d70016 0x254422287d5015e)) (q (w 0xc403d81030016 0x6e41180610aaa 0x208c1c7818905f9 0x1b9c01b87db0982) (w 0x61c3ea87d70e0a 0x114081800b12a2 0x6c0a88061091a 0x1114018807b051a)))))) (q (q (q (q (q (w 0x28f449a86a28037 0x222030c4ed0982 0x26a00dc01b0882 0x11200cc01914f6) (w 0xd3c3e4407b83e6 0x4e204dc1590e06 0x205408940af8aa2 0x1c140ac86c88227)) (q (w 0x52e0ad86c88273 0x11fc568855f0089 0x205430286a10f0a 0x1e0438d861b0c42) (w 0x33406b800b0efe 0x54423f842082a3 0x105c3c080d7019a 0x200408f804482a3))) (q (q (w 0x1be442c834d02a2 0x2c3bf83050e36 0x1e2a08fc0bf082e 0x1b7408f80d3118a) (w 0x12ec05f800b0efe 0x110c3bf86bd0ef6 0x2c222843d00ca 0x2be2a980ae823f)) (q (w 0x106a0a5c14b0d51 0xcec0c641518972 0x11e0b6804682d7 0x19f20b6c4bb0769) (w 0xb340a1417185aa 0x62626984fe8287 0x1c2034c2d900d1 0xbdc0b440718596)))) (q (q (q (w 0x6362aa88b882d3 0x7204bc117012d 0x15543f9401d897a 0xae16c802a822f) (w 0x78e0db855b1495 0x11401684770a9e 0x18b432586050e6e 0x2abc3c583a7011a)) (q (w 0x105c31986290fee 0x112016c37d0976 0x9e4022408d84ee 0x7c613d804483d7) (w 0x1120f9c26d0089 0xa1402241f78506 0x7fe143804483fb 0x112102c26f0089))) (q (q (w 0x1e4022407780ee 0x1ce039804480f3 0x112037c06f0089 0x6fc022406780ce) (w 0x1d603a8044837f 0x1120f4c1e90089 0x7bc02241c38386 0x7b60f6804483df)) (q (w 0x73a022c1f50089 0x21cc09341cf83a6 0x18da0e9c47710f2 0x160c05541f5888a) (w 0xb40e5866d1052 0x15240cb837d082e 0x7616b82f7003a 0x1fdc0db85610f9d))))) (q (q (q (q (w 0x72e21e86368157 0x41a103c1bf1291 0x7d431a80bf0976 0x53c036838f0a9e) (w 0x72c309800b0c2e 0x34c42486f2820f 0x7d431a802d018e 0x2c30b81cb0c26)) (q (w 0x1242107c14f00da 0x83c30a88f1025a 0x7f4036838f020e 0x2fc0e58613029e) (w 0x185c2c481f50c6a 0x110c2fd41078016 0x2c30b8491071e 0x18dc17b81cb0c26))) (q (q (w 0x2b9a096c1f50c6a 0xe3c0a7c61b08c2 0x1ebc23b837d0156 0x4b422185fb0976) (w 0x41c30582d90c6e 0x2fc1b6800b0c2e 0x7d431a81cb0c26 0x17ec2218636820f)) (q (w 0x7d431a810710a2 0x6c3c941078062 0x832096c00b0d96 0xba0e5c1f1040a) (w 0xf40f041f585ae 0xf630085bb00ae 0x41a02bc2f7147d 0x26009800f0012)))) (q (q (q (w 0x28a007c4ef038d 0xda2009c0a7007e 0x50c3be40a7866e 0x15c418e81bc8287) (w 0x1a1c24f84a10d42 0x152427686470cb2 0x69c08041c78aaa 0x1cc31b80e7058e)) (q (w 0x12ec1c7805100d6 0x1ea073c00b0faa 0xb203dc1d511a6 0x1ef400587d5018e) (w 0x386070802c8203 0x78600587d50f7a 0xf22106c5b105d5 0x285431c80c110e2))) (q (q (w 0x11dc0c78031024e 0x7c40ea420f8976 0x16d44388a568423 0x205c0b686390e92) (w 0x83c10887db09be 0xb41be80df01b6 0x1f7438f84bb01ce 0x1c140f0877d010e)) (q (w 0x1e443eb872d0f4a 0x1ef41c7854f0036 0x40420b800b0faa 0x21e44398816841f) (w 0x1ac10887db06fa 0x2c3ea81a703a2 0x7ba109c2010f7a 0x27cc22d421583e2)))))))) (q (q (q (q (q (q (w 0x22dc3fd86611152 0x9a41ff83b10bfe 0x1e9402880770d52 0x83c09a838f0fae) (w 0x2c3ea87bd097e 0x1aa210cc01b0f22 0x8640f681eb0326 0x1df410982150fb6)) (q (w 0x2c3ea8565107a 0x4043de801b0f22 0x2c43ed41eb841e 0x1f543be8213042a) (w 0x1f7400d87910016 0x13b425340b183d6 0x842109c4bf0d42 0xc1410987db01ce))) (q (q (w 0x2c416381a7115e 0xe3c2a781eb0fba 0x40400587d50f7a 0xb2c06e40b1841e) (w 0xbdc00f864e81bb 0x1f543eb803110f2 0x69c2b3877d0016 0x1ef400d87910e5a)) (q (w 0x15a00fc0b1041e 0x6c3c88119122a 0x1f543aa821881cf 0x7ae00d87910016) (w 0xf3c04b83430fb9 0x1f6c0f78251040a 0x1dc31b811d03d6 0x1e9437380e700d6)))) (q (q (q (w 0x1e4400587d50e5a 0x40420b87bd0036 0x7c058820f026a 0xb243be406b8062) (w 0x1cb4058801f00d6 0x1df200fc20f0202 0x12ec4a6406b858e 0xb2c14682a308ee)) (q (w 0x1de0c7803105ee 0x22a42aa882b08b5 0x1fec4388665116e 0x74c31c86410562) (w 0x12ec016837d024e 0x153c3eb87a508ee 0x2c3ea87bd071e 0x63c1078135082e))) (q (q (w 0x46450a4097803e 0x63c04b806b03d2 0x1f541078135003e 0x40420b87bd0016) (w 0x784438820c803f 0x46431c80390002 0x285409381d30172 0xc423b84bb005a)) (q (w 0xe3c2a787a5031e 0x105c00587d50f7a 0x7c03980170202 0x36c09f816c8003) (w 0x1f6c01684df01be 0x21c3ee871f0422 0x153c3eb872d0f4a 0x105c00587d5071e))))) (q (q (q (q (w 0xff422d4017802e 0x136426f816d0b36 0x11dc1c787d70f4a 0x159a01cc37d0976) (w 0xe43ed406b8422 0x1cb400b870500d6 0x6c3c8800b0faa 0x7c03981010f7a)) (q (w 0x1cc000807b0002 0x111c005801f0006 0x193c2e088a08003 0x17ac437838106a6) (w 0xb5c1c784c30362 0x22dc41587d8802f 0x1fdc01e801f90e2 0x30405c86390c82))) (q (q (w 0x65c0fa820b06fa 0x1e4408187d705ae 0x1ef4261854f0036 0x1f5423b8001088e) (w 0x2ab2000c0310016 0x130c2a781b31422 0x13b40dd4039871e 0x1ae1798836807b)) (q (w 0xb82033c06713bd 0xa3c4da835f0626 0x133c0e680bf08a6 0x202a039c2f701a6) (w 0x156c51482910412 0x21c449f855909ca 0xaac1c185d50bb6 0x11dc25e819710ce)))) (q (q (q (w 0x14a03dc4170a9e 0x153c06b839711de 0x1640ca883880a7 0x275c11d897480b3) (w 0x11dc45a85691042 0x122a043c5550a92 0x139449e84e5033a 0x1240e7409785f6)) (q (w 0x7f413f8347150a 0x12619b836502d6 0x2c6110822703a9 0xef2000c0010f91) (w 0x69c4be40df84ae 0x287c235800881cf 0x46604a80088203 0x46c2ab829305c5))) (q (q (w 0x9ac2e885a90afe 0x1c00681068237 0x15844aa40078022 0x460fb835c801b) (w 0x1e400882070089 0x7cc49b401183ee 0x1b22022c17906d2 0x260433840018002)) (q (w 0x1eb208ec3130612 0x46405241278086 0x22052c161010a 0x7fc04280a50816) (w 0x1342368152810b 0x58407b840b012a 0xe0c078404d800e 0x29642d8a80812b)))))) (q (q (q (q (q (w 0xeac0d7838d0c1d 0x167c30088770222 0xce2a8803281e3 0x1b2421f88510f79) (w 0x11a4093823e8233 0x8a093c00702c2 0x104403783770116 0x1340938009010a)) (q (w 0x10fc00581ff02c2 0x2ac2cf402381ee 0x8c35481c5009b 0x2c3ea843f0f7a) (w 0x8e3ed86c905b2 0x15c18881130ba9 0x108c09a80230efa 0x152455587a50fae))) (q (q (w 0x161a011c00b0faa 0x3d442d87a303ba 0x115c2f980cf0192 0xc5c0158959136a) (w 0x8c3828139031a 0xb6455587a505ee 0x432011c1190d92 0x1dc0f680510176)) (q (w 0x2c3ea87bd0086 0x17742d286c905b2 0x24ba015caab00ae 0x19c0e8802b00f2) (w 0x7c400581610106 0x7140cc402b8efa 0x17742d2802b0d52 0x28044e5877d00ae)))) (q (q (q (w 0xb64555846f013a 0x128a015c0070d92 0x31c1ee82c7034e 0x42c404825b07b2) (w 0xdf42cf864701e2 0x11dc3de80ab0976 0x4e4019877d087e 0x8c3ee802b0e0a)) (q (w 0x1e943eb87db0232 0xb64555800b0faa 0x1a43de40238d92 0x1104011843f0d92) (w 0x10f43734023887a 0x214436440238046 0xae3c8851500da 0x49409840438046))) (q (q (w 0x1f40138025000a 0xbfc0c181c303aa 0x5d454282c70406 0x178a002c00703fa) (w 0xb3c08a80258156 0x1c1400280278efa 0x1b243ea86e7006e 0x10d43c8806d0086)) (q (w 0x15940058023087e 0x5c2002c0070a2a 0x176c3ff85bd0282 0x10e0d885490baa) (w 0x422026c04d0221 0x19e2cf860106c2 0x14a429881bf0301 0x6dc0c784dd03de))))) (q (q (q (q (w 0x17c03387f7104e 0x22940ba81550d52 0x2c3ea84bb03fa 0x1c28a806d06fa) (w 0x1b9c01b8705004e 0xac36487d51556 0x1454002879100da 0x1c2b2800b0046)) (q (w 0x9e0118790800b 0x21a015c2fb0275 0x23d41798871102a 0x130416d868502be) (w 0x2c3ea87a50fae 0x344cc81bc806f 0x12e405b898505e6 0x191432e8919006a))) (q (q (w 0x1a1c344868b100e 0x15243d287d7147a 0x1f6c00587d509da 0x1c12006c2ad0aaa) (w 0x116201ac45711ce 0x108c0508035038e 0x137c15687a50fae 0x11dc25c8555012e)) (q (w 0x340cc800b0faa 0x77a006c7db006e 0x13c1ef83db061e 0x25c07482f310ae) (w 0x13ec23b84b909be 0x1554006877d059e 0x1f5455587db09da 0x9c3eb87a50d92)))) (q (q (q (w 0xb12002c00b000a 0x3619b8a91086a 0x50a013ca610aed 0x2fc00587d5001a) (w 0x15bc024400d8d92 0xd6003800b03fa 0xd43ed851d0445 0x1f5425d81750d52)) (q (w 0xd6003837d0016 0x16c31281370159 0x6a438287ab0b02 0x20cc30783bd0832) (w 0x1804323821d1056 0x25405585e30b3e 0x1df414682cf0aa2 0x11dc25d837d006a))) (w 0x1b9c006843f0f7a 0x1b243ea87dd017e 0x143c887d70f4a 0x2c0230016)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15034138648),(2,123159731961909),(3,163),(4,14631420108),(5,231),(7,111225344855152483705151561),(8,497710233474106272179545055272),(9,7674638256168252833927),(10,8301935592680882348057),(11,31133049917344037328035881),(12,1013372043397660725),(13,1581209),(14,21103644626026187780689317257359564841),(15,39191117915449222635267775642300054380808723546116),(16,1148535560240545856),(18,11474338724744893210649),(19,9408920467961177161871),(20,963870386418819095),(21,11363446580124294914068),(22,56630687899670),(23,328793562680729620),(24,52),(25,3800322043400073502745),(28,255045269985471699173832384519),(29,15385093521410626093109),(30,6267579038454410225365020440010805),(32,1035927981531652233),(33,51344007465686460214930986561232511001),(34,8301904132361858293800),(35,123708950962321),(37,262474119146958555059021324313),(38,255037713055270348241242325000),(41,255041945254883207022934917127),(42,32039744282049511516610585),(43,1387144423049437204),(44,2109519168511405015395447467048965),(48,38387564200847578019323945),(50,12214403126),(52,508946894429790233),(53,1387141124581662740),(54,12952928328),(56,38387748497130087656980502),(57,18777495591301440291839982649506783257),(58,110510113595432),(60,110510650499112),(61,2150190459931741670357719591493652),(63,963857185367072791),(64,7707617740913359772144672207970350),(68,14362550358),(70,106114751766568),(72,14362001432),(73,7220800293624010394679364599365678),(76,131402243891334),(77,77076917031102172746752025),(79,4685968426419056189462),(82,15384877322239427846164),(83,1148524020133920928),(84,262469585158594638189578067999),(85,15385048468371318153241),(87,14362271799),(88,130303738839080),(91,4686022496006085263430),(94,77077876451004021784985757),(97,7121303503895436451997),(98,6936846558870249725474672803520521),(101,18135916674775919785852948),(106,114859316607209121102839853),(110,2576158205552777775641736742625333),(111,34156065465173959791558705),(112,463918595274367007),(113,15100772376),(114,60449501038489697494835225),(115,886415545135228242131799433289),(117,140202430881951),(118,4169292960818646032401),(124,2393462999139871937875617673019400),(125,292172589650934328110566522900),(126,8301904124665948029087),(127,34897589233779776067310530576057350097992923234357),(128,9408924968810817503391),(130,812120100536059364813488463895),(131,9798992004),(135,76775681912114757928091822),(138,11437553313092724842521),(139,945882908765604155573318123567),(141,38091635408957801329105467993837438745252471128080),(142,3434459051264739919553383298381548862255972356),(143,8301904132912955441205),(145,14094852773211485651023),(148,6383316631413488566420),(149,62569327548896197049720968),(150,6845628440),(151,508963386433118249),(153,58337681383401670298542230),(156,1008893188150665249),(158,1013398437045190677),(162,1387138925356982297),(163,1080995317645164727),(164,76775681939148451595346096),(165,1008889889078911009),(167,4639019163724903049559220443529630663724941337),(168,1612350795918532687),(179,9408924968811823866001),(180,15385070981971408494612),(182,486445390913790025),(183,131948912115776),(186,869295344269369489),(189,31133049957871486172020743),(191,8892344075503711543453),(194,869299743725125656),(195,548888),(196,4132570628149905735726),(197,1013416030842953887),(201,508963387641176081),(208,529896674200279155709548339225),(209,26296350433634148407255060),(210,11363487115820214427673),(219,195720318345289),(220,10846928735012546469894),(224,1085491220153884817),(226,84627500890423569485602833),(228,13613949345570645770248),(229,1085469776657268776),(233,3837386685926860963876),(234,96768030212136),(236,15099961385),(237,1008893184325640271),(241,69293230110292622596917863568260767765),(243,15435874376),(246,792724804889280552),(247,96768164659240),(249,106114751782952),(251,106114751537192),(254,132504104607784),(255,132503030603816),(260,2150190453584401461496005454520324),(261,1603338097092108329),(265,314472437459593292941881753638),(267,2109625640724585885447466298687510),(274,1148524020670759074),(281,26296534923593984560586777),(286,126941269622481847775969294),(293,557139212270719285252192338054),(295,15100772424),(314,131956495745048),(318,8892402629996791210129),(331,38386604799000266645168153),(332,13208440776058034905161),(334,4169428064409085190180),(349,819741999438700567),(371,12617964804669589348377),(372,7121289989798019465361),(382,4685981958111276752969),(384,3800421132487614603289),(387,84628017399257631876653076),(396,262472003194705813433917751340),(406,869299743725289634),(409,71632692176327010542977032),(415,38387564205347329960124424),(421,6653125571957956327228293180325929),(423,140202833535135),(441,8296198800612104815408404765024276),(458,126456051982423),(466,1035945575865442438),(478,224307486244930),(480,10330505473189956755478),(481,6936896081005993981052673585299478),(482,108203546837467422681391177),(501,8377088302537625830236600247443526),(503,1860056472676524094),(507,235851083227156),(512,292182262238096372811765547016),(513,1085487370991116421),(531,1878101108091347026),(540,15089733919008555704326),(556,3911137632875260166174),(557,4649056940367345631262),(560,68623504908040331697814292930874253321),(561,2109509262572796317214229072609288),(568,1148550410023714975),(575,3911061064534164914182),(584,3210048753788418170905),(621,15384890837986582110233),(624,4169455095903125192750),(625,2576145826152975204138546903777321),(635,4685864843627626668057),(637,38387896242220013063675951),(640,108202919607636519910301769),(646,4685864838679824343071),(649,1144045712428351662),(654,1878063174000386068),(669,72845455265533977341075592),(696,7748791630851748451635522859499567),(706,1823994134176776196),(707,1842008532686258180),(711,3547445),(712,139651399532613),(713,12618036868861838114889),(717,32644834493759068150743108),(722,3514649),(729,3252519),(734,3481897),(739,220459195547714),(741,9408852893621573304462),(742,222658218803266),(751,123707272527926),(766,77077212197062438848536726),(770,3481929),(775,217710416478274),(783,1148550411231420561),(785,1085491220153868433),(789,26296424243129542303227924),(793,12618036865013211799574),(798,123707943616576),(802,3449191),(804,8855337958878606925848),(805,3481959),(809,3449175),(814,3481969),(815,11363487112520941248532),(825,419245489656327940694835022079390155702278),(843,140203907621071),(848,1720444884228038718),(854,1085491220154261664),(865,314473646385412919117069566022),(871,106115624206369),(874,12953329694),(875,1720444884026351671),(894,38385793119740276307787798),(911,1148518521837469846),(913,900803498021822473),(924,8296352310013454361379438493581316),(925,314470925933311839435676106760),(926,1873554075674026022),(954,1491011),(961,314470925933212750347397169200),(977,15384890835237534605332),(983,186922815791124),(999,15384913353235671457817),(1004,3911061037592707383300),(1008,15089828501747556081668),(1012,208914457518133),(1019,3416421),(1020,1387141674270367769),(1021,3383639),(1022,2810185),(1023,3383607),(1024,31133049917337439318515734),(1027,3416445),(1031,31133049917345685655724052),(1034,3383679),(1039,869299742987010207),(1045,7261914762440218286556985017573444),(1047,9408839372378203242655),(1050,11363464596172608536595),(1054,140200014766230),(1059,314468810017979600957679714348),(1060,106115154305174),(1061,292182262238096388205599514649),(1064,40135731519513),(1065,711652309847171095),(1066,963817604156563481),(1067,3911061060685136248876),(1068,869299739899117598),(1069,3416373),(1071,2793781),(1074,2924885),(1076,16040517807),(1080,3383655),(1084,1612345297286537254),(1088,13208692972138535657495),(1092,3137879),(1093,1080990367828746281),(1096,93696436884977388666396697),(1103,124825649627337670323806215),(1105,7121267467951591915677),(1107,109964048244800),(1117,869291495978688669),(1124,130870057148278909912268808),(1141,14905446628855839596585),(1142,2109509262572796326225276819390472),(1145,215426352397754669868924583958),(1147,140203706032311),(1150,14905541226988472623148),(1152,732894658104826098746225115161),(1154,9408852893621774704797),(1156,208915397484604),(1157,12281438231),(1166,113260906021007),(1173,84626873593024926529536017),(1174,9408708775684919787665),(1177,314472437459624835183314337840),(1180,1720506464261365878),(1181,15348159487672958091272),(1187,8301904124666082246813),(1188,869298643609600157),(1191,12544686795606588915732),(1194,7464206541237527728224084374716460),(1195,32644834493755219658702856),(1197,2393604140929220610521119093817382),(1200,123707943551000),(1203,126458937524248),(1206,314470925933248783541657018376),(1209,8855401035659521876039),(1214,886400735498763035596462563366),(1220,767558489956262898957153460249),(1229,487305287165304300059648064112083654426654),(1259,1720444884563640414),(1260,77077913403047209287803025),(1274,314470925933311835585707646984),(1278,126034354058990271072772149),(1280,1148550411030225055),(1282,1540287703718486038),(1289,11437373172956055117849),(1297,1148548761964232863),(1299,2393539759583294864682998514761748),(1305,15680200877151237996552),(1308,1387144423049437209),(1309,12618144951404268347417),(1310,1720444884228038750),(1313,186922480246804),(1316,123705796321361),(1328,131957436235919),(1348,1860051524471373874),(1352,140202632290487),(1353,99135754523020228232028167),(1365,15033630741),(1366,103367511400510442348732423),(1368,631421964071222995437049077910),(1369,10470227989),(1373,1013398437381013534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569932 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x3ec179831f10ad 0x3441de84390196 0x10e417d80ca801b 0x3606883bd001a) (w 0xffc0ab81c90a3d 0x215a011c06304ce 0x64401ac85b00d6 0x2fc1e084630b3e)) (q (w 0x20d42c3403780c6 0x215c0d581950ac2 0x1ac48081e50a36 0x216c2de865d0056) (w 0x18c05f859f0b46 0x24ea015c3bd0996 0x1261be84bb0156 0xcb2027c8690a25))) (q (q (w 0x16e00388a3011a 0x12024c05f0091 0x892002c441087a 0x1c40f4067800e) (w 0x1de00388ba80df 0x228a03ec0071291 0x1c07e4083800e 0x21e003882e810b)) (q (w 0x2762045c00705d1 0x1c4a34095800e 0x276003832c812f 0x5d2050c0071209) (w 0x1c06140ad800e 0x30e003892c8177 0x4ca05ec0070179 0x1c02240c9800e)))) (q (q (q (w 0x460038010808b 0x1c7a065c0070395 0x26413e4007800e 0x8a411580130146) (w 0x22c1b48335013a 0xd9a009c41502fa 0x1dc0b1808d00de 0x5e402d804480df)) (q (w 0x7bc02081d480b7 0x1bc05d80448083 0x21c407383ea8117 0x24a04cc38f09da) (w 0x1a2c48487e90ae2 0x192c33a86390cae 0xa6423b809908a2 0x24e26f855505fa))) (q (q (w 0xf0401b84f50055 0x3b402c402b8996 0x35c06687e108fe 0xef405f82670056) (w 0xae03184cb067e 0x201c40a865d01fd 0x15542cf859d0b46 0x227c0dc84a0806f)) (q (w 0x16cc040867510e2 0x8dc1f740598c1e 0x9644aa895b0cae 0x155402c81fb03f2) (w 0xc9c350405989da 0x19d42c7881500d6 0x17b42aa80810d02 0x114436140818b8e))))) (q (q (q (q (w 0x114405b40998726 0x232204ec5550726 0x25540ae866300ba 0x7e412a81ad06e6) (w 0x1304040803703f6 0xde2e385ad077a 0x115451d88891479 0x18a439c4081882e)) (q (w 0x1e0c47e80a50336 0xa9415580df0522 0xbdc16c803d034a 0xef42e68417017e) (w 0x1fec22d8a04807b 0x28e424885d50726 0x5fc08040a385ee 0x35408d40a58692))) (q (q (w 0x8d442d8807016a 0x1bf404f85e30c56 0xa3406c88910622 0x27e2aa82f705b2) (w 0x2d617b82d90f9d 0x164c091818913ad 0x17cc3148687022e 0x6c410b40b78a96)) (q (w 0x1f205dc28d059a 0x1be03b806f03e6 0x105c0b486290785 0x15c42f87ae80ef) (w 0x29623380a480af 0x33e366801b0f29 0x3463cd801b0da5 0x23dc54883f5028d)))) (q (q (q (w 0x119c19e802681ab 0x9e06388530b96 0x1b5c2b1845109c1 0x163c40a8681147a) (w 0xa3427d82a50baa 0x1eea06bc55509da 0x3c42b40df80d2 0xbcc17d81b50cc2)) (q (w 0x124447983f70ac2 0x105c14682cf01b2 0x266a007c4bf071e 0x5b406980930c8e) (w 0x11dc26f802d0a3a 0x1b8c25f800f0dba 0x153c37586e10886 0x6c358800b0dd2))) (q (q (w 0x14372801b1566 0x38e03480e281cf 0x93a01ec09d0079 0x1b9c07386df01c6) (w 0xcec03e409d8dde 0xcd42ba407d86d2 0x1b1400d878c81c7 0x114412e831881cf)) (q (w 0x18427d84e30426 0xe3c0d8854f0aaa 0x1bec00d86b280c3 0x1c40ad809e81d3) (w 0x36416c82f7052e 0x27e00287c880e3 0x290a076c0d90059 0x105c05f81b710ca)))))) (q (q (q (q (q (w 0x2c04f87d509be 0x3c600280010f7a 0x215c42383930d85 0xbcc17d8555082e) (w 0x35e2aa80d709f6 0xb3c42581db0019 0x7dc03e80c2801b 0x1f740aa81570d52)) (q (w 0x1c14006806f0e0a 0xb3c0bd80d700de 0x2aac3eb87a5051a 0x2c3ea854f0206) (w 0x12e402c400d882e 0x1e9422884df08ee 0x44354854f0fae 0x1f540408705066a))) (q (q (w 0x46006877d0016 0x194c21680c71091 0x153c0088a3d0d12 0x1c14006877d082e) (w 0x4600587d50102 0x1df400880d50fb9 0xda006c00b001a 0x4bc16d854f09be)) (q (w 0x105c2aa80990102 0x113c06384008023 0x1c1436a80e30192 0xcdc00587d50a9e) (w 0x6440d68034806f 0x118c476859f03b6 0x34c49581570802 0x1741338037026a)))) (q (q (q (w 0x443ee80ad0d52 0xb6c260812f0efa 0x1e44555854f001a 0x27c3ea87a50fae) (w 0x3c404e800b0206 0x41a006c0050002 0x1ca01ac83d01de 0xef201bc2d902b2)) (q (w 0x67c066873902a2 0xa7403b86290c8e 0xbdc26f84b90076 0xdc20b854f05b2) (w 0x1f5c555803d006f 0x40c3e487d50f4a 0x36006800b000a 0xd641e80f30069))) (q (q (w 0x1f6c00680050001 0xcec0468096801b 0x944c4403b80ce 0x1c0c14680af059e) (w 0x16c04583050ef6 0x1b1c3dd878f008a 0x2c00280890f96 0x1472012c00d013a)) (q (w 0x1dfc50985e3098a 0x2fc022805b060a 0x2c09687bf0f26 0x18a4213800e80b3) (w 0x105c15682e70eea 0x3e05f838f0a9e 0x1dcc03782bb0059 0x2740068059001e))))) (q (q (q (q (w 0x24c3cd400f804a 0x12fc2a786fb069e 0xb202ec05b0f12 0x1e5402e406781a6) (w 0x164007805b00ce 0x3e04e800d004a 0x176074808b12c1 0x19e00d80e10d79)) (q (w 0x19e03380e10ee5 0x174033805b12c1 0x274006802500b2 0x543bc400f801e) (w 0x3c073878d00b6 0x34221800d013a 0x1f4c050807e801f 0x5140d8804301f2))) (q (q (w 0x76404e828d015e 0x1f2c3e687a1001a 0x5600280630016 0x25b4011838d08b1) (w 0xffc2a484ed1266 0x2f412886a70fa6 0x543bd8083015a 0x1eec3c7806302f2)) (q (w 0x143d087cd0f96 0x222c00681d9013a 0x5605f800b001e 0x2b43f2802b0d55) (w 0x1e4c02a877f017a 0x7643d487df0f7e 0x26423f40238016 0x288a012c4170aaa)))) (q (q (q (w 0x1e1c42c85cb14c2 0x34c014880f004a 0x1dcc3c080c7019a 0x2c00283011002) (w 0x340ec841700a6 0x1de2015c0bf001e 0x54011802b01ca 0xae04e800d001e)) (q (w 0xcd442c89f50d29 0x20c05680c904a2 0xd245584043855a 0x1bec012879b08ce) (w 0x2aec00580430f2a 0x203c06380cd01a6 0x105c02980631002 0x1f1a012c0bf03b2))) (q (q (w 0x1e743c680bd0022 0x8c01580250f82 0x3404e80bf002a 0x9c0684011801e) (w 0x6c35e80610176 0x33c0c381d90016 0x564b0812d071e 0x1c8c06880c70e75)) (q (w 0x2b405e80c90c92 0x39c00d8179030a 0x39c00a8961025a 0x1444580110122) (w 0x3c006809d0016 0x37c007c00d0886 0x110c00280890d8e 0x1a43df4011801a))))))) (q (q (q (q (q (q (w 0x191c1e240158016 0xdd43ce84db0037 0x5a400d402386de 0xf426884d50f82) (w 0x2fc16c82f70046 0x8e05f80368037 0x963e3834f0e01 0x6e00a801b0045)) (q (w 0x1402011c0690f39 0x1f040b484bf0c8e 0x6c26884d309aa 0xb6405f80150046) (w 0x259a00ac011001e 0x64c348401b8016 0x166a011c17302ee 0x11dc1be816d1492))) (q (q (w 0x8c1c784bf09be 0x3c00880150036 0x3400c809d001a 0x28a008c00f05ee) (w 0x8cc3ba85d51512 0xab41468a3901b2 0x562a7841705ee 0x3400883a70031)) (q (w 0x1432007c00f05ee 0x22c3c2870d059e 0x764017401180b6 0x5bc05f80110033) (w 0xec02240118f32 0x443f780190037 0x4605f816f0f32 0x5a43d184870555)))) (q (q (q (w 0x12ec0a787ae8033 0x124423b837d0156 0x2c3f189730f8a 0xb6417b80bf0f66) (w 0x27400287d10022 0x34221800d001e 0x36006800f04ea 0x62c04282010081)) (q (w 0x1ffc08a8703001f 0x2c15687f90baa 0x11240fe80210fa6 0x40c28a806d074e) (w 0x46002800d0f1e 0x4417681a106d5 0x7f401087d30ef6 0x3428a80050f1e))) (q (q (w 0x4402d86e48023 0x1e3c03683a70892 0x3400281030a2a 0x188c49c852e8023) (w 0x714353841503fe 0x2d4372859f0d0e 0xb6400587cb0a92 0x3400280110f92)) (q (w 0x71430f86a68043 0xcc2ee87030b4a 0xb6400587cb1472 0x1f4c00680110f92) (w 0x14c2011c021000a 0x10540ff80070162 0x17c08586a7018e 0x2ac026859f00a2))))) (q (q (q (q (w 0x1f4c011877b0136 0x2fc00587cb0042 0x1400887c905b2 0x110c3dd4007801a) (w 0x143e480070023 0x1f24008800510aa 0xc143674007800a 0xdaa008c62b0346)) (q (w 0x143400882ed0daa 0x1b72010c0bf059e 0x40c224811f008a 0x145403683a7000a) (w 0x1c00681fd0042 0x12ec02f89568043 0x1a4c1c7847706fa 0x4c0a484dd0dd2))) (q (q (w 0x2c2b2802100b6 0x40c22481fd000e 0x145403683a7000a 0xc1407d4021801a) (w 0xbb41b5836502aa 0x1b72008c0bf0022 0xaec00887870036 0x460058395001e)) (q (w 0x7f45488473014d 0x12ec02f83328037 0x1abc0a4838f08ee 0x4c00d87e50b22) (w 0xe9c22480210022 0x2c002806d03fa 0x1c00681030a2a 0x18f2009c7910023)))) (q (q (q (w 0x1e4c003877301da 0x6e00980110016 0x18841c784611465 0x1e3423b84bb0c36) (w 0xab422188a7129e 0x1e243c980130036 0x2fc20b800b0022 0x141c0044011800e)) (q (w 0xe941c283ba8027 0x11c400180750012 0x3ac1a480350806 0x1c400a40038016) (w 0x14543be87d50fae 0x1c1ca8011001a 0x48c062401b8016 0x167c31486870222))) (q (q (w 0x2fc20b82d9016a 0x113c0e0869e8043 0x2d401080b702b6 0x1dfc3c086f90bbe) (w 0x1454005829709ee 0xbdc20b82d9001a 0x6c3ba8011000e 0xfdc00a804a8043)) (q (w 0x28e42ea85dd1512 0x5605f8417051a 0x11d434f83fb0091 0x1b740b284670c3e) (w 0xe3c513802905b2 0x105c16c800d000a 0x1e1c3bf801b017e 0x440058395002a)))))) (q (q (q (q (q (w 0x540328021000e 0x1c008800b072a 0x1ab400940238042 0x119c20a8167012a) (w 0x56c36e86f90d3e 0x1e1c011815502b2 0xe5400d8021002a 0x4400680070016)) (q (w 0xd64485810a8027 0x6200ac5f30b3e 0x2fc16c801510b6 0x56009801105ee) (w 0x1c1c18387cf0b3d 0x6617b80bf05b2 0xb1c0d380ab0e79 0x4ac087401b818e))) (q (q (w 0x104c03c81ff0a76 0x2c22481390296 0x113c311402182aa 0x1ea437486ab016e) (w 0x220431940238a2a 0x2d431486470046 0xbdc20b82d90016 0x1594010800702b6)) (q (w 0x40c0088013002a 0x14ba011c005001a 0x10540ff8047009e 0x110c01187010d4a) (w 0x2c00285650042 0x564009800d0206 0x86008801502b6 0x11243ee80030271)))) (q (q (q (w 0x12ec30081048007 0x16441c780ab005a 0x6c01640238fca 0x2c011834f0032) (w 0xc221802505b2 0x4c00a81590042 0x340038103000a 0x110c3c840038022)) (q (w 0xa008c06d0f1a 0x2c0f3401390a2 0x4c00840158026 0x1ea008c00d0a2a) (w 0xc16d80bf05ee 0xe0038011002a 0x1e3e084430fad 0xc3ce84430f49))) (q (q (w 0x242001c013000e 0x1e0028003002e 0x3e156800f10a5 0x3c35e81850589) (w 0x1afc0fe802d018e 0x422286cb0122 0xc005800d000a 0x247401f81ec801f)) (q (w 0x59c0a6824b0252 0x2404380cb0242 0x1a5c3568a010bfa 0x2cc09e8ab308ce) (w 0x15c05488530da6 0x153c366818701ba 0xb4063800f05ee 0x422286cb0122))))) (q (q (q (q (w 0xc005800d000a 0x27f40f187a28013 0x74c43c86470fee 0x2435e82c7034e) (w 0x11dc01684bb018e 0x153c00782f706fa 0x105c00584450d96 0x1400180010122)) (q (w 0x19040d9801e8013 0x2e406081d30c72 0xdf40cb820b08ee 0x4b42a784c3005e) (w 0x240ec8091019e 0x3e00280030002 0xc00580070d95 0x3c0008009088a))) (q (q (w 0x8f2003c0050006 0x191427e88eb011e 0x11fc2c28673023a 0xa441048039094a) (w 0x197c035837f0a86 0x61c42d87a3054a 0xbdc00081d9082e 0xe3c2a786cd001e)) (q (w 0x1b2c26180050122 0x4600480030016 0x36c311847f0695 0x18cc556844f08a6) (w 0x105c30086290b26 0x130c1c7854f074e 0x2ab43fe8a928027 0xa8a00ac4c30a9e)))) (q (q (q (w 0xf742a1897d03ae 0x192c1d583af1056 0x114c2c9862d0c0a 0x30420f80150fb2) (w 0x4c42d80110172 0x105c35880a50d66 0xbdc00081d9001a 0x1c35e86cd001e)) (q (w 0x14048838f0a9e 0xc00586cb0986 0x130c00e86d30012 0x61c00586cb0d9a) (w 0x2400280030122 0xc0008445001e 0xc0004007800a 0x1b142218001800a))) (q (w 0x422280070006 0x62 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h42 h46 h50 h62 h64 h92 h108 h122 h124
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R u122 (R u108 Z3090 108) 122) 124)
  have u116 := (R u124 (R u122 (R u108 Z3092 108) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569932 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1060 85),(R (R Z2035 u38 38) u48 48),Z3653⟩,⟨Z284,Z1224,(R u50 Z2553 50),Z3879⟩,⟨Z563,(R (R Z1548 u90 90) u126 126),Z2837,Z3969⟩,⟨Z830,(R u50 Z1728 50),Z3321,Z4059⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1106 85),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3712⟩,⟨Z402,Z1305,Z2616,Z3904⟩,⟨Z648,Z1571,(R Z2885 u64 64),Z3991⟩,⟨Z904,Z1813,Z3434,Z4083⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1157 85),(R u124 (R u108 Z2259 108) 124),Z3782⟩,⟨(R u42 Z479 42),(R (R Z1388 u89 89) u92 92),Z2654,Z3926⟩,⟨Z757,Z1592,(R u57 Z2926 57),(R Z4017 u90 90)⟩,⟨Z969,(R u101 Z1890 101),Z3515,Z4108⟩⟩,⟨⟨Z160,Z1197,Z2414,Z3831⟩,⟨Z531,(R u21 Z1449 21),(R u50 Z2766 50),(R Z3947 u14 14)⟩,⟨Z805,Z1634,(R u62 (R u46 Z3178 46) 62),(R Z4037 u90 90)⟩,⟨Z1013,(R u37 Z1970 37),Z3572,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1068 85),Z2046,Z3660⟩,⟨Z291,Z1228,(R (R u50 Z2562 50) u58 58),Z3883⟩,⟨(R Z587 u44 44),Z1556,Z2841,Z3975⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,Z3328,Z4065⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1110 85),(R Z2191 u44 44),Z3718⟩,⟨Z406,(R Z1313 u58 58),Z2620,(R Z3909 u48 48)⟩,⟨Z718,Z1577,(R (R Z2907 u116 116) u128 128),Z3998⟩,⟨Z941,Z1822,Z3443,Z4089⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1168 85),(R u108 (R Z2271 u106 106) 108),Z3787⟩,⟨Z513,(R (R Z1393 u89 89) u123 123),(R u50 Z2663 50),(R Z3931 u48 48)⟩,⟨Z770,Z1598,(R u57 Z3010 57),Z4021⟩,⟨Z980,(R u101 Z1896 101),Z3524,(R Z4124 u48 48)⟩⟩,⟨⟨Z174,Z1202,Z2421,Z3840⟩,⟨Z544,(R u85 Z1487 85),(R (R Z2804 u114 114) u126 126),(R Z3954 u14 14)⟩,⟨Z810,(R (R Z1657 u92 92) u128 128),(R Z3233 u64 64),(R Z4043 u90 90)⟩,⟨Z1018,Z1983,Z3579,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1078 21),Z2053,Z3666⟩,⟨Z331,(R u57 Z1245 57),(R (R u50 Z2567 50) u58 58),Z3895⟩,⟨(R Z591 u44 44),Z1560,Z2856,Z3981⟩,⟨Z894,Z1774,Z3341,(R Z4070 u48 48)⟩⟩,⟨⟨Z88,(R u21 Z1130 21),(R Z2195 u44 44),Z3724⟩,⟨(R u65 Z443 65),Z1355,(R (R Z2643 u113 113) u116 116),(R Z3918 u14 14)⟩,⟨(R Z722 u110 110),Z1583,(R (R Z2911 u116 116) u128 128),Z4004⟩,⟨Z945,(R Z1843 u44 44),Z3500,Z4094⟩⟩,⟨⟨Z141,Z1182,Z2399,Z3799⟩,⟨Z518,Z1399,(R u37 (R u21 Z2710 21) 37),Z3936⟩,⟨Z774,Z1606,(R u57 Z3014 57),Z4027⟩,⟨Z988,(R u101 Z1934 101),Z3546,Z4129⟩⟩,⟨⟨Z180,Z1216,Z2428,Z3866⟩,⟨Z554,(R u62 Z1504 62),Z2813,(R Z3960 u14 14)⟩,⟨Z815,(R u37 (R u1 Z1672 1) 37),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4049 u90 90)⟩,⟨(R Z1038 u116 116),(R u101 Z1996 101),Z3614,(R Z1038 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1085 21),(R u57 (R u42 Z2074 42) 57),Z3689⟩,⟨(R Z352 u69 69),Z1290,Z2601,Z3899⟩,⟨(R Z612 u92 92),Z1565,(R Z2880 u64 64),Z3985⟩,⟨(R u50 Z899 50),Z1788,Z3410,Z4075⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1142 21),Z2214,Z3775⟩,⟨(R u42 Z469 42),Z1365,(R u50 Z2648 50),Z3922⟩,⟨Z727,Z1587,(R u57 Z2922 57),Z4009⟩,⟨Z957,(R u108 Z1862 108),Z3508,Z4102⟩⟩,⟨⟨Z155,Z1192,(R (R Z2404 u45 45) u48 48),Z3827⟩,⟨Z522,Z1406,(R u101 (R u85 Z2736 85) 101),(R Z3943 u14 14)⟩,⟨Z783,(R Z1629 u64 64),(R u57 Z3118 57),Z4033⟩,⟨Z997,(R u37 Z1959 37),Z3566,(R Z4136 u48 48)⟩⟩,⟨⟨Z186,Z1220,(R u50 Z2542 50),Z3875⟩,⟨Z558,(R u62 Z1515 62),Z2823,Z3965⟩,⟨Z819,(R u101 (R u65 Z1698 65) 101),(R (R Z3263 u123 123) u125 125),Z4053⟩,⟨(R u21 Z1044 21),(R u101 Z2000 101),Z3620,(R u21 Z1044 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1062 85),Z2043,Z3654⟩,⟨Z287,Z1225,(R u50 Z2554 50),Z3880⟩,⟨Z565,(R (R Z1551 u90 90) u126 126),Z2838,Z3971⟩,⟨(R u21 (R u1 Z836 1) 21),(R u50 (R u42 Z1732 42) 50),Z3322,Z4060⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1107 85),Z2170,Z3713⟩,⟨Z403,(R Z1310 u58 58),Z2617,Z3905⟩,⟨Z650,Z1572,Z2888,Z3993⟩,⟨Z921,Z1814,Z3436,Z4084⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1159 85),(R u124 (R u108 Z2266 108) 124),Z3783⟩,⟨Z496,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2657,Z3927⟩,⟨Z762,Z1595,(R u57 Z2927 57),Z4018⟩,⟨Z970,(R u101 Z1892 101),Z3519,Z4109⟩⟩,⟨⟨Z161,Z1199,Z2416,Z3832⟩,⟨Z532,Z1470,(R u62 Z2768 62),(R Z3949 u14 14)⟩,⟨Z806,(R Z1653 u92 92),(R (R u62 (R Z3180 u58 58) 62) u64 64),(R Z4038 u90 90)⟩,⟨Z1014,(R u37 Z1971 37),Z3574,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1073 85),Z2047,Z3661⟩,⟨Z293,Z1231,(R (R u50 Z2563 50) u58 58),Z3884⟩,⟨(R Z588 u44 44),Z1557,Z2849,Z3976⟩,⟨(R u85 (R u65 Z862 65) 85),Z1770,Z3333,Z4066⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1111 85),(R Z2192 u44 44),Z3719⟩,⟨(R u1 Z408 1),(R Z1314 u58 58),Z2639,Z3911⟩,⟨(R Z719 u110 110),Z1579,(R Z2908 u116 116),(R Z3999 u48 48)⟩,⟨Z942,(R Z1839 u44 44),Z3470,Z4090⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1169 85),(R u101 Z2317 101),Z3789⟩,⟨Z515,Z1395,Z2666,Z3933⟩,⟨Z771,Z1599,(R u57 Z3011 57),Z4022⟩,⟨Z982,(R u101 Z1898 101),Z3525,Z4126⟩⟩,⟨⟨Z175,Z1205,Z2424,Z3841⟩,⟨Z546,(R (R Z1496 u89 89) u125 125),Z2806,(R Z3955 u14 14)⟩,⟨Z811,(R (R Z1658 u92 92) u128 128),(R Z3234 u64 64),(R Z4044 u90 90)⟩,⟨Z1021,(R u101 Z1985 101),Z3591,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1080 21),Z2056,Z3668⟩,⟨Z334,(R u57 Z1248 57),Z2594,(R Z3896 u14 14)⟩,⟨(R u108 Z598 108),Z1561,Z2858,Z3982⟩,⟨(R u50 Z896 50),Z1782,Z3353,Z4072⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1131 21),(R u108 Z2201 108),Z3752⟩,⟨Z459,Z1362,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3919⟩,⟨(R Z723 u110 110),Z1584,(R u57 Z2919 57),Z4006⟩,⟨Z946,(R Z1844 u44 44),Z3501,Z4095⟩⟩,⟨⟨Z149,Z1187,Z2400,Z3820⟩,⟨Z519,Z1400,(R u37 (R u21 Z2716 21) 37),Z3939⟩,⟨Z775,Z1608,(R u57 Z3015 57),Z4028⟩,⟨Z989,(R u101 Z1937 101),Z3560,Z4132⟩⟩,⟨⟨Z181,Z1217,(R u108 Z2468 108),Z3868⟩,⟨Z555,(R u62 Z1507 62),Z2814,Z3962⟩,⟨Z816,(R u37 (R u1 Z1677 1) 37),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4050⟩,⟨(R (R Z1039 u92 92) u116 116),(R u101 Z1997 101),Z3615,(R (R Z1039 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1102,(R u57 Z2080 57),Z3707⟩,⟨Z378,Z1296,Z2604,Z3900⟩,⟨(R (R (R Z640 u5 5) u14 14) u45 45),Z1566,(R Z2881 u64 64),Z3986⟩,⟨Z900,Z1799,Z3424,Z4078⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1144 21),(R (R Z2222 u105 105) u123 123),Z3776⟩,⟨Z473,Z1366,(R u50 Z2650 50),(R Z3923 u90 90)⟩,⟨Z734,Z1588,(R u57 Z2923 57),Z4010⟩,⟨Z959,(R Z1867 u116 116),Z3509,Z4104⟩⟩,⟨⟨Z156,Z1193,(R (R Z2406 u45 45) u48 48),Z3828⟩,⟨Z525,Z1408,(R u101 (R u85 Z2742 85) 101),(R (R Z3944 u14 14) u90 90)⟩,⟨Z794,(R Z1630 u64 64),(R u62 (R u46 Z3166 46) 62),(R Z4034 u90 90)⟩,⟨Z1010,(R u37 Z1960 37),Z3568,(R Z4137 u48 48)⟩⟩,⟨⟨Z187,Z1221,(R u50 Z2545 50),Z3876⟩,⟨Z560,(R u62 Z1518 62),Z2824,Z3966⟩,⟨Z822,Z1712,Z3317,Z4055⟩,⟨(R u21 Z1050 21),Z2011,Z3645,(R u21 Z1050 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1064 85),Z2044,Z3656⟩,⟨Z288,Z1226,(R u50 Z2557 50),Z3881⟩,⟨Z570,Z1553,Z2839,(R Z3972 u48 48)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1751,Z3325,Z4061⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1108 85),Z2187,Z3715⟩,⟨Z404,(R Z1311 u58 58),Z2618,Z3906⟩,⟨(R Z670 u69 69),Z1573,Z2889,Z3994⟩,⟨(R (R Z934 u90 90) u114 114),Z1817,Z3437,(R Z4085 u48 48)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1166 85),(R u124 (R u108 Z2268 108) 124),Z3784⟩,⟨(R (R Z509 u90 90) u106 106),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u50 Z2659 50),Z3928⟩,⟨Z763,Z1596,(R u57 Z2928 57),Z4019⟩,⟨Z971,(R u101 Z1894 101),Z3521,Z4110⟩⟩,⟨⟨Z164,Z1200,Z2417,Z3833⟩,⟨Z533,(R u85 Z1475 85),(R u62 (R u50 Z2771 50) 62),(R Z3951 u14 14)⟩,⟨Z807,(R (R Z1654 u92 92) u128 128),Z3211,(R Z4040 u90 90)⟩,⟨Z1015,(R u37 Z1972 37),Z3575,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 (R Z1075 u69 69) 85),Z2049,Z3663⟩,⟨Z300,(R u57 Z1239 57),(R (R u50 Z2565 50) u58 58),Z3885⟩,⟨(R Z589 u44 44),Z1558,Z2850,Z3977⟩,⟨(R u85 (R u65 Z868 65) 85),Z1771,Z3337,Z4067⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1112 85),(R Z2193 u44 44),Z3721⟩,⟨Z429,Z1341,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3913⟩,⟨(R Z720 u110 110),Z1580,(R Z2909 u128 128),(R Z4000 u48 48)⟩,⟨Z943,Z1841,Z3472,Z4092⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1170 85),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3791⟩,⟨Z516,Z1396,(R Z2672 u60 60),Z3934⟩,⟨Z772,Z1601,(R u57 Z3012 57),Z4024⟩,⟨Z983,(R u101 Z1901 101),Z3531,Z4127⟩⟩,⟨⟨Z177,Z1213,Z2426,Z3854⟩,⟨Z548,Z1500,Z2811,(R Z3956 u14 14)⟩,⟨Z812,Z1659,Z3237,(R Z4045 u90 90)⟩,⟨(R Z1036 u92 92),(R u101 Z1987 101),Z3610,Z4161⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1081 21),Z2057,Z3670⟩,⟨Z335,(R u57 Z1251 57),Z2598,Z3897⟩,⟨(R u108 Z600 108),Z1562,Z2859,(R Z3983 u90 90)⟩,⟨Z897,Z1783,Z3372,Z4073⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1133 21),(R u108 Z2203 108),Z3756⟩,⟨Z462,Z1363,(R (R Z2645 u116 116) u123 123),Z3920⟩,⟨Z724,Z1585,(R u57 Z2920 57),Z4007⟩,⟨Z954,(R u108 Z1849 108),Z3505,Z4096⟩⟩,⟨⟨Z150,Z1189,Z2401,Z3823⟩,⟨Z520,Z1402,(R u37 (R u21 Z2719 21) 37),(R Z3940 u14 14)⟩,⟨Z777,Z1627,(R u62 (R u57 Z3106 57) 62),Z4029⟩,⟨Z990,(R u101 Z1941 101),Z3563,(R Z4134 u48 48)⟩⟩,⟨⟨Z183,Z1218,(R (R Z2485 u110 110) u128 128),Z3873⟩,⟨Z556,Z1511,Z2815,Z3963⟩,⟨Z817,(R u37 (R u1 Z1678 1) 37),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4051⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z1998 101),Z3616,(R (R Z1040 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1103 85),(R u46 (R u42 Z2124 42) 46),Z3708⟩,⟨Z400,Z1299,Z2607,(R Z3901 u90 90)⟩,⟨Z645,Z1569,Z2882,Z3987⟩,⟨(R u50 Z901 50),Z1801,Z3432,Z4079⟩⟩,⟨⟨(R u1 Z104 1),Z1154,(R u124 (R u108 Z2255 108) 124),Z3778⟩,⟨(R u42 Z474 42),Z1367,(R u50 Z2651 50),Z3924⟩,⟨Z751,Z1589,(R u57 Z2924 57),Z4015⟩,⟨Z962,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z3512,(R Z4105 u48 48)⟩⟩,⟨⟨Z158,Z1195,Z2411,Z3829⟩,⟨Z528,Z1411,Z2753,(R Z3945 u14 14)⟩,⟨(R (R Z801 u14 14) u48 48),(R Z1631 u64 64),(R u62 Z3167 62),(R Z4035 u90 90)⟩,⟨Z1011,(R u37 Z1961 37),Z3569,(R Z4140 u48 48)⟩⟩,⟨⟨Z189,Z1222,(R u50 Z2548 50),Z3877⟩,⟨Z561,Z1529,Z2825,Z3967⟩,⟨Z823,(R u50 (R u42 Z1726 42) 50),Z3318,(R Z4056 u48 48)⟩,⟨(R u21 Z1057 21),Z2017,Z3651,(R u21 Z1057 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1066 85),Z2045,Z3658⟩,⟨Z290,Z1227,(R u50 Z2560 50),Z3882⟩,⟨Z573,Z1554,Z2840,Z3974⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1762 u106 106) u114 114),Z3327,Z4064⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1109 85),Z2188,Z3716⟩,⟨Z405,(R Z1312 u58 58),Z2619,Z3908⟩,⟨Z708,Z1574,(R (R Z2906 u116 116) u128 128),Z3997⟩,⟨Z936,Z1818,Z3439,(R Z4086 u48 48)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1167 85),(R u124 (R u108 Z2269 108) 124),Z3786⟩,⟨Z512,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u50 Z2660 50),Z3930⟩,⟨Z768,Z1597,(R (R u57 Z2929 57) u58 58),Z4020⟩,⟨Z972,(R u101 Z1895 101),Z3522,Z4113⟩⟩,⟨⟨Z173,Z1201,Z2418,Z3835⟩,⟨Z541,(R u85 Z1481 85),Z2795,(R (R Z3952 u14 14) u48 48)⟩,⟨Z809,(R (R Z1655 u92 92) u128 128),(R Z3232 u64 64),(R (R Z4041 u48 48) u90 90)⟩,⟨Z1016,(R u37 Z1974 37),Z3578,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1076,Z2051,Z3665⟩,⟨Z320,(R u57 Z1242 57),(R (R u50 Z2566 50) u58 58),Z3886⟩,⟨(R Z590 u44 44),Z1559,Z2855,Z3980⟩,⟨Z883,Z1773,Z3339,Z4069⟩⟩,⟨⟨(R u65 Z70 65),Z1129,(R Z2194 u44 44),Z3722⟩,⟨(R u65 Z434 65),Z1352,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3917⟩,⟨(R Z721 u110 110),Z1582,(R (R Z2910 u116 116) u128 128),Z4003⟩,⟨Z944,(R Z1842 u44 44),Z3495,Z4093⟩⟩,⟨⟨Z139,(R u85 Z1171 85),Z2382,Z3792⟩,⟨Z517,Z1397,Z2700,Z3935⟩,⟨Z773,Z1603,(R u57 Z3013 57),(R Z4025 u48 48)⟩,⟨Z985,(R u101 (R Z1904 u69 69) 101),Z3539,Z4128⟩⟩,⟨⟨Z179,Z1215,Z2427,Z3861⟩,⟨Z550,Z1501,Z2812,(R Z3957 u14 14)⟩,⟨Z813,(R u37 (R u1 Z1666 1) 37),Z3257,(R Z4046 u90 90)⟩,⟨(R (R Z1037 u92 92) u116 116),(R u101 Z1995 101),Z3613,Z4164⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1083 21),(R u57 (R u42 Z2067 42) 57),Z3680⟩,⟨(R Z349 u69 69),Z1256,Z2600,Z3898⟩,⟨(R u108 Z609 108),Z1563,Z2862,(R Z3984 u90 90)⟩,⟨(R u50 Z898 50),Z1785,Z3399,Z4074⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1140 21),(R u108 Z2205 108),Z3763⟩,⟨(R u42 Z463 42),Z1364,(R (R Z2646 u113 113) u123 123),Z3921⟩,⟨Z725,Z1586,(R u57 Z2921 57),Z4008⟩,⟨Z956,(R u108 Z1853 108),Z3506,Z4101⟩⟩,⟨⟨Z151,Z1191,Z2402,Z3826⟩,⟨Z521,Z1405,(R u37 (R u21 Z2720 21) 37),(R Z3941 u14 14)⟩,⟨Z782,(R Z1628 u64 64),(R u62 (R u57 Z3112 57) 62),Z4030⟩,⟨Z992,(R Z1957 u110 110),Z3564,(R Z4135 u48 48)⟩⟩,⟨⟨Z184,Z1219,(R u57 (R u50 Z2490 50) 57),Z3874⟩,⟨Z557,(R u62 Z1513 62),Z2816,(R Z3964 u90 90)⟩,⟨Z818,(R u101 (R u65 Z1692 65) 101),(R (R Z3261 u125 125) u128 128),Z4052⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1999 101),Z3619,(R (R Z1041 u92 92) u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1104 85),(R u46 (R u42 Z2135 42) 46),Z3710⟩,⟨Z401,Z1302,Z2615,Z3902⟩,⟨Z647,Z1570,(R Z2884 u64 64),Z3988⟩,⟨(R u50 Z903 50),Z1811,Z3433,Z4080⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1156 85),(R u124 (R u108 Z2257 108) 124),Z3780⟩,⟨(R u42 Z475 42),Z1384,Z2653,Z3925⟩,⟨Z756,Z1591,(R u57 Z2925 57),Z4016⟩,⟨Z967,(R u101 Z1889 101),Z3514,Z4107⟩⟩,⟨⟨Z159,Z1196,Z2412,Z3830⟩,⟨Z530,Z1447,(R u62 (R u50 Z2764 50) 62),(R Z3946 u14 14)⟩,⟨Z804,(R Z1632 u64 64),(R u62 (R u46 Z3168 46) 62),(R Z4036 u90 90)⟩,⟨Z1012,(R u37 Z1969 37),Z3570,Z4148⟩⟩,⟨⟨(R (R (R Z269 u5 5) u14 14) u38 38),Z1223,(R u50 Z2551 50),Z3878⟩,⟨Z562,Z1540,Z2829,Z3968⟩,⟨Z825,(R u42 Z1727 42),Z3319,Z4058⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2030,Z3652,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
