import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2595794 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 57349) (lf 57349)) (node (lf 15100813465) (lf 13422649416) (lf 15100813465) (lf 15100813465)) (lf 127007083520135) (lf 15101272273)) (node (node (lf 110510650499205) (lf 3440993) (lf 110510650499205) (lf 110510650499205)) (lf 1532077) (lf 6375989319) (lf 1941613)) (node (node (lf 29138736029701) (lf 92369177608216) (lf 29138736029701) (lf 29138736029701)) (lf 837768498751226002) (lf 103366625961301253300994070) (lf 16712114389)) (node (node (lf 32437673631771) (lf 15435874339) (lf 32437673631771) (lf 32437673631771)) (lf 16980091037) (lf 8255168603) (lf 8523849849))) (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 11611218085) (lf 126458199326806) (lf 11611218085) (lf 11611218085)) (lf 99135754527527676485877828) (lf 1099008067021340836)) (node (node (lf 918828892453707908) (lf 3342703) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686309) (lf 53331750412361) (lf 140203773255855)) (node (node (lf 117108257235077) (lf 10469269532) (lf 117108257235077) (lf 117108257235077)) (lf 1396180759832051734) (lf 9076798001593970114710) (lf 7986798679)) (node (node (lf 10478020867438799962124) (lf 109962437656616) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 17114325167) (lf 16980386005) (lf 3260675))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 15435956326) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 647245) (lf 9076843046387410583718)) (node (node (lf 82209907429028706310520840) (lf 3277179) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 7449600047) (lf 941365585509941392) (lf 974931)) (node (node (lf 47830433718279) (lf 139648446742556) (lf 47830433718279) (lf 47830433718279)) (lf 4094124059) (lf 48933972287513) (lf 8523849851)) (node (node (lf 8191210140627843104910) (lf 123157382692916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1728707) (lf 53332690001999) (lf 3522833))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 10920940892388331913224) (lf 139654620758136) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 7315497029) (lf 15638257833)) (node (node (lf 10403094675) (lf 9664225296) (lf 10403094675) (lf 10403094675)) (lf 62125695639569) (lf 12544182333624451366932) (lf 2023603)) (node (node (lf 963857191810515078) (lf 139648580960286) (lf 963857191810515078) (lf 963857191810515078)) (lf 33538661785629) (lf 123709622493385) (lf 14020088513050675347516)) (node (node (lf 10625756950164884619280) (lf 15435874371) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 7822338331541218279556) (lf 123710025097375) (lf 3490079)))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 138551887888456) (lf 319523) (lf 319523)) (lf 127008023044231) (lf 1859683)) (node (node (lf 6198790635083801870468) (lf 3195235) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1925295) (lf 14027448519) (lf 15906480301)) (node (node (lf 46731190509573) (lf 109961363914776) (lf 46731190509573) (lf 46731190509573)) (lf 11363464594523139899412) (lf 103367511432038389123694614) (lf 16980549813)) (node (node (lf 87421711769747) (lf 1925283) (lf 87421711769747) (lf 87421711769747)) (lf 139100905906333) (lf 1794259) (lf 8523817057))) (node (node (node (lf 4630683653) (lf 3506487) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 136353804124246) (lf 12148121765) (lf 12148121765)) (lf 99135754527527676485877768) (lf 108203214782563847118798918)) (node (node (lf 9961593105864873598982) (lf 3359091) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11611185293) (lf 62128917192777) (lf 1144045712696787118)) (node (node (lf 117110136348821) (lf 10469531676) (lf 117110136348821) (lf 117110136348821)) (lf 1482921) (lf 66526426882133) (lf 16712130791)) (node (node (lf 12684861595) (lf 126455112319016) (lf 12684861595) (lf 12684861595)) (lf 1564861) (lf 16980385949) (lf 3416479))) (node (node (node (lf 4764917767) (lf 3293511) (lf 4764917767) (lf 4764917767)) (node (lf 783718705347707014) (lf 917611) (lf 783718705347707014) (lf 783718705347707014)) (lf 745539) (lf 66528037642343)) (node (node (lf 114910844559501) (lf 3416479) (lf 114910844559501) (lf 114910844559501)) (lf 16040468655) (lf 6107603027) (lf 1007667)) (node (node (lf 47830836371463) (lf 98966650126366) (lf 47830836371463) (lf 47830836371463)) (lf 8254873627) (lf 66526963769369) (lf 8523833403)) (node (node (lf 18144022470681) (lf 12080513076) (lf 18144022470681) (lf 18144022470681)) (lf 46734143692805) (lf 69825364451415) (lf 3178773))) (node (node (node (lf 22541666164741) (lf 3539285) (lf 22541666164741) (lf 22541666164741)) (lf 11879653541) (lf 1712333) (lf 16712016073)) (node (node (lf 12013756563) (lf 117657408552976) (lf 12013756563) (lf 12013756563)) (lf 11879686313) (lf 12544308436063486509076) (lf 1859795)) (node (node (lf 10330573015638421454868) (lf 12080930868) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11658900734477227950108) (lf 119311307448473) (lf 2089087)) (node (node (lf 88521357598865) (lf 917571) (lf 88521357598865) (lf 88521357598865)) (lf 56630687899719) (lf 140202699612319) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 126458065109076) (lf 1368227) (lf 1368227)) (lf 8486466157489704943750) (lf 15906709701)) (node (node (lf 24740957921293) (lf 3359079) (lf 24740957921293) (lf 24740957921293)) (lf 3288703013) (lf 14966972615) (lf 62129856897103)) (node (node (lf 86321931657363) (lf 126454038577176) (lf 86321931657363) (lf 86321931657363)) (lf 93091568025196665124454420) (lf 135804250415255) (lf 2023543)) (node (node (lf 102815008776339) (lf 16644333688) (lf 102815008776339) (lf 102815008776339)) (lf 8523341883) (lf 14698569883) (lf 8389533793))) (node (node (node (lf 11074084997) (lf 3277117) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 15033262176) (lf 1368103) (lf 1368103)) (lf 119311039013061) (lf 108203214782563297027211302)) (node (node (lf 113810124972175) (lf 3375481) (lf 113810124972175) (lf 113810124972175)) (lf 8707709976289488437388) (lf 123709085573321) (lf 7584194641)) (node (node (lf 7822230220957683957892) (lf 117658213859356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16711590041) (lf 53332287348761) (lf 16577781975)) (node (node (lf 52231030448159) (lf 136350717116456) (lf 52231030448159) (lf 52231030448159)) (lf 104466222547104) (lf 16980222109) (lf 3383707))) (node (node (node (lf 11208302727) (lf 3457353) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 16912449643) (lf 22542605918217) (lf 22542605918217)) (lf 1679555) (lf 66527500754985)) (node (node (lf 7674638256168252850316) (lf 3539327) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226767) (lf 14430150867) (lf 111830139851395718072385586)) (node (node (lf 118207768879251) (lf 116558836432926) (lf 118207768879251) (lf 118207768879251)) (lf 12819325083) (lf 136903762043093) (lf 16980599003)) (node (node (lf 53328528793625) (lf 13422362691) (lf 53328528793625) (lf 53328528793625)) (lf 13758963909) (lf 69825364418591) (lf 3473689))) (node (node (node (lf 40134926016521) (lf 3490135) (lf 40134926016521) (lf 40134926016521)) (lf 385069) (lf 15906480325) (lf 893035)) (node (node (lf 15944596496403) (lf 9664593936) (lf 15944596496403) (lf 15944596496403)) (lf 1466419) (lf 14295802005) (lf 8389599349)) (node (node (lf 10268893333) (lf 13422362659) (lf 10268893333) (lf 10268893333)) (lf 16980091067) (lf 136904298930329) (lf 115457101795695841518534718)) (node (node (lf 123705863954577) (lf 16912449603) (lf 123705863954577) (lf 123705863954577)) (lf 56630687883271) (lf 140202699514015) (lf 3309861)))) (node (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 136353669906516) (lf 29140078370853) (lf 29140078370853)) (lf 40136939708425) (lf 1099008067021586596)) (node (node (lf 95117487743109) (lf 3539303) (lf 95117487743109) (lf 95117487743109)) (lf 7315234853) (lf 14966972559) (lf 110621361574202983892762670)) (node (node (lf 117110136283283) (lf 136349643374616) (lf 117110136283283) (lf 117110136283283)) (lf 3422871575) (lf 8191327264458147414166) (lf 991351)) (node (node (lf 1286173) (lf 17046986878) (lf 1286173) (lf 1286173)) (lf 11732696719070832476190) (lf 16980336853) (lf 3187075))) (node (node (node (lf 11074183301) (lf 3326271) (lf 11074183301) (lf 11074183301)) (node (lf 6912548903) (lf 138553498501216) (lf 6912548903) (lf 6912548903)) (lf 8560226109437932765320) (lf 131407143297191)) (node (node (lf 927837191354318991) (lf 3506553) (lf 927837191354318991) (lf 927837191354318991)) (lf 7449485359) (lf 114912724066449) (lf 958563)) (node (node (lf 47830433718291) (lf 15771861020) (lf 47830433718291) (lf 47830433718291)) (lf 16711491737) (lf 53332287332425) (lf 16712130777)) (node (node (lf 86441664369572614550765582) (lf 13087703092) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 680003) (lf 1135026967093543068) (lf 3244301))) (node (node (node (lf 11208417415) (lf 3244363) (lf 11208417415) (lf 11208417415)) (node (lf 26940786647049) (lf 16643981424) (lf 26940786647049) (lf 26940786647049)) (lf 1794243) (lf 62129453998121)) (node (node (lf 3422724115) (lf 86871082516496) (lf 3422724115) (lf 3422724115)) (lf 26941189333009) (lf 14430134419) (lf 2007251)) (node (node (lf 118208171532435) (lf 15771877406) (lf 118208171532435) (lf 118208171532435)) (lf 1548349) (lf 123709622509721) (lf 9372081034554964132026)) (node (node (lf 53328528744465) (lf 14362001475) (lf 53328528744465) (lf 53328528744465)) (lf 13490495621) (lf 123710025162959) (lf 3391773))) (node (node (node (lf 110510650499207) (lf 3318163) (lf 110510650499207) (lf 110510650499207)) (lf 876603) (lf 15906480269) (lf 1941739)) (node (node (lf 46731190509587) (lf 85772107743256) (lf 46731190509587) (lf 46731190509587)) (lf 483379) (lf 48934106488855) (lf 8389566517)) (node (node (lf 14563877013) (lf 14362001443) (lf 14563877013) (lf 14563877013)) (lf 12685058205) (lf 9150593986187843240088) (lf 1148555360443547838)) (node (node (lf 10805813393) (lf 116561655005256) (lf 10805813393) (lf 10805813393)) (lf 127007486189767) (lf 12986944728738332016672) (lf 3408169))))) (node (node (node (node (node (lf 548869) (lf 3244331) (lf 548869) (lf 548869)) (node (lf 15100813457) (lf 15772221512) (lf 15100813457) (lf 15100813457)) (lf 127008023109831) (lf 15101272225)) (node (node (lf 110511187370117) (lf 3490145) (lf 110511187370117) (lf 110511187370117)) (lf 1925293) (lf 7449731143) (lf 13429788191944845393964)) (node (node (lf 46730922074117) (lf 98966247473176) (lf 46730922074117) (lf 46730922074117)) (lf 1482805) (lf 103367511432038939215151126) (lf 16712114357)) (node (node (lf 50029859676187) (lf 15436374118) (lf 50029859676187) (lf 50029859676187)) (lf 103915996946589) (lf 6376087579) (lf 8523849841))) (node (node (node (lf 4630585349) (lf 3408183) (lf 4630585349) (lf 4630585349)) (node (lf 12148088997) (lf 14362173526) (lf 12148088997) (lf 12148088997)) (lf 99135164195684672269221896) (lf 1892455)) (node (node (lf 1171471) (lf 3457393) (lf 1171471) (lf 1171471)) (lf 11879686285) (lf 62127843434569) (lf 1144045712696983758)) (node (node (lf 117110136316053) (lf 10940022812) (lf 117110136316053) (lf 117110136316053)) (lf 1396180759026647062) (lf 1777753) (lf 974951)) (node (node (lf 10478020865789331144716) (lf 116559507521576) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 17114325151) (lf 15101239453) (lf 3293443))) (node (node (node (lf 1543577607) (lf 3342661) (lf 1543577607) (lf 1543577607)) (node (lf 127005338443943) (lf 136354877866086) (lf 127005338443943) (lf 127005338443943)) (lf 745549) (lf 9076870068535266164902)) (node (node (lf 82209907429036952849072140) (lf 3309947) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 91277957943850287122137102) (lf 1008921229322190992) (lf 974899)) (node (node (lf 5838675991) (lf 10603487262) (lf 5838675991) (lf 5838675991)) (lf 8254890043) (lf 66526426865689) (lf 8389615707)) (node (node (lf 8191210140627843072142) (lf 126455917625396) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1859779) (lf 69825498701911) (lf 3358995))) (node (node (node (lf 22541666164743) (lf 3424597) (lf 22541666164743) (lf 22541666164743)) (node (lf 11342766245) (lf 139654889193596) (lf 11342766245) (lf 11342766245)) (lf 5167947789) (lf 136904835915977)) (node (node (lf 12013707411) (lf 13087408144) (lf 12013707411) (lf 12013707411)) (lf 11216124826914795126800) (lf 12544308436063486623764) (lf 2056419)) (node (node (lf 1253401) (lf 11274616867) (lf 1253401) (lf 1253401)) (lf 68723570810925) (lf 136904298930389) (lf 16980599021)) (node (node (lf 88521357631641) (lf 15436636262) (lf 88521357631641) (lf 88521357631641)) (lf 1630279) (lf 140202833862815) (lf 3178785)))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 139651399532616) (lf 417827) (lf 417827)) (lf 7896134315035445444742) (lf 13060772241828601151522)) (node (node (lf 7379454313395251101828) (lf 3228003) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1532067) (lf 14966989007) (lf 1135037413930401964)) (node (node (lf 46732801187861) (lf 116558433779736) (lf 46732801187861) (lf 46732801187861)) (lf 11363716799950764785700) (lf 119311441748167) (lf 2007253)) (node (node (lf 102815008792731) (lf 917539) (lf 102815008792731) (lf 102815008792731)) (lf 9298010295745849426076) (lf 2056411) (lf 8523751521))) (node (node (node (lf 4630814725) (lf 3522871) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 138552827412566) (lf 11611185285) (lf 11611185285)) (lf 99135754527527676485861384) (lf 108203214782563847118798886)) (node (node (lf 87420906365063) (lf 3391859) (lf 87420906365063) (lf 87420906365063)) (lf 15906218149) (lf 53331750363153) (lf 7584211053)) (node (node (lf 117110136283269) (lf 13087506460) (lf 117110136283269) (lf 117110136283269)) (lf 1482905) (lf 48934106603545) (lf 16712130775)) (node (node (lf 10537312397) (lf 11275165736) (lf 10537312397) (lf 10537312397)) (lf 1564849) (lf 16980287693) (lf 3482023))) (node (node (node (lf 4765048839) (lf 3342663) (lf 4765048839) (lf 4765048839)) (node (lf 1035923583082487970) (lf 1925232) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 876635) (lf 62129454243913)) (node (node (lf 6493974569610265067656) (lf 3441021) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819226791) (lf 5704933395) (lf 811091)) (node (node (lf 5838725143) (lf 10603749406) (lf 5838725143) (lf 5838725143)) (lf 94905178124558541550665754) (lf 66526426767385) (lf 8255135803)) (node (node (lf 18144022470673) (lf 136351522422836) (lf 18144022470673) (lf 18144022470673)) (lf 46734412128261) (lf 52232909938719) (lf 3375385))) (node (node (node (lf 40133852209157) (lf 3359063) (lf 40133852209157) (lf 40133852209157)) (lf 11342749833) (lf 15906513101) (lf 16712016041)) (node (node (lf 14161240211) (lf 123154966773776) (lf 14161240211) (lf 14161240211)) (lf 11879686289) (lf 14295916693) (lf 1728691)) (node (node (lf 10330573011789929414664) (lf 1597475) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11658900734477227884572) (lf 136903762026649) (lf 8523604031)) (node (node (lf 10805829785) (lf 1597552) (lf 10805829785) (lf 10805829785)) (lf 47833655336967) (lf 140202699579599) (lf 3195173)))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 14227955796) (lf 1466531) (lf 1466531)) (lf 1646665) (lf 15906709669)) (node (node (lf 42333143965709) (lf 3408231) (lf 42333143965709) (lf 42333143965709)) (lf 4094042157) (lf 16040714439) (lf 62129856897071)) (node (node (lf 117108257235091) (lf 10201423896) (lf 117108257235091) (lf 117108257235091)) (lf 11363716799950764670996) (lf 122609976631495) (lf 8523817079)) (node (node (lf 981871590655615122) (lf 16912449571) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228243487) (lf 15101288661) (lf 8121098337))) (node (node (node (lf 13221568645) (lf 3309885) (lf 13221568645) (lf 13221568645)) (node (lf 3154452519) (lf 15772418144) (lf 3154452519) (lf 3154452519)) (lf 119310502109321) (lf 131407277777095)) (node (node (lf 113811198713999) (lf 3408249) (lf 113811198713999) (lf 113811198713999)) (lf 1433647) (lf 114912858284177) (lf 7583965233)) (node (node (lf 1237015) (lf 123155772080156) (lf 1237015) (lf 1237015)) (lf 1384601) (lf 66526426882121) (lf 2039929)) (node (node (lf 34636696870935) (lf 138549740404776) (lf 34636696870935) (lf 34636696870935)) (lf 1597507) (lf 1135030266031145164) (lf 3178761))) (node (node (node (lf 13355786375) (lf 3490121) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 16913358972) (lf 57727112241189) (lf 57727112241189)) (lf 1794253) (lf 57731273269289)) (node (node (lf 7674638256168252850312) (lf 3342721) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040583343) (lf 14698586323) (lf 2023669)) (node (node (lf 87421443301511) (lf 117658348077086) (lf 87421443301511) (lf 87421443301511)) (lf 12550824091) (lf 119311441764505) (lf 16980598971)) (node (node (lf 18143888220177) (lf 13423370312) (lf 18143888220177) (lf 18143888220177)) (lf 112713432342661) (lf 105785658228184424664121374) (lf 3490073))) (node (node (node (lf 40134926082057) (lf 3539287) (lf 40134926082057) (lf 40134926082057)) (lf 483373) (lf 13758931085) (lf 909419)) (node (node (lf 29138736029715) (lf 136349106503696) (lf 29138736029715) (lf 29138736029715)) (lf 434227) (lf 9002984002601856041108) (lf 8121131093)) (node (node (lf 10268893321) (lf 13423108168) (lf 10268893321) (lf 10268893321)) (lf 103916399665309) (lf 136903761928345) (lf 140204578824383)) (node (node (lf 15100813471) (lf 16913031292) (lf 15100813471) (lf 15100813471)) (lf 98530627489893313900199942) (lf 8265145767599913156766) (lf 3326245)))) (node (node (node (node (lf 873787397950718084) (lf 3473717) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29139809902597) (lf 138552693194836) (lf 29139809902597) (lf 29139809902597)) (lf 57729259986953) (lf 1062977070576468132)) (node (node (lf 95118293082253) (lf 3342701) (lf 95118293082253) (lf 95118293082253)) (lf 4094009357) (lf 16040714383) (lf 140203773452495)) (node (node (lf 86321931657349) (lf 138548666662936) (lf 86321931657349) (lf 86321931657349)) (lf 4228177943) (lf 9076798002144061571222) (lf 8523800679)) (node (node (lf 33537319477275) (lf 98967321215016) (lf 33537319477275) (lf 33537319477275)) (lf 12819325087) (lf 14698586269) (lf 3195139))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (node (lf 56627600613383) (lf 139653010145376) (lf 56627600613383) (lf 56627600613383)) (lf 8560262138234951729288) (lf 9076870068535266394310)) (node (node (lf 927837191354310790) (lf 3539321) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228243495) (lf 123709085556881) (lf 958547)) (node (node (lf 2080579607) (lf 10469900316) (lf 2080579607) (lf 2080579607)) (lf 136351522816152) (lf 66526963769429) (lf 16712016089)) (node (node (lf 7010483411371519295630) (lf 109963242962996) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 811075) (lf 1826911) (lf 3211535))) (node (node (node (lf 13355901063) (lf 3293515) (lf 13355901063) (lf 13355901063)) (node (lf 10920940892388331929636) (lf 16912449648) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1053962173398220994) (lf 66527500509225)) (node (node (lf 5570224147) (lf 10939924496) (lf 5570224147) (lf 5570224147)) (lf 62125695688745) (lf 8043744303020015894674) (lf 2056439)) (node (node (lf 118208171532423) (lf 10604118046) (lf 118208171532423) (lf 118208171532423)) (lf 33539064504349) (lf 136903762043081) (lf 2072701)) (node (node (lf 10625473221738958618640) (lf 14362894422) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 14295867589) (lf 140202833862871) (lf 3440925))) (node (node (node (lf 110511187370119) (lf 3342687) (lf 110511187370119) (lf 110511187370119)) (lf 10994736881380318609442) (lf 1695823) (lf 1958123)) (node (node (lf 46732801122323) (lf 86871619387416) (lf 46732801122323) (lf 46732801122323)) (lf 417811) (lf 65427317907527) (lf 7852433461)) (node (node (lf 14563877001) (lf 14362632278) (lf 14563877001) (lf 14563877001)) (lf 16980091061) (lf 9150562459341049888920) (lf 1148555359906676926)) (node (node (lf 15100813469) (lf 117661166649416) (lf 15100813469) (lf 15100813469)) (lf 113812943986823) (lf 15101321433) (lf 3457321))))) (node (node (node (node (node (lf 155655) (lf 3260715) (lf 155655) (lf 155655)) (node (lf 1335331) (lf 13422690376) (lf 1335331) (lf 1335331)) (lf 118211393151111) (lf 15101206689)) (node (node (lf 110511187435657) (lf 3514795) (lf 110511187435657) (lf 110511187435657)) (lf 1433763) (lf 7449862223) (lf 16980484301)) (node (node (lf 46732801155093) (lf 10201096216) (lf 46732801155093) (lf 46732801155093)) (lf 29140480991253) (lf 103367511405016791359471638) (lf 2072821)) (node (node (lf 10404368998033204142098) (lf 1925155) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100905971885) (lf 8255135771) (lf 8523849825))) (node (node (node (lf 4630618117) (lf 3424567) (lf 4630618117) (lf 4630618117)) (node (lf 11342749829) (lf 15772336214) (lf 11342749829) (lf 11342749829)) (lf 99135754491495030974873608) (lf 57731273482279)) (node (node (lf 17043571204103) (lf 3482023) (lf 17043571204103) (lf 17043571204103)) (lf 15906250925) (lf 62128917192783) (lf 1144045712696983726)) (node (node (lf 99516339626117) (lf 92369446043676) (lf 99516339626117) (lf 99516339626117)) (lf 1396180759831953430) (lf 53332287348821) (lf 974935)) (node (node (lf 10478020867438799912972) (lf 117659019165736) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 140200551866527) (lf 16980385997) (lf 3326211))) (node (node (node (lf 4764803079) (lf 3162439) (lf 4764803079) (lf 4764803079)) (node (lf 127004935774343) (lf 138553901154406) (lf 127004935774343) (lf 127004935774343)) (lf 876621) (lf 9076870067985174806694)) (node (node (lf 82209907429036952849072136) (lf 3342715) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702695) (lf 1728595) (lf 1007715)) (node (node (lf 2080563219) (lf 10940039198) (lf 2080563219) (lf 2080563219)) (lf 4228341787) (lf 66526963769417) (lf 8389615675)) (node (node (lf 8191210140077751713934) (lf 12080472116) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1613893) (lf 53332690001951) (lf 3391763))) (node (node (node (lf 40133852209159) (lf 3473749) (lf 40133852209159) (lf 40133852209159)) (lf 11879653543) (lf 7315496973) (lf 136904835915945)) (node (node (lf 10403111059) (lf 109960827043856) (lf 10403111059) (lf 10403111059)) (lf 11879702697) (lf 102762974708232082422267924) (lf 2056403)) (node (node (lf 48929945346057) (lf 11275624488) (lf 48929945346057) (lf 48929945346057)) (lf 68723570810909) (lf 123709622493337) (lf 16980484285)) (node (node (lf 88521357631633) (lf 1925187) (lf 88521357631633) (lf 88521357631633)) (lf 47834058006599) (lf 140202699612375) (lf 3211553)))) (node (node (node (node (lf 1335429) (lf 3522861) (lf 1335429) (lf 1335429)) (node (lf 811043) (lf 117661971955796) (lf 811043) (lf 811043)) (lf 8486430125394151096454) (lf 1892579)) (node (node (lf 7379454317793297612932) (lf 3309923) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1053944579064430754) (lf 16040730831) (lf 1957999)) (node (node (lf 46732801122309) (lf 117657945423896) (lf 46732801122309) (lf 46732801122309)) (lf 11363716799950764785684) (lf 122610110881991) (lf 2007221)) (node (node (lf 120407194837147) (lf 1335408) (lf 120407194837147) (lf 120407194837147)) (lf 1564735) (lf 1794203) (lf 8389599345))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 139652339056726) (lf 12148056197) (lf 12148056197)) (lf 119310502125765) (lf 108203214755541699262988326)) (node (node (lf 113809185431687) (lf 3539315) (lf 113809185431687) (lf 113809185431687)) (lf 15906349229) (lf 62127843385361) (lf 7584210993)) (node (node (lf 6641530511650192507012) (lf 109961632350236) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 2039989) (lf 53332287348809) (lf 17114783975)) (node (node (lf 12684861581) (lf 15771959336) (lf 12684861581) (lf 12684861581)) (lf 1564833) (lf 14295867549) (lf 3514795))) (node (node (node (lf 9597689991) (lf 3375433) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 16643981419) (lf 1384489) (lf 1384489)) (lf 12175328519692063703106) (lf 62129454243881)) (node (node (lf 7674566190327676371080) (lf 3539325) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11745419407) (lf 6107619411) (lf 811059)) (node (node (lf 5838659591) (lf 13087522846) (lf 5838659591) (lf 5838659591)) (lf 12685107355) (lf 123709622509781) (lf 114248139091603012690067514)) (node (node (lf 53328528793629) (lf 138550545711156) (lf 53328528793629) (lf 53328528793629)) (lf 11953832472922519257092) (lf 69825364418639) (lf 3408153))) (node (node (node (lf 22541666230281) (lf 3408215) (lf 22541666230281) (lf 22541666230281)) (lf 15637815465) (lf 14027432077) (lf 15638012073)) (node (node (lf 7748434236364146507923) (lf 9664552976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879653521) (lf 14564368581) (lf 9224480056518695862450)) (node (node (lf 10330573015638421454856) (lf 1335363) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12685107381) (lf 136904298930377) (lf 69827243532351)) (node (node (lf 123705863954585) (lf 16643981379) (lf 123705863954585) (lf 123705863954585)) (lf 56629748359175) (lf 122609976598687) (lf 3227941)))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 1597575) (lf 1597575)) (node (lf 1859747) (lf 15772319828) (lf 1859747) (lf 1859747)) (lf 44535120453701) (lf 15637979301)) (node (node (lf 9887797121270329483268) (lf 3457383) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094009381) (lf 13893165199) (lf 69826438291503)) (node (node (lf 99516339626131) (lf 15771828248) (lf 99516339626131) (lf 99516339626131)) (lf 12148056213) (lf 122609976533143) (lf 8121147495)) (node (node (lf 981886983818403986) (lf 16912769148) (lf 981886983818403986) (lf 981886983818403986)) (lf 8523341871) (lf 16980386011) (lf 1729451534465237088))) (node (node (node (lf 10000375941) (lf 3211583) (lf 10000375941) (lf 10000375941)) (node (lf 56628003282983) (lf 15033303136) (lf 56628003282983) (lf 56628003282983)) (lf 8560262142083443769540) (lf 128108608413863)) (node (node (lf 113811198828687) (lf 3449251) (lf 113811198828687) (lf 113811198828687)) (lf 3288719399) (lf 123709085573265) (lf 111225344864161882050265136)) (node (node (lf 17044108140563) (lf 126454307012636) (lf 17044108140563) (lf 17044108140563)) (lf 2039977) (lf 48934106505241) (lf 13872496543863466164312)) (node (node (lf 52231030431767) (lf 139649252048936) (lf 52231030431767) (lf 52231030431767)) (lf 565315) (lf 1008926177527169180) (lf 3211529))) (node (node (node (lf 11208351879) (lf 3539273) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 17046683755) (lf 26940786663433) (lf 26940786663433)) (lf 1695939) (lf 66528037642313)) (node (node (lf 7674638256168252833928) (lf 83572547584016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452239) (lf 14295916691) (lf 2056437)) (node (node (lf 118208171548823) (lf 123155906297886) (lf 118208171548823) (lf 118208171548823)) (lf 16845856923) (lf 123709622509769) (lf 17114816731)) (node (node (lf 53328528777241) (lf 14227767363) (lf 53328528777241) (lf 53328528777241)) (lf 14295834821) (lf 123710025195735) (lf 3522841))) (node (node (node (lf 79790579942186610048679940) (lf 3211615) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 876589) (lf 1941709) (lf 876643)) (node (node (lf 46730922074131) (lf 138548129792016) (lf 46730922074131) (lf 46730922074131)) (lf 3959857203) (lf 1761367) (lf 8121131061)) (node (node (lf 14563877015) (lf 14227767331) (lf 14563877015) (lf 14563877015)) (lf 139100906021021) (lf 9150593986187843240136) (lf 1148555360443678942)) (node (node (lf 10805813401) (lf 17046683715) (lf 10805813401) (lf 10805813401)) (lf 98531217785703672605851654) (lf 1843297) (lf 3309863)))) (node (node (node (node (lf 872488965) (lf 3506485) (lf 872488965) (lf 872488965)) (node (lf 10773096719422698307588) (lf 139652204838996) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 44535120437257) (lf 1099005867595432100)) (node (node (lf 112710479126669) (lf 3211631) (lf 112710479126669) (lf 112710479126669)) (lf 7315234829) (lf 8781650092566125265038) (lf 140203773452463)) (node (node (lf 99516339658901) (lf 139648178307096) (lf 99516339658901) (lf 99516339658901)) (lf 1396149972701069334) (lf 9076770979996205891734) (lf 8523800663)) (node (node (lf 33537319477269) (lf 11274838056) (lf 33537319477269) (lf 33537319477269)) (lf 17114325179) (lf 16980336797) (lf 3227907))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 6912598055) (lf 15435915366) (lf 6912598055) (lf 6912598055)) (lf 8560262142083443769480) (lf 9076870068535266394278)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 123709085524113) (lf 958515)) (node (node (lf 47830836387863) (lf 136349911810076) (lf 47830836387863) (lf 47830836387863)) (lf 4228358203) (lf 53332287332377) (lf 1121531563521933528)) (node (node (lf 8191075032088930599054) (lf 116560312827956) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1614019) (lf 53332690034775) (lf 3244303))) (node (node (node (lf 13356032135) (lf 3342667) (lf 13356032135) (lf 13356032135)) (node (lf 10920940888539839889416) (lf 17046683760) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1679437) (lf 16712016103)) (node (node (lf 82814444134824463330082835) (lf 92368640737296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 26941055115281) (lf 1744981) (lf 2023651)) (node (node (lf 711652314142883974) (lf 136350046027806) (lf 711652314142883974) (lf 711652314142883974)) (lf 68723570860085) (lf 119311441666201) (lf 8389615677)) (node (node (lf 10625756950164884652056) (lf 15033172035) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 13758931077) (lf 123710025162911) (lf 3490077))) (node (node (node (lf 110512261111943) (lf 3375457) (lf 110512261111943) (lf 110512261111943)) (lf 1433773) (lf 5436465223) (lf 1925347)) (node (node (lf 29139004497941) (lf 10200834072) (lf 29139004497941) (lf 29139004497941)) (lf 12550840499) (lf 52232641372183) (lf 16980582645)) (node (node (lf 7969714099905612644488) (lf 15033172003) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12684992669) (lf 9150593986187843141784) (lf 1148553160883421374)) (node (node (lf 10805780625) (lf 123158724870216) (lf 10805780625) (lf 10805780625)) (lf 127008023060679) (lf 15101321425) (lf 3506473))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309867) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 303139) (lf 136352864600136) (lf 303139) (lf 303139)) (lf 127007486173319) (lf 1013431976446263456)) (node (node (lf 110512261243017) (lf 3539297) (lf 110512261243017) (lf 110512261243017)) (lf 1532079) (lf 6375989263) (lf 16980484269)) (node (node (lf 29139004465157) (lf 13087473688) (lf 29139004465157) (lf 29139004465157)) (lf 33538661720085) (lf 103367511432038939215052822) (lf 16980549845)) (node (node (lf 10404369013426501148690) (lf 1335403) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100905971869) (lf 1827035) (lf 8523817073))) (node (node (node (lf 2483200005) (lf 3473719) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 14362214486) (lf 99517413499013) (lf 99517413499013)) (lf 99135754527523827993837576) (lf 57731273252903)) (node (node (lf 25840603766799) (lf 3539313) (lf 25840603766799) (lf 25840603766799)) (lf 12684992677) (lf 62128917192781) (lf 1076488969238724782)) (node (node (lf 117108525670533) (lf 98966515908636) (lf 117108525670533) (lf 117108525670533)) (lf 11437512784544167936022) (lf 48934106603593) (lf 17114800375)) (node (node (lf 10537361557) (lf 123156577386536) (lf 10537361557) (lf 10537361557)) (lf 140200551768223) (lf 15101173917) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3211591) (lf 2617434119) (lf 2617434119)) (node (lf 127005338427527) (lf 139653412798566) (lf 127005338427527) (lf 127005338427527)) (lf 745551) (lf 1908841)) (node (node (lf 97316510998665) (lf 3391869) (lf 97316510998665) (lf 97316510998665)) (lf 11879702671) (lf 5839167571) (lf 1007699)) (node (node (lf 5838659603) (lf 92369580261406) (lf 5838659603) (lf 5838659603)) (lf 8254906427) (lf 53332287234073) (lf 8523833435)) (node (node (lf 1318945) (lf 15772057652) (lf 1318945) (lf 1318945)) (lf 46734412161093) (lf 69825498701903) (lf 3522835))) (node (node (node (lf 40134925950983) (lf 3490133) (lf 40134925950983) (lf 40134925950983)) (lf 15637749927) (lf 14027432133) (lf 128108608430249)) (node (node (lf 12013723795) (lf 116557896908816) (lf 12013723795) (lf 12013723795)) (lf 11879702673) (lf 12544308434414017740820) (lf 2056371)) (node (node (lf 10330320810210796666888) (lf 12080021539) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11658617006051033448476) (lf 136903762026697) (lf 1139548161054703804)) (node (node (lf 10805829789) (lf 1597547) (lf 10805829789) (lf 10805829789)) (lf 56630151028807) (lf 122610245099679) (lf 3244321)))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 123159530176596) (lf 1351843) (lf 1351843)) (lf 8486466154191170060422) (lf 15906660517)) (node (node (lf 15944059559941) (lf 3342691) (lf 15944059559941) (lf 15944059559941)) (lf 1417261) (lf 14027448463) (lf 69826572574823)) (node (node (lf 83417800140907063963435012) (lf 123155503644696) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11363716796102272647188) (lf 119311441649815) (lf 16443416757)) (node (node (lf 102814874558611) (lf 16643981347) (lf 102814874558611) (lf 102814874558611)) (lf 4228341791) (lf 16846151899) (lf 8389599329))) (node (node (node (lf 10000343173) (lf 3178813) (lf 10000343173) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 126458870415456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 128107132035271) (lf 108203214782563847118569510)) (node (node (lf 96217938927759) (lf 3252619) (lf 96217938927759) (lf 96217938927759)) (lf 15906218125) (lf 62128917192721) (lf 7584194665)) (node (node (lf 7822122132367603810436) (lf 116558702215196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16711590057) (lf 66526963769431) (lf 17114783959)) (node (node (lf 6936696433977169445004) (lf 11275206696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1548449) (lf 16980287645) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3408201) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663461) (lf 16644923512) (lf 26940786663461) (lf 26940786663461)) (lf 1695949) (lf 66527500755017)) (node (node (lf 7674638247921714299016) (lf 3383707) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16040452263) (lf 5839151123) (lf 679987)) (node (node (lf 87421443301523) (lf 109961766567966) (lf 87421443301523) (lf 87421443301523)) (lf 12819325107) (lf 119311441764553) (lf 17114833147)) (node (node (lf 18144022437905) (lf 139650057355316) (lf 18144022437905) (lf 18144022437905)) (lf 11953868503918561476612) (lf 52232641437727) (lf 3424537))) (node (node (node (lf 40133852274697) (lf 3473751) (lf 40133852274697) (lf 40133852274697)) (lf 15637749897) (lf 1679557) (lf 1117020816129196200)) (node (node (lf 1220629) (lf 15771762704) (lf 1220629) (lf 1220629)) (lf 797232803100295312) (lf 14564368533) (lf 2007157)) (node (node (lf 10330573015638421438472) (lf 1597603) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12685107357) (lf 123709622395033) (lf 69826438225983)) (node (node (lf 10805829777) (lf 16644595832) (lf 10805829777) (lf 10805829777)) (lf 56630687948871) (lf 140202699579551) (lf 3260709)))) (node (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 14227996756) (lf 1351717) (lf 1351717)) (lf 57729259987013) (lf 1099008067021586628)) (node (node (lf 86321394720901) (lf 3506535) (lf 86321394720901) (lf 86321394720901)) (lf 3020201997) (lf 16040845519) (lf 110621361578709332567638062)) (node (node (lf 117108525670547) (lf 10201464856) (lf 117108525670547) (lf 117108525670547)) (lf 9002857884217955877012) (lf 9076798002144061571270) (lf 8121147479)) (node (node (lf 981886983952621714) (lf 17046683683) (lf 981886983952621714) (lf 981886983952621714)) (lf 8523341855) (lf 15101288605) (lf 3162371))) (node (node (node (lf 13221601413) (lf 3277119) (lf 13221601413) (lf 13221601413)) (node (lf 2751782919) (lf 136354475212896) (lf 2751782919) (lf 2751782919)) (lf 7969930299079227113608) (lf 127008828350631)) (node (node (lf 927837190414786694) (lf 3473785) (lf 927837190414786694) (lf 927837190414786694)) (lf 4228259887) (lf 123709085556937) (lf 974965)) (node (node (lf 1677910035) (lf 10469859356) (lf 1677910035) (lf 1677910035)) (lf 2039961) (lf 66526426882073) (lf 16712130793)) (node (node (lf 86441664369572614550798358) (lf 12080144436) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 581699) (lf 1135030266031079580) (lf 3178765))) (node (node (node (lf 13355835527) (lf 3195211) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 17047576702) (lf 57727112241161) (lf 57727112241161)) (lf 1794255) (lf 66528037642281)) (node (node (lf 1543675923) (lf 85771570872336) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 14698602707) (lf 2007267)) (node (node (lf 118207768879239) (lf 126454441230366) (lf 118207768879239) (lf 118207768879239)) (lf 9224227824150620029082) (lf 136904298930391) (lf 17114816699)) (node (node (lf 53328528777233) (lf 14228676692) (lf 53328528777233) (lf 53328528777233)) (lf 117111478853765) (lf 140202833862875) (lf 3277083))) (node (node (node (lf 79791760533807327459983364) (lf 3277151) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 483375) (lf 1679501) (lf 1007723)) (node (node (lf 29139004465171) (lf 139647641436176) (lf 29139004465171) (lf 29139004465171)) (lf 3557187603) (lf 52232775721031) (lf 8389566549)) (node (node (lf 10268876937) (lf 14228414548) (lf 10268876937) (lf 10268876937)) (lf 12685058221) (lf 8265118743802991411352) (lf 1148555360443678910)) (node (node (lf 123705863938201) (lf 17047249022) (lf 123705863938201) (lf 123705863938201)) (lf 118211393167559) (lf 6510338081) (lf 3375401)))) (node (node (node (node (lf 1409359877) (lf 3522869) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 123159664394326) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 57729259970569) (lf 1099008066618687652)) (node (node (lf 95118293049477) (lf 3285391) (lf 95118293049477) (lf 95118293049477)) (lf 90673421238059478307602444) (lf 1712209) (lf 131407143362735)) (node (node (lf 117108525703317) (lf 86871887822876) (lf 117108525703317) (lf 117108525703317)) (lf 1396180759832051750) (lf 9076798002144061472918) (lf 1040503)) (node (node (lf 10478020867438799962132) (lf 13087604776) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 12819226783) (lf 15101239501) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6912532487) (lf 15772467302) (lf 6912532487) (lf 6912532487)) (lf 8560262142083443753096) (lf 8781695141208057757862)) (node (node (lf 26940249612297) (lf 3219847) (lf 26940249612297) (lf 26940249612297)) (lf 4228243471) (lf 1008921229322191048) (lf 1007735)) (node (node (lf 1677910023) (lf 138548935098396) (lf 1677910023) (lf 1677910023)) (lf 4094124083) (lf 66526426865737) (lf 2056315)) (node (node (lf 8191210140627843104918) (lf 117659824472116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1630403) (lf 69825498701915) (lf 3457297))) (node (node (node (lf 7305658333200028598407) (lf 3375445) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920940892388331929608) (lf 138555109113976) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 5436448837) (lf 15638257865)) (node (node (lf 10134659219) (lf 98965710602256) (lf 10134659219) (lf 10134659219)) (lf 62125695672361) (lf 12544308436063486623812) (lf 2023635)) (node (node (lf 963853893275631750) (lf 138549069316126) (lf 963853893275631750) (lf 963853893275631750)) (lf 68723570860061) (lf 136903762043033) (lf 8389500989)) (node (node (lf 10625756950164884652048) (lf 15033983072) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 14295801989) (lf 140202833862863) (lf 3522845))) (node (node (node (lf 84122371432581) (lf 3408225) (lf 84122371432581) (lf 84122371432581)) (lf 1417379) (lf 6376005711) (lf 2056427)) (node (node (lf 46731190542357) (lf 10939990040) (lf 46731190542357) (lf 46731190542357)) (lf 12148170899) (lf 103367511432038939215151174) (lf 2040053)) (node (node (lf 17044376608787) (lf 15033720928) (lf 17044376608787) (lf 17044376608787)) (lf 16980091053) (lf 1794139) (lf 9408965512754617893054)) (node (node (lf 123705863905425) (lf 126457259802696) (lf 123705863905425) (lf 123705863905425)) (lf 118210990497927) (lf 15101321377) (lf 3522857))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fa3a6c6770e99 0x283a532c3e90a5a 0x287a533ca0d0a5e 0x299e533853b0a52) (w 0x1f3e3e788b51101 0xa32440c4c70a05 0x1402534c39d0742 0x21ac280c5070d82)) (q (w 0x1402283c7cb0f62 0xc32535c5c50a62 0x29b617986fb020a 0x29be39785eb0a2d) (w 0x2134538c8cf10d5 0x18b4366832294e7 0x1eac3d688951052 0x8e4280886f10e2))) (q (q (w 0x1eae39283e90ca6 0x1f2c53ac8cf1041 0xbcc0b4832114ef 0x231a53dc10514f3) (w 0x1b5c31048c79192 0x8cc18f461b8c36 0x200c10e827b072a 0x1e743cc879f0fd2)) (q (w 0x188638f80070f2e 0x5a253ec2d5016d 0x1dd253fc1430a56 0x1f2a540c6df0dca) (w 0x1b3c2814a8394e2 0xbcc1904a858d86 0x138a544c14b150f 0x146a545c4c70a4e)))) (q (q (q (w 0x2a3e0aa8a8d8e5e 0x2a460a781530035 0x1c94293814b0a09 0x1b7c28f4a93898e) (w 0x17641fb85198a32 0x4ac1eb84f2952b 0x2a6607e830c952f 0x1d9a535c13d14d5)) (q (w 0x7cc4af4a9b86f6 0xe7c1464a9d9472 0x15cc4fc4a9f8736 0x15a450c4aa18ad6) (w 0x242a550caa1140e 0x2a8448c89090ace 0x15cc2b889fc9547 0x28dc2b78a06954b))) (q (q (w 0x15b44874aa5954a 0x2a9655289191212 0x217a3ecc8c90fb1 0x2572435c86b119e) (w 0x1f6a553ca3703e6 0x26c2554c819116a 0x2552555c3370666 0x1392556c20103d6)) (q (w 0x14a427f8aaf90d6 0x1b42558c4c70de6 0x1cf2454c7b11152 0x1c0439e4ab38dfa) (w 0x2ade34086b4956b 0x2ae64fe8569141d 0x2ae42b7856513f1 0x1ca4331873c9573))))) (q (q (q (q (w 0x2aee51789fd146e 0x287a40cc8b51031 0x27ea55ec9fd0aba 0x2af655e85590ade) (w 0x1de255fc3ff00bd 0x21ba560c5ef0746 0x2052561c895114a 0x2b1e18f8ac594ea)) (q (w 0x21fc564c8c910c1 0x242433489189597 0x2b3e1ea843a959b 0x1902568c66d0c2d) (w 0x22144414ad387fa 0x16141a481869107 0x1ea440b830e830f 0x16161fe851c8693))) (q (q (w 0x2aac48083351231 0x218e45a886295ab 0x2402565cacb0bf1 0x1d9a56bc32b0652) (w 0xffc28f4ad98e9e 0x146228fc72f0bde 0x1c5c5584adb87fe 0x2b76174828c9563)) (q (w 0x24ca56fc333128d 0xc3a570c92d0ade 0x1af41844ae385e6 0x1cac51643098626) (w 0x1bf44e643138e4e 0x1eb43ee4ae58e06 0x1bf43838a188fbb 0x273c0918a1c95cf)))) (q (q (q (w 0x201c43c885a8247 0x272a574c27b089a 0x13a2575c7090dfa 0x2022270c4e10d76) (w 0x2b8a274c27b0f4e 0x23244594809958e 0x1c644044ac7902e 0xe8c0e1480985e6)) (q (w 0x2bbe38e8a6095db 0x10f2547c5ef151d 0x205a578c43b08ce 0x27bc00d4af39192) (w 0x221440e49ef9322 0xc3c57bc86715eb 0x1c9c5594af989ca 0x2bf6442886695f7))) (q (q (w 0x287a57fc2011381 0x2b244594b018402 0x2c1646788909607 0x1392583c59d08b5) (w 0x201c13d4b098d9e 0x7cc2f18aec900f 0x25144a6801a95db 0x5540ab8151129b)) (q (w 0x276c54889529617 0x27ea548cb0b12f6 0xc02586c40307f2 0xcd41968249050e) (w 0x20644654b0f8422 0x2c461ea84f29033 0x1cf2589c08502f9 0x2c5e31a8b158e52)))))) (q (q (q (q (q (w 0x26f258cc6ff0a46 0x185a58dc9bb0a72 0x12fc2338b1d88d6 0x242429c890a897f) (w 0x2c861ea861c963f 0x2c42591c6cf0619 0x1cf2592c7010ace 0x18d43948b278ace)) (q (w 0x205c1844b298e02 0x96a595c7a9042e 0x1c0458b4b2d842e 0x2cbe3a78774962f) (w 0x245a412c8b51049 0x2cc648e88b58f16 0x93412482cb0efa 0x844394873315aa))) (q (q (w 0x2cd603888d49667 0x200c59bc8af0f39 0xaac3454b39800e 0x216259dc6170c3a) (w 0x2cde2268007166e 0x154420584911665 0x1741df8b29162e 0x170c27f4b178c72)) (q (w 0x23244274b298e3a 0x1a1430b4b3390c2 0x2cfe3428618967b 0xa325a0c2f3063d) (w 0x2c1a1bac3750712 0x88c30c43898b62 0x1e963d387a4960f 0x20a43d3c88510e1)))) (q (q (q (w 0x1e6441f83cc9687 0x2d1e3a886ec968b 0x2d2637d810b09c5 0x18725a5c3c50c39) (w 0x245a5a6c577085a 0x20a45a04b4f8f22 0x1c9427f88710f5a 0xcbc4814b51871a)) (q (w 0x243412484c716a2 0x1ddc28685bb0596 0x1bf43a7873d0eea 0x174118821107c6) (w 0x2d3e5a7891a96a3 0x2c5c4858b3116a2 0x2c6431c86350e52 0xb2c19a8248962f))) (q (q (w 0x2d4602e82111663 0x289a5a9c6ff0e79 0x2d5e2638b558f22 0x219c3d6881d15c5) (w 0x187410b8b5709c6 0x13fa5abc1050dee 0xd641d84b598e4a 0x2d763c889c896b7)) (q (w 0x131c5ac4b5f865a 0x10b45ab8b5e96b3 0x1b5439e850d0aee 0x17d43948b510eee) (w 0x2c6431b86390c6a 0x1df25abc4dd162e 0x8443948b571662 0x138a598c63900ba))))) (q (q (q (q (w 0x14343ba4b57898e 0x143436a873c96bf 0x1cf25b0c77d0eee 0x14025b1c7010aa2) (w 0x1c945444b659686 0x2d9e2b38a169513 0x99616282650491 0x1b542058b670e79)) (q (w 0x2d443be87770922 0x1ca427a805d077e 0x2cc43c886390c6a 0x2da65b18a1696a3) (w 0x289a5b5c7570519 0x2cc43c88b5116d2 0xc8a598c6350e52 0xbcc2808b519686))) (q (q (w 0x1c742e18b698286 0x2dbe442885296db 0x1e1452e4b718ffa 0x1f563d787d496e7) (w 0x232a5bac0ff124d 0x1e74003486390c6 0x1bfc30b479d8f3e 0x138459984228f3f)) (q (w 0x232e3c88a5c8847 0xb2c1244b319662 0x2de636784e296ef 0xb141d84b7b861e) (w 0x1e1459842c58596 0x2df60c581be9663 0x1ffa5bfc06d02d9 0x1ebc41547ff8f5e)))) (q (q (q (w 0x90e121828c9057 0x2e0625486590851 0x4145714b8380e6 0x1ebe3d7881e970b) (w 0x9ea40fcb3904f5 0x1b3418f48039006 0x216642c844c9673 0xa321b6c36d0519)) (q (w 0x228a5c3c38306e6 0x2d7c39e48a3914a 0x28245afc6fd0e9e 0xe244a04b899416) (w 0x18621c4ca5703aa 0x116c1468b8b8d12 0x9243aa875704c6 0x2d8428682cb0eea))) (q (q (w 0x17410883bf0e7a 0x1ca45298a630dfe 0x100c31b86390c6a 0x2c58786ec971b) (w 0x1a1422d83e10ea2 0x1741df86190c3a 0x1f323a8ca570dfe 0x5bc587c8171192)) (q (w 0x273c37d8105170a 0x1cc3a88217065a 0x142c1c48335136a 0x2e345c4873d16be) (w 0x18d439483bf0dfe 0x137458c86370c72 0x24b21c4c40307fa 0x414187475181fe))))))) (q (q (q (q (q (q (w 0xe5c53d4b5f8df6 0x21425c4c71f0276 0x2e363e88851914a 0xc025bac10516e9) (w 0x2e340b740e981d2 0x2e461788316971f 0x2e4e039806f11b9 0xc925cac6870c31)) (q (w 0xe225cbc71f0276 0x2e6658b8b310f16 0x18825cdc3fd1409 0x4fc10c8b9d8436) (w 0x2d7c186835b026e 0x208440b893b0646 0x70c3d887a903ce 0x5bc4ad87cb0f9a))) (q (q (w 0x262c52489e91712 0xbcc08286fb0e3e 0x7440e1895a902f 0xcb44e48817038e) (w 0x108a40bc9af00e6 0x143c40b442381fe 0xb2c16682310a1a 0x2e6c02e82110492)) (q (w 0x2cc41c483351732 0x1ca439e8b19162e 0x1f32166c6fd0c6a 0x1e5c00348179592) (w 0x6240df47998f32 0x2e5e1cb8b969733 0xe245cdc78b14b5 0xb3658b8b31059a)))) (q (q (q (w 0xe263d4886109c5 0x14143d4ca711029 0x131c3928143170a 0x22943fd48618df6) (w 0x1e5a5cfc7d10ff7 0x138a3cbc007168a 0x219e40e87ad10ce 0x218658c83e310c1)) (q (w 0x17d43948b4d0e79 0xb3426e86370c6a 0x2a0c2824637842e 0x131c392814314fe) (w 0x273431b8860968b 0x2c5c1668a2b065a 0x21865a885048c6f 0x2d36392814305e6))) (q (q (w 0x2daa31bc6ff0c6d 0x205c0b44b6b8cfe 0x205c2714ba189c6 0x81c1058b5e9747) (w 0x2e9e1e284de974b 0x18da5d4c13f02d9 0x1d3c3bb46379662 0x99610882649757)) (q (w 0xc7619286c30639 0xcb44e74325871a 0xc741c68bab0d87 0x141443887ad1052) (w 0x131c0a18725169a 0xcd45bb8baa90e3 0x8c41088871145a 0x2da43c589c890e3))))) (q (q (q (q (w 0x2dde38f82310b86 0x2ddc5d6c78b144d 0xb3431b8871065a 0x18e402e872907c6) (w 0x102a166cb171632 0x170c52e46378ace 0x1c942488b69165e 0xefc5b389c90816)) (q (w 0x1bf439e84f507c6 0xff42b38a0c90e3 0x21c64388a2696cf 0x4fc1c882df1739) (w 0xc7c12f825d026e 0x1eb441087fd0646 0x2e0442688530f62 0xbcc03986590e3e))) (q (q (w 0x26fc4fd8a2d0f5b 0x27644bc8a23134a 0x2dde17983228ffb 0x1e2c4e781430e4a) (w 0x2e0442687b11042 0x26d25c0c3e300e6 0x1e2c5054b9d8f16 0x21c43fe8b9d1702)) (q (w 0x1cf41f185510ace 0x285a3fecbab0dfa 0x2db45b389f90f5a 0x284c4d189bd143a) (w 0x2eac3fe897513aa 0xcd419682490596 0x84439483e30e7a 0x18e431a805d0462)))) (q (q (q (w 0x1bf41668b171632 0x1ff63928b688f5b 0x1412438c3df0c39 0x2cc450d4b678d9e) (w 0x1ec4410832296d3 0x1eb41668b688f63 0x2da65b68a2a859b 0xc325b6c09b01a1)) (q (w 0x5b257ac7d315ea 0x170c4da4b81971a 0xe8c4af4baf934a 0x298c3fe877d0b8a) (w 0x2734515823116d2 0x1ca424884031662 0x2c5c58c863907c6 0x18da3d6c32d0f5a))) (q (q (w 0x1c041df873d16c6 0x17439482cd0f5a 0x1fda166c3370c6a 0x1eb64108637919e) (w 0x2182410c5730e79 0x20ac19348618e4a 0x2c5e2b9840a864f 0x1bb258cc4d10a35)) (q (w 0xdb21aac35506a6 0xce4124436d86ee 0x2da62b58ab49663 0x1b542488b170e79) (w 0xefc5b087770efa 0x28ec2b88b52962f 0x2c5c1658b309763 0x2c5e02e82111762)))))) (q (q (q (q (q (w 0x1ff4598c32d1381 0x148c2b6890f143e 0x16ec248873d0816 0x2d843bb877d0daa) (w 0x84411882490596 0x1ff602e83bf07c6 0x26fa5a6c4c71699 0x2d8648189bd0a56)) (q (w 0x1ff25d8cac50619 0x18e431a8729066a 0x1ca45a947fd859a 0x28b45a68a1c9767) (w 0x2ecc29185570ac6 0x247451d86c307c6 0xb3458b87fd0462 0x18d639486350c72))) (q (q (w 0x187431cc4710c31 0x2c5e26884f28ffb 0x196412f8b9f02dd 0xfe42bb4b4d80e6) (w 0x14ac5a24bb58806 0x1964039825e968b 0x14143658628976f 0x2eee07f8a8a9773)) (q (w 0x297c5dec78314b1 0x6040c18ae8977f 0x197430686408307 0x1a741464ae98e52) (w 0x2f0e599842a9783 0x145a5e2c5d90a2d 0x138a5e3c4d70baa 0x23925e4c88110d6)))) (q (q (q (w 0x2eea5e5c07300da 0x294c1b64bbb8dee 0x221444b4bcd86f6 0xdbc1be828c979f) (w 0x2f462f1877886df 0x2f4e3178ac30a09 0x1aa2429cbcf10a5 0x1b2c3164bcf8926)) (q (w 0x2f5e3268a5897ab 0x149c545886b0a09 0x21ae263872107d2 0x245a355c6ab0ec1) (w 0x1d825ecc62f0d1e 0x19a4505486390c6 0x2256452889497b7 0x181a5eec5dd0c0d))) (q (q (w 0x18dc4484bdf8bb2 0x294053881e8c6f 0x6dc0dc818102fe 0x185427940a58396) (w 0x6063c18a46814f 0x139a0dbc3e30c89 0xf8c32041b995ee 0x2f5428246158462)) (q (w 0x2f8653888b09123 0x10da5f1c18b06ad 0x153458c4be5878a 0x2c0e58184e29633) (w 0x2f9e32d865113fd 0x2fa637886f31435 0xb2e16580590491 0x2fae50b868f1421))))) (q (q (q (q (w 0x2fb651383e91409 0x29825f7c0530c81 0x18245a54bf18f06 0x1e0c52f4b4b842e) (w 0x2fd6396864097e7 0x10aa5fbcbbd14c1 0x11e40504bf9895a 0x1e963d2800697f7)) (q (w 0x67c0d280910305 0x176c28c41838396 0x2ffe152861e97fb 0x23da600c0710855) (w 0x285a601ca5d05c2 0x52c4ad4c058f06 0x302605580d2980f 0x2a32605c4010879))) (q (q (w 0xb8448b4c0d8bb6 0x2c424e48d591aa 0x1a3c1f48bd2981f 0xb8452d4bd38e3a) (w 0xb8450b4c1191ea 0x14d45034c1391ce 0x281417088e4982b 0x30662938880982f)) (q (w 0x306e378852916ad 0x272260ec7811329 0xa3260fc9cd0f1a 0x1d9a610c37f06e2) (w 0x131c5e44c238e0a 0x309601984f29793 0x1de2577c71715dd 0x1b2439f8321071a)))) (q (q (q (w 0x196c32b8a04984f 0x30ae0a5895e9853 0x1de2616c6e30c3d 0x30be5b5828d074a) (w 0x30c63c6878714c5 0x1dee3bd86db0ef9 0xb2a3bec49b14f9 0x84412542cb8422)) (q (w 0xc0610983008497 0x1a8a3acc67f0eb1 0xefc20846a38cf6 0x1a9e33d86a68823) (w 0x1032352c67b0d49 0xefc205440d877e 0x136e1e084da8817 0x2a521f0c3bd07c1))) (q (q (w 0x8441244a7d8aaa 0x103e1df840e8493 0x1a2a354c67b0d51 0x83c117468b8cf2) (w 0x2a563958b62845f 0x2f3a074c35301d1 0x19c43414b638cf6 0x90610482408d07)) (q (w 0xf321e7c3b5079d 0xedc1f943cd876a 0xfd61db83f487e7 0x1a6234bc6730d2d) (w 0x19d430546998ce6 0x876103821c8c17 0x2b8a10fc207043d 0x56c28f4ae38dea)))))))) (q (q (q (q (q (q (q (w 0x2e1637d8b848a3f 0x2c8259fc705167d 0x1c145ca4b218e16 0x21c63858870972b) (w 0x2022532c72114c9 0x151c5c148098dea 0x2f3e37b84e29707 0x309a5e9c64b17a5)) (q (w 0x81c3104c278d7e 0x1e8e3d180068c43 0x1a3cdc79b000d 0x1f0c06e40078f42) (w 0x1f0e3e280dc8f43 0x9ea06ec7c701b9 0x201413d47c59002 0x1f1e405829e84f7))) (q (q (w 0xb0a14fc80d053d 0x20b41a542c3901e 0x200642b844c8697 0x1132402c85b0899) (w 0x222c305444d90ba 0x2036447860a9017 0x182a407c8890c15 0x22ac368460b911a)) (q (w 0x1b4645686d0905b 0x1d3242bc8c10e99 0x230c3a6485b918a 0x1e8646787a08e9b) (w 0x1f0a1a5c8cf0695 0x23243e347c39192 0x20b6464882c8f8f 0x1f4a3dfc8a50f7d)))) (q (q (q (w 0x22143f047d3910a 0x1f7e41e87de8fc3 0x3723e0c83d0f81 0x20f414f40dd907a) (w 0xb0e41e82c2853f 0x1f1241ec8bd1089 0x22fc3f547c5917a 0x1e6e45f879a8fd7)) (q (w 0x203a400c8bf1001 0x22bc3f6480f917e 0x202e457880a8fdb 0x1a3f7c89f0fdd) (w 0x227c13d4007913e 0x210643c884084f7 0x1e8a422c8791091 0x21e440247a390f2))) (q (q (w 0x20e641d8838900b 0x6a3f9c83b0fe5 0xf0400d445588aa 0xef61de801a8783) (w 0x6a41dc96b0035 0xecc00d484993ce 0xefe1df801a8767 0x6a1e1c3c30035)) (q (w 0x116400d445188a2 0x21764cf801a88b3 0x6a43cc9d30035 0x27cc00d488593ae) (w 0x222e4fb801a9113 0x6a446c9eb0035 0x278c00d488f93b6 0x2296483801a913f))))) (q (q (q (q (w 0x6a455c9df0035 0x238c00d48ad9372 0x6e495801a915f 0x116a00cc01908b5) (w 0x3c22d48bd92de 0x5600a845a801f 0x3a222dc9891179 0x81441d40e98426)) (q (w 0x20ee4c38848840b 0xf0a1d9c96d0765 0x83440643c3842a 0x182e106860a901b) (w 0x202a407c20d101d 0x259442e480b841a 0x21764b988789093 0x222243cc9771109))) (q (q (w 0x26644454885932a 0x222e4c6888c9113 0x227a446c97b111d 0x23fc452488f9306) (w 0x22964bf88aa913f 0x22ba455c9691159 0x248c00d48ad91b6 0x5400c89ee8037)) (q (w 0xc82457ca4f001e 0x177c00a48bd9056 0x2b1c18648bf8bae 0x14a429989f89183) (w 0x26ec1f489c29187 0x1c5c2948880918b 0xbdc0bf87a09193 0xbcc5d88a8882ff)))) (q (q (q (w 0x1e8629e8a1885ef 0x2cda467c1330a39 0x10aa46dc4cb0992 0x205c27048e38952) (w 0x3fc495c16f120f 0x2b24584830c92d7 0x8ec40f496f95e6 0x1d3c3bc4235846a)) (q (w 0xbac173828c903f 0x267e09b879c9313 0x11324dcc2390c55 0x2f8a252c4a5094e) (w 0x26243a989d385fa 0x81c12d49d78762 0x1f5445349db8412 0x13640ac80ec93bf))) (q (q (w 0x279e03c89ee93c7 0x2644527898911e5 0x27ce17d832093d7 0x1fec45b49f7826e) (w 0x1cbc2f7881e9613 0x2f8e397881e966f 0x5a2619c68115b1 0x257209ac0f5026a)) (q (w 0x17944574c358746 0x2eac5f18497186f 0x1b041904c398e5e 0x2b2453a84e30d9e) (w 0x4ec0b487cd0f96 0x30f636783209877 0x30fe0778217062d 0x31062f783a317c5)))))) (q (q (q (q (q (w 0xeca621c2390c59 0x10da622c1190256 0x11d461c4c4787f6 0xfdc5374c3995b2) (w 0x11d42cc88ae9893 0x179c4574c4b95b2 0x277c35a4c4d8bda 0x313e11b832293bf)) (q (w 0x295c00780151111 0x25c04080d498a3 0x302603c8c0898a7 0x32a62ac3a30761) (w 0x4fc4cf4c578136 0x3166039816c933f 0x316e0fc81e711b1 0x2b6a62ec13b0641))) (q (q (w 0x9ec41b4adb82b6 0x1fc262fc33d0732 0x27ba630c21f0f46 0x2a5a604cc531812) (w 0x56c4f74a978e1e 0xed426f4c6382b2 0x79c62a4c658772 0x319e1f1842898ab)) (q (w 0x204617187c51021 0x31a617c8391063d 0x31ae268854f0a35 0xc725c8c2171721) (w 0x972636c2b7056a 0x18b2637c209040e 0xdec18b4c718092 0xdec1bc893e98e7)))) (q (q (q (w 0x31c60238c7098eb 0x5b463bc7d51175 0xe3418f4c798e6a 0x31f61a3839898f7) (w 0x2b6263fc07304b9 0x18ea640c70906f6 0x1cc2144c8387fa 0x321e01e83bc990b)) (q (w 0x10aa644c07302dd 0x18c5d44c8b8956 0x3d406d84e29753 0x13442a7858481b7) (w 0x323e1288322991b 0x97a648c12b1109 0x982649c7d10ff6 0x2f3264ac16f173e))) (q (q (w 0x321a5e6c37b132a 0x4ec1914c87841e 0x13cc23785b6992f 0x1cd444a88b69933) (w 0x327623a8ad89937 0x223264fc019077d 0x289400c800f002a 0x30260f28c089943)) (q (w 0x328e38781191621 0x137a652c23b0c59 0x18dc12f4ca78992 0x32ae1d1877a9953) (w 0x1462656c23904b9 0x2e5a657c13307c6 0x2e5e09d816d14ee 0x2262658c015190d))))) (q (q (q (q (w 0x16fc42c4cb39056 0x6462845bf8b8e 0xf8c46745c794ae 0x31463e98166919f) (w 0x2e7c0b64cb59052 0x30ea65cc25f196f 0x1dd452b4cbb81fe 0x148265ec67b0cfe)) (q (w 0x327a65fc13307c6 0x310a64fc3f707fe 0x544454cc18e46 0xefa661ca4b0032) (w 0x134454b4cc58232 0x33260c681ae998f 0x190431d82cf0491 0x10f401984349997))) (q (q (w 0x333608c84f28067 0x2cbc667c2d30d4d 0x13c21b4cd197c6 0x335626c83c099a7) (w 0x254a66bc7270e79 0x12343544cd98276 0x322e0378c8a99b7 0x275266ec0ff179d)) (q (w 0x12c1f94c6598ca 0x337e11f832287e7 0x201c40187a3133e 0xed421089d099c3) (w 0xb40684ce3876e 0x179428b4ce581a6 0x33863918ce099cf 0x18f2674c6f31791)))) (q (q (q (w 0x1da431ac63b0c6a 0x124c2064ceb8e4e 0x26ba319c63319db 0xb40504cef8f22) (w 0x181a016c0d101a6 0x33ce2f08cf18962 0x6fc0de82d1016d 0x11dc0d580a085a3)) (q (w 0x33406982a3006a 0x6ae2488410806b 0x26ba151c70109e5 0x33de4d98cf58f1a) (w 0x26d467cc787135d 0x33f6363876099f7 0x2fba67fc783135d 0x1e3c4d94bef80a2))) (q (q (w 0x340e3c989ae9a03 0x1ec1e04d059362 0x146c248840c9a0f 0x342639584d90a3a) (w 0x342e34883e70c51 0xbba686c6c109c5 0x52c4644d0f8592 0x268432789a89a23)) (q (w 0x1b4c36e861c9a27 0x29965ea8a649a2b 0x269a5eac655135d 0xb3431e4d1799de) (w 0x18343cf4d198c76 0x34763408d1b8cba 0x220268fc4d10a39 0x183468c4d218e42))))))) (q (q (q (q (q (q (w 0x18b268cc7290cba 0x1c745e44ac39586 0x3496393881e9a47 0x2ee65388b051771) (w 0x2f4a67fccff1369 0x334c53e4bd3898e 0x13c42cf80150962 0xc7a669c3ff0b26)) (q (w 0x1412693c2090416 0x1c3418b4d298286 0x34b653a88b09a57 0x1bfc697c60d0dd9) (w 0x34ce334873c9a63 0x5a24b5c1d512d5 0x3f40b44907920e 0xedc2958d289a6b))) (q (q (w 0xc3269bc7250772 0x34ee5a48d3995ee 0x1bd429d8d3d8216 0x35063c989e89a7f) (w 0x350e3bd82d50385 0x27a26a2c65513d1 0x30ea6a3c9f10f1a 0x4ec4a54d498392)) (q (w 0x1cbc3bc8c270746 0x2772613c74113ea 0xfe431d4d419a82 0x70a6a5c72d0d36) (w 0x154c5474d4d816a 0x1cc46414d4f89a2 0x354e2ef877a9aa3 0x355600c800f0765)))) (q (q (q (w 0x27526abc3d9086d 0x1bcc4f88d598b42 0x123c0e14d5b8de2 0x16a46a34d5d8c0e) (w 0x276453e89d09abf 0xc326b0c5290a7e 0xde40ca4d638216 0x1cc428e434d869a)) (q (w 0xff43068cca9acb 0x19444e889e10e62 0x359e4ce86470cb6 0x351a6b4c2ab045d) (w 0x1cc42c24d478b42 0xeec1db8c428b0b 0x275458889d09887 0x35ae29185430a96))) (q (q (w 0x27626a6c5e11a99 0x14dc6b589d509a2 0x178c3bd4d6b8a86 0x35be2f8877a9adb) (w 0x1c143a7837f0ecd 0x35ce5348d718d0e 0x21ca6bac7ed0439 0x19a44e848bd917a)) (q (w 0x35e625a86069aef 0x35ee28d84910a39 0x35f639585510a35 0xc326bfc1e91625) (w 0x31726c0c8a9102a 0x20ac5444d8385e6 0x361e335899c9b0b 0x1bec08581b90619))))) (q (q (q (q (w 0x13ca0dcc3b50772 0x100c5374d8988de 0x363657489e09b17 0x310a6c7c5eb1af9) (w 0x2c526c8c7230ca6 0x224c62189e10cba 0x26dc17986f9105a 0xee419a832d133a)) (q (w 0x27c43a086ff0776 0x197439e4d938e3e 0x365e1cb8d829b2b 0x18a46ccc65d13c1) (w 0x1cfc1c687770d1a 0x20ac41688950642 0xedc439886d10de 0x191c39383bb0772))) (q (q (w 0x34a429a8d769b37 0xedc39281431b36 0x1cfc6134d9b8772 0x2264449882b105a) (w 0x1c8c335899d1886 0x176c32383bb0772 0x27c437c8d9b13b2 0x309e48289b705e6)) (q (w 0x146a6cdc1f10c0d 0x14626cec51700b6 0x36726cfc15b080a 0x368639584d10aa2) (w 0x1cf219cc3391209 0x369637e8da38e56 0x526d3c55b0e79 0x147428c848b09ae)))) (q (q (q (w 0x1cac2ad843d15e2 0x1482028c05100b2 0x1bfc6ca4da982b6 0x1a241174dab8e52) (w 0x109c5398d289b5b 0x241432c80730a6a 0xedc1978331133a 0x29ce39283b50772)) (q (w 0xee437d810509c9 0x29cc4f44daf876a 0x36c619a899c94e7 0x1de26d9c06f02d9) (w 0x185a667c775199e 0x14c46944db587aa 0x36de39283b9076e 0xc32588c70b1621))) (q (q (w 0x196c39a4db986ca 0x36f65648c649b77 0x34da6dfc4010875 0xed41dc80ff155e) (w 0x18341228bf49a6f 0x27444f0899d0802 0x1954324865713ea 0x370639a87870c8e)) (q (w 0x370e36d86e51b39 0x2b6a6e2c2f31059 0xbcc1864adb8bba 0x5f419581309b8f) (w 0x2b242d18c649b93 0x1bcc69b886d1252 0x15844ec89d51a52 0x1c641dc83b70aaa)))))) (q (q (q (q (q (w 0x16a44f84dcb8a46 0x35166a287349b9b 0x373e4e88ac91166 0x34a453888b11a89) (w 0x373c632854d13b2 0x148c38c83b9076e 0x372e6ad8dcb13a2 0x148c6decdbd1165)) (q (w 0x35126e7c9d50de6 0x15bc4e885230e32 0x15946e789d50de6 0x36f26a2cdcb120a) (w 0x310a6dec6f309ba 0x355264dc7191936 0x326c4ce4d55802a 0x27946aa4c9b93c2))) (q (q (w 0x197c3368c9a9aab 0x3bc0be4c9b8c8e 0x373e157868a9b97 0x1cd26e8c78d13e1) (w 0x37563798dd38a52 0x24a26ebc4d51621 0x27a469b878d1b9a 0x359a69bc5430de6)) (q (w 0x2b2445987350652 0x137438c801118ca 0x34dc4ec85430de6 0x34de306861c98cb) (w 0x192411683d913c2 0x1c346e087350766 0x27a438c8c651b7a 0xcac48285431936)))) (q (q (q (w 0x356c6e04c658de6 0x14dc69487a71172 0xedc6228cd313b2 0x311638c83b913ca) (w 0x167c3748c9b1675 0x35ac58885a11ab6 0x31944ea83d5188a 0x2794386832b120a)) (q (w 0x1cd24f2c9e91a8a 0x195438c86f31b7a 0x27944e8854b13d2 0x27964f48dd11ab2) (w 0x27964f2832b1209 0x1e1c10e87ef10ad 0xe22480030cae 0xee4224cd3909c9))) (q (q (w 0xc39a4857876a 0x1ebc45488b315c6 0x2b241b2835b06c2 0x139442b886910be) (w 0xeec1da83b90216 0xe37a82f30e32 0x27a40018d5f1251 0xe4f289b713aa)) (q (w 0x215e245848d0ef5 0x6e2001cd470005 0x311649481b986ca 0x31962d285a713e2) (w 0x5441d980831aad 0x35546b083f702ae 0x27c40dc89290b2e 0x14a44ec853f13a2))))) (q (q (q (q (w 0x27546328543120a 0x35521d9c2f31a8e 0x31941d9859517be 0x150c4ec89050402) (w 0xbcc6a389d50a52 0x14fc25889d08767 0x16842ca89d51aaa 0x165c6aa4bdf88d2)) (q (w 0x6e44e889290962 0x2f7c4f884690a7e 0x2f7c6a389d497bf 0xc821d9c2f30766) (w 0x20c21b4bdf872e 0x26dc1d9800298cb 0x181a001cd4513ca 0xbcc0dc43b38402))) (q (q (w 0x27c44948331136e 0x18c411c8db08373 0x1ca44fa89e10d1e 0xeec1db87110e4e) (w 0x31162cb8c4493cb 0x2ece0018bb313d9 0x1d04416889313c9 0xbcc1dd83b90df2)) (q (w 0x1bfc4f2873c9937 0x2412669c00313da 0x8e419183370286 0x22644158335133a) (w 0x276439182f319a6 0x27b437f873d0e56 0x2ece5d989e10006 0x2ecc669c32d136d)))) (q (q (q (w 0x366a5d9c00313da 0x2f444a54d398bc6 0x24146138c970e9e 0x20ac5a0838d066e) (w 0x1c8c11c8c431132 0xcb44db82f30e4e 0xc4f68bb30c8e 0x27b45d989f51b0e)) (q (w 0x19ac4f64c278006 0x2762621cbb30006 0x252c0a181f317ba 0xc8c19b8397120a) (w 0x310c4ce82391682 0x20ac00189ed05e6 0x309c34786291132 0x1c8c1db8bb30c8e))) (q (q (w 0xc4f68cd30776 0xc4f68bb31b32 0x1504211494b93d2 0x164c2cb89d51252) (w 0x127c03983b5076e 0x135c6ce44239296 0x6e62cb81b89253 0x97c6c882311b19)) (q (w 0x215442687ff160a 0x2ece1708071084a 0x27a44e888e10cb2 0x355425884b50912) (w 0x309e24f83b5076e 0x6e448284231aed 0x1d6c2c989d50e7a 0xc4f6894b184e))))))))) (q (q (q (q (q (q (q (q (w 0x27a43268d928373 0x1c9c39489f513c2 0x108e3ad800313da 0x26dc4ea82f31889) (w 0x108c0dc87030e02 0x252c00189ed184e 0x27445d988e08373 0x12c425a848913d2)) (q (w 0xed41db85951aaa 0x1bf439e8647093e 0x27b40dc89f11296 0x1c465444238006) (w 0x238432c82e11b22 0x12c425a89e913a2 0x278411c85951aaa 0x6e44f884230e52))) (q (q (w 0x6e64a5800313da 0x2d4a211c7291a61 0xc4f687038cd6 0xce25d9c1b9133a) (w 0x225c5b78ce30a6a 0xedc209864b0c52 0x1cac4ec87110776 0x278439389f50d1e)) (q (w 0x16544f843398e52 0x12c44db8d551936 0x127c19c89d1065e 0x1c440dc899d1296) (w 0x27b45d9872713ea 0x27820dcc9e90006 0x21345828d911a36 0xed41db8071084a)))) (q (q (q (w 0x27a419c8702865f 0x267432c832e8673 0x127c00189ed0672 0x12dc4e8846b08ce) (w 0x6e425d88e113d2 0x29cc4db41b99296 0x34a44368ac91b5e 0x275448289d10e4a)) (q (w 0x158c2b8856d13b2 0x27b40dc85230aae 0xe1dc83b70006 0x2e0c0dcc3371209) (w 0xedc6c8889716de 0xc4ee866913a2 0x334a197cd871b32 0x159c4ea83399b5e))) (q (q (w 0x225419789e50e7a 0x14c4436886f1592 0x277419b89051b6e 0x36dc0dc47038006) (w 0x1964671884d14e2 0x1c0c4e884a90a5a 0xc4ee8335133a 0x213c56483388373)) (q (w 0x241429183b71706 0x27742ad89d10abe 0x1cf44ea8db10006 0x6e44ec872b152a) (w 0x332a0dcc6ff065e 0x1612028cae900a2 0x1cac028432f89b2 0x146306866307fa))))) (q (q (q (q (w 0x27a219cc6df1621 0x122c21b41b98372 0x1c0e0ab851900f6 0x3502426c40d0a2d) (w 0xe0dc89ed0006 0x185a0dcc4d70a35 0x1b64374861d1ad2 0x23860898dd6912f)) (q (w 0xedc39a8be10a09 0x2eaa482c7170772 0x176c3ba494b8d1a 0xe1e1c38316933b) (w 0xc8a4dbc10514fd 0x6443c49d1950a 0x275650a8015001e 0x33524e9c3a513a5))) (q (q (w 0x1cc428c851b0812 0x44408d887893c3 0x27d616486a893cb 0x1042539c2e515b9) (w 0x10d421f849300a6 0x2ece396863a95bb 0x2ad2613c7311919 0xf41174ab58ac6)) (q (w 0x303e2598c0e9887 0xc82622c64b1a15 0x1e92646c6bd0d6e 0x227a64dc0fb021a) (w 0x245400780150032 0xd461a881949953 0x334e25884b70029 0x335632786551481)))) (q (q (q (w 0xc82671c6f50e69 0x29d40a18725150a 0x16bc50b4d0b94e2 0x34c607e81051276) (w 0x330e525800f1985 0x339a6a0c1c91a69 0x187a673c72f09ae 0x313c10e4d458d12)) (q (w 0x200c3d187ed029a 0x126c3534c4f900e 0x12c2824d4785aa 0x22c44158a710646) (w 0x10aa6aac14d1176 0x31dc39a4b7196e2 0x19a44b84d5782d2 0x356e31b862a9ab3))) (q (q (w 0x31fa6afc68f0c55 0x331a63fc2070412 0x1e344c54cc78a9e 0x262a6b3c98f1ac3) (w 0x35ae4c78d698f26 0x5ba6bbc7871315 0x1e3c4be4c7798ee 0x35de6bb898e9b0f)) (q (w 0x5ba6c6c6571315 0x35844c94d9180da 0x1cbc2ed881e9b27 0x366e44a862a9b33) (w 0x34b41914daf904e 0x82c10487351b63 0x36f62d089749b6f 0x3c00a80190409)))))) (q (q (q (q (q (w 0x373632a898a9b83 0xf8c1fe862d1301 0x250c2aa85dd0a32 0x50c09d8b0512f2) (w 0x1cd46db88b10266 0x16844ba85430de6 0x23f438c820d0412 0xca44b14dd18656)) (q (w 0x22ec3ff8c7f1bb3 0x376e2a587190e6a 0x25c46ed86f31b79 0x374619588fd1ba2) (w 0x37444c586571bb1 0x3744196898e9ba3 0x376632c898a9ba3 0x1cf26edc1430645))) (q (q (w 0x1cac6d343398672 0x37761148b949b4f 0x377e268854f1621 0x37446b4cd6912f9) (w 0x2cda6e8c32d131e 0x325c6938943071a 0x140a4a1c20b0412 0x1cb45d54b378d76)) (q (w 0x320e3068c829bc3 0x378e34685bb0ef5 0x14826f2c47107c1 0x31ba6f3c77f0dca) (w 0x2604039868f1ab6 0x824335865d12c6 0x376a637c647041a 0x357a6edc20b0412)))) (q (q (q (w 0x1de26f4c20d0412 0x37446c94deb8e5a 0x328a6c9c32d131e 0x74c0b74ca389aa) (w 0xc441b289209ba3 0x81c10580ef023e 0xc466c989670df2 0x25c46f6c5691621)) (q (w 0xc464ba8af30622 0x18f46f7c4930815 0xe3416b83b09be3 0x1ffc69389db1be7) (w 0x196c39a88bb1056 0xccc4c789630a66 0x364c4b386f9066e 0xd641b2892103ea))) (q (q (w 0x2bcc10383110616 0x259c37c882d098a 0xc46105820d1b26 0x361e58885611b0d) (w 0x36da6fac65b12e2 0x258a6dbc1430a6e 0x2c944b88c7f066a 0x1fec37c8db7131e)) (q (w 0x259c0a18323104e 0x36de10582091b26 0x373619a8dcd131d 0x37366e68dd912c5) (w 0x2c966fa8b25131d 0x2c944b183351acd 0x3bc6db8dcd12e2 0x131418888fd061e))))) (q (q (q (q (w 0x834103820b105a 0x25d46c989670df2 0x1004320420d95e6 0x2c841128205048a) (w 0x13544c586491302 0x81632386df0dd2 0x8146c380ef061d 0x259c37c82070416)) (q (w 0xcd44c742059b26 0x159c66b4205840a 0x36344c743118e02 0x265c10289630622) (w 0x25c2102c6470e82 0x31fa102c2051b9a 0x19a441389710ff6 0xcdc47e81430646))) (q (q (w 0x82c104866b12c6 0x1fda6c3c205164b 0x31fc0a18db78f62 0xcd44b888fd12c6) (w 0x8246c38311066e 0x8143a089970416 0x25d41068d6715e6 0x8144118dda840b)) (q (w 0x83619b8d66840b 0x2602102c20511fa 0x2b146ed4d679bd2 0x364c4b38207170a) (w 0x37366ec8c7e9b0f 0x2e926ecc56d0e79 0x23f4082852b10ce 0x1be410284c7041a)))) (q (q (q (w 0x138a102cd9312ce 0x259c37d8529020a 0x349a106c4c71b26 0x24840fa83b1071a) (w 0xc3c16b83590216 0x1ffc3d789db0616 0x81c6c68dd51176 0x259c37d820b14ea)) (q (w 0x219e10688fd1b26 0x219c4edc33312c5 0x8364c7820d11fa 0x1cd447e8d8d13b5) (w 0x20544588867974a 0x364c4b386fb041a 0x219a106c98f0a52 0x22cc6c989670df6))) (q (q (w 0x8344348ac90f5e 0x23f2106c98f0a52 0xcdc1064867866e 0x36f4106cd8711fa) (w 0x24824edc2051326 0x1aec18780fd0b5e 0x1c9c4cb85c30a06 0x364c4b382070416)) (q (w 0x8144c9820d12ea 0x37344b84d278a62 0x1e9c693873d0ace 0x209c4148af30ff6) (w 0x258c6ed81431046 0x1c1c19b833511fa 0x276c4be820d12ea 0x1fe24edc2051326))))))) (q (q (q (q (q (q (w 0x191c5924d278692 0x16846b449db93b6 0x8144c9820d12ea 0x81639289db131e) (w 0x259a106c3e30875 0x2dc24edcd93174a 0x12a40398c7f0a8e 0xf142d1897d1ab2)) (q (w 0x3bc07e84f31242 0x13444c58d9312ce 0x8144bc85510e02 0x29d44a14b258c8e) (w 0x31fc63787f7132e 0x1be44c9866912e2 0x191c592830f0d6e 0x25e4103820b152a))) (q (q (w 0x364c4b3898b040a 0xff438f8d668417 0xf54188843b132e 0x31fc03089710cd2) (w 0x262c103820904ba 0x2c1410289790aa2 0x82c40d87fb102a 0x25c402889808417)) (q (w 0x93410586590c9a 0x262c1028979130a 0x81454a897880a3 0x219c02889630cd6) (w 0x8146d1897880a3 0x25c432c8c7e8417 0x25e42af855b11fa 0x206c3fd898b040a)))) (q (q (q (w 0x1bfc105833512c6 0x23f463f8d588417 0x258c40d87fb066e 0x82e1058647066a) (w 0x25d419b89db11f9 0x3702028c20b00a2 0x544197420b930a 0x1443c9898e8623)) (q (w 0x1694246820a865f 0x8043ba86070b2a 0x265c397874f0bb6 0x25e4197897d0f0e) (w 0x262c028898f040a 0x25f40288d6a8417 0x8144bc820b0ab2 0xcbe01e83e08417))) (q (q (w 0x259c5d285af12e9 0x1446bb46b79b26 0x250c56286b690cf 0x25e438c8867132e) (w 0x263c10588fd040a 0xe3440446b780a2 0x3f410485db103e 0x82c47e86b71242)) (q (w 0x364c4b38051131e 0x8144bc872f040e 0x263c6b48867132e 0x263c6b0899300a2) (w 0x1d64376405180a2 0x8161aa80e9031a 0x182a103c7b11029 0xeec40542098776))))) (q (q (q (q (w 0x182e1dd880c8417 0x373a1ddc3bb101d 0x1bf456c46b788f2 0x202e2688d7c9013) (w 0x2382406c55515b5 0x1574188480f8ad2 0x219e38b8dd48623 0x1de2470c4d11b1d)) (q (w 0x3dc0bf48fd8e4e 0x5fe29e896a81ef 0x3422490c5471915 0x1c9469449438022) (w 0x259e37d896e92c7 0x33424b5c7071895 0x1c5c674496f8e5e 0x25d62938bd292e3))) (q (q (w 0x35524bcc7211771 0x1c944e8497d8e4a 0x26160f389d69303 0x18fe31f86dd0c85) (w 0x2612321c52912e1 0x1f44f749858702 0x64658407d9362 0x263e5f38d129317)) (q (w 0x264e5e58b351211 0x259e67189671165 0x230637a88c119c5 0x1e5a4cbc60b1151) (w 0x2bdc184479780a2 0x27463b3835909c6 0x275e53a8a711301 0x276e0b48a831101)))) (q (q (q (w 0xc7a541c14310d5 0x18aa562c33d067e 0xae415b8adb9672 0x1c5c3908a428573) (w 0x2c961f4862895ef 0x297259ac14302d5 0x30c452d8b398f02 0x2e963a78dea96e3)) (q (w 0x22225dcc79314b9 0xc825e5c15702a2 0xfa42824bd39a5a 0x32cc1914be78e42) (w 0x312e0958cc49863 0xc8a637c79709bd 0x1a6263fc14705f6 0x1f240874c8b857a))) (q (q (w 0x10a2087c0510f32 0x1f261f28b5908fe 0x31825acc291043d 0xa44081810501ea) (w 0x150412f825d02d6 0x219a630c05100e6 0x28a25f0c8c917c2 0x296a658c7190e4a)) (q (w 0x2f02662c78f0f26 0x2f0639686450cf6 0x3346297854513f5 0x5400780191159) (w 0x53408748ad91de 0x1482477c143028e 0x2f42674c72f0bb6 0x17428c4bd18746)))))) (q (q (q (q (q (w 0x14c28c4d0980b2 0xff45e34d13809e 0x7c40de4d298e62 0x4f42e58502837b) (w 0x356642583f49aab 0x5a402281030f4a 0x4d6028813502da 0x1e6c08183cb09c9)) (q (w 0x12c1fa88471002 0x4d40d8831d13ee 0x1f545648a7112c6 0x22cc45885cb1056) (w 0x131c4338be11176 0x4d6028813d0de6 0xf2e25d84b5001d 0x60a052c0510149))) (q (q (w 0x14411a418380a2 0x1e660288798846b 0x1e6a003c051000d 0x14446d479b80a2) (w 0x1e9602887a491b7 0x1e8a3cec0510f39 0x14440347a380a2 0x13a602884e8900f)) (q (w 0x1f12401c0511005 0x14413d47c580a2 0x2046028881084f7 0x267a4fbc05118bd) (w 0x144670499f80a2 0x326e0288c9a98bf 0x17ca028c051189d 0x154c5144c4f8b0e)))) (q (q (q (w 0x15ac4864ce19232 0x242a2b5cce10aa2 0x27ba670ca0d0abe 0x320a6b0c1110236) (w 0x19a46d24c838cbe 0x1ccc2b58ce09acf 0x1ece3cc87b28ad7 0x291a670c727165d)) (q (w 0x276a6b4c7270e52 0x3fc6b5c7250286 0x3c00a88a49aef 0x11326beca330032) (w 0x16746544d878f4a 0x16844854d8d8b62 0x363e2978529121e 0x364e2c384971951))) (q (q (w 0x1a6c6d1c5871951 0x11d43968bab103e 0x36961bd870915b2 0x11d45d58d93103d) (w 0x364e1bd870915b2 0x18aa6dec793122d 0x2c141918dc18d9a 0x22c46e7c82b1b9b)) (q (w 0x219c11c8dd59176 0x7cc47d814b15ae 0x376e48b86490e22 0x2b2412d8c3f09c5) (w 0x8e445d88b30ffe 0xec456b82d710ce 0x131c6de890f1bb6 0x1b841bd87090de6))))) (q (q (q (q (w 0x30fe48b86491b1e 0x16846c7c793121d 0x24343468c3f1216 0x1c9c48c89170e5e) (w 0x30fe6d289111b26 0x161c65485df1b1d 0x1c9c48c8c3f0ef6 0x1c2456c84751b26)) (q (w 0x24546b9891706f6 0x34b439a4c3f91fe 0xe8c54488fa9ae7 0x1e1c48b4d8f871a) (w 0x369638c87349b27 0x282c4fc81c91711 0x247a6edc94f125a 0x26826f4c1cf03a6))) (q (q (w 0x28626fac9a30a82 0x291a6fbc54b0a82 0x23046fcc7130e2a 0x41407e892e9bf7) (w 0x90e10882429bfb 0x14626ffc52b1101 0x32a700c9e1081a 0x380e03f89890132)) (q (w 0x381615682a50761 0xfa41f58c9b0c15 0x91420486409c0f 0x157458942458e62) (w 0x382606b810e9627 0x382e2e085bd10b1 0x230c4fd853f1419 0x38361e38d869187)))) (q (q (q (w 0x306c26f810901f2 0xf9426386f10a66 0x8c40db4e0f87d6 0x1c940a18320836f) (w 0x2b245bd4e1185e6 0x2dee45d88b30f5e 0x308e33c867f1845 0x1862709c78d1495)) (q (w 0x384c527432f865e 0x3856118863c9c27 0x36d270bc7931495 0x19f433c870b0cbe) (w 0x386632b8a4a9b6b 0x386e31e805d0c75 0x36a2105c20b10b1 0x1c243b34da98812))) (q (q (w 0x97a70ec6790cfe 0x294a584c7351612 0x1eb412f4e1f8f1a 0x1bf43b34e219682) (w 0x389611c8b409c47 0x292a713c7931af9 0x73c0b74e298f0e 0x8e409d831c9c57)) (q (w 0xf5438586169c5b 0x388a717c67d0cf2 0x271a711c6790cfe 0x1bc437a8a531536) (w 0x5b254dc6790cfe 0x4140b54e31839e 0x38d63ea816a9c67 0x1cac6d084d11099)))))))) (q (q (q (q (q (q (q (w 0x2c963668b249c6f 0x1dda71cc78b1af9 0x8e412f4e3b8e4e 0x38fe3e98d409c7b) (w 0x3f449c4e41903a 0x2f3470e4e439182 0x2a6a144c28914a6 0x50c4eb46ef8dde)) (q (w 0x38760a185009537 0x3562722c06d04bd 0x38bc50a4d598f4a 0x38a67148a4e9c5f) (w 0x310e30c8c430c2d 0xa0e33e86790506 0x2852723c0590491 0x19e45834e4989c6))) (q (q (w 0x30f44b14b078cfa 0x29c445d882b0286 0x15b42054c3d9162 0x2840664e4b8aae) (w 0x2c1e3868b069c9b 0x19ec33f872f1339 0x393e3ce85be933b 0x2992717c6f31c5d)) (q (w 0x1ecc03b4a6587d2 0xfc40a6889080ef 0x22460a587aa8f67 0x232427181331b95) (w 0x1cc1304dcb898e 0x29c45828a649ca3 0xcd437f828294cb 0x394e32e8283865a)))) (q (q (q (w 0x25d611c814312e9 0x8e431788cf0645 0x39564bc87ca919f 0x28fc50185350f55) (w 0x2674512865d0cd2 0x39663348a029caf 0x2bf446784c509c5 0x20745128a75160a)) (q (w 0x15045368975102a 0x24e450a80fd0df6 0x388c1c083590b42 0xa0c39b873b0c8e) (w 0xbcc38f8335135a 0x233e347832d138e 0x28ca72dc0570819 0x4ec52987911cae))) (q (q (w 0x16ec1d489591c46 0x295c65e87770746 0xa0c39b867b0cfe 0x256619a89ad1496) (w 0x394c51f88cf1cb1 0x1e2c3c18a3314a6 0x2454525828312b2 0xe047214283866e)) (q (w 0x233e1418a4f06b2 0x200a4acc38d1c21 0xd641864e23933e 0x38762e18e1c9c87) (w 0x259a729c1370c41 0x16847244967820a 0x233c49c86cf01fa 0x1bbc4e38c230702))))) (q (q (q (q (w 0xa0c527875b0512 0x3926039842a9847 0x395e40182370f39 0x38a2641c7311905) (w 0x2b246114e298506 0x14dc38b88671166 0x26742d08a25142a 0x24544d68a4b0cae)) (q (w 0x38a452b8283149e 0x260611c89809847 0x292c5198c231c3d 0x1e92611c283149e) (w 0x308a09cc1390282 0x292c1418a4f0f26 0x4140a18bc89847 0x150c4e38a251962))) (q (q (w 0x2854144899d0dde 0x294c3c385a114ae 0x292c48a8283149e 0x354451f46ef9466) (w 0x19f433d86470c92 0x1bba33dc283149e 0x292c1418a4f0f1a 0x292c1418a4f0f26)) (q (w 0x271c17988ce8ddf 0x1c4456c82890a86 0x32f452b8a150da6 0x19e451987870b42) (w 0x292c48a8283149e 0x1e4c52986ef0b76 0x1bbe5258283149e 0x28942a184c713a1)))) (q (q (q (w 0x38bc50a8217020a 0x36d430c89c70cf6 0x28fc5838a030e0a 0x1bbc32386490caa) (w 0x19f433c867f14a6 0x292c48a8283149e 0x293c525878d1846 0x14a458146798506)) (q (w 0x293c37a8dd3098e 0xa0c709467b8506 0x19ea144c2890cfb 0x168449c8a150216) (w 0xa0c52787170b52 0x19ec33e8a528cf7 0xa265198289138e 0x295c144899d1449))) (q (q (w 0x293a144ca331c52 0xa2614482831c32 0xa244d683330cf1 0x19e6362862a8513) (w 0xa2233dc14d0f39 0xa0e1418a4f1c2e 0x1eca144cd751005 0x5040b5467d847e)) (q (w 0x12c12f467f80c6 0x233e1fa80450ddf 0x2f8427f80491c11 0x29c429484c70e2e) (w 0x245600188671162 0x210c22683cd194d 0x26763968b2e9273 0x1e9428280630ddd)))))) (q (q (q (q (q (w 0x21dc2e941398272 0x21de03682608ddf 0x9724d6c06302d5 0x18c28289c78096) (w 0xe8c5d240638282 0x274637984e28283 0x131c29488b31592 0x50c5f04a0390ce)) (q (w 0x14a426389d0942b 0x2552519cac9144b 0x18a51fc1e703f6 0x1fcc09c87a516b2) (w 0x1d363a688a88273 0x233a525c5f702d9 0x1fbc1f8806316b2 0x212c41788310f32))) (q (q (w 0x2d6412e47ef8272 0x35643f882391c7a 0x2e440314a4f8f46 0x29c445d87ff12fa) (w 0x1dbc6e040639162 0x356411c831d0646 0x1e0463a870d00c6 0x20ac1e684430ba6)) (q (w 0x210c2828481160a 0x29c4482813910f6 0xc0c45d87ff1162 0x22cc56484df0e2e) (w 0x14a437984c710ce 0x11343c38a4894a7 0xa5c0604a578b92 0xbe440382dd04c2)))) (q (q (q (w 0x174c22585811152 0x77c11980a914ae 0x1e8c63087bb0fca 0xfac0b6860b0f36) (w 0x1cc1f483c7082a 0x1f043ea84df14a6 0x3fc07788b31592 0x4e443d85050902)) (q (w 0x40c07a86f3120a 0x22ec3ff88b114e2 0x131c294830310ce 0x26e46ac4a538e2e) (w 0x24dc386837900c6 0x22c458286730cea 0x9745ac825e9373 0x1f1c10b8d2a94af))) (q (q (w 0x1e3416f8c7506d2 0x1b34403862b0d2e 0xc8c1c9838f05e2 0xfc411c8e2d0f46) (w 0x26e42308463026a 0x2c1441583cd0fde 0x4e445088430a0a 0x1ffc4588a71120a)) (q (w 0x137c38b83031176 0x131c43388b31592 0x294209ac5290de6 0x20cc1b387610b52) (w 0x9e413a8a31126e 0x11343d186710cee 0x137c09a83c707d6 0x2b2452985d11aaa))))) (q (q (q (q (w 0x3fc07788b3118e 0x241409c85050902 0x29c408180f50de6 0x219c45d87ff1162) (w 0x1c5c26385290606 0x18ac1608398826b 0xc7419186cd05f2 0x1e6c6ac88350472)) (q (w 0x20ac63a870d00c6 0x29c42828b051176 0x3bc3c787171162 0x1cc5254063920a) (w 0x4d42e185c500c6 0x3d40a185050902 0x285450180ff0206 0x22ec45887d514e2))) (q (q (w 0x131c38b86f310ce 0x10643cb40638a52 0x2b245ab41358046 0x9d60c581ba8273) (w 0x24944d385a919ed 0x9e60318a0301fe 0x26143bd8d0f0761 0x79c1d183791ae2)) (q (w 0x251c68083678506 0x16ec13c85c5175e 0x3fc49281431bfe 0x219c4588a711406) (w 0x1c5c27a806312ca 0xdac13d883080c7 0x9ee00c88aa84f3 0xcea1b4c7871391)))) (q (q (q (w 0x18c399867182c6 0x334c007827a80c7 0x1e5c015825c84f7 0x4d609a83e90472) (w 0x1f1e1e483e51b0d 0x27223f7c56f1afd 0x18345fa48318656 0xd0c45448338cbe)) (q (w 0x28144198a40906b 0x246c61f891c9067 0x2c0c43349059206 0x292e3c38a349373) (w 0x7e00f802704c1 0x9e33b86751151 0x294e031832b1b25 0x22a216cc2d91005))) (q (q (w 0xf1c3e38e070e8e 0xda2581c0fb098e 0x30c03b4a5394a6 0xa6c583c2610187) (w 0xc2c14dc0030526 0xe4440180a90432 0x117c6ac8e25072a 0x210c58183cd0882)) (q (w 0x4343ce87bd1936 0xbcc013800301f6 0x8643104b03898e 0x2c0c26f4b9185e6) (w 0x1e743f38d1103ba 0x280c085810d01f6 0x20ac03180030de6 0x22ec3e087af0ffe))))))) (q (q (q (q (q (q (w 0x13fc02488b31592 0x14a443388b114e2 0x294c5f084c70e2e 0x2e96343861e94a7) (w 0x137a5d7c7a50c15 0xa4c12d4bf58832 0x294a18dc31b06d6 0xaf435a4a538f12)) (q (w 0x82a15ec2db04be 0x1d32105c3e507d2 0x1d361f2820b100a 0x308e16f82db1005) (w 0x24b216cc2dd05b1 0x16a449d42dd8b52 0x1a0c15e880298c3 0x22a43a1874b0f2a))) (q (q (w 0x105470383c710b2 0x86426383e50832 0x1a4c35a42bd860a 0x972341cc231006) (w 0x200c16c82b500ee 0x1d8215ac0030f3a 0x97a1afc74506be 0xad412d40c38186)) (q (w 0x30a11ac003046a 0x110463740c38006 0x216a653cd5910b3 0xd0c4014cbd8686) (w 0xc2c45482330526 0xaf4104825d04c2 0xfa451284df0832 0x22ec3d787ff0a52)))) (q (q (q (w 0x22dc45188b31592 0x219c45882f3004e 0x1e743798717098e 0x1e94469889b0f46) (w 0xe0450442bd8006 0x5f41d8856f15c2 0xe041d8489b8402 0x28e449981eb15c3)) (q (w 0x1d9430f4d0192aa 0x35fc6084d0f8e0a 0x5ec6878c2b1412 0x3404100889b0762) (w 0x30c30482d70676 0x9dc1a380a91152 0x4cc39987950d06 0x1e944698717004e))) (q (q (w 0x1e743f381dd0f7a 0x142341c38d0006 0x1b143a2862b0582 0x8e471286830ec2) (w 0x117c23084631ab2 0x137c1e287970882 0x52c10b8219060e 0x231c3e087ff1056)) (q (w 0xc0c45b88a3160a 0x1c5c45882f3004e 0x274408580ef0de6 0x22ec4598ac9057a) (w 0xc0a3814d10ce 0x1a0e263852900c6 0x226e5628c2304b5 0x226c4e8c239194d))))) (q (q (q (q (w 0x1e94469879d0f2a 0x22a411a82089137 0x226c3ae835d06c6 0xc3d182f3004e) (w 0x257c2d4891e846b 0x1a0c11a830a8ebb 0x51c0318529057a 0x1ebc3ff882b029a)) (q (w 0xbcc4598ac91176 0x1c5c26388671162 0x86c57142358de6 0xafc05442bd821a) (w 0x1a0e0018b06857f 0x22ec3d782bd0469 0x1ad43ca423590ce 0xa6434c84df082a))) (q (q (w 0x1bcc10f8b5904e2 0x22cc5648529098e 0x228443388b71146 0xf943f887a511a6) (w 0xfa40a681470f46 0x2c1e5fa82609137 0x2fd6489832b1389 0xf1c454874b0899)) (q (w 0x2fd440184df05f2 0x234c3ce879505b6 0xfa43d182090f4a 0x8d41f2889b160e) (w 0x2b2453884ff14a6 0x53445d87ff1166 0x2f8443388b1028e 0x131c29480630006)))) (q (q (q (w 0x1e521f2c6f30e2e 0x226c58383e505be 0x2b2445d87ff0de6 0x234c52982351166) (w 0x51c001814d0f4a 0x22c453884ff17c2 0x131c38b852910ce 0x22a43a18e0e87cb)) (q (w 0x106452b8319004e 0x1bcc10483e509be 0x22cc56488bb0ffe 0x294c11a8a03122a) (w 0xc0a387a30fe2 0xfa45f0814d00c6 0x219c4588a7109fe 0xf9626387170a52))) (q (q (w 0x131c10f89d104b5 0x5340a387a30fe2 0x27042b788c48e87 0x71c4828dcb0656) (w 0x137c3cb845f0186 0x2a4311823900c2 0x52c3798d59149e 0x2b2445d87c10ffe)) (q (w 0x22c453884ff1166 0x131c38b852910ce 0x5340a3879d0f7a 0x1ad23dec00317c2) (w 0x1e543de847d0906 0x1e944698299052e 0x1d0c1388147029a 0x228c2638a7109fe)))))) (q (q (q (q (q (w 0x1ffc4598ac9116e 0x2f8443388b11176 0x1bcc38b85290006 0x111c42d88a888fb) (w 0x8e418c8d590412 0x1d0c139847d04b6 0x2b2445d87ff0de6 0x22c453884ff1166)) (q (w 0x131c38b852910ce 0xc0a387a30f4a 0x1e5223ecbe1029a 0x2164527448385c2) (w 0x1bcc23e848300ee 0x22cc56488bb0ffe 0x22c453884ff046a 0x131c38b852910ce))) (q (q (w 0x51c3d288d314a6 0x2f840a680630006 0x1a5c33c447d87ca 0x87c14a82710ec2) (w 0x8e403b82d904b6 0x11846ac8a4f06be 0x137c3cb8441088a 0x1ffc379847d0f1a)) (q (w 0x22cc4638ac91176 0x8d45018915160a 0x219c4588a7109fe 0x294c26387170a52) (w 0x1fc43d288a10f3a 0x18c00181470f46 0x8d61f28be1029a 0xc7c1afc3471151)))) (q (q (q (w 0x11f60f081a087cb 0x2b1418f83450341 0x1dc05f82d905f2 0x118c6ac8a4f0472) (w 0xc3ce87970882 0x8d401484de817f 0x219c4598ac91406 0x8d629486f3098e)) (q (w 0xbcc0a380270f8d 0xf1c0248003098e 0x1d2c11988028907 0x381c182879d1152) (w 0x120c22584e301ae 0x106412f82610432 0x1ffc00186f30792 0x1244598ac91176))) (q (q (w 0x2f8438b852909fe 0x131c43388b114e2 0x22cc56486f309be 0xc16263852910ce) (w 0xb62241c2f3004d 0x52c45481db0e96 0x1e742fc87e505e6 0x10541e387c70f36)) (q (w 0x137c06b810d1c0e 0x1bcc182848309c6 0x2d2445c88830006 0x13fc02488b31592) (w 0x29c45f087170a52 0xc1626388671162 0x16741648d6f1985 0x24ec1c083b105de))))) (q (q (q (q (w 0x296c52e8d71180e 0x38940ed838d017a 0x2d2445d882b0296 0x356422e879d0fce) (w 0x17e40e387930882 0x124086879708be 0x1c5c4588a7109fe 0x2f8427180d7060a)) (q (w 0x22cc56484df0006 0x220c29486f3098e 0x294c11a88671172 0x12611a878f00c6) (w 0x24120edc32b1209 0x18c0248a531062 0x12611a87930f1e 0x8d62ce85b11985))) (q (q (w 0xc1651885a9126d 0x120e1e383eb0f8d 0x113428281491935 0x3ec26383c70906) (w 0x271a0a4c5cf0b96 0x10c12e4743808a 0x1d0e3a18505008e 0xc223a5c5a911f1)) (q (w 0x243a3cac21906c2 0x51c282474b8e96 0xc8c11c8d588f7b 0x173c0a485050f8f) (w 0x3ec17984c70296 0x18bc16086968293 0x381c10482391c4a 0x110c2c089391152)))) (q (q (q (w 0xbcc0138b05088e 0x216a44dc8a1098e 0x18bc30588a9068e 0x234e1798b051682) (w 0x182c1858cbd1151 0x10a4469823904a2 0x120423f848510b2 0x216643d82f30ba6)) (q (w 0x298a469c7050c39 0xc2c10b88d30ef6 0x1a343498399158a 0x3894337862f071a) (w 0x182410486230472 0x24e445484131c0e 0x111c22185811136 0x326c58285bb10b2))) (w 0x3ec00388370f46 0xbcc0138149078a 0x1ccca71098e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(15,10920940892388331790341),(19,15237542093418975084594),(22,515044718053547161499015979150),(25,8560262142083443769477),(26,7674566192526900969608),(36,50779349004306307181355049),(40,3456776136663468947104060511313736342870048772),(49,6198651001501764984857),(59,178283313818643190094904737796),(62,74960817064825511073480744),(82,389300641935207681905832873525591345864708),(83,73753072152125359902728340),(95,127541469110306106117237685804012633366503686334551765678391607300),(97,1814678264449886429628391664237996152915349817181549412356),(109,102762974708232078596694035),(110,130869245464505973024653331),(116,12081062043),(123,124824616379946375282081811),(135,163423802254450952530827460612),(145,9371635122109512581172),(154,402911604487639958362151315646478536556550),(156,15385107023414891814932),(160,1148557008704356511),(164,17176050730796398700775422930676163358278320596309357252100100),(191,3579051193653321211912),(192,1144040757578834022),(193,386578382675346380550001040468561434411025),(195,1270082716897075218),(213,1035950524204638342),(219,9076870067985173766183),(220,9076798003793396162710),(222,68010268423848631332905102),(237,815220810108534808),(258,42208100642531451327920472706434441371),(259,1391677159399276566),(260,27112816739),(261,262473212563341868572330221634),(262,8560262138234817019975),(270,1315075283132653572),(271,1315079681447600132),(279,810742502202318980),(282,139102046625904),(288,10847144907794660253702),(289,8634116660276118233255),(290,8560329705974398263431),(292,95668787273862),(293,126455515512999),(306,11879637126),(314,57430876234641815261855886),(316,37480611392548597035008028),(317,4746640986166338136201148935602228),(321,235),(324,32038674249289998237212676),(333,1814678264449886429630551740868213905272207024698354089988),(335,130870204740245898366582796),(337,9187451443338951557268),(346,27038962371686654977368224277283319955580394717188),(348,886458764233252442973650935846),(350,11363739331692796911621),(351,9961593115210722435078),(353,130870278536229392593764366),(354,103365838430368),(357,105014636109975),(358,1121523314164293729),(360,549707643026093256057979797638),(364,14610298719827592028177),(366,1139534414205222940),(379,35062058781549237331288084),(384,102266662445202),(386,139095402348572),(388,1387141674136010772),(392,1040449724912705683),(393,136905774579798),(397,430166095739186561128813859260346428260375),(398,170428463366166),(402,170437120409622),(403,15975411826676717633558),(407,604186074354930017551022358725),(412,75264635327072511488237716),(420,15385107004170954899476),(421,124826092160020613624643610),(422,981888634763567250),(424,981889732597473426),(426,9076897086833086128283),(431,1022574140041488761575633805362),(435,631425892784804178123298168989),(436,98964570316852),(438,1053946228801650850),(439,1053946228331790493),(442,9335106447525364908189),(451,76473560916982665657426068),(452,15385107023414757572628),(460,420690206566829643433090855117810798445902887680442919378438593441621440381807991324328116228),(473,1013431976446263449),(477,26374619235),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(485,8634089656273022886021),(486,1459208065542299652),(487,1459212463857246212),(496,954875284611965060),(498,8377402724800088585515160926830630),(505,12027664488512367419431),(506,12027736546106405347334),(517,963883583378350214),(518,1035941177416278150),(519,1035945575462789254),(520,1035945575865442438),(529,1126036811544150194),(548,2352977417163207235222985291218964),(550,15053020595190753755202),(552,923326993851793540),(554,932334193106534532),(556,986377388634980484),(557,119860593524899),(574,47857968290287031035959950514738823180),(577,2150158273491421285300415744196626),(594,123314603042287727034376258),(607,73753035303679256004509896),(621,981902380739747986),(624,1531272257522401300),(628,1842030525603495980),(640,12617996333166656798742),(643,10367493556174091501590),(652,999917878962077846),(655,9408812373322373521543),(693,1121515609998917656),(706,8523368657784919367830),(735,119688342092277903713206338),(739,1144034165945630846),(773,27381252195),(778,9076843046387409543207),(781,129757942939812),(784,421971238626495623837598853285389619216388),(793,1076488417469587590),(794,75264709141079201391853694),(795,2941225),(796,9003056067342384013476),(799,1071984270166769830),(801,4464535452037144559636),(824,136351522816025),(828,108203399286036679835312166),(829,14647106643978392584196),(830,886468435639809360009666158599),(831,84628054391816724358004743),(833,1814678264449886429628391664233044392758208296081952915460),(837,138554371571884),(843,13503584177088541343790),(844,13503584176538181550126),(849,139654017630414),(850,139654017630382),(851,131407076245678),(852,139654017433774),(853,114852565098911132782813244),(859,16913375373),(865,139654687866932),(872,130568490055422470280331314),(887,120897230973367289347948574),(897,534855084371945943980223701127),(929,56830500705233119050761780671291883527),(933,1139494275051126808),(934,2531776929232029476406891715704034888708924344915905167410),(936,7379400237759766667285),(940,1144052860663316666),(942,1013396785898700828),(957,140203706269886),(958,131401304367238),(970,11363433064927097757716),(971,22972247214609227875139588),(972,1751936540138848260),(973,1769950938648330244),(974,1787965337157812228),(975,1121526065158439108),(976,9150539889658148102169),(977,1823994134176776196),(978,1842008532686258180),(979,3514711),(980,2810165),(981,31133308239327159508082710),(982,2548009),(983,3547445),(984,1860051520645808150),(985,7261949424761318277199185171496967),(990,103367511405016791359471635),(991,3481873),(992,3547409),(993,126033542186047456325828627),(994,1751958533056086060),(995,3456776132010866738094618425564554336420282372),(996,6937396204549960823247527316365320),(999,2892057),(1001,3514649),(1002,3547417),(1004,3416349),(1006,3514653),(1007,3547421),(1008,3514655),(1013,3219749),(1014,3252517),(1015,68009493660596985775947921),(1017,3350821),(1021,3481897),(1022,1099005867595505828),(1023,3547433),(1024,14499618272979467206722),(1025,1783483730447679532),(1026,14942340130748496445506),(1027,1819512527466643500),(1028,1148557009912430780),(1029,1121518367436087446),(1030,1013428127148531847),(1031,117111478493331),(1032,33853833920188962826453008),(1035,2793753),(1036,3121461),(1039,1148557009710989502),(1040,9187586568371679338649),(1042,3449143),(1045,3547447),(1046,126035018231867610875183154),(1048,10268573748),(1049,9408731281585072816200),(1050,1022574140041488761575499587634),(1052,3350847),(1053,80273342496875),(1054,3187015),(1056,3318085),(1058,3318087),(1060,756685010740740136),(1062,4990042282019735149658621567631494),(1064,3481929),(1065,2941257),(1067,140201759989950),(1069,15053110685878018850874),(1070,900800198816596040),(1072,26599578134324323012624406),(1073,12581242475301330321468),(1075,1693419987324821589),(1077,35062649189963331958652948),(1080,1044959372659425413),(1083,89464347790445215033270289),(1084,954843394345042004),(1088,103367511432038939215175702),(1089,3514721),(1090,1134987379439861884),(1092,1143994578694602878),(1093,80273342496880),(1094,963850593599782998),(1095,1035908187637710950),(1096,31133308239327159508082719),(1098,3481959),(1099,8560239617486827618436),(1101,93413868244099661545656914565353073936405730335744115099876587856208639205380),(1103,684627416702812184),(1105,3481969),(1106,1008886589873487968),(1108,124826092412252981700476978),(1109,810728206269186100),(1110,981897982155816976),(1111,1117012568181407864),(1114,83571407331352),(1118,1544799547535278102),(1119,9408893443614701092999),(1120,299617156656059775173943246868),(1121,963886881912594521),(1122,8486403092793753395252),(1123,3416445),(1124,12618117933655130808342),(1125,139646433468513),(1127,6612798422729536300421297610293289),(1130,684626311486185496),(1133,262468981064678267941168398340),(1136,9408960992110882447510),(1137,812122821762973238486863740936),(1143,26296571781038489540403204),(1150,1148555360644874430),(1154,684616420914790424),(1155,26599504284276740992450580),(1168,99135754568056224505602065),(1172,9076798003793396162695),(1173,26599504284276740992434184),(1180,555397317357814415208252370261797075697668),(1185,75264118746180302954217619),(1189,1148557009710727279),(1190,711649014467035166),(1196,1396220893684211737),(1201,12617969311018801217561),(1203,2454463747326441790823180771172377),(1205,77078356169943726322843768),(1207,9408979014756333183182),(1208,36573474427592991599411220),(1210,314470925933311842184455331865),(1212,1022571721747150195846537592854),(1214,13909241396178469666823),(1216,846844682422672907725531586582),(1218,626468389049427863518974288017),(1220,1053944579265675409),(1221,8634058124478226407589),(1223,1035937876733272169),(1225,900803498021822473),(1227,1022661787384861841762177138738),(1230,1148557009174192350),(1231,1787965337627713540),(1238,84628054184642345204613127),(1243,10330568541177731350553),(1244,299616552193149982704910614548),(1257,77078245219249011094184093),(1258,981901280825409620),(1259,15237433991633412866070),(1261,2393557092557860909331686183059476),(1263,84931208287543697500405808),(1264,69823657410009289765077124),(1265,7932901679850289528979),(1266,7822126636516986896468),(1267,74960817064829909455634552),(1269,1116994974048518160),(1271,1116972980930379896),(1273,1396180759831822355),(1274,139654017433777),(1275,38085074311364760144543774),(1281,544992735355641876),(1290,4464580491881843695641),(1298,1531290399598616596),(1305,1878067570906144788),(1311,88521222914078),(1317,123153826127968),(1323,732948758678933967724783665156),(1330,8376927351593283010995480424947750),(1331,1008923978503233625),(1332,1148546560659128482),(1333,12618009843414641926169),(1334,1387155418501259289),(1335,9408812373322977894598),(1336,3383639),(1337,1053944579265732770),(1338,3383607),(1339,2547993),(1340,292180447927016240232135835668),(1341,292180448775607011564763422742),(1342,1013428127551529110),(1343,10330568541176322007060),(1344,140203706269907),(1345,35062649189963331958677524),(1346,12617996333166656643094),(1347,1396180759832076310),(1348,1396163717401845791),(1349,12544308435513730736148),(1350,9408839395470833500310),(1351,9408812373322977501337),(1352,689133764974657566),(1353,12617964806319058239519),(1354,136904768676053),(1355,7969952822025367494789),(1356,93091568025196665124397081),(1357,15237433991633412866073),(1358,1134995625105686558),(1359,1053947327709200543),(1360,977365239832674376),(1361,977347095474798616),(1362,977347096280104984),(1363,1116981226327769118),(1364,2531613),(1365,10268639272),(1366,88520954478622),(1367,103669669072943054303297556),(1368,36573474423088291454156820),(1369,1139547611433074904),(1370,1121531562716569813),(1371,111229919670204060412805168),(1372,977365238222061640),(1373,73752740110680898591785032),(1374,977365238222078024),(1375,64987179143083960426365063),(1376,1148555360443490463),(1377,103669742931986839857840166),(1378,1396180759765016614),(1379,3088693),(1380,3416405),(1381,12581116359116721881120),(1382,1049422284114690072),(1383,8560262144832222838920),(1384,9003074081740625051817),(1385,74357498236005668642955430),(1386,8053391384),(1387,12147032088),(1388,1148557009576886460),(1389,886458764233279465124794974246),(1390,591805464962424588981524570308),(1391,86871686578206),(1392,1139515171141845149),(1393,1387175209240657940),(1394,136905640345652),(1395,139104663568468),(1396,136904701427878),(1397,139104663568436),(1398,1148541610709139598),(1399,139654620700759),(1400,8560262140434176327816),(1401,3416373),(1402,10367592619970448998420),(1403,136354877857879),(1404,2352977417163207235219136799080468),(1405,1148557009912398040),(1406,3514709),(1407,810736453881167924),(1408,963858841211764822),(1409,93411162435994257180481231763199597760416462280998135009713664909504908795910),(1410,3383655),(1412,2454463750953809558977229491585032),(1413,968358042658701342),(1414,1040445326731427912),(1415,2531609),(1416,972894631594893460),(1417,64987179116064012466552977),(1418,1121530463204991192),(1419,9002984003701568995476),(1420,9076811516241478590614),(1421,7822320306140880773172),(1422,9003056067342652514500),(1423,7822320290747717984280),(1424,1044959372659728548),(1425,11363716812595618291732),(1426,886400735498763035596462563379),(1427,9187586568371679437001),(1428,103367843486943064869191750),(1429,1878091758349754388),(1430,10921215642752396894246),(1431,1148557009711120606),(1432,136904230830132),(1433,2793801),(1434,10330573045874991202312),(1435,103367511535625029246705686),(1436,139646366326896),(1437,76171329700799479589470404),(1438,9335151507164628623556),(1439,1139538264241840292),(1440,1396180759832076326),(1441,2810167),(1442,3210116313278843133972),(1443,76473634987712128990462130),(1444,12544182333624451244061),(1445,1099005859071565861),(1446,2292130184724220264900957787332628),(1447,138548666441752),(1448,1544799546729873430),(1449,136905708339416),(1450,117656133574742),(1451,12544308436063620866068),(1452,1315079681783144452),(1453,104465417109565),(1454,98964435902516),(1455,11363577184513824161817),(1456,7896161325634938413108),(1457,139654017376430),(1458,11474298200596664598550),(1459,103367511405016790554009622),(1460,1121531562716471449),(1461,1148555905367113890),(1462,62870636653085369849487502),(1463,3514697),(1464,17047715961),(1465,139646366253153),(1466,810733700538114069),(1467,1396180759227973654),(1468,12544308436063486369812),(1469,113945538539667400341880852),(1470,67102393593621030745907350),(1471,84628054184646193696653329),(1472,12138353934861957513224),(1473,99136086609449551411879961),(1474,1387155418031357977),(1475,8633927506343123763357),(1476,38386641782556556710371353),(1477,9003056067342383816868),(1478,2695449),(1479,12138353934861957496840),(1480,421971238626495623837709520239032994414596),(1481,756683907134595081),(1482,1139538264241578148),(1483,38386641570875829284708360),(1484,67102393472023290916814995),(1485,138546988941409),(1486,1144006671912935464),(1487,2433305),(1488,287228688618555550912372457492),(1489,10367592635365759533076),(1490,9335151503864080212132),(1491,12544673243026667774034),(1492,10330573020586693566471),(1493,1148557009711120574),(1494,117656267792470),(1495,3763581683684949934084),(1496,11474397264393022095380),(1497,9408911461862038323398),(1498,69823731201487537983512728),(1499,89464679944432381115809817),(1500,139646433435745),(1501,102763306745121808962527257),(1502,136347965694072),(1503,138555109138552),(1504,631419243840446821342454792354),(1505,103064763441275221303656456),(1506,74357239914028594649227462),(1507,9076811514592278274246),(1508,292188911588502819581324345364),(1509,9371914347487110922366),(1510,103915996954748),(1511,12544348968460132958228),(1512,1148555360443572383),(1513,1697921934865874966),(1514,756671264898752552),(1515,1116958685332824105),(1516,7261479010266989440173547838554136),(1517,1144051210187161672),(1518,8302007728900270194847),(1519,11437553347727139790870),(1521,1148557008100319422),(1522,7969930299079226622021),(1523,103366958002694580072947734),(1524,138552693170293),(1525,1035944471051493460),(1526,963880278937100359),(1527,9076843046387410083975),(1528,1144050653183541361),(1529,1135043454063018097),(1531,139654620749944),(1532,812122821762932697843544236040),(1533,1067447680156934276),(1534,9408852906269715513494),(1535,9003029029250066129060),(1536,812120101089506725772176728081),(1537,1143993478645424169),(1538,116556756394068),(1539,86868935499799),(1540,5030552625516973389041000359534712),(1541,70126220906302428157116551),(1542,9408852906269715611798),(1543,71939277553794800009076881),(1544,1134986279256465449),(1545,954842291477291049),(1546,9150485846462082768921),(1547,900799095143538729),(1548,103367511432038389325045782),(1549,12544348986602209058836),(1550,138549404885113),(1551,138550545686580),(1552,1139539361270186146),(1553,14610330271413866733609),(1554,73752444949314401467441285),(1555,1040449725718405270),(1556,109959283810345),(1557,1134993975838171159),(1558,1130537662727880868),(1559,631423777607526361175199858847),(1560,1616857140767801366),(1561,1148557009576493165),(1562,1148554257240096798),(1563,77078171589914098054824056),(1564,631425893744318622573121732728),(1565,287228688618465478920227725332),(1566,113945612326644795832778777),(1567,1148557005348339736),(1568,140204712845471),(1569,73753182904654541010337960),(1570,108203214796074095909396553),(1571,65289669037080275546341511),(1572,9408812373322977894601),(1573,7859209291242790887558),(1574,9150589481488032718968),(1575,1008928926440472734),(1576,15827450544176243048456),(1577,62871559003799854209179781),(1578,1148521270884950173),(1579,53199119357155448965939336),(1580,84628054328766330044620822),(1581,88521222373392),(1582,11437512784544167878681),(1583,421967749342159459622477478531062644752388),(1584,139103321325596),(1585,9150553421901131186296),(1586,65289669010057028514816133),(1587,99139259480963673854910472),(1588,1396185711392546854),(1589,9076798001594171465878),(1590,170427591024662),(1591,462803294603477711304155614758229992587268),(1592,108203214755541699262603271),(1593,9335151479123860553876),(1594,103915996545052),(1595,13909241365938074451976),(1596,2454463750953809558968432324689928),(1597,1396220895764561958),(1598,11732696752056516853790),(1599,1396180761509675027),(1600,140204713017525),(1601,130857387614409),(1602,812120101089506725772310945817),(1603,108312969494662),(1604,84628054328766330044620820),(1605,13503584176538181550119),(1606,170432154550294),(1607,93696104676937680334012425),(1608,76170185763930494244798588),(1609,10367538570177045381128),(1610,2109588490735310581555671108583432),(1611,11437512777946292805657),(1612,5111771402567281864138860839272596),(1613,15089819494550180372486),(1614,1148557009576632508),(1615,579421832775745762476176982148),(1616,981902380337037398),(1617,972894630990749843),(1618,886400735277397600362400391175),(1620,981897982155882520),(1621,140203706269855),(1622,10920940922624901677064),(1623,999917878961037335),(1624,16644751479),(1625,2941239),(1626,11474018942780788867080),(1627,10957762314144546209800),(1628,2109588490735310590562870363340808),(1629,287228688618465478920227758105),(1631,9076798001593969074199),(1632,13208337187768711561257),(1633,119860593524848),(1634,16912425057),(1635,968391031363379333),(1636,66195625320336024197562508),(1637,74357498236005667501834374),(1638,73752444949314404689027219),(1639,9408965512754081022158),(1640,963880279541031001),(1641,8634089656273023344775),(1642,126451958227017),(1643,1148554810553598168),(1644,963857187447447575),(1645,139654017458350),(1646,102763306749625409193877529),(1647,11437512807084156174343),(1648,1148557009912447198),(1649,13872496543862660726837),(1650,7674638256168252850309),(1651,1148538315999994054),(1652,9408852905719624155286),(1653,9408961004756541432034),(1654,1076486768202145926),(1655,92367366135848),(1656,8302034751047723458720),(1657,8302007724501753921695),(1658,92367366332456),(1659,138549740380200),(1660,92367500550184),(1661,139649252007976),(1662,14020088509751603388476),(1663,139649252040744),(1665,92367097700392),(1666,136350716928040),(1667,63778253305456582278062212),(1668,999917878961823879),(1669,15237433991633413062681),(1670,12544321962255732875284),(1671,1139534963693559972),(1672,12618117933655130808351),(1673,999917878961578119),(1674,135805256892580),(1675,123156577624104),(1676,136905171460193),(1677,136905037242564),(1678,136904701411437),(1679,9076770979996407218326),(1680,103366958029716727928627222),(1681,314471832295639664529508581396),(1682,1148557009912316094),(1683,10957888426480662511636),(1684,8523409192380991725769),(1686,3088695),(1687,9224480056519031406770),(1688,1139472281932865557),(1689,1121531563521802441),(1690,84628054238689389493559318),(1691,1099005867930976420),(1692,9408852906269245431953),(1693,2352977417163207199190339780059156),(1694,287228688618555566307414523933),(1695,299610809094503501972048855069),(1696,84628054238688839737745430),(1697,77077212210581484134981782),(1698,9003029034199143522468),(1699,16040902799),(1700,287228688618465478370337693716),(1701,9408884439714182586569),(1702,68009715161149554038136982),(1703,1148536116774953113),(1705,1148548761964372158),(1707,2454463750953809558968432324689940),(1708,252563344724350999821138575364),(1709,89767096033440752204529702),(1710,557140121031335525053537443990),(1711,886403455877045606638934573094),(1712,9150292209824074612856),(1713,93091568137790504300855325),(1714,8523368657784919343254),(1715,1139547609419669705),(1716,136905774579814),(1717,28413003779760657459781652),(1718,1148548761964232863),(1720,17114833069),(1721,11474419814281224454232),(1723,28413003779760657459814425),(1724,8302034751047723122833),(1725,9076770979996205965462),(1726,1008926177124515936),(1728,2474746160557239841457292339200020),(1729,11437512784544369205273),(1730,1950106471568416799),(1732,9002984002601856114836),(1733,9408879927867479834831),(1734,1139523965959733272),(1735,93701159719882450461433880),(1736,84628054184646193696636945),(1737,83571407527960),(1738,1121531563521925336),(1739,11437553347727341117465),(1740,1148557008301646014),(1741,128452722261108885795127334),(1742,9076798002144061571207),(1743,8191327264457945768071),(1744,1121518367436087431),(1745,1004415980292735000),(1746,1693419988130267224),(1747,1121530463204860105),(1748,74357461301979076927676551),(1749,16711999704),(1750,8744680027829260558468),(1751,93998336402091954316001318),(1752,1697921934060470294),(1753,84628054328761381772509201),(1755,1337633963870830614),(1756,93091900318791571029073940),(1757,113643491687329513744179241),(1758,83571004678168),(1759,70126220906298579530875015),(1761,1130525566757953671),(1762,126035018231867610875183157),(1763,1387172460931489812),(1764,4381525409328206670678544033579140),(1766,1022632168554671295363698442262),(1767,1072180899965941583060912095254),(1768,84628054130599149541924872),(1770,113945612425733335698161686),(1771,972894630990479507),(1772,9187586568371679535305),(1773,5152256986356302143387835222630425),(1774,1139538264241643693),(1775,118211795820692),(1776,1148557009174192318),(1777,140200484135007),(1778,1067469673342738564),(1779,631423777755100336306609701014),(1780,711654505246302225),(1781,1148555359436914878),(1782,959382182840967316),(1783,1076477972109123718),(1784,4990047236500344315685013342699654),(1785,103364830945329),(1786,7822320299543273734169),(1787,1117009261793714201),(1788,139653412757623),(1789,5152301528319438925068675660005396),(1790,954848886466486293),(1791,103367511432038389324652566),(1792,4503229787095005882048728666259588),(1793,4746544413241124204738575726657669),(1794,130304879992992),(1797,119687567288493311217205314),(1798,17614096571487847391846150224063021060),(1800,1396163717401845785),(1802,9076870068535266394151),(1805,9076870068535266394247),(1806,103367843486943064869093401),(1808,292185283630294707546001555464),(1809,262463237744553761984097738756),(1810,11437512807084961734697),(1811,8265123243004034752625),(1813,84628054139606348796665864),(1814,11437445230549153341465),(1816,84628054139606348930883592),(1817,84628054382816122173046792),(1818,15975276698345052209160),(1819,616563660990074482535658275016),(1820,8265123243004034801777),(1821,1148555360645005502),(1822,10920940922625371480072),(1823,129660541019333776495550486),(1824,93392766430894901254365206),(1825,11364045593509888409620),(1826,89464347790445215167488017),(1827,95668787273879),(1828,812120101089506725772176728089),(1829,9187491977934352736390),(1830,4219246329085289787507094672441476),(1831,2576128492272046993798198600974340),(1832,89464347903039054343864345),(1833,3456788386828252150477609806113915610052214788),(1834,695755551375809803273168797718),(1835,2150098843603384418182525842767876),(1837,1035941177416278159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2595794,get4 s2595794 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2595794 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18841c887490695 0xd2e1798219060e 0x8e4712876f0c5d 0x9c4054829a888f) (w 0x182c454834306d6 0x117c1a5830b088e 0x17340c2844d078e 0x7741cc8b030b92)) (q (w 0x9c5828a710292 0x326c08584c705e6 0x1f5c3cc882f0fc6 0x3ec3cd87bb000e) (w 0x1db44cb41858006 0x77619183210472 0x20ac399818509bd 0x22cc56487c10ffe))) (q (q (w 0x1c5c45888b916de 0xaf40248a030de6 0xbcc4be88bb0f5e 0x18c263852910ce) (w 0x9c627e87c6830b 0x301c52e81411481 0x2d0412786b514b6 0xd0c1a386990616)) (q (w 0x182c454885b04ee 0x1a5a127c8a105e6 0x389431782c10f26 0x9c4282824f0472) (w 0x137c1e3845f08c2 0x17042e185bd1c16 0x326c3ce88a1030a 0x16ec0018a0301f6)))) (q (q (q (w 0x22cc564882b0092 0x22dc4518b0514e2 0x9c45d87af057a 0x25f437987171162) (w 0x131c294886705e6 0x24d42d48a2e830b 0x93e3a787790e5a 0x226a13bc2390c5d)) (q (w 0x1e8c564882b0f1a 0x22ec3d782bd01f6 0x25f45018c9b0f02 0x131c45882f30a52) (w 0x219c45986f30e2e 0x21ec3c785d28537 0x1de43968a40868f 0xb0c1c6878d14ba))) (q (q (w 0x86412c825100a2 0x16ec00187170616 0x121c17987af1056 0xadc12d42c3890a) (w 0xd8c40382331682 0x1cfc3a282c3060e 0x10a413b860b1152 0x120423f8485079a)) (q (w 0x52414d83470882 0x1e8c421878109be 0xc50180fb1936 0x29c43ff882b0092) (w 0x61445c8b6f160a 0x1ebc15e88b31592 0x1c5c45880271176 0x219c179897d0de6))))) (q (q (q (q (w 0x245a07dc4c70a52 0xa6413041499062 0xf3442087f0830b 0x10c023842914ae) (w 0x4240847f0a0a 0x231434682768533 0xe8c396877b1386 0x22a214dc74f17a2)) (q (w 0x51c4f942b78eda 0xb0e195891c857b 0xade17d82b70579 0x1e94015802304b9) (w 0xcac489430798fe 0x2734195891a868f 0xa42418d588697 0x181c258827a86d7))) (q (q (w 0x3e424189bb0ade 0x16942d48595124e 0x2bfc26f8283138a 0xc26389c11206) (w 0xe66195890e84f7 0x52c28281db04f5 0x2b244588a71098e 0x1c5c29488671166)) (q (w 0x280c2e885cb0de6 0x295a0edc34b0b76 0x9ee11b8045808a 0x53411b80450a09) (w 0x8ba022c7eb0f36 0x8e41fa447f8d0e 0x20fc13d8307107a 0x112c49c83cd0fe6)))) (q (q (q (w 0x31ec3bd43cd8886 0x9dc316868d0d9a 0xf1c1fa44858472 0x23ac0f4817c890f) (w 0x7a648789550aea 0x2cbc2bac69b1985 0xcac48845cb8e5a 0xe642d286998b96)) (q (w 0x1ad21ccc9c90586 0x200c1cc8c23030a 0x295c17c82331916 0x1e6430587e91152) (w 0x105420c87a50f3a 0x15fc2c083cd07d6 0x21d444e85d30896 0x16ec00184c7008a))) (q (q (w 0xb0c4e7418594e2 0xaf41c6824e8587 0xa42dd818501f2 0xf3437741858586) (w 0xfc45f38c7f000e 0x131c27e81850472 0x6160148a710006 0x93e2d286991391)) (q (w 0x87c14b82950341 0x7841278c2304b6 0x295c030807103d2 0x22a420982f90632) (w 0x15fc2c085830f2e 0x1fa42e9844b0886 0x1e643f288750c16 0x23bc02287a50f3a)))))) (q (q (q (q (q (w 0x121409980d7029a 0x13d426e81850a0a 0x29c42dd8003098e 0x3bc1618029160a) (w 0x93e14d8948830b 0x16542d2832b1951 0x18403881e9049e 0x35c3cb84130f92)) (q (w 0x120414c85050266 0xb0c0c2847b0882 0xc26384f509ba 0x3bc5828a710b76) (w 0xa0c53441858052 0x93e141828c83d3 0xdd2146c283153d 0xa0c5c342978506))) (q (q (w 0xa6e1418b3a8533 0xdba161c28306d9 0xa0c610436d8506 0xdd61418c2e86df) (w 0x2612007c283001d 0xa0c4c443998506 0x561418014879b 0x22fa00cc2830031)) (q (w 0xa0c64f44198506 0x110e1418a728883 0xf2a225c28319a5 0xa0c4c543cb8506) (w 0x15fe1418e02890b 0x2042121c2830485 0x1fb463682d90522 0x1d0c13d88cf05f2)))) (q (q (q (w 0x211c1b5848312fa 0x1ffc41584c7008a 0xa44588a711176 0x211424388048507) (w 0xa0c00282b70412 0xc26389c9068e 0x172445d882b1162 0x308a104c4fd0b9a)) (q (w 0x9ec46782f90fda 0xdac241884712fa 0x22ec3ff84c7008a 0x9ee01488b114e2) (w 0x76c0c287870411 0x2dbc45b88a31406 0x1f7c4598ac91172 0x22c445d882b0ffe))) (q (q (w 0x1bcc38b852910ce 0x61426f42098e66 0x1c5c3798733098e 0x1f7c3ff882b0a52) (w 0x22c44598ac91176 0x22dc45188b916de 0x1d6c50181db10ce 0x934031804901f6)) (q (w 0x1bcc26384de830b 0x219c4598ac90a52 0x95463482d8856f 0x956001879d00ee) (w 0xad416c829308f9 0xc644548749030e 0x1e745ac825514ae 0x1e643f480070fae))))) (q (q (q (q (w 0x67414f42938006 0x94405488070d06 0x1d243b6831f0466 0x1f043ff882b1152) (w 0x31ca0cec0030f46 0xbc418c825b042e 0x3040f0429f8e12 0x8cc14a80a90342)) (q (w 0x61c130825f0c42 0xa7c454819d0e92 0xf1c23084630526 0x1bcc1a3844d08be) (w 0x1f043ef87ff1056 0x1c3eb87a501de 0xda4001802901ae 0x1e943dd87e50c16))) (q (q (w 0x35c0a688ef008a 0xadc01482090a0a 0xc2948717098e 0x22c453888bb0ffe) (w 0x3ec0ed8a0310ce 0x17342e4875b00c6 0x2a61268049030a 0x9c418f876f04ed)) (q (w 0x85c1bd831705e2 0x11341e3825504b6 0x17240778709068e 0x295c18381850b9a) (w 0x2c143d987990fd2 0xc29488b114e2 0x8e438b882b18fe 0x3ec50180290152)))) (q (q (q (w 0x22ec3ff80630092 0x3ec1b4824d10ce 0x131c26f824d030a 0x22cc56485290de6) (w 0xbe41f240a990ce 0xb6414f88a88183 0x295c03b80c110b6 0x1fa43ce87a50eb6)) (q (w 0x982060c0030f32 0x6840eb807705c6 0x61c1398343043e 0x8cc18c88a910b6) (w 0x1f5c3d2875b0182 0xc3cc87e9000e 0x14141e384630f26 0x1e941b5860b089a))) (q (q (w 0x1f7c41586f3021e 0x16f42e185c10b8a 0x204c07780490152 0x22c45388029008a) (w 0x3ec43388bb0ffe 0x14a412680630006 0xa0a060c717098e 0x3040a6850504f6)) (q (w 0x3ec2948717098e 0x219c4588a710006 0x12405485bd0b82 0x9340318347049a) (w 0x273c0a089c28183 0x31f445440d79292 0x211c42583bb1072 0x82c1af874c8283))))))) (q (q (q (q (q (q (w 0x8cc0a083f5078e 0x31fc15e8505004e 0x304002814701b2 0x1c5c37984c701ae) (w 0x16ec00180fb0a52 0x22c453888bb1056 0x17042e2875b10ce 0x12405485bd0b86)) (q (w 0xb0418f40c1849a 0x9dc31686970d9a 0xafc06140d98472 0x36427e80bf063a) (w 0x118c03b81d70f26 0x1f7c226845f078e 0x170c2e085c50f82 0x43c02480a90b7a))) (q (q (w 0x1143dd83071142 0x1e643f48a57098e 0x22c45388b050f66 0x1c5c4158c7f0a52) (w 0x8e407d80630006 0x219c45d87ff0052 0x4d413b4029849a 0x1ecc01484450ce6)) (q (w 0x1c5c060823918fe 0x1ffc41580030a52 0x22c45828a711176 0x1bcc26384df10ce) (w 0x219c4598ac90a52 0x14a437984c709c6 0xa643388b31592 0xa6a022c2f91069)))) (q (q (q (w 0x1e340a440498cbe 0xd2c12680fb00c6 0xa4126806301f6 0x12630680488053) (w 0x2ab448781f311f5 0x1dec6a381c280ef 0x2fe3c68a348153 0x22aa060c78d122d)) (q (w 0x35c4e640c3801e 0x36600c888481af 0x12dc258844b001e 0x12dc25885c681f7) (w 0x6400a888e821f 0x16942e58135801e 0x18c48041418b2a 0x79c49d40638052))) (q (q (w 0x61637187748293 0x6760f781e711ad 0x28fc49981f3123d 0x75e19480628343) (w 0x30a060c0c11235 0x307a061c019002a 0x75c0edc0c1020a 0x22cc6718c1e83c3)) (q (w 0x75c0f084e31592 0x14a438b86f3098e 0x7860148cf683af 0x782104c1e90ef1) (w 0x22120ebc1d70666 0x5c00680130f1a 0x82e6c288ba83c3 0xca410fc7931391))))) (q (q (q (q (w 0x26e40318dbd020a 0x9c629486f3098e 0x1d6c3a5810b1209 0x9ee2d48b7484e7) (w 0xca4141c1051382 0x131c13889b904e6 0x18c0eb85290de6 0x3c00c884880c7)) (q (w 0xccc0148d0284e3 0x16a4492427380c6 0x138c195899b0216 0x269c43388b31592) (w 0xa429486f3098e 0x18c0eb82730666 0x75e1d3824e80c7 0x34da04bc097007d))) (q (q (w 0x5406c42738cc2 0x4144e040d9801e 0x1a146544293921e 0x1cb41d280a8853f) (w 0x350a054c375049e 0x4144e442b5874e 0x42c48142b7922e 0x330a15ecb7511f2)) (q (w 0x1a343bd42bf8162 0x2a615a80a88583 0x446088811b1149 0x355a16cc13d1a81) (w 0x1c5c171c13d0392 0xc6625e8606860f 0x12441a1c4930ee9 0x125c2f943478822)))) (q (q (q (w 0x6a1a5c81f1756 0xd7e0078019002a 0xdae49d80ff122d 0x1dea1ddc0bf1471) (w 0x110c1d843e59a8e 0x362221c36d0316 0x111647a84b50976 0x28ea138c01504e1)) (q (w 0x3fc60d44619772 0x90615d824088c7 0x11f6031802919f1 0x70a243c5a90579) (w 0xca423e4581871a 0x383223ec06306d2 0x41448b45838792 0x172e3c3895a8b93))) (q (q (w 0x28d22e6c7871409 0xa5410e45d38f12 0x243c243891a843b 0x16a44d344878666) (w 0x42c24389251366 0xa43b58e1109c6 0x22cc56484c70606 0x14a46d288bb1056)) (q (w 0x1e243c0847d0de6 0xccc4d7447d80c6 0xa42f9c917090f 0x11f450a80630f0e) (w 0x2d241b288628053 0x11f66f8864080c7 0x2462341cb630c79 0x247234bc93d01fe)))))) (q (q (q (q (q (w 0x23ea34cc94101fe 0x702377c91f01fe 0x8845ca473f9a8e 0x53c0a989ee8e87) (w 0x54e2cb88ae829f 0x274a3a2c86d12c5 0x29fa3a5c24f16d6 0x1d3626384e5102e)) (q (w 0x258a3b7c2ed11e5 0x50c0b447b39586 0x1f062f488ae8f77 0x33aa09cc1391045) (w 0xf82332c6650d3a 0xb2431f47c7967e 0x1f7e71a88728f93 0x187430c803b1bc9))) (q (q (w 0x1f8e37b8ba08077 0x1f962cb85a70031 0x25243f5c3a311f9 0x1fce01184e48fdb) (w 0x9b6137826d01a5 0x9be3e58a751919 0xdd2402c3e10535 0x1e2c52c46658cca)) (q (w 0x2672409ca61100f 0x169c0a948318d36 0x175c2ef88ae82a7 0x20de3c88a58906b) (w 0x16d23e0c5f10f81 0x1e0c50248398b0e 0x1e0c51a483d9412 0x1e1452d48419472)))) (q (q (q (w 0x212e4658a629087 0x1fb62dd85c50fd9 0x272a42ccb5d1381 0x216e0148329066a) (w 0x20ac44a8b250641 0x1c945f3887310de 0x3494597838d0d1a 0x169406148638e4e)) (q (w 0x1940b548678b2a 0x10fc244841090eb 0x4e4708487b8876 0x70c6a3877e9137) (w 0x207457e8b56913b 0x3452454ca6d1143 0xc8a45fc22507b2 0x1bec45448c58462))) (q (q (w 0xaec4fb48a9820a 0x112637d8448919f 0x2b2a469c3a516f9 0x24f44798b490956) (w 0x12ae0e381f503fa 0x2b5239fc72d0e7d 0x23f601488ef849a 0x2e8248ac791146d)) (q (w 0xd6453649398392 0x26160148bf092fb 0x1d542c6873f17a1 0x181c2348857115e) (w 0xe8c2f1877b03e6 0x110e22181c08e7f 0x26440a986a10936 0xe8c2f1877b03e6))))) (q (q (q (q (w 0x21a43d78a6c9313 0x262449e8b4906ca 0x297c42d84c7130a 0x26160148a5911fa) (w 0x2e8443481b11b09 0x1bec26384e31792 0x32c44c4c13d020a 0xa44c2895d09ea)) (q (w 0x296448a885b11fa 0x297a4c2c02914be 0x14ac477498b97e2 0x208a4c2c029130a) (w 0xd8c46749978712 0xaec14a89f6933b 0xcd44c249b98646 0x271e37d8388930b))) (q (q (w 0x22ba45ec8bd1101 0x22ba4e8c5950b4a 0x16943038595091a 0x24f24e9ca37154a) (w 0x165445749f38b52 0x281c55285a519e6 0x8fc1f888609407 0x24640f68a02942b)) (q (w 0x19b445f41ed946e 0xbb41c68b5a917f 0x1ebc4798e1114da 0x24f443481d31056) (w 0x7cc2d48ba109c6 0x28dc08286fb098e 0x26244ae4a038286 0xa5413c4a039406)))) (q (q (q (w 0x280a51fc33d04f3 0x23f44c284f51962 0x110a527c02910b6 0xe041d88d4705ca) (w 0x207c396877b03ce 0x7545d044438746 0x25742218a6094a7 0x26442dd85c50b86)) (q (w 0xe343b783b094d3 0x35ac45e81c703b2 0x294c49e838114d2 0x293c65882f30286) (w 0x131c27a88fd020a 0x261442d86fb0052 0x216e37d886a8edf 0x11246c083c9175d))) (q (q (w 0x17c41ba48fd8df6 0xa5c3b38d8d0d0e 0x36324c2c8ff0e9e 0x26141d38d250be2) (w 0x1d324c2c7270dfa 0x265c708474d878a 0x1bec5e44a4f871a 0x1de2539c725020a)) (q (w 0x1c9c53985bb149e 0x41437d84c70e9e 0x2a7e10d8b90949f 0x2852561cb510a05) (w 0x111c27f4a15829a 0x1c7453a8a71160a 0x29c42418b28888f 0x112447e88150e8e)))))))) (q (q (q (q (q (q (q (w 0x1c7437d84c7061a 0x20ac0228a9e8893 0x138c022c86910be 0xc3c10d87a50c16) (w 0x51c0a684491142 0x131c179871d0df6 0x170c38e86fb1792 0x86c5d780448893)) (q (w 0x21a43d7830d061e 0x22d4552404585e6 0x1bf448486630e7a 0x1ccc19b89110e52) (w 0x17d42bb8d948907 0x104c39484f509ba 0x23f62d482928e8f 0xc0c37e82bd0e8e))) (q (q (w 0x1d1e24183371222 0xc565c04509c5 0xfac4304aff8df6 0xe5427443eb846e) (w 0x77418687950682 0x20ac3d780dd0642 0x138c5e4886910be 0xbcc38e86fb098e)) (q (w 0x8c41f1886081bb 0x2bfa1a0c63d0c76 0x1c742d488f901ba 0x2bfe26382f307d6) (w 0x2b2e0a3814d1595 0x1d1c224890f15fe 0x1bec00184c70906 0xcdc3998ad50e3a)))) (q (q (q (w 0x2a7c18d830a8893 0x1ffc3d78e250722 0x23f218dc2f31056 0x120e18182bd116a) (w 0x207412a8afd0fe5 0x2a7c187825b04ba 0x208c3fc8e250722 0xbcc37d8003138e)) (q (w 0x265c63f42558472 0x1c7437d848304aa 0x8e426382f3142a 0xc6c44c8bd884ab) (w 0x42c0868799105e 0x1c7437d80030eb6 0xbcc4308147142a 0x138c26383e90472))) (q (q (w 0x9541f4844710be 0x131c56a83370892 0x208212ac6fb0e66 0x138a18dc7290cc6) (w 0x1e2c502444990be 0x1d1e0388bf88907 0x26146b881e90695 0x16742d4872711fe)) (q (w 0xc0c15e84f50fe7 0x20be6b881e89043 0x1bec27148fd8ef2 0x183459f8da2930b) (w 0x1ddc40f82170d36 0x20ac3d78d8f061e 0x131c331898510d2 0x2424393874f0df6))))) (q (q (q (q (w 0xacc353499785e6 0x86410d849700a2 0xc343bb881f067a 0x363c7128c7f061e) (w 0x1d3c001882b0f5e 0x244411c82f30e4a 0x271e3348cd680a3 0x265c02888691309)) (q (w 0x265e39386fb098e 0x197439e85fb0aed 0x21cc27f4aff8e4e 0x2bfc488805107d2) (w 0x35c40f4881f0b76 0x131c27a84dd0e4a 0x1c9c47f86fb0dfa 0x247441089970826))) (q (q (w 0x14612a83351202 0xdbc0f4869d0eed 0xdfc1c089351246 0xcdc02842558e9e) (w 0x1ddc24b881e80a3 0xcb448147778e9e 0x14602883371043 0x348a57fcdef1995)) (q (w 0x1bec2e18b038286 0x7645bf4b07820a 0x4f40e889da964b 0x2c1e58389c89653) (w 0x2cee196878b00a2 0x3642583c78b160d 0xa341d84b3f83b2 0x41437d889a96a3)))) (q (q (q (w 0x41437d8b029137 0x1f54128816a9607 0x22845618873170a 0x131c0a182f31102) (w 0x22025acc1050df6 0x2b245454b5b8fbe 0x5ac0ee87ca96bb 0x2e1410c825109d2)) (q (w 0x22841c883950646 0x50c179889b0272 0x41437d871d098e 0x2d765ae87cc83bb) (w 0x2df608286fb02d6 0x29ca0eec1dd1605 0x198c6ec4b7f8286 0xe5414a8288970f))) (q (q (w 0x38445c2806b0722 0x22a409c88a116fa 0x269c0a18b871342 0x41437d86fd03ba) (w 0x2df62b68d328513 0x1f7c5f34b918dfa 0x2f662ca82708fbf 0x269c5c88a831341)) (q (w 0x41437d81dd1352 0x17445ad42898512 0x160a541c71d027a 0x2df45984583876a) (w 0x9ea5c8c2890dfa 0x160418e427b865a 0x332c118805900aa 0x29c428283e315d2)))))) (q (q (q (q (q (w 0x16ec3e581f314ea 0x2a0c5ad816b1292 0x50c039865d0c1a 0xcb438e84c71376) (w 0x25d44e4427b84f6 0x160619689c31376 0xa245c88b3104f6 0x2a0e196899a92eb)) (q (w 0xcd459d828912ea 0x1af4561428980a2 0x131c0a182391792 0x17440e489da92eb) (w 0x1425c8c71d027a 0x33cc1384be183ba 0x26842d285950e72 0x17444a381f310b6))) (q (q (w 0x269c4d4814314e6 0x14419a810517c2 0x1ce659d82890e52 0x12c42dd81c70c0d) (w 0x219c5ba89751742 0x15b40a184c70b52 0x15b4679886697c3 0x1c745f04bf583e6)) (q (w 0x17441cb88bc97c3 0x2f844a486bd17f3 0x1c7419689c317ea 0x1ca459885810286) (w 0x1ce459d828900a2 0xa2619a87391506 0x27da2c0c5c51651 0x22a45c282330432)))) (q (q (q (w 0x4e445083230642 0x1c940a182f30b02 0xa242c0c1050df6 0x50c527473980a2) (w 0xcd439c8a4f936a 0x1b0a39cc28900a2 0xdec5ba4b298e9e 0x1ddc0614b318702)) (q (w 0x25a45ba81e90b3a 0x11d4343832d139e 0x2cc459486fd0ece 0x1ddc2c380c29663) (w 0x32746b881e9103e 0x1bf419689cf12d2 0x7543f68d6a9677 0xdec49389cf1652))) (q (q (w 0x1445988b3b0702 0x1b0a39cc7390512 0x1ce439389b50b02 0x1ce61448051066a) (w 0x2ba40d883e31689 0x8e41198a4713ee 0xc8c40f82190462 0x228409c85bb170a)) (q (w 0x226c1c688a916b2 0xa24392814305e6 0x226e02881050df6 0x207c0e485bb1aed) (w 0x16a40f48949124e 0x1d3c4e0896917a2 0x1b0c6b8832d1653 0x226c39c828900a2))))) (q (q (q (q (w 0xbcc09c83229137 0x1b0c5a2c1430df6 0x8e42d4894101fe 0x1c443938d691476) (w 0x1ce414480511136 0x2b2426389849137 0x3fc0e481690f9a 0x251c09e85a9124a)) (q (w 0x269c3a7872717a2 0x226c4da8a83130b 0x14419a82890e72 0xa260828b4480a3) (w 0x1ce60a183371225 0x208c0b58c8f1709 0x9c41687cb102a 0x19dc19a89ab05e6))) (q (q (w 0x131c08286fb0cea 0x271439283371226 0x14433ac739065a 0x19de37d8dc480a3) (w 0x22d239cc64d122d 0x2a7c187489b866e 0x226c1968b06938b 0x2c1e32689c89507)) (q (w 0x24744cb87f30579 0x1d6c27a8901120a 0x160452747f38826 0x1cf42bb8a830fe6) (w 0xcdc2fa84f509ba 0x191c19686fd066a 0x95459d458180a2 0x1fb45988d6b03aa)))) (q (q (q (w 0x2c1c19689cf0e9e 0x2a0c3f985811336 0x1cf419a83370aee 0x1bf427a84dd065a) (w 0x9562fa80510c8e 0x2a9456a8659122d 0x15b413d45818e66 0x9ee4e0899b1386)) (q (w 0xec457482c916c5 0x251c1c6823103e6 0x17441ac8e110646 0x22a430681390682) (w 0x26a4179814316fe 0x1bec08281dd134e 0x1cf4263858104f6 0x95419b8335065a))) (q (q (w 0x1da402886470dfa 0x194c56a427b8e3a 0x15b44dd47f3954a 0x265e32981dd1382) (w 0x4140a1885b1341 0x265c4d3899b0ada 0x1cf4399827b0fe6 0x1bf412a8335065a)) (q (w 0x266a13dc0510c8e 0x2e123f9c9b5130a 0x1c9414488a104a6 0x1fcc129c1050df6) (w 0xcd419b858104f6 0x191c37e873d065a 0x2ca23f9c05104aa 0x16043f989cf1ae2))))))) (q (q (q (q (q (q (w 0x95419b832d0e7a 0x9ec02886470dfa 0x193412989c884ab 0x160619b891084f7) (w 0x1ccc19b873915a9 0x1ca402885810e73 0x7cc4a347f384aa 0x270c0ee89a890b7)) (q (w 0x1ca46b4832d066a 0x9ee196827b130b 0x189c31286770e89 0x4e470883230eda) (w 0x1bec08282f314e6 0x9ec4da899b0286 0x1c44263832d066a 0x1443f989850e4e))) (q (q (w 0xa9c117405184aa 0x14633a805084ab 0x9ee0288029100d 0x2b6423a8587115d) (w 0x37843bb869d06de 0x26446b881e9103e 0x9ec53042a78e0a 0x1440148a43054e)) (q (w 0x18960a58bf884f7 0x1bec54580dd0089 0x131c17983eb0216 0x42c37d84c71596) (w 0x13d465885a9127a 0x2202022c32b1396 0x7b206ec3210ed6 0x18944ae8045808a)))) (q (q (q (w 0x9ec51b82a714c2 0x1dbc4d88a430006 0x272c17984f51962 0x14401489190656) (w 0x9ec396881284f7 0x19d602880291486 0xc33a8045146d 0x18944ae876f1362)) (q (w 0x290c13d872d14c2 0x32c419589cb05e6 0x144014891909ea 0x9ee39682a6808b) (w 0x187233ac2f30c49 0x201a23fc61708fe 0x1c1423f467780a2 0x1d1638e867488ff))) (q (q (w 0x14433b81ed12ba 0x1db613d8a608cef 0x19de0288a430cee 0x2b543f9c65914b1) (w 0x265e10b8272930b 0x11433b80511309 0x261619589188cef 0x293e1ec822d0c39)) (q (w 0x272a539c0590c81 0x19de0288677130a 0x19644c2c3291361 0x195c48b4a8394b2) (w 0xdbc1d84acb9202 0x9a45d38272960f 0x19d2134c7050762 0x364c33b4b298e2e))))) (q (q (q (q (w 0x161c14f8ad89663 0x37843bb869d06de 0x1c146b881e9103e 0x2444598891d0e5a) (w 0x1654661429f91fe 0x15bc4ad85a519e6 0x2f62598ca350cea 0x15bc56f85a519e6)) (q (w 0x2cc432b89a70cea 0x30a44d046758e2e 0x19d4594807695bf 0x19dc56f829f0f12) (w 0x195c49d4675808a 0xccc33a4b29924a 0x195c5204675853e 0xccc59dc9a91663))) (q (q (w 0x1cb43bb8234968b 0x16c4138423594ba 0x26d439687770b3a 0x297211ac2350cae) (w 0x26325acc9b50cae 0x2f864b28ba78cae 0x6400783bd08fd 0x207c3bb8587002a)) (q (w 0x2b6423a8be1105e 0x1c143068b590e5a 0x1a746f04bf58c8e 0x2f845fcc82f06de) (w 0xd2a5f0cbf516b2 0x1cb4417881f0b0e 0x306e34e863c97eb 0x2d14181833317c1)))) (q (q (q (w 0x19dc022829f0cea 0x272432b899a853f 0x114565832b0ceb 0xda25a2c29f0cee) (w 0x23fa1b4c24d15ae 0xda433b4ad78666 0x2f821b4cb45053e 0x24141998b3b0656)) (q (w 0x1143ad829f06d2 0xca44e4429f8cee 0x196c32a85f286d3 0x11633b8045053e) (w 0x26aa14fc6571491 0xa4489829f0666 0x1160228051149a 0x1d144ae878b03d9))) (q (q (w 0xa7e48c832b1396 0x53c43083d90419 0x2a4099817302ea 0xbcc4c881eb0f82) (w 0x274a106c32b1396 0x17143bd8a370402 0x24640a58ac30b76 0x32424984368cef)) (q (w 0x53c01f82ef0d4e 0xb240b9817102ea 0x2a43bd86130c22 0x7ac3e0820d0762) (w 0x2b64342867712ba 0x29843828d71105e 0x272c1798239053e 0x1c8431184c70656)))))) (q (q (q (q (q (w 0x26c450389911232 0x2b52064ca590ede 0x14402280c917ae 0x194432485f28193) (w 0x114064814f8052 0x131c1798d3a8193 0x24f41ac86fb0216 0x5c61bd89cb0702)) (q (w 0x28da064c0510192 0x53c06441739026 0x24c0c140c9808a 0xe444e24093834a) (w 0x20ac49e8e250216 0x18bc51b88990b52 0x2934390868f0f16 0x21840a38a150df6))) (q (q (w 0x111c40a82f30472 0x296432984c707d2 0x2a423a87c0829f 0x7ac3828d7115b2) (w 0x2184099814b12ba 0xfa4263823905e6 0x171425541839322 0x8040f58a3712ba)) (q (w 0x60c530420d898e 0x192c52c414f829e 0x53c0c1c9b10ede 0x246406480450006) (w 0xcac4e5414f80a2 0x14448c814f053f 0x29842dd82b4829f 0x2574538844709fe)))) (q (q (q (w 0xc34099814b102a 0x1c8411c82f310c2 0x42c1f484c70ca6 0x60c4e5820d0df6) (w 0xe041bd836f127a 0x324022814f06b2 0x53e02889911232 0x3240a7864f0051)) (q (w 0x16a451b4045808a 0x19020a7c78b0193 0xc0c19d41838d06 0x58c19dc24d041b) (w 0x280a223c051008a 0x9a2255c71d0b86 0x71c436838d1592 0x12ac6b58881117a))) (q (q (w 0x1bec263814305e6 0x114028871d020a 0x29a4529893c89ff 0x13fc3b645f39406) (w 0x14452184471362 0x170c2e88aa6888f 0x1a5a27fc1c71ad6 0x184e52c8163029e)) (q (w 0xe6647983991279 0x22bc05080b10199 0x23cc25e85950b4a 0x35ac5ad81d300c2) (w 0x1f2233bc93d0286 0x3944f34683858a 0x2c40e181c1019a 0xfe4258868305de))))) (q (q (q (q (w 0x16542d288af0142 0x257433b85bb0762 0x28dc2d4893d1722 0x296438e824d0f16) (w 0x183452786131bba 0x1af422446778cbe 0x25742e886251a16 0x13fc33b838d051a)) (q (w 0x197c3068ddd0c26 0x281c4c88045098e 0x2bac52180510e3a 0x1db402884471396) (w 0x272c4c280511486 0x272a223c051088e 0x111c1ac837b1152 0x3272223c051008a))) (q (q (w 0x8e414444ff8e0a 0x1c8402289cb0513 0x1a3c52c461380a2 0x21bc36688950c56) (w 0x1442638d211586 0x8e402281430e42 0x1d162d486968cef 0x1af435c8daf0645)) (q (w 0x4e43b5831c8edb 0x1d1452c868f0eda 0x8e433b85c3146e 0x1c8402281630286) (w 0x28da33bc05117ae 0x18421b47c9900e 0x85c1f184b304ba 0xc5c31688f3078a)))) (q (q (q (w 0x1b3444a8b2509be 0x1fdc42f82f10d7a 0x275c561886f0f96 0x15e40a182391a42) (w 0x16742d488af146e 0x13d426e80ef0d2e 0x2f5c3908163098e 0x25d43848ad908ea)) (q (w 0xd9c4ae45798e42 0x1a5c3a28a370b8a 0xe621b3c5bb1322 0x1db45d08a5303b2) (w 0x25741d1877b0d1a 0x1c844c884c70b8a 0x217a1ccc5bb0286 0x1db427188691b9e))) (q (q (w 0x7243e98a7e917b 0xe8c18e895d1052 0x22f4346877b071a 0xe6451b85a9127a) (w 0x131c2bc85bb06ce 0x50c5eb872102c6 0x19dc530824d0472 0xe6602280510c26)) (q (w 0x1142558b030089 0xca44e544ab80a2 0x4142f98b7e8af3 0x17ce0a184c70df6) (w 0x1141cc89b10af2 0x144503872100a2 0x1c841444399888e 0xe6402881708513))))))))) (q (q (q (q (q (q (q (q (w 0xe6632b89c882e3 0x111e51a865718c1 0x15e601486570f12 0x2d6449d882f0469) (w 0x93407f85791676 0xa45d386510cae 0x8d40a18970846b 0x111e32b8446846b)) (q (w 0xafa129c2530051 0xb1c17785a50b2a 0xbbc66d8e4c857f 0x164341863f0b4a) (w 0x3944458401009e 0x66415f81c10386 0x293c14683b1088e 0x256c3068ddd03e6))) (q (q (w 0x194412686471662 0x94c1cc87090b76 0x170c51a85d10ed2 0xa432b8ba7046a) (w 0x207a129c0291852 0xe6639682bf905e 0x16ec1298b3b14ba 0x194432b824d046a)) (q (w 0x2cea11ac029174e 0x1d94621425397c2 0x191c59d87050c1a 0x8d4014837b06fe) (w 0x8d6014824d0ca2 0x64007801510b9 0x4140a1864286ff 0xca44d744479392)))) (q (q (q (w 0x1e1c11a84470af3 0x26bc5bf8368888f 0x20bc0fd826886d3 0x2dd414989c3139e) (w 0x29b2134c163020a 0x190a10ecb85043a 0x1e4c4368ac904d2 0x1bcc26381431192)) (q (w 0xa41b4864904a6 0x1ddc23a827084a7 0x20bc3968ad90b2a 0x1c2459d89b5134e) (w 0xa432487930652 0x136a129c36904a6 0x1cb438286ed0b12 0x8544cc89830e9e))) (q (q (w 0x192412980170426 0x13d426e844706d2 0x872129c2350052 0x1dac70842698fd2) (w 0xadc4e483698272 0x1bcc0b189af0652 0x111e3c38253046a 0x184e02886710089)) (q (w 0x35c08285f71741 0x16ec37984c70b8a 0x294c49d46438286 0x297415b895b0886) (w 0x131c2e286430c92 0xa437981630eb6 0x184c22382530b76 0x110e022814302e2))))) (q (q (q (q (w 0x22a45c289b91c21 0x1bcc38b88a10272 0x2952321c2f30286 0x35a1ccca3d0732) (w 0x1d3413940d78c86 0x384438282170362 0x1bcc4e78a47170a 0x270c4178dea84e7)) (q (w 0x35c139874f1312 0x1d6c1cc88a10272 0x1142dd86f30e2e 0x9ce4c4864281af) (w 0x35c3248a491392 0xa438b84430506 0x1140b8844704a6 0x41413942838c26))) (q (q (w 0x1c5c141898712d2 0x9ce0228171088e 0x19244178deb1675 0xca44da89af0e9e) (w 0x2592141c5bb0052 0x111c13982830652 0x1140b8823504a6 0x1e1c45489c8846b)) (q (w 0x2892129c37b06b2 0x9ce536881d15fa 0x2fe44e186491391 0x2dd40148273139e) (w 0x94c1ac837b0702 0x94e0228171046a 0x2dd4129827312d1 0x8d41ac838106f6)))) (q (q (q (w 0x35720b8c171008a 0x2bf454542358bc2 0x272c52681dc84a7 0x26c20eec04500a2) (w 0x1444e581dd0956 0x107c20d8ab083bb 0x9ce0a1802916b6 0x1bcc38e810506d2)) (q (w 0x77401486551392 0x29620eec171008a 0x58c5ad8697029e 0x53e0a180730e3a) (w 0x29c427186bd01b9 0x1f343e58ac914ea 0x170c51b874502d6 0x1c740b184c7029e))) (q (q (w 0x50c0b8807300a2 0x1440ee8985008a 0x195432d857881bb 0x5c40ee80dd0052) (w 0x9ec1448a4281bb 0x32c42f9414f9396 0x272c0a789b109ea 0x1f7c1b387aa829f)) (q (w 0x131c0a1827b1486 0x53c039824d02c6 0x26c4541876e83bb 0x144530814f03ba) (w 0x14606e8171008a 0x263438b80d704e5 0x26bc32789c9020a 0x14401486550cb6)))))) (q (q (q (q (q (w 0xca4022817101ba 0xa432d8655135e 0x712022c17100a2 0x90c60d40518266) (w 0x2cf206bc72d049e 0x2411740dd87a2 0x310c1508618829f 0x7762d28bd882e3)) (q (w 0x2eaa0ebc3a503ad 0x1ca45c342438d4e 0xa0e3938b7c84e7 0x11fa121c7770485) (w 0xa26006820f0f8e 0x241b3c3e108fd 0xe661e2847e86d3 0x93a1d2cd0b0f95))) (q (q (w 0x864185441b91a6 0x3ac2c884da8887 0x111e033825e81d7 0x32720a6c14d07d5) (w 0x47c4f243eb8dfa 0x15e62aa8d288957 0x36922c8c72518fd 0x1bfc5be45f38dea)) (q (w 0x190e3868a4e8c27 0x236a338c6f51b8d 0x14dc59a43b98772 0xed61da87968cef) (w 0x38da341c6511c79 0x1bd46dd474d8aa2 0x1dbe3918e248ed7 0x9da1dbc3b71ab1)))) (q (q (q (w 0x14c470e47978e46 0x1d2e14c874a8f8f 0x259a3a3c6590e8d 0x1bec5bd47df8a86) (w 0x22863908a648fd3 0x30f22bfc00d0afd 0x1c9433e48a98e4a 0x18e37c80628cfb)) (q (w 0x1db2312c7250c49 0x14ac4ed476d8e46 0xae611e82b8917b 0x1f8a183c0fd060d) (w 0x1c9456147e38a7a 0x236e1dc8c6e91a7 0xae22bfc1fd0afd 0x14dc18342b98e46))) (q (q (w 0x236e37b88da860f 0x2cd24b3c6fd04e5 0x194c520497180e6 0x2b3466b49758cb2) (w 0xf142734989923a 0x1bf439e8d151373 0x2bcc564830f042e 0x276e19b890e93a7)) (q (w 0x149c29583371311 0x262637e80450a46 0x1e5a4f2c3371211 0x208c449832309f2) (w 0x245c34789d30472 0x24441798acd0e72 0x240448486fb12ce 0x131c27a84dd16c2))))) (q (q (q (q (w 0x149c295852513b6 0x262438e80450a46 0x1ce65798e4289f3 0x1e5a27cc33709f1) (w 0x13e24c4c31d1966 0x14ac56a44f9865a 0x13e627c824d008a 0x274e25b84b1001d)) (q (w 0x1f2a4f3ccb30c59 0x86c18747b18f62 0x21425e8be49407 0x24f405288f309ce) (w 0x86410d83e30192 0x1f843d3830f0a12 0x208c4148af31592 0xbcc1cb814b1512))) (q (q (w 0x27b452684c70df6 0x26c450389190a46 0x7b44ae85d115de 0x149c2958525146e) (w 0xa7c27c8a61008a 0x13e4022852b1232 0x326064893c83db 0x274414fc5df19e1)) (q (w 0x804284ca37140e 0x14ac48c852303da 0x1142938525146e 0x11429588ef09f2) (w 0x1ecc366886083db 0x243a27cc1430e4a 0x1143d9c52b0a4a 0x14940224a15866e)))) (q (q (q (w 0x248a50aca15146e 0xc5a512c8ff01fe 0x275c17887f7165a 0x1a6c6754a3d91a6) (w 0x2422527c60d0cba 0x3fc49247518ea2 0x42c4dd4a539202 0xcdc15e4a65925a)) (q (w 0x29a650a81ed0b52 0x29a419883031041 0x7b2410c0450a56 0x29a64108a150e8a) (w 0x7b44e5810b0191 0xcac4108a150bea 0x3fc49a40c994d2 0x19444d741ed9222))) (q (q (w 0x195c51a48218c92 0x195c4a34a15934e 0x2f5456f4a6992b6 0x3c1e14a7f9852) (w 0x330a541c0150032 0x19244ff4a8b8bae 0x14a40224ab1940a 0x141c0b440458192)) (q (w 0x28644b38a0e8a0f 0x285c55a8a3492cf 0x16ac1384ac394b2 0x168451b4adf8b32) (w 0x2bbe05881c295d7 0x16944ea4b038bc2 0x197c5904b2d8b2a 0x122c0694b318c1a))))))) (q (q (q (q (q (q (w 0x22ba59ac0b10386 0xd7a59ec5990b56 0x21c25a2c5990b56 0x24ba5acc60d044a) (w 0xc325adc5a10b52 0x133c4e242f585ea 0x170c1c885030d76 0x1c9419182370006)) (q (w 0x1ddc59e49c585e6 0x158c6d54b618e5a 0x109c004839896f7 0xf8c249840b0cb2) (w 0x19745748ac30c7a 0xe6620987290c1a 0x2b0e3948663164d 0x30525bec58713a9))) (q (q (w 0x641de4b7f8a6e 0xf7c1ed845b002a 0x2e4632c8e48970f 0xe561ca82331681) (w 0x101c322849b00bd 0x44c09088a4880f 0x2f5617088ea974f 0x2f5e170807104bd)) (q (w 0x52055c0ab0199 0x10fa233c467091a 0x20bc1ea866d10ae 0x2f8603d8c4697b3) (w 0x1b7c588812113de 0x203c1ea88570eee 0x29845f2c82f167a 0x26445038a590f16)))) (q (q (q (w 0x14bc29885231232 0x2b3457d4c158a5a 0x2b362918337123a 0x1dba60dc66915f5) (w 0x245a60fc38d1056 0x226c5664c21866e 0x14c42978c150a5a 0x2b3619b891c9137)) (q (w 0x30564e4878b139d 0x30be48b878b1209 0x121e5558793090d 0x26025f2c99117c9) (w 0x256c4c0c5c5180e 0x31862d58cc2987b 0xc8c09980a90be2 0x30f40f582f30472))) (q (q (w 0x20ac5388d710b32 0x194439a88bb1162 0x30f64c686f50e2e 0x330c634c82f0eed) (w 0x290439685990b56 0x2f943c9898d187a 0x2ee2243c89b090e 0x204e4098bb98f12)) (q (w 0x2f96538887d0bf1 0x7345f2814b0a01 0x2964254895d0b8a 0x290c1f485af127a) (w 0x31b62f88b3c987b 0x1a340998c310f2d 0x8e4636877b0152 0x35c461e81eb05e6))))) (q (q (q (q (w 0x290c57b83e9105e 0x2aac32c89911136 0x204c2438a0714b2 0x2282618c81304f6) (w 0x8e4450c7971bc6 0x2c144c683e9105e 0x30f638b876b1162 0xe341d18a8912b5)) (q (w 0x16642d58cc30eee 0x20ac61e8a410e5a 0x26bc53f876b1176 0x1c5c3c98a050666) (w 0x204c44d84871862 0x2b74248877a890f 0x3744578857086a 0x19b42cc834b0dba))) (q (q (w 0x1c1c27a882f07aa 0x27da618c9910bea 0x215c4574c3d86c2 0x1dec36e8add01ba) (w 0x19b46368599103e 0x13d461883a307aa 0x2f945354c318e0e 0x24f40ea895d0b8a)) (q (w 0xfa452c84a90b5e 0xb044bc4be59486 0x50c0b487cb18da 0x192c1f48be50746) (w 0x29645218c31140e 0x16bc49e81d501fa 0x5a42dd83a497cb 0x1ddc0a18b2f071a)))) (q (q (q (w 0x2fe44b583a58d36 0x3f44c88be50e5a 0x24642d7893d03aa 0x30c611c89d697cb) (w 0xbcc11c87b102d1 0x290c57b8c6f8286 0x16bc49e81d501fa 0x121c5f289b11232)) (q (w 0x204c13d889b1026 0x2a143138c9697cb 0x1f2c53a8a7114d6 0x4f42e282d9060e) (w 0x290448b86f50e2e 0xc8c1b088ce98e7 0x29d43388e1118f7 0x5a43e687cb15e6))) (q (q (w 0x3f438b814305e6 0x754524876918e6 0x31ce48b85af1276 0x16642d583a51985) (w 0x3f40ea8c730e5a 0x1e4c48b85af1276 0x226c409848717ca 0x5a45878670874b)) (q (w 0x8e46d88ce2890f 0x25925f2c2f30ca2 0x2cdc1864c7d95ae 0x1f343e58af314e2) (w 0x50c0ea80fd02d2 0x1aec1864c7f85e6 0x2bcc5388503150a 0x3f40b487cd0f96)))))) (q (q (q (q (q (w 0x82c2f94a85827a 0x30c60a58c308417 0x7342e28a851231 0xd642d7893d12ba) (w 0x2cdc1874a858666 0x1f2c10b8af314e2 0x1ddc6a08d150f9a 0x3f4417866d05e6)) (q (w 0x13d448c857d027a 0x25742d7893d1322 0x17d419984ed12d6 0xe94542895d0b8a) (w 0x38fc4144a859136 0x2bda59bc14b1c22 0xa9e5428711054e 0x207c3e68b2b1a29))) (q (q (w 0x16ec0b4866d07aa 0xe8c1ac814318fe 0x24f447781d501fa 0x64403e4a858b5e) (w 0x22fc127843906ae 0x1a842498d710cda 0x1ddc42b877b0dc2 0x1d3c4b584ed0be2)) (q (w 0x10e61d1824d1322 0x10e45fc8af71509 0x13d415383330afa 0x26441d2889b0bea) (w 0x10e607e8c6e854f 0x290c57b88911546 0x25742e281cd04f6 0x24f41d2889b008a)))) (q (q (q (w 0x15f615389b10b5e 0xd6449e8c7f1231 0x1eac09982b49123 0x22440f58aa118da) (w 0x16bc1d2889b008a 0x290c2be82a71362 0xad2448c99106de 0x10e448c81eb02ea)) (q (w 0xdbc44885bb0bee 0x24f44c883a51136 0x15f415389b10b5e 0x75463744399486) (w 0x5d4054489181fa 0x224448c81eb1c0a 0x10e456c896b0be2 0xe9444d87071486))) (q (q (w 0x26c42d7893d1322 0x2bdc2be83a3054e 0xa9e2be83a316c2 0x26ba21cc33318e5) (w 0x29c44ad8a411302 0x1cd445d88b11056 0x10e46398569131e 0x2fd221cc6f50e2e)) (q (w 0x17d427a8439131a 0x22c458288a08873 0x28145f687350472 0xccc2b489af1042) (w 0x1c5c27a8a4118e6 0x31822bec3a30dea 0x15f439687770b32 0xa9c3c984390746))))) (q (q (q (q (w 0x2f92153c3a51136 0x2d9454443a58286 0x204a21cc3970296 0x1aec46942a7854e) (w 0x30c445887350d7a 0x15f638b88210472 0x26bc2be8bf51481 0x17d427a8329180e)) (q (w 0x256c2e289c9131a 0x204c153889b0f26 0x2a40f58c3e9143 0x1cd245fc1330286) (w 0x22fc4c0c76d1baa 0xca44d788210472 0x1cb43468a411ae2 0x330c2f887770ef6))) (q (q (w 0x27244c685990b56 0x2c9245fc7170746 0x22fc409498f8286 0x22843c982a71136) (w 0x23cc0378a069143 0x28f4266844c917f 0x3c435984a70f4a 0x5a42fc806901de)) (q (w 0x1f2c43e8ba902da 0x27b432682391862 0xdec0e685c5149a 0x290a078c9b1027a) (w 0x24f444d80f104f6 0x25ac23d87070b5e 0x29641958c2f06f6 0x1d6c15388a11396)))) (q (q (q (w 0x257415389cb0652 0x2c92078c8131142 0x9ee25782e113be 0x13c00480a10155) (w 0x38144f5819102be 0x7bc1d881c10386 0x193413d419191e6 0x1a346a38191130a)) (q (w 0x17c4521877b0286 0x16ac5b088570d02 0xe8c6178ad912d6 0x1d6c52c832b06f6) (w 0x16bc44d870709ea 0x3c415388a11396 0x134c37640f19026 0x13d42cc834a8323))) (q (q (w 0x23fa13dc7270bea 0xa9e4a28923166e 0xd2e0a5814311f5 0x20ba253c7cf0bf1) (w 0x16bc13d838d054e 0xcd44cd42a7866e 0x127c1d680d4895f 0x5b42fc88df00c2)) (q (w 0x342c3e5887d164a 0xa941c6874f0fda 0xe841b78809055e 0x9ec257896903d2) (w 0x2524482813d03a2 0x1da43ad8337054e 0x2b7a13dc0f11136 0x221c3ea83351912)))))))) (q (q (q (q (q (q (w 0x159c1bf84a90bf2 0x4b41de83c10546 0x5465480fd03aa 0x330c22d8019001e) (w 0xcdc2d785ab168a 0x17a42dd87270eee 0x30a153c3a31a4a 0x17a415384cd8b56)) (q (w 0x1c9c1d18d250eee 0x9ee078889b04f6 0x29d453889c51a15 0xa9e3e687cb15e6) (w 0x279a3e7cb810851 0x1fb643083230d96 0x21f613d8acd01e1 0x2244450c5af1281))) (q (q (w 0x190247dc7251136 0xf8c53a88c5918a 0x7544b887cf0f96 0x50c179872501fa) (w 0x183432e88a100e6 0x2b0c50586590952 0x1c1c47d8a471ad2 0x9ec52e80f11136)) (q (w 0x1f3e13d89b510fa 0x21f644885af1275 0x50c2e182a712e1 0x29045618a051a62) (w 0x1c743838c2110fa 0x1f3c3c589af1492 0x3c2153c0f11136 0x9ec60a82a7066a)))) (q (q (q (w 0x16ec367886284f7 0x8e43d586530fda 0x1fb2153c3e90e4a 0x3c227cc4f90d9e) (w 0x27f2078c27b065a 0x14dc171427b8a66 0x16642d58d7c85c7 0x218e1d08d528f9f)) (q (w 0x19c243ec1d31b65 0x14cc484489b81fa 0x174421c48a18a6e 0x174641589588873) (w 0x255403b85f10151 0x20ac19181330296 0xbcc2f983a51176 0x1de11c871712fe))) (q (q (w 0x25521d2c14309f1 0x1dec2dd85f10afa 0x243c0a189810d1a 0x1c5c03b89c10656) (w 0x1cb45178239142a 0x2e9a03bc9a70eee 0x27f41ea8b1117c2 0x148c29b8533121e)) (q (w 0x1ddc42b86df00ee 0x35c44bf882f0f9e 0x31ec46040779476 0xc1c07e81431c22) (w 0x22ec4158333121e 0x28c437a82f30be6 0x13e62d789330e2e 0x243c4fe808717b1))))) (q (q (q (q (w 0x13e429185370a66 0x28bc32483291382 0x1dc3e787770e5a 0x28d43c38a3b105e) (w 0x1de078897f146e 0xe9227cc2390749 0x24722bec23907d2 0x1a8443148fb9b26)) (q (w 0x396072819490c7 0x2662482ccd51561 0x25664c689238f0e 0x22a44bc838d0581) (w 0x4b2454c1431162 0x2ec4708496b81be 0x1de2d08076930b 0x8c411c8399145d))) (q (q (w 0x1f4453a88510646 0x1ccc02284f50f96 0x27041798725134e 0x1cc29a814312e2) (w 0x16bc49980fd134e 0x27f403b89c113b6 0x1c8427c40f181e2 0x1dc19680f08733)) (q (w 0x24ca078c077066a 0xcd411749c58b5e 0x2c4401c8687062a 0x1b7436f8d150f3e) (w 0x159c1ea8669164e 0x1de03b870701e2 0xf02078c6591469 0x19344ff49df88b6)))) (q (q (q (w 0x26a24bac975140a 0x25d44d789a10c96 0x1de2d0807693cf 0x285657d83370aed) (w 0x2cb4418c5df1061 0x50c1538a11147b 0x268c19b890b0a6a 0x1c942be42a7808a)) (q (w 0x1e4c50b457d8a6a 0x2a860228077150b 0x242a558c6530af9 0x11427c8af7866e) (w 0x28441f4872100ee 0x196450e8a150cba 0x2a8450c8a170f16 0x283c29684f51346))) (q (q (w 0x2a86022807713f2 0x2874592c78b142d 0x19ac27a8a15164f 0x1dc5078a851432) (w 0x2a250acaa1008a 0x4cc0a589510bc6 0x378c3d54aa192ee 0x242c1008aa11302)) (q (w 0x1c5c1f4823909f2 0x28f450889a30cb6 0x1e1c50e8d71105e 0x28544fc8977142e) (w 0x13d40228a191186 0xa9c4fc44f980ee 0x11403b8a1509f2 0x19642be8af6854f)))))) (q (q (q (q (w 0x268c4fc84f9142e 0xf823d5c077008a 0x24354847f089e 0x2ba431d8ccb059e) (w 0x2a86306865d0e52 0x70c262835501c9 0x124c24a83410382 0x16542d48b2d0bf6)) (q (w 0x19743948a150e0a 0x13e46d585230c1a 0x11403b89bd05e6 0x346c11583e081cb) (w 0xa343438b950b4a 0x10e44a881f301ca 0x26f40a18aa107c6 0xcdc19685231216))) (q (q (w 0x284432e860d1b56 0x285427c89770f56 0x1dc02282a7143a 0x29c42dd850081cb) (w 0xa9e0a188b11152 0x242c19489bd19c6 0x28f450883e90666 0x285c3c38655143a)) (q (w 0x39450a804513f2 0x1dc27a88c30e2e 0x10e619a8a188683 0x1dc02280e50682) (w 0xd065428a0e81cb 0x234c41386cb1b35 0x50c17982390646 0x148c551868d0b76)))) (q (q (q (w 0x2bec5d58d25137a 0x2874393882f065a 0x1c8450b878b0c9a 0x19a44d1841312ee) (w 0x39402280771432 0x293c5be8d2489f3 0x285c3c58a1d105e 0x13e4508860d01ba)) (q (w 0x1c141a08a190cd2 0x11450780e512ee 0x2a1421c434180ee 0xd0403b8045141e) (w 0x80414f8b2c8683 0x13e62fa84131572 0x1a343bd85df1659 0x242c29b81431302))) (q (w 0x28f4508823909f2 0x1e1c32b8a1d105e 0xd044d180e512ee 0x1c9403b8045142e) (w 0x9f3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,10920940892388331790341),(19,15237542093418975084594),(20,66527433515093),(22,515044718053547161499015979150),(25,8560262142083443769477),(26,7674566192526900969608),(29,73753035303672658330419349),(34,16979255381),(36,9298258018465977278660),(40,8191210140077751648279),(49,309521886043736398337828888605),(59,16980287575),(62,74960817064825511073480744),(73,386578382675321619935310031556661039235089),(75,59243416400319521383055493),(82,389300641935207681905832873525591345864708),(83,73753072152125359902728340),(84,77077212129509544016732310),(85,62870046294216368882516103),(95,123153691910240),(96,138548666638360),(97,981897982156111924),(100,139096274690133),(107,631419546256495266526410383522),(108,1135026966690889852),(109,102762974708232078596694035),(110,9335151507164628623561),(114,16980181079),(116,12081062043),(117,117661972979867),(120,1008864047334498345),(123,124824616379946375282081811),(125,9298172442926567202940),(135,9371959419221405409406),(136,8264848494286016135264),(145,9371635122109512581172),(154,1035947774888738918),(156,11474397279788466872340),(160,77078356066365882695024742),(164,88521357262876),(166,26599578134325972280090631),(167,810742502202318983),(169,1117016416471720056),(184,73753182904654541010378920),(185,139654621560952),(191,3579051193653321211912),(192,1144040757578834022),(193,76775866388575340004229286),(194,1148553160883462366),(195,1270082716897075218),(200,75566940623001157109457074),(206,88521356574736),(208,88517128732700),(213,1035950524204638342),(219,9076870067985173766183),(220,9076798003793396162710),(222,68010268423848631332905102),(235,1148522919883980959),(237,9297969744653545283605),(238,1139534414608662568),(240,138549404835953),(244,140200551743650),(246,8486204919017993052181),(258,42208100642531451327920472706434441371),(259,1391677159399276566),(260,9408965512753543741602),(261,36573843362474464247193631),(262,136350717378613),(270,93098061391700600899706884),(271,98964167467060),(279,810742502202318980),(282,68010047279112320812572822),(288,10847144917140509089798),(289,9408979023552962871470),(290,8560329705974398263431),(292,95668787273862),(293,126455515512999),(295,102266259734690),(297,15827828880634030923796),(298,851279296895164548),(306,11879637126),(308,117277168079803543099482116),(310,8597119579990615269518),(311,154489235947542),(312,981897982156013608),(313,1121530463137833161),(314,57430876234641815261855886),(315,108203214782563847118569513),(316,37480611392548597034950684),(317,8265042131474249883735),(321,1148554810553540809),(324,626467785914823261992053440675),(326,105014904504479),(329,8264952076524132671509),(331,1139514621251829917),(332,851279847053607069),(333,9298258019017209512132),(335,9408852906269178667168),(337,9187451443338951557268),(339,933483862479563846361383747609),(346,9408839372927153725590),(347,810731503327289365),(348,13209264929842041069615),(350,810733705034899477),(351,1148557009710989474),(352,140202632265839),(353,103915996954786),(354,103365838430368),(357,105014636109975),(358,1121523314164293729),(360,549707643026093256057979797638),(364,84628054391823321830498329),(366,1139534414205222940),(369,2454463750953809554464283209965588),(378,11363716799951167463444),(379,35062058781549237331288084),(384,102266662445202),(386,139095402348572),(387,299616552193145460409961259033),(388,1387141674136010772),(392,1040449724912705683),(393,136905774579798),(396,8302034751047320469649),(397,1121530463137636505),(398,170428463366166),(402,170437120409622),(403,15975411826676717633558),(407,604186074354930017551022358725),(412,75264635327072511488237716),(413,136349642825769),(416,16980377687),(417,9408965512753544028359),(419,77078245480481431196590214),(420,15385107004170954899476),(421,86871619854359),(422,981888634763567250),(424,981889732597473426),(426,9076897086833086128283),(431,981897982155915292),(435,5132024102214232180264296217116804),(436,5132024102214232180264296217116807),(437,702645112270397461),(438,103915527094429),(439,139100905914530),(442,77078097798411661318832287),(447,981897982156275784),(451,76473560916982665657426068),(452,15385107023414757572628),(458,11437553347727341248553),(460,31435871735624143372361753),(466,292185285143085369019565654041),(473,1013431976446263449),(474,2804229396311381688324),(475,30830486416546749686530052),(476,32039670540121858879045636),(477,138553498476640),(478,887298196832829572),(479,896305396087570564),(480,950348591616016516),(481,124804368744580),(485,1013429776952729733),(486,102266460979345),(487,1459212463857246212),(496,954875284611965060),(498,1148544363716395151),(501,1148557009912176828),(505,12027664488512367419431),(506,12027736546106405347334),(515,609136323133350497794323972231),(517,963883583378350214),(518,1035941177416278150),(519,1035945575462789254),(520,1035945575865442438),(524,1148541615004549255),(525,5172564146903238229817440710402198),(529,1126036811544150194),(540,116559574925396),(544,65894390187793823386845316),(545,93091568025196665124528169),(546,9298172442926566572048),(547,89464347903039054343880711),(548,15200639582677662056468),(549,1013429776953188487),(550,15053020595190753755202),(552,923326993851793540),(554,932334193106534532),(556,986377388634980484),(557,119860593524899),(560,139653010145401),(561,102763306898245296610058265),(563,1076480171736342663),(574,609136625549358436973267959942),(575,76473118397796776538341508),(577,109959686398024),(578,981897982156251301),(579,299608088088941545586692374548),(594,123314603042287727034376258),(595,10367507070271575687200),(597,707149264137011284),(599,136901277679656),(607,73753035303679256004509896),(614,9335034403127614144564),(621,981902380739747986),(624,1531272257522401300),(628,1842030525603495980),(636,139099496194135),(639,140204712763580),(640,12617996333166656798742),(643,232759326963731751916120752148),(644,631425893744192491542287220808),(652,999917878962077846),(655,9408812373322373521543),(693,1121515609998917656),(698,9408915964911037284464),(700,1040455223679312073),(702,3837386685926860988441),(703,6862968002277859770501),(704,136904633532440),(705,262470492295739760873408970758),(706,8523368657784919367830),(712,170430141087763),(735,119688342092277903713206338),(739,1144034165945630846),(740,684608721716158485),(741,86869942411294),(742,109959686594632),(744,1950163647850782745),(745,123153826127984),(761,1693419987324829749),(773,27381252195),(777,136905708282057),(778,9076843046387409543207),(781,129757942939812),(784,421971238626495623837598853285389619216388),(786,4685869359323895185439),(793,1076488417469587590),(794,75264709141079201391853694),(795,2941225),(796,9003056067342384013476),(799,1071984270166769830),(801,1044959371854258309),(818,42374193294771825848162468000550895775),(824,1387175209710559252),(826,810740300024455220),(827,10330721664662694428680),(828,108203399286036679835312166),(829,14647106643978392584196),(830,108211478896886720471162887),(831,84628054391816724358004743),(833,10921017483819036778504),(837,138554371571884),(843,9150287705672744869909),(844,9371648634557662142485),(849,139654017630414),(850,139654017630382),(851,131407076245678),(852,139654017433774),(853,114852565098911132782813244),(859,16913375373),(865,139654687866932),(872,130568490055422470280331314),(887,5829873772402676318229),(897,534855084371945943980223701127),(924,15385435801578570661908),(927,9408956494009014149240),(929,1139538264241578153),(930,76473708689079342333599765),(931,99136086568917154631327761),(933,77075699505508196780597405),(934,75264118773201901591314632),(936,7379400274594278998037),(940,1144052860663316666),(942,1013396785898700828),(949,113643491687314119574593577),(950,4317033566388563001366),(951,1396172513494868009),(955,1148557009710866622),(957,140203706269886),(958,131401304367238),(970,11363433064927097757716),(971,13208364209916567142441),(972,1751936540138848260),(973,1769950938648330244),(974,1787965337157812228),(975,1121526065158439108),(976,9150539889658148102169),(977,1823994134176776196),(978,1842008532686258180),(979,3514711),(980,2810165),(982,2548009),(983,3547445),(984,1265576369832902678),(985,1008889885388103765),(989,10330573045875461005332),(990,103367511405016791359471635),(991,3481873),(992,9408956492908697215096),(993,126033542186047456325828627),(994,1751958533056086060),(995,12618144956902162350105),(996,136354475270264),(999,1139533865322922080),(1001,3514649),(1002,3547417),(1004,3416349),(1006,3514653),(1007,299617156656046268773577433113),(1008,3514655),(1009,309514329408786528776199782420),(1010,123708883837075),(1012,13909241395077011767316),(1013,1148555360644874399),(1014,2393581855892155343008282643316758),(1015,68009493660596985775947921),(1017,1116958685332578345),(1021,3481897),(1022,1099005867595505828),(1023,3547433),(1024,14499618272979467206722),(1025,1783483730447679532),(1026,623995532835135331207757758596),(1027,136347965653089),(1028,1148557009912430780),(1029,1121518367436087446),(1030,1013428127148531847),(1031,117111478493331),(1032,33853833920188962826453008),(1033,17047683169),(1035,2793753),(1036,3121461),(1039,1148557009710989502),(1040,92367097765991),(1042,3449143),(1045,3547447),(1046,126035018231867610875183154),(1047,140204712648866),(1048,1148557008704381135),(1049,9408731281585072816200),(1050,9408956494009484279928),(1051,136347831435361),(1052,1008928926306238620),(1053,80273342496875),(1054,138551887913032),(1056,138553498525792),(1057,138546988843105),(1058,3318087),(1060,756685010740740136),(1061,139654889193569),(1062,4990042282019735149658621567631494),(1064,3481929),(1065,2941257),(1067,140201759989950),(1068,123157382930484),(1069,1013402285939949598),(1070,900800198816596040),(1072,26599578134324323012624406),(1073,140202833731759),(1075,1139534414608760884),(1077,35062649189963331958652948),(1080,1044959372659425413),(1082,84628054328757533280468999),(1083,89464347790445215033270289),(1084,954843394345042004),(1085,574473699433001609407595872390),(1086,84628054328759732505067537),(1088,103367511432038939215175702),(1089,3514721),(1090,1134987379439861884),(1092,1143994578694602878),(1093,80273342496880),(1094,963850593599782998),(1095,1035908187637710950),(1096,2393579378198688042816442630119449),(1098,3481959),(1099,8560239617486827618436),(1101,11363739317948901466137),(1102,5172633493308243056721180897829014),(1103,684627416702812184),(1104,900803496478711895),(1105,3481969),(1106,1008886589873487968),(1109,810728206269186100),(1110,981897982155816976),(1111,1117012568181407864),(1114,83571407331352),(1118,292182262238226981049451331604),(1119,9150485859658302169097),(1120,299617156656059775173943246868),(1121,963886881912594521),(1122,6288156113757567189851819569725462),(1123,3416445),(1124,12618117933655130808342),(1125,139646433468513),(1127,38085074311364760010285086),(1129,28413003779759009400406038),(1130,684626311486185496),(1133,3791296842547722409961443992853214910822268932),(1136,9408960992110882447510),(1137,812122821762973238486863740936),(1143,11342381080),(1149,139648178266136),(1150,9408979025753060130978),(1154,126457259958377),(1155,26599504284276740992450580),(1162,1117015861279785073),(1168,99135754568056224505602065),(1169,139648916463729),(1172,9076798003793396162695),(1173,26599504284276740992434184),(1180,2352977417163207068572754769002516),(1185,75264118746180302954217619),(1189,1148557009710727279),(1190,711649014467035166),(1196,17046986873),(1201,12617969311018801217561),(1203,76473081441260979087999060),(1205,6641530511650326749316),(1207,9408979014756333183182),(1208,84628054391834317617831956),(1210,126457259827241),(1212,1022571721747150195846537592854),(1214,1387212594783625241),(1216,299617156877492785294344503318),(1218,287228385538451352219187093524),(1220,272378244514438206082045493270),(1221,1144052860461187185),(1223,84628386437738940598525969),(1225,900803498021822473),(1227,1099005315826130981),(1230,311998672742772290377899892766),(1231,1787965337627713540),(1238,84628054184642345204613127),(1243,10330568541177731350553),(1244,12544673243026466422804),(1250,1139533865322020892),(1251,1148554810553467081),(1256,1139547060267761784),(1257,1013429776953188485),(1258,981901280825409620),(1259,15237433991633412866070),(1261,136904230830104),(1263,65894242622850078675615876),(1264,69823657410009289765077124),(1265,7932901679850289528979),(1266,136902620020760),(1267,126457260343401),(1269,1116994974048518160),(1271,1116972980930379896),(1273,1139547060267057180),(1274,139654017433777),(1275,38085074311364760144543774),(1281,93091567993669817861308421),(1298,734172511369601045),(1305,1878067570906144788),(1310,9408979015306290298964),(1311,37480611401557445557133340),(1317,123153826127968),(1319,140204444541135),(1321,6198808653876867432469),(1323,732948758678933967724783665156),(1330,7379508363184359145493),(1331,1008923978503233625),(1332,756691606937870366),(1333,12618009843414641926169),(1334,1387155418501259289),(1335,9408812373322977894598),(1336,3383639),(1337,74357498236005667501695111),(1338,3383607),(1339,2547993),(1340,292180447927016240232135835668),(1341,292180448775607011564763422742),(1342,1013428127551529110),(1343,109962438058089),(1344,140203706269907),(1345,124809201172684),(1347,1396180759832076310),(1348,1396163717401845791),(1349,9408852910117402280048),(1350,9408839395470833500310),(1351,9408812373322977501337),(1352,689133764974657566),(1353,12617964806319058239519),(1354,136904768676053),(1355,7969952822025367494789),(1356,93091568025196665124397081),(1357,15237433991633412866073),(1358,1134995625105686558),(1359,51510160965148391581751650419803832326),(1362,977347096280104984),(1363,1116981226327769118),(1364,2531613),(1365,10268639272),(1366,88520954478622),(1367,103669669072943054303297556),(1368,463918595274252313),(1369,1139547611433074904),(1370,1121531562716569813),(1371,111229919670204060412805168),(1373,73752740110680898591785032),(1374,977365238222078024),(1375,64987179143083960426365063),(1376,1148555360443490463),(1377,1121530463137734857),(1378,1396180759765016614),(1379,3088693),(1380,3416405),(1381,756688308402987032),(1382,139654687866904),(1383,8560262144832222838920),(1384,9003074081740625051817),(1385,74357498236005668642955430),(1386,8053391384),(1387,11342733336),(1388,1148557009576886460),(1389,886458764233279465124794974246),(1390,591805464962424588981524570308),(1391,1139527817538895912),(1392,1139515171141845149),(1393,1387175209240657940),(1394,136905640345652),(1395,139104663568468),(1396,136904701427878),(1397,1139547059461750880),(1398,1148541610709139598),(1399,67103020796430335752716433),(1400,8560262140434176327816),(1401,3416373),(1402,10367592619970448998420),(1403,136903425425432),(1404,2352977417163207235219136799080468),(1405,1148557009912398040),(1406,3514709),(1407,4990064567963310287404148496597126),(1408,963858841211764822),(1409,68009715161141307633746065),(1410,3383655),(1411,9334908281994935025824),(1412,2454463750953809558977229491585032),(1413,968358042658701342),(1414,1040445326731427912),(1415,2531609),(1416,972894631594893460),(1417,64987179116064012466552977),(1418,1121530463204991192),(1419,9002984003701568995476),(1420,9076811516241478590614),(1421,7822320306140880773172),(1422,9003056067342652514500),(1423,7822320290747717984280),(1424,1044959372659728548),(1425,11363716812595618291732),(1426,116556756164692),(1427,139652204601428),(1428,756690507426242588),(1430,1139534415011627092),(1431,1148557009711120606),(1432,127007888842916),(1433,2793801),(1434,512564606734553706001419346056),(1436,139646366326896),(1437,1035920281392980070),(1438,1139547059462455416),(1439,84628386437713650757304337),(1440,1396180759832076326),(1441,2810167),(1443,76473634987712128990462130),(1444,12544182333624451244061),(1445,1099005859071565861),(1446,2292130184724220264900957787332628),(1447,138548666441752),(1448,6936768499818081550495),(1449,136905708339416),(1450,117656133574742),(1451,12544308436063620866068),(1452,1044962121438535813),(1453,139103321096220),(1454,10367592634816003645460),(1455,11363577184513824161817),(1457,139654017376430),(1459,103367511405016790554009622),(1460,1121531562716471449),(1461,1148555905367113890),(1462,62870636653085369849487502),(1463,3514697),(1464,17047715961),(1465,139646366253153),(1466,810733700538114069),(1467,1396180759227973654),(1468,12544308436063486369812),(1469,136904701649109),(1471,1117002664724062233),(1473,99136086609449551411879961),(1474,1387155418031357977),(1475,119861063303365),(1476,38386641782556556710371353),(1477,9003056067342383816868),(1478,2695449),(1479,12138353934861957496840),(1480,812122821172600858687819816985),(1481,756683907134595081),(1483,38386641570875829284708360),(1484,67102393472023290916814995),(1485,138546988941409),(1486,1144006671912935464),(1487,2433305),(1488,287228688618555550912372457492),(1489,10367592635365759533076),(1490,9335151503864080212132),(1491,8265100695865148883040),(1492,10330573020586693566471),(1493,1148557009711120574),(1494,117656267792470),(1495,3763581683684949934084),(1497,9408911461862038323398),(1498,69823731201487537983512728),(1499,89464679944432381115809817),(1500,17046642785),(1501,102763306745121808962527257),(1502,136347965694072),(1503,138555109138552),(1504,631419243840446821342454792354),(1505,103064763441275221303656456),(1506,74357239914028594649227462),(1507,9076811514592278274246),(1508,292188911588502819581324345364),(1509,9371914347487110922366),(1510,103915996954748),(1511,12544348968460132958228),(1512,1148555360443572383),(1513,1697921934865874966),(1514,8264789925497070297129),(1515,89464680084057713459642385),(1517,1144051210187161672),(1518,8302007728900270194847),(1519,11437553347727139790870),(1521,1148557008100319422),(1523,103366958002694580072947734),(1524,138552693170293),(1525,1035944471051493460),(1526,963880278937100359),(1527,9076843046387410083975),(1528,1144050653183541361),(1529,1135043454063018097),(1531,139654620749944),(1532,1148557008704086178),(1533,1067447680156934276),(1534,9408852906269715513494),(1535,9003029029250066129060),(1536,812120101089506725772176728081),(1537,1143993478645424169),(1538,116556756394068),(1539,86868935499799),(1540,5030552625516973389041000359534712),(1541,70126220906302428157116551),(1542,9408852906269715611798),(1543,71939277553794800009076881),(1544,1134986279256465449),(1545,954842291477291049),(1546,139650057117748),(1547,900799095143538729),(1548,103367511432038389325045782),(1549,1148557009912266953),(1550,138549404885113),(1551,1950163648924524585),(1552,16711024664),(1553,14610330271413866733609),(1554,73752444949314401467441285),(1555,1040449725718405270),(1556,109959283810345),(1557,1134993975838171159),(1558,1130537662727880868),(1560,124825391327876395779301407),(1561,1148557009576493165),(1562,1148554257240096798),(1563,77078171589914098054824056),(1564,631425893744318622573121732728),(1565,287228688618465478920227725332),(1566,311992928758700118952527511581),(1567,1148557005348339736),(1568,140204712845471),(1569,73753182904654541010337960),(1570,108203214796074095909396553),(1571,65289669037080275546341511),(1572,9408812373322977894601),(1573,7859209291242790887558),(1574,9150589481488032718968),(1575,1008928926440472734),(1576,15827450544176243048456),(1577,62871559003799854209179781),(1578,1148521270884950173),(1579,53199119357155448965939336),(1580,84628054328766330044620822),(1581,88521222373392),(1582,11437512784544167878681),(1583,421967749342159459622477478531062644752388),(1585,9150553421901131186296),(1586,65289669010057028514816133),(1587,99139259480963673854910472),(1588,1148557009710866594),(1589,9076798001594171465878),(1592,108203214755541699262603271),(1594,103915996545052),(1595,13909241365938074451976),(1596,2454463750953809558968432324689928),(1598,10939072536),(1600,140204713017525),(1601,130857387614409),(1602,812120101089506725772310945817),(1603,108312969494662),(1606,170432154550294),(1608,76170185763930494244798588),(1609,10367538570177045381128),(1610,2109588490735310581555671108583432),(1611,11437512777946292805657),(1612,5111771402567281864138860839272596),(1613,15089819494550180372486),(1614,1148557009576632508),(1616,981902380337037398),(1617,972894630990749843),(1618,886400735277397600362400391175),(1620,981897982155882520),(1621,140203706269855),(1622,10920940922624901677064),(1623,999917878961037335),(1624,16644751479),(1626,11474018942780788867080),(1627,10957762314144546209800),(1628,2109588490735310590562870363340808),(1629,287228688618465478920227758105),(1631,9076798001593969074199),(1632,13208337187768711561257),(1633,119860593524848),(1634,16912425057),(1635,968391031363379333),(1636,66195625320336024197562508),(1637,74357498236005667501834374),(1638,73752444949314404689027219),(1639,9408965512754081022158),(1640,963880279541031001),(1643,1148554810553598168),(1644,963857187447447575),(1646,102763306749625409193877529),(1647,11437512807084156174343),(1648,1148557009912447198),(1649,13872496543862660726837),(1650,7674638256168252850309),(1651,1148538315999994054),(1652,9408852905719624155286),(1653,9408961004756541432034),(1654,1076486768202145926),(1655,92367366135848),(1656,8302034751047723458720),(1657,8302007724501753921695),(1658,92367366332456),(1660,92367500550184),(1661,139649252007976),(1662,14020088509751603388476),(1663,139649252040744),(1666,136350716928040),(1667,63778253305456582278062212),(1668,999917878961823879),(1670,12544321962255732875284),(1671,1139534963693559972),(1672,12618117933655130808351),(1673,999917878961578119),(1674,135805256892580),(1675,123156577624104),(1676,136905171460193),(1677,136905037242564),(1678,136904701411437),(1679,9076770979996407218326),(1681,314471832295639664529508581396),(1682,1148557009912316094),(1683,10957888426480662511636),(1686,3088695),(1687,9224480056519031406770),(1688,1139472281932865557),(1689,1121531563521802441),(1690,84628054238689389493559318),(1692,9408852906269245431953),(1694,287228688618555566307414523933),(1695,299610809094503501972048855069),(1696,84628054238688839737745430),(1698,9003029034199143522468),(1699,16040902799),(1700,287228688618465478370337693716),(1701,9408884439714182586569),(1702,68009715161149554038136982),(1703,1148536116774953113),(1705,1148548761964372158),(1707,2454463750953809558968432324689940),(1709,89767096033440752204529702),(1711,886403455877045606638934573094),(1712,9150292209824074612856),(1713,93091568137790504300855325),(1714,8523368657784919343254),(1715,1139547609419669705),(1716,136905774579814),(1718,1148548761964232863),(1721,11474419814281224454232),(1724,8302034751047723122833),(1725,9076770979996205965462),(1726,1008926177124515936),(1729,11437512784544369205273),(1732,9002984002601856114836),(1733,9408879927867479834831),(1734,1139523965959733272),(1737,83571407527960),(1739,11437553347727341117465),(1740,1148557008301646014),(1742,9076798002144061571207),(1743,8191327264457945768071),(1744,1121518367436087431),(1747,1121530463204860105),(1748,74357461301979076927676551),(1749,16711999704),(1750,8744680027829260558468),(1752,1697921934060470294),(1755,1337633963870830614),(1756,93091900318791571029073940),(1759,70126220906298579530875015),(1761,1130525566757953671),(1764,4381525409328206670678544033579140),(1766,1022632168554671295363698442262),(1768,84628054130599149541924872),(1771,972894630990479507),(1773,5152256986356302143387835222630425),(1775,118211795820692),(1777,140200484135007),(1779,631423777755100336306609701014),(1780,711654505246302225),(1782,959382182840967316),(1785,103364830945329),(1786,7822320299543273734169),(1787,1117009261793714201),(1788,139653412757623),(1789,5152301528319438925068675660005396),(1790,954848886466486293),(1791,103367511432038389324652566),(1792,4503229787095005882048728666259588),(1797,119687567288493311217205314),(1800,1396163717401845785),(1802,9076870068535266394151),(1805,9076870068535266394247),(1808,292185283630294707546001555464),(1809,262463237744553761984097738756),(1811,8265123243004034752625),(1813,84628054139606348796665864),(1814,11437445230549153341465),(1816,84628054139606348930883592),(1817,84628054382816122173046792),(1820,8265123243004034801777),(1821,1148555360645005502),(1824,93392766430894901254365206),(1826,89464347790445215167488017),(1827,95668787273879),(1828,812120101089506725772176728089),(1829,9187491977934352736390),(1831,2576128492272046993798198600974340),(1832,89464347903039054343864345),(1833,3456788386828252150477609806113915610052214788),(1834,695755551375809803273168797718),(1835,2150098843603384418182525842767876),(1837,1035941177416278159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2595794 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71c0e48cf312a1 0x12c421e806102ce 0x1f4c31783e3165a 0xc8c4138829112a) (w 0x2fac49782f301fa 0x28742d489bd0286 0xcb411c864d1216 0x15b4508833715f6)) (q (w 0x13e450c89670cd2 0x268c2fa80e50e4a 0x1dc0228a170682 0x350461e867081cb) (w 0xaec2d4892f01fa 0xbcc0a18e110646 0x1ebc3ea882b1426 0x28443248ce31176))) (q (q (w 0xca44de8537147a 0x1e1c50e83331216 0x1dc1a080e5142e 0x39421c8717008a) (w 0x378a03bc04500ee 0x14bc13d40e5871a 0xd060ea87ba84f7 0x10e634782391301)) (q (w 0x187a27cc65f087d 0x8c419247ab8dd2 0x21c336843e864b 0x19ea3ddc3d50ad2) (w 0x133c3de4147828e 0x1d603a87b50f36 0x133e1f184fd1189 0x1084214802300e9)))) (q (q (q (w 0x1d600183e90cfa 0x34d2153c3e9054d 0x21143fa44fd8286 0x19f63368b208cf7) (w 0x14023cdc6551415 0x1ed653889d70c4e 0x24ea3cdc79b14b9 0xf023dec92d0caa)) (q (w 0x193c5054845801e 0x3f46ab48a9948e 0x259e2ef8a8a918b 0x21da4ebc1c902d9) (w 0x14b4503487785c2 0x16342d94a15946e 0x3540d784690c02 0x176c2aa85168b67))) (q (q (w 0xff43338640947b 0x2a2e2ab8cd6950b 0x2b0a550c5231b55 0x6441d4aa38e02) (w 0x306a41dc015001e 0x153428b4ab98ab6 0x31dc39a4afb89a2 0x2cde36c85169657)) (q (w 0x5a25a2c65d0c75 0x20ea0dac1b1036a 0x14825b0c5950b4a 0x2c8c2714b65898a) (w 0x14f4082816896fb 0x2e561198e569703 0x922232c4650129 0x2ec631e863b00ba))))) (q (q (q (q (w 0x42c18688190ec1 0x365a40cc3650df2 0x1bdc69e4bd98e3e 0x86c1e48af897c3) (w 0x1b4c36e829a95f3 0x2fae09d8d5697cb 0x2fd64ad878712c1 0x242260dcd9d0819)) (q (w 0x2832617c5430a7e 0x195450b4c3d80ee 0x84c10a86ec98c3 0x26f402289be98db) (w 0x28a40648ae698df 0x2b9e1708b4c8193 0x31ce473806f13f1 0x145a183c6f5060d))) (q (q (w 0x16844bb4c7787ee 0x31fe3c38a1698f7 0x37dc5034c89943a 0x2caa645c4dd0a86) (w 0x31da647c65500de 0x24a63bc5d90aaa 0x24e1ac836f0566 0x26823f9c7f3140d)) (q (w 0x2cac64fcb931326 0x17362e68a0a994f 0x32ce2aa85d919e1 0x330a65ec06d1c61) (w 0x16941384cd38b4a 0x328402289d499ab 0x145c374864499b7 0x34b45a04cf78e62)))) (q (q (q (w 0x173629f85cc9a03 0x2cba681c6e90a2d 0x173421c4d0b8e5e 0x122400a840c9a43) (w 0x22ec1cb83269a53 0x1dac1798b0b0472 0x9c409a8df90a7e 0x219c1bf800f0b8e)) (q (w 0x4cc2ca85a513a2 0x34ae2e6876a864f 0x34ac52c8bd711e5 0x17342f94bd793ce) (w 0x1fec4588bd7140e 0x8e4191882714ea 0x173617989e70e46 0x37e4695839717a5))) (q (q (w 0x290c4ff8957148e 0x2aaa2e6c2f30b9a 0x34822e6c5cd19f6 0x272c4e489c30e26) (w 0x279c2e689cf1336 0x14640aa8133066e 0x165410086071a52 0x1a9a2e6c5590b4a)) (q (w 0x2f8c68583a1091a 0x304c6db868297a7 0x37e4038823905e6 0x268c47389bd1422) (w 0x2f4c2e68a1913f2 0x181c69485190266 0x16542d285590402 0x22c6e44bd3866e)))))) (q (q (q (q (q (w 0x5400c800f064e 0x2f4c2ec85db165a 0x16a42d285590402 0x171a5e9c3370b2a) (w 0x2c2c2ed882b17be 0x372428b88bb0266 0xf0432d82f30be6 0x14fc38c808b077e)) (q (w 0x5400c800f04e2 0x2cb44e8886706fe 0x16a42d285590402 0x2f4c39883370b2a) (w 0x17cc29f8a649617 0x29d457988b10ce2 0xbcc38c83231046 0xc34554809294cb))) (q (q (w 0x23cc4ae810b0396 0xbcc5328a4d127a 0xc72532c6fb06b2 0xe5c379853f1ae6) (w 0x272c4dd89490e26 0x29960018a65139e 0x1c641cb80711c41 0x239c4de89511826)) (q (w 0x286450e89f91346 0x391c32382c514ca 0x55c67b8ccb0462 0x1234374813302aa) (w 0x20c430385170a32 0x2c2c23d85d90806 0x16a419b8bd30e62 0xc9a162c5590402)))) (q (q (q (w 0x380428b872f0e62 0x6422d83bf0782 0x12d42fe83cb002a 0xc9e2ca85a50ab2) (w 0x8dc0a2835b0c41 0x8645a083210ce2 0x1fa441587af0436 0x42c1cb85f31176)) (q (w 0x14fc4a6865b05e6 0x9c41af85c70e32 0xdfc00a8019001e 0x17642ed89d116c2) (w 0x804001860717ba 0x16a42d283370ab2 0x33dc2e641458b2a 0x116c244848d1a16))) (q (q (w 0x17f419382c50422 0x169426e83370ab2 0x176443343278b2a 0x8041938607028a) (w 0x35e416241458ab2 0x168459689770bb2 0x5160a285590402 0x512162c5d91af1)) (q (w 0x1b4c59b41458656 0x5161998144864f 0x16542d28787115d 0xcdc10081451966) (w 0x16542d285c71986 0x173610081451966 0x17342fec72f1479 0x6422d83c10882))))) (q (q (q (q (w 0x16542d2800f002a 0x51610081451966 0x223c0e986491189 0x330c3988133115a) (w 0x145c28c835f097a 0x17740f985a917ba 0x15542ca8bd9129a 0xd7e38f8145113e)) (q (w 0x10e42e6c32904e1 0x10e6324871f0266 0x145c310c5dd02b9 0x16162aa87310b0a) (w 0x25341cb8e2d0b99 0x51444f85950bba 0x146421c8cc28b9b 0x16541af88ab0b9a))) (q (q (w 0x5142c2888f0aaa 0x1cd43248cc286bf 0x1bcc1af8a751162 0x275438f889f0a86) (w 0x161444785950b42 0x188428e435f828a 0xd7c457872b0a2e 0x11040a2888908aa)) (q (w 0x1f6a1afc5550b2a 0x272c0498bd9104a 0x257434b893d11e6 0xc50c8919149a) (w 0x1bd44de409386f6 0x168463f44398de6 0x17362a18d568b0b 0x10e42d48585057a)))) (q (q (q (w 0x168404988fb0b42 0x287221cc37b0b52 0x298448e89cf0fbe 0x1d9c1ac837b0872) (w 0x10f41e286110c8e 0x4cc388872b086e 0x80c1938dc31a26 0x29f463b85a1038e)) (q (w 0x5423d8cb30bb2 0x11041af880d0896 0xd7e2aa8595028a 0x32cc53e81f302b9) (w 0x10e22c2c01308b6 0x24e2d480930e26 0x273c50e87190fbd 0xdec0498a61123a))) (q (q (w 0x191c334876706b2 0x10dc21e83c50c22 0x71c1018d130266 0x11ec65985d914fa) (w 0xf04406844b002a 0xd7c37286d909a2 0x16540a285850882 0x150c59540938aaa)) (q (w 0x24e2d2809286bf 0x24a21cc5430e69 0x5722c2c019001e 0x1c4604986218012) (w 0x1f6e03b878514bd 0x1f7e34d84031765 0xe923f4c3651135 0xe96392823f07e2))))))) (q (q (q (q (q (q (w 0x1e821f8c4990171 0x80c06947a18a92 0x1ca43068b44904b 0x22b619b89ca9137) (w 0x145a221c3630885 0x145a370c6e10dd6 0x36aa375c3bf0782 0x1dc50d4a3d8aae)) (q (w 0x2aa632e861c94cb 0x2992585c7911435 0xbcc4c24a658f22 0x1ecc2638ba0930b) (w 0x4ec0b44b3782c6 0x17940614b4583a2 0x1dc4df4b618bd6 0x25fc049899497a7))) (q (q (w 0x3400b87890f02 0x1bfc4e34bd78ed2 0x90e3938242938f 0x1c1e268870718d9) (w 0x11f25efc5590c0d 0x11f610a82110026 0x342a383c74f0e0d 0x1cbc3834c7f8bb6)) (q (w 0x193c590897299f7 0x193e10a820f0c8e 0x1cbc24a849b1bcd 0x18ba690c1c31a17) (w 0x34ae391823f07da 0x4c269bc7931319 0x2dc20687ef034e 0x70c0df8519092a)))) (q (q (q (w 0x3400b85590bba 0x264205bc2850026 0x25fc69b8131866e 0xc0c311838d016e) (w 0x5c446894503d6 0x23fc0068a910026 0x1e244bf40b789ba 0x1dbc1998964834f)) (q (w 0x23fa05bc8ff016e 0x194439a47ef866e 0x34ee3f789909a6f 0x22c456b88491a6e) (w 0x1c8c37d80b714ea 0x2de0068013002e 0x2b5e2f385ed08b5 0xf8c3cb868f1115))) (q (q (w 0x34f6009800d002e 0x2b5c5c384750c3d 0x34f428c85e70bda 0x83c38583331092) (w 0x353c4cc8553042a 0x23fc19b89ef0c9e 0x2c140098017001a 0x193c39187351162)) (q (w 0x3447f833713de 0x27bc37a8013002e 0x2a4405b8879066e 0x4c0068017111a) (w 0x6a05bc94511fe 0x5c07784ab1b72 0x1a0a255c013001a 0x2124030876f1be6))))) (q (q (q (q (w 0x25fc2b2833302fa 0x5c13f838b0f1e 0xc0c1458013001a 0x12ac3ff882b03d6) (w 0x193c39a88bb0f5e 0xbcc26e89950e46 0x1e3c4bf44ab91fe 0x265425585a30bcf)) (q (w 0x2652255c94500ee 0x12ac098478f80ee 0x1bd409844ab91fe 0x12ae255894591fe) (w 0x193c39a82391b61 0xcdc19989ef1092 0x23fc009800d002e 0x12ac099864f8e46))) (q (q (w 0x12ae05b82f3128a 0x2516014865118f9 0x2dc25589770262 0x52c32740b791fe) (w 0x3443c82f312f6 0x12ae37a8013002e 0x222c397870703c1 0x12ac009800d002e)) (q (w 0x4c00b800d10f2 0x26540a281a68c9f 0x193c4cc88ff0f02 0x1fbc4f780b70956) (w 0x2de0098017001a 0x23fc0a2879312fd 0x2dc4a2888d03c2 0x5c00687ef13de)))) (q (q (q (w 0x27ba05bc98d0026 0x2f5c4cc41a78f1a 0x151443c897319f6 0x22340a2897f0a76) (w 0x4c006801700ee 0x193e60e84ab91fe 0x2bec383c4890819 0x5c209853f10f2)) (q (w 0x1dd2548c013001a 0x32cc353845b0b16 0x181c2348a9112e6 0x23fc14282010bb6) (w 0x22242f3872f0a46 0x4c00680170c9e 0x179e25589950c46 0x164c2cf84b108b5))) (q (q (w 0x167c22d464f8c0e 0x193e32785df0bae 0x80432787811331 0x14cc43c897f12e6) (w 0x179c4bd89450a5e 0x3400b84ab132a 0x2dc29188ff0026 0x25a205bc8ff0262)) (q (w 0x23fc05b81318656 0x12ae3c18998816f 0x1ff2297c5db17bd 0x18643458215041e) (w 0x343c989ee8bcf 0x2a52327c013002e 0x1dc0f047fd8cba 0x1e3e3c8878e90f3)))))) (q (q (q (q (q (w 0x854107827f0bcd 0x2644196896884ff 0x7445d045e78f26 0x1bec08284c50276) (w 0x31044bb8c6d129a 0x26644ca8cfb0e9e 0x1bfc3f7878b0f22 0x22343c989910e56)) (q (w 0x4c00b800d0f1e 0x18cc65545e78bce 0x15440b1851702ba 0x4c00b87ef1016) (w 0x1d623c7c72f09a2 0x1cac3a68c6d08ae 0x34ea3f7c4d10516 0x179e2f385470a8a))) (q (q (w 0x414512838712d1 0x58c107821301de 0x18ac1f98628870f 0xe1c384896887e7) (w 0x1bfc13f4387820a 0x369c44649458cd2 0x5c5908977008a 0x8541078013001a)) (q (w 0x25164a286690dfa 0x179e32785e712e6 0x2c62327c7a912c5 0x17543ac47a98bb6) (w 0x1344636828b0fde 0x176c3c7428b8e56 0x31ec1454759952a 0x21242be888d0eb2)))) (q (q (q (w 0x223c32580b7066a 0x25fc26e85631b56 0x251442e86ff0bce 0xa2e00b8013001a) (w 0x16542ec85a508b5 0x1d660f98bdc88b7 0x146c28b815d0e0e 0x4dc15c8c5e8f1f)) (q (w 0x29b43ca87ef867a 0x2c143b78323176e 0x217c41587ff0f5e 0x2be400d84e310d2) (w 0x116c3c784c50b52 0x1bec39d87370472 0x2234424872305e6 0xe1c19a88ab0512))) (q (q (w 0x25b410a832d008a 0x192c2f3897f130e 0x223c05b854102c6 0x4c006894510ba) (w 0x6e1458977002e 0x2edc53684430fdd 0x1ebc582876f0646 0x21a442f882b0ffe)) (q (w 0x2dc325898712da 0xbcc11c87230dee 0x1e3c2628af909c6 0x251442e854102c6) (w 0x19ac42489950dee 0x155c395801b04fe 0xcb4455810505e6 0x25dc37f85e712fe))))) (q (q (q (q (w 0x5c44780b70516 0x12aa144c013001a 0x179c4bf82890bb6 0x25ea144c01b132a) (w 0x19ac42482890afa 0x192c05b801b04fe 0x251442e86ff111e 0x6e00b8013001a)) (q (w 0x36ac23e84031c95 0x6c394865d15d2 0x25fc1088013128a 0x33ec4ac401b8bce) (w 0x2f340988317025e 0xc0c142820f0426 0x1dc44687090eb6 0x5c006801b13de))) (q (q (w 0x6c4f781e10026 0x2de0098017001a 0x34098c01b034d 0x26520d3c013002e) (w 0x179c4bf81a70b52 0x1cc454240b7816e 0x195c4c1897312ca 0x85410886490caa)) (q (w 0x5c006801b13de 0x21e44f741a78026 0x5c00680130036 0x17cc6968c5c8423) (w 0x150c38c821585e6 0x310444f838d129a 0x25fc0f081451b32 0x22ac00d89ef0bce)))) (q (q (q (w 0x84444681a7016e 0x25dc0098017001a 0x33ec0988994816f 0x4c108888d016e) (w 0x27bc4918017001a 0x4c00b800d0036 0x1cac2ab85168037 0x4c63c389ee816f)) (q (w 0x190431d82cf0d51 0x7860398e32834f 0x177428e833702b9 0xf041df80b70aae) (w 0x115471c872b0036 0x84600d845908a2 0x4c213fc1d11701 0x176c71341318422))) (q (q (w 0x114422a81311112 0x1472108c01b08b2 0x1a9c0ae8ccb0e76 0xe743bc8e3b0bde) (w 0xcb419a8301050e 0xefc1e186ed0e5e 0x1cbc00d84550782 0xa160b181311112)) (q (w 0x1d3c144c7911109 0xa160988889050a 0xa1614286fd0511 0x32a2144c5db016d) (w 0xa246be8285066e 0x116422a83c1077e 0x4c4444801b08a2 0xa1410889ee850b)))))))) (q (q (q (q (q (q (q (w 0x1564620815c8423 0x1e4c3c68d7d110a 0x27bc10885170a42 0x4c4444872f050a) (w 0x114422a83bf08b2 0x332a098c01b0782 0x26c0d742118cba 0x15f4108888e850b)) (q (w 0x1c9c1df83c30cb2 0x22bc44f83351092 0x22143c188890f1a 0x11540988ca100ee) (w 0x84600d845108b2 0x35f4108861306fd 0x1e3445787270f22 0x1dc44287831112))) (q (q (w 0x114422a81311942 0x22bc19b801b08b2 0x328403b88850f1a 0x116422884550262) (w 0x1bfc14d41318036 0xa845ff42118cd2 0xa862ea8d9c8517 0xdfe02286f714bd)) (q (w 0x297a0c8c7550321 0x2d0c18e438780ee 0x114658e829a8787 0x4842794459886a) (w 0x330c007813088b7 0x12dc225801908fb 0x15f603c80aa8957 0x14ac263864f14d9)))) (q (q (q (w 0x193e1b28be08bcf 0x98239bc65914b9 0x1e445314261996e 0x1b0e3618a608e77) (w 0x1e3e1898ab11ad1 0x28b4558865d148d 0x1c0455a80a709a2 0x1fbe4da878f0ac6)) (q (w 0x298c12e86f91a4d 0x197452385a10472 0x2ad43f7864701de 0x1cc10b82f30f1e) (w 0x7cc67947ef936a 0x1c8c11c8c9712c2 0x9cc53a8a4705e6 0x3f41b28309102a))) (q (q (w 0x16842e3894114c6 0x282c2cf85930b46 0x1c0410b85630fde 0x2a52139c91d136a) (w 0x50c3f7ca2d17b6 0xbcc39182390646 0x26d43808ac3148e 0x2f6c19c48498826)) (q (w 0xbcc579830f01de 0x85c37c88491046 0xce6209891d0e02 0x1fbc39185311121) (w 0x16bc5618941148e 0x26d4380833914c6 0x104c1398a3b123a 0x1fbe11c8b768673))))) (q (q (q (q (w 0x250a424c0771095 0xe4096896b0cba 0x1cf453180a70b5e 0x28b42688a5d0f22) (w 0xce4505878f1092 0x24744da83030e02 0x29e53082731476 0x32a19cc3d5112d)) (q (w 0x1e3e0fc80d5091e 0x9cc53188cb1475 0x29c2a88a2d00ee 0xce458840a794c2) (w 0x8e41f487ec84e7 0xcdc05343398e4a 0x1ec40b640a794c2 0xd02032c065047e))) (q (q (w 0x56c44443418a62 0xcd4530484982b2 0x29e50e86c3014e 0x2222361c0771459) (w 0x4ec7204225844a 0x11fa42ec0fd15c6 0x13c0ae48798072 0x29f421b884901be)) (q (w 0x164c22085c7021e 0x43e2a789990b3e 0x196c30682451369 0x221650586471152) (w 0x17642ea859f0b8d 0x221411289b49113 0x29f2112ca0b0cb6 0x43c2c985c71796)))) (q (q (q (w 0xf5401c84610b3e 0x43e50e80a71bbe 0xd9445482f31bf5 0x25044b58a6313c2) (w 0x266444485a30b42 0x282c48e854b01de 0x28ea277c4ef139e 0xe439984ef1026)) (q (w 0x43c0538a1d062a 0x164c2cf8d28862b 0x278410084ef8c0e 0x151451d88890a32) (w 0x2b8c57988b30be6 0x44c5e58123044a 0x3bc01c83150aa6 0x29c10b8a1d1332))) (q (q (w 0xeca091c10f1416 0x164c28c89e11a52 0x43c6c489991112 0x154c279803d1796) (w 0x2874385812309a2 0xc565dc80a6844b 0x89611283b39476 0x14742c38491170d)) (q (w 0x221639884d113c2 0x1cc431d84970a2d 0x88c03989b4911b 0x1bc44e78c790447) (w 0x2504531885d0392 0x152c10b85a30b42 0x21244b0871908c2 0x13cc3cd8133007a)))))) (q (q (q (q (q (w 0x48c112891d0e16 0x29c268810f1416 0x125c28c4461943a 0x88c4e748498926) (w 0x1ebc5b787e9084e 0x1bc439a88bb1172 0x14644a08a6307c6 0x28ec44485a30b42)) (q (w 0x11844428df9062a 0x13cc1e2803d0f36 0x287438584d11332 0x43c505854b0246) (w 0x43e0538225123a 0xeca091c0731959 0x43e50e810f0a9a 0x3a111ca731995))) (q (q (w 0x2f12112c5ad0b36 0x338a18ac7310806 0x1c3c66643b38a96 0x65e2c6819688c3) (w 0x28b43cdc07716e1 0x1182053c10f014e 0xd745ca410f89aa 0x217632d8e5088c3)) (q (w 0x22262e2823313ed 0x2aa2447c5d50371 0x3162448c6ff0c1a 0xf5c22d48978a8e) (w 0x1b24367806287af 0x193c363881880c7 0x18d2031c54300c6 0x104222dc60d1ad2)))) (q (q (q (w 0x13e6004808309f2 0x147231ac2bd1255 0x115c2db46c982a2 0xfdc007489f889e) (w 0x11a406144418882 0x22ae06f8dde9153 0x29c454d86150a01 0x1ccc45646158286)) (q (w 0x219e43389cc915b 0x1b742cf83d50421 0x248e08d817c9197 0x19124a1c469087d) (w 0x17942664185830a 0x27343938d250eee 0x2f4c4e68969105e 0x12a425344cd939a))) (q (q (w 0x34944e48b450b76 0x20bc48182bd1292 0x26f44b483371882 0x31bc55c8b1b1376) (w 0x129e4e684cd0332 0x7544a2c3371205 0x1a8467044a7894e 0xa5c2ce80c30bd6)) (q (w 0x202425389270b62 0x27342668c6f12d2 0x2d844178d24852f 0x133463789690d0a) (w 0x366214bc297139a 0x25a414b89c1105e 0xa5e4e684cd18de 0x129e1d6848d0c0d))))) (q (q (q (q (w 0x156c3958ae51a65 0x1a8614b8c14899b 0x27345e984cd1375 0x56c0ac86ea899b) (w 0x24096415b93c2 0x7cc5cb89488dd7 0x18d2404c1c71206 0x2f4c4e646358b52)) (q (w 0x1a8443389c09293 0xaf40e98ae690cf 0xb142d488df124e 0x273c11c880910ce) (w 0x13344cd80731392 0x19ac2d089bd1206 0x1cac2ab8ae50e7a 0x1a844e088ad1292))) (q (q (w 0x26f42a089cd052e 0x240c4e684cd0b42 0xa5e35089c1115a 0x270c03b8a3d137d) (w 0x273435089c1052e 0x13366d589c2852f 0xeb430384891151 0x1dd45408755016e)) (q (w 0x1332350c5db0ef6 0x133645689031562 0xa22404c783052d 0xa263728dc30c66) (w 0x181a319c5db0aae 0x129c3bc4867875a 0x184c66b8633199e 0x176c2ab872b0dfe)))) (q (q (q (w 0x155c39586a11b56 0x273c40489c8894f 0x51e0a38e0a8c67 0x18ba350c791052d) (w 0x20263298b8310a6 0x170c37b85251a45 0x22b635089ca9153 0x30a46fc6131375)) (q (w 0xf82061c6890b2e 0x186468d822b0b4e 0x184c37f81e90186 0x183432e8a4f0e4e) (w 0x30e4b48dab0ac6 0x5c415285a70d15 0x1a741b680c30762 0x270c32e860d08b6))) (q (q (w 0x1bfc30989bb1562 0x1da414b875b12d2 0xcd44cd89bf0e4e 0x7ec4e583371206) (w 0x2e52061c8ad1382 0x30c4e4494985f2 0x129e25388588187 0x30e4e582970186)) (q (w 0x129e4e584a7052d 0x2ea409f82370f61 0x27023d8c6c10d9e 0x25c44df46a18d42) (w 0x21a43ea84af094e 0x272c14b8b751776 0x129c4df80c3124e 0x25144dd89bd0a46))))))) (q (q (q (q (q (q (w 0x50c59b44af9396 0x270448182bd03aa 0x1bdc257856d0ae6 0x249c4e58297137a) (w 0x30e25389bf0186 0x272c06185630d41 0x13344df40c39392 0xcd44cd80c3094e)) (q (w 0xb8472240c39396 0x1c9c06188de894f 0x272445689c11396 0x12be0c681c08187) (w 0x18ca266c7290c25 0x992061c9cb0186 0x17631d863d00ba 0x1bb2319cb5d12e1))) (q (q (w 0x37c071851b0b1e 0x221407386ec81c7 0x134407184f30b16 0x38e30687310e16) (w 0x1032073c2870601 0x146228dcce71252 0x19544e4458f9a52 0xf9c2c146a19376)) (q (w 0x2a04537485987da 0x22b63938612910b 0x237e24684891109 0x1cac2a884d10a2d) (w 0xf5437482109207 0x1d32108c5671622 0x337a2eac4570baa 0x1cbc634492798e2)))) (q (q (q (w 0x23f639788fc9253 0x1b2c28b83e30c51 0xb3c3204629898a 0x1cc41fe860d0cbe) (w 0x10da167c6a30d52 0x12f469c46a380f6 0x25362ed896e928b 0x144e289846f086d)) (q (w 0x137a4acc0831a0d 0x1984122496d878e 0x10246b242458c1a 0x261e0908c2492df) (w 0x368440580df077d 0x4437549999206 0x266e3aa8cce8dd7 0x1ebc0858b231691))) (q (q (w 0x21fe43f8ac9110e 0x1d0a169c2d30d51 0xf823a1c60d0cc2 0x242a01bc03708e6) (w 0x13640ae49bb9bee 0x1cbc2ed851717fa 0x15f625c857c937b 0x7941e6839b04e9)) (q (w 0xe6e64f816a84eb 0x270e48680fd1261 0xab418b49bf937e 0xab638682290c32) (w 0xef200dc01b1319 0x222a1dec61d10e2 0xef411681318262 0x135c5a343bd8e1a))))) (q (q (q (q (w 0x222e3c68a0890e3 0xc5a4c6c78d1365 0xe163868229070a 0x28a4450854b13f5) (w 0x1d5c5e048a196fe 0x1c341148d4493ef 0x1a6c0c88014944b 0x5062ed81408323)) (q (w 0x4940984a739062 0x1144864a85822a 0x1144d24a919216 0x8a45d24a9b9346) (w 0x11bc30f4aa98e1a 0x2b0e66283ba9573 0x245652c891514bd 0x2b5e513878d1455))) (q (q (w 0x193a572cb870c2d 0x24ec5138ae7898e 0x26c258cca1714b6 0x2b923f9ca7f0fe6) (w 0x1145144ae58e16 0x36b44484b1b9432 0x19743068b8715ca 0x11e42398d1a95cb)) (q (w 0x44c090845488e7 0x164c2cf82708227 0xfd433d824088f3 0xb1610182c487eb) (w 0x35a33dc0fd1ba1 0x116a06bc6e30eae 0x6c0f4445b8cba 0x2c8e3858d2e963b)))) (q (q (q (w 0xc8a3d4c72f0f51 0x1472120c3210482 0x167c4574b37881a 0x62c0e04b438b26) (w 0x32637e80c88317 0x2cea1bfc6f306fd 0x16845964b3b9042 0x1f3e2d087ce965b)) (q (w 0x28525a2c66116b1 0xa742324a1584f6 0x116e311845a853b 0x15fa232c1631141) (w 0x1c1406e457f8502 0x7c60f88b0281bb 0x342a297c2010a5d 0x135c15048a18932))) (q (q (w 0x135e26c86c88543 0x34da364c5eb11bd 0x17c469048df8e2a 0x10e637984389607) (w 0x2232221c6f90885 0x1cc40ad488d8806 0x7862a081e082b7 0x25b2442c5eb1109)) (q (w 0x1b8c4fb496d8a72 0x12e02583f493ef 0x38ca1fac531131d 0x6c054498f8a86) (w 0x142655285088153 0xb8a091c6530245 0x1c8c4c042e38e2e 0x231637a88c49303)))))) (q (q (q (q (q (w 0x17321afc6f306bd 0x194c19c45cd8de6 0x249e39189268673 0xe6a314c6c10c51) (w 0x1c843f6439b82c6 0x4360868af88fdb 0x192552c54b191d 0x14ac3194065827e)) (q (w 0x133e27d84ce8c67 0x4e227dc1630c69 0x58c65341398a56 0x1d639080748c6b) (w 0x35406682c70175 0x26cc32b8a5a95f3 0x10043f28130968f 0x193c5948b3b07f2))) (q (q (w 0x1145a384c705e6 0xccc01485290cea 0x2d663968b7087f3 0x183432380111996) (w 0x2d7601480451676 0x1ec21e85970895 0x191c1fc8b5d0262 0xbcc3278b290ade)) (q (w 0x19d40228b47098e 0xfe619980290a52 0x2f9436a8bd116e1 0x10fc0b084b70536) (w 0x20c08d83d902fa 0x2ca41fc800b0012 0x18345a382f30c9e 0x13d41998b3b0cea)))) (q (q (q (w 0x191c29484c7008a 0xcac100856f0052 0xfe63248a4482c3 0x2324025c4810095) (w 0xbcc708832312c6 0x273452d86490286 0x131c02280290e2e 0x2d7643688230a52)) (q (w 0x258c46486270095 0x50c1798e110646 0x21b45ae878d1392 0x131c01487171046) (w 0x4144e646278a52 0x76c5194b5d9236 0x76e1948161008a 0xca40ed86270181))) (q (q (w 0x5842098045049a 0x232412b804a83b7 0x1f34436867712c6 0x50c29484c70052) (w 0x4e419183210712 0xdfc38b810505e6 0x50c29484c70e66 0x11467a8b468097)) (q (w 0x3ac37642578052 0x1a741278b6b06ae 0x2dc41d8872d00ba 0x6c26e84f5071a) (w 0x2cec30682ad03f6 0x2ca41bc82f10c8e 0x1c340778ac908c6 0x1145a3804b0cea))))) (q (q (q (q (w 0xefa02ec0291042 0x352c41984010fca 0x8c45b8801b0826 0x50c02e831d055b) (w 0x195c56484631652 0x2cec306864304ae 0x2b2c02586750c8e 0x20840228b4702c2)) (q (w 0x1760ed80290826 0xedc39680411995 0x23241f1848116e2 0x11441487a712c6) (w 0x20843238529098e 0xa40a18b3b0c1a 0xc8a1c4c0f50206 0x1c5c1c4805d055a))) (q (q (w 0x2b242318b290286 0x19d432182570cae 0x20840228b470096 0x2b2c3238b3b0c1a) (w 0xa420981db02c2 0x1ccc1bf8ac909c6 0x6d2025c529098e 0x2bb41db8a690206)) (q (w 0x1542c8831d0082 0x1a7411882491c8e 0x2dc43c68bb31066 0x258c46483e30902) (w 0x12c41187cd10da 0x191c29484c70286 0x1145a388210826 0x2cec30681611596)))) (q (q (q (w 0x296a025c02903b6 0x4e4191405d87f2 0x195452d416185e6 0x1b5410441db9412) (w 0x95e30d86170442 0x95c34480d70411 0x191c396860d0036 0x12c39987f3120a)) (q (w 0x1a8206bc46f0052 0x21b468842098652 0xca44ad82b71466 0x256a12bc78d0666) (w 0x95a156c94f0caa 0x1fcc06b85bb0bc6 0x11402581db0e66 0xc9431e40d78052))) (q (q (w 0x82212bc72d0ef6 0x1de41c682099512 0x95c34d8cc30eaa 0x21cc415878d12ce) (w 0x1fcc323814b1a22 0x2414396860d0e66 0xa4022804b03b6 0x1d542ba425781ae)) (q (w 0x1e341d18bd10ef6 0x1cb412b82ad0bc6 0x11402581db120a 0x137a12bc0d70052) (w 0x8c418e88231592 0x2a4c1f184170c82 0x191c29484c706fe 0x1ccc482872d0c1a))))))))) (q (q (q (q (q (q (q (q (w 0x1140ed878d140a 0x20ac10442b78052 0x301c1c682b710e6 0x1d545e88779055a) (w 0x16ec482872d0fe6 0x76c3c6873304ae 0x82601480450096 0xab460383c31525)) (q (w 0xe341d183e30462 0x1a6c3bd8bb30c7a 0x183432382091986 0x16ec06b89050e5a) (w 0x76c3c68a0504ae 0xa60258029008a 0xa6014804516e1 0x1d642ee89d302b5))) (q (q (w 0xc3206bc5790aaa 0x2a620adc2f30df2 0x2292104c6f906ca 0xc8212bc15102ae) (w 0x2b4a156c33f067a 0xade398860d0cbe 0xc96379853f0e69 0x367219fc09d0af9)) (q (w 0x2e8a1bfc72f0bb6 0x41437b852b098e 0xf8c57489fe8713 0xc8c4b182310472) (w 0x1c942638a7514e2 0x1124295814305e6 0x1bdc29584c7020a 0x5aa1e1c0451412)))) (q (q (q (w 0x2f721fcc0690206 0x1dc4d9441788d2 0x118e628881c8893 0x30445228239176d) (w 0x137e2ab8dab14b6 0x181a294c3351365 0x1b2443345758d92 0x113c22b85b88afb)) (q (w 0x189e39586128b23 0x181a321c6131411 0x9bc61d467588d2 0x1a866d58a448cef) (w 0x2f9a40bc81703c1 0xc9a410c4c7155e 0x133c4b148339836 0x346a433ca710c2a))) (q (q (w 0x362436c46f08ea 0x20c49148c98b3e 0x2edc3d6831c9247 0x1d6420b858e8f5b) (w 0x257c54e85dd0b1f 0x17d4099813b111e 0xb142ea88c89467 0x1f4c0f084df1436)) (q (w 0xc8c41388290ff6 0xcb44e682f31466 0x2ac4515872b0aae 0x188c19b891b0826) (w 0x137e29482390e46 0x175626f86271411 0x190a464c32d052d 0xbcc464464389be))))) (q (q (q (q (w 0x14a411c87230646 0x286c5ae81389467 0x1a3c32688cb0eda 0x28ac26f8a090472) (w 0x190c3938a630baa 0xcdc48d832d1466 0x1d622eaca5b0a52 0x257c395888f01f6)) (q (w 0x4cc0a1813b1456 0x137c504856d0baa 0x291207dc3371236 0x1a82266c0fb099a) (w 0x183443344df81f6 0x78409c87cb0cba 0x1ca417981050df6 0x23242eac4c70286))) (q (q (w 0x155c2b18a2b1436 0x133450484df0a46 0x246c29480fb148a 0x15b44a240fb866e) (w 0x137e6628a38899b 0x190e07d802914bd 0x1fac26fca5f09be 0x1a241e88d1a8d43)) (q (w 0x26545b5875501b2 0x20545c2476d949e 0x85c19689cd0c2a 0xc6c1e8891b1122) (w 0x1a842dd85e901b2 0x293c37f87270a4a 0x1a74504876d0c1a 0x137c3218a391a32)))) (q (q (q (w 0x50c11c81608637 0x298a0b0c6fb0e42 0xcdc26f46a18f16 0x219e00488048edb) (w 0x18340d38ccb089e 0x5ac1288b84834f 0x234c43987d50f5e 0x2d740a188819102)) (q (w 0x131c2e1876d1236 0x26cc3218a390a4a 0x25164e682f30e4a 0x131c0a181051101) (w 0x246a440c2f30e4a 0x14944408a33866e 0x137c4d986431472 0x63401b81ae94d3))) (q (q (w 0x11740f180d90536 0x326c085844d127e 0xc2c187835901de 0x1bec26e89f114a2) (w 0x25b40a38504831b 0x29d45388afd099e 0x14942638815103a 0x102c66541478e4a)) (q (w 0x11c41f0800903c7 0x63410b88910c32 0x534086891b028e 0x183418d84130baa) (w 0x294437f8a4f0cba 0x131c26e84f513e2 0xbcc37d89b30a4a 0x16f42e084df0e52)))))) (q (q (q (q (q (w 0x190c51c85c512be 0x29144a28a6314d2 0x2d740b04147939a 0x26cc0a3876d1236) (w 0x51e26f832d139a 0x1de20a6c46f1a35 0x22f20c6c7550bd2 0x137a18dc105027a)) (q (w 0x298a0a3c147066a 0x63c0d7444d9736 0x362063c0c7079a 0x70c06985e908da) (w 0x32e1d18b350196 0x138c26484cb0b05 0x1e3406140d989c2 0x29c45b383208187))) (q (q (w 0x20ca0c7c72514ea 0x30c4e4446d8db2 0x2d4a14bc2970187 0x3a437644df8cd2) (w 0x196c64240e981d6 0x2f4c06189cc81d7 0x149601b82b08a0b 0x1b2c1918cbf0c59)) (q (w 0x272a2dec6cf098a 0x87e4e08297043e 0x33a22e0c2af17f5 0x1ac21545d587c6) (w 0x17a609f88748857 0x190e03781cf18f1 0x23f2376c4571335 0x87c28285db12d2)))) (q (q (q (w 0x30c4e689cf0e9e 0xa5c4e589c90f0e 0x87e24a8e5a8187 0x2b5a14bcbad1459) (w 0x230c50f85058b42 0x1e4c513476d99a2 0x336a419c505143e 0x169443ac595053e)) (q (w 0x1e1c5158a2d117b 0x20cc5338a270f1a 0x28323b6c5230eda 0x117c40045058a0a) (w 0xb5c1f986b5108e 0x288c3bd83b10d1a 0x31744a943f393b2 0x30ca22fc38d0746))) (q (q (w 0x117c3bb83f30da6 0x138c36786cb0992 0x2b2458288a309c2 0x22cc45888b71056) (w 0x192407f87351176 0x16a41b78a211262 0x11ec2ef88631062 0x1bcc209871912f6)) (q (w 0x32821f9c5a1141a 0x15bc48683f30b2a 0x16942d08a2710ea 0x169466d43f3943e) (w 0x2cb426e859508bf 0x181c41788568da7 0x1b4c2ef85a10af6 0x20ba369c73312f6))))) (q (q (q (q (w 0x42c06c480192f6 0x1a341958d2b0186 0x11ec2ef88010ef6 0x16a42d289311942) (w 0x2b245828a230b2a 0x1bcc19288b31162 0x27ec32a86d30e32 0x1e1c516876d07e6)) (q (w 0x1e4c50f878d1456 0x1e4c50f8505144e 0x175c15f43f3944e 0x117c4bd8a210e5a) (w 0xfcc51085a11062 0x1e1c50f8a2b145a 0xafe51387930f1a 0x42c1f9c3650ce1))) (q (q (w 0xe8c716895288bf 0xb0c0614505871a 0x38b469688de8ce3 0x1db668085f28da7) (w 0x288439685ff103d 0x150c07f8d570c92 0x71c2d08a0d0de6 0x28b43c98a1f057e)) (q (w 0x1c6409d882f0f0e 0x7cc486893112a6 0x287c5808a2d03f6 0x25ec51387930f0e) (w 0x150c65d42bf857e 0xca406148018de2 0x211e15f8ad69067 0x215e2ca85a51941)))) (q (q (q (w 0x56a1bdc37b0185 0xb0c1b680c3137e 0xb0e1ac816312f6 0x1cd243ac1191921) (w 0x1f4c53a88b9191a 0xec245bc7190f96 0x1de21bbc37705d6 0x251639688c38eaa)) (q (w 0x25a60eb85f10381 0x25b637d81391c21 0xf34175828d0315 0x266e03b89fa8317) (w 0x25ba4dfc5eb186d 0xbec4a449c182ae 0x28ac0a38a1a9293 0x272e19680c29393))) (q (q (w 0x82450b85a101f5 0xc8c4118af302c2 0x50c17980fd0472 0x285c2958b18939b) (w 0x27345208aa300ee 0x24ec27a891705e6 0x26bc19b89cb139b 0x1c7638e8a05066a)) (q (w 0x33cc2d385971985 0xbcc295862512b6 0x18942d18a168c4b 0xcdc48b89cb0e3a) (w 0x330a312ca050ada 0x165c38ec96719e2 0x1c944e649cf8b4e 0x189452e89cf139b))))))) (q (q (q (q (q (q (w 0x26bc2b689cb066e 0x289a312ca05066a 0x189650286250c4e 0x137a313c5e50dd9) (w 0x21e422c4a698e56 0x285c1ea8b111642 0x170c3e38dff07c6 0x1b7436f872714ba)) (q (w 0x1e9c37f866909be 0xc0c11c83231052 0x50c39282f3135e 0x11646d58a4088b3) (w 0xcd448b8a69144e 0x22a4444832288b3 0x22047088a6d0886 0x26bc17987250286))) (q (q (w 0x21a441587af066a 0x1140a384c709c6 0x289c50b86fb020a 0x1164291855b0ace) (w 0x189451a89171492 0x11664e58337140a 0x233a2e1c87f0bf1 0xc8c2818027036a)) (q (w 0x1c9470883631152 0x131c179815b0286 0x21a43d787d51056 0x4145ab885f14e2) (w 0x17bc3f540278df6 0x824587867a8c4b 0x21e60e781668f4f 0xd2243fc389136d)))) (q (q (q (w 0x2e043f187cd0d9e 0x2e244ad4349820a 0x26bc0fd89cc8fc7 0x1dc52d4889866a) (w 0x13f43e68af30412 0x22a648b80c305e6 0x285c6188aa31481 0x17141fa831b0f96)) (q (w 0x5240fc895b11e2 0x28d429888a91276 0x26bc0e387251112 0x245c19680c3066a) (w 0x52622c8a05066e 0x289c0fcc55b14d1 0x8320a4ca050292 0x16845b8431b82c6))) (q (q (w 0x150c51a8a1708b3 0x32cc66945c58a92 0x7cc3f148898b2a 0x168450b8889038e) (w 0x1e2451a8077144e 0x296452e85c516e2 0x23f22e2c149140a 0x1f8e3a7801b0bb6)) (q (w 0x24a456c84751985 0x74424383590e0a 0x189c00d87e3146a 0x31044ad813b0e5e) (w 0x285a454c077144e 0x15242a18a350b42 0x330a454cd311152 0x1344313859f1892))))) (q (q (q (q (w 0x289c51a8a170e5e 0x148c29b85490a86 0x189c2cf8440919f 0x1cbc00d8a350bfa) (w 0x273a4dbccc509a2 0x2b424e6c55503f6 0x333c1e286d50dc6 0x131457e8c7709c2)) (q (w 0x18c327881d0d02 0x176c4e6893b0fd2 0x285c0828cc5146a 0x296c179872f136e) (w 0x23c2031c8cf1152 0x16ec4dbc607097a 0x121c3da81c703a6 0x1fa41b288151182))) (q (q (w 0x50c179871901fa 0x1ed42d1893a8f6b 0x28d40258a170ac2 0x233c0318a27198a) (w 0xc6c2e288a914b6 0x52452c8a051482 0x17162f28cc280c7 0x179466186d71939)) (q (w 0x8c440f87770c82 0x29d462e8c97071a 0x5a46ab87cb0c8e 0xff44ad813b03a2) (w 0x2fe45138c411a62 0x6c2a48cc500ee 0x296437a8719140a 0x18c39682f30292)))) (q (q (q (w 0x20c40a08a268a93 0xada0a0c62300ee 0x176c2aa89bd1a12 0x58c00d83fd01ae) (w 0x71c0e989b68daf 0x1fa440e87d31a6a 0x1ed62b085a31276 0x285c3da859f12cd)) (q (w 0x289c0a185370052 0x28d40a08a5b0dae 0x28140a48a590a92 0x1e0452d414180c6) (w 0x176466185a50a93 0x285c0258a270af2 0x285a36bca5d08b2 0x15542b08a270096))) (q (q (w 0x71c22586068f6b 0x256c26c8b8902ba 0x35c2bc85190a2e 0x12c513873107fa) (w 0x1b5c22c8a170a86 0x29743da81630036 0xab415d82788daf 0x174a13cc3230642)) (q (w 0x18c0a08a5d0dae 0x18e0a48a59140a 0x5060a48cc514b1 0xc441fe86a30261) (w 0x1ec09842ad8aba 0x171215dc92302fa 0x16ac2688c6b1892 0x212444245c58e5e)))))) (q (q (q (q (q (w 0x6c66184410ba7 0x1cbc2f281b88d47 0x1b5e00d882e8373 0x1fa60a481411026) (w 0x138411f80250769 0x1f7457e8631034a 0x207436584cb160a 0x7341868d3f102a)) (q (w 0x2b6449d83590216 0x1a3438286850b62 0xff452087e91756 0xbcc37a871907c6) (w 0x14ec620895b0e5e 0x1a8c22e85c5142e 0x245c2ae88130372 0x50403b8a2700c6))) (q (q (w 0x96502814914b2 0x256423485130a31 0x1a8c012851d09ae 0x245c2ae801b0372) (w 0x281403188130e5e 0x5240a08077144e 0xf4c2348436804b 0x8fc4948cc2847f)) (q (w 0x289c2ae801b19ce 0x333a041c08300ee 0x20c1fe83f70a2a 0x940ab81510262) (w 0x289c409872f0e9e 0x28140a4814100ee 0x330a012c063122e 0x14bc39784b70c4e)))) (q (q (q (w 0xff41fb8b71146a 0x1c72041ca35028a 0x285c3cd859f0b26 0x20c0a0ca270096) (w 0x20e51a856f0402 0x289c0a28ce716e1 0x15bc2c98a170096 0x12dc38e423f922e)) (q (w 0x289c0a28b710a5e 0x8fc2b782010096 0xf4e51a89170106 0x144e51a859f0e39) (w 0x144c52e85a10a91 0x20c11f83d3142e 0x9451a82010ade 0x52452c8063122e))) (q (q (w 0xcac0614025940a 0x134c2898b7080c7 0x285c03b85f5152e 0x328c09840838052) (w 0x30c0148a170106 0x52452c8a05004a 0x8fe6598cc28107 0x1734194c3291675)) (q (w 0x278c099895b0392 0x163449d836b01da 0xbfc48b85790b2e 0x285c38c823f09b2) (w 0xe5c40040ed9946 0x24ec195ca5d0392 0x296c30385a70bb6 0xcaa1e9c4b7122e))))) (q (q (q (q (w 0x2a1406f893b181a 0x222452d83d301da 0x245c6518a1709b2 0x5646068b7081db) (w 0x222426c80ed12b6 0x35c31385b881db 0x1e0452e872f082e 0x8fa06bca5b0036)) (q (w 0xc421b423f8b2e 0x1b842588317190e 0x6c2208cc3064e 0x2a142d385970262) (w 0x22242ee80d706f2 0x35e0768131198e 0x29f400781b91671 0x35c4ad815d07a6))) (q (q (w 0x3b40988cc7142e 0x20c513888914b6 0x281401280630186 0x8fa041c14914b2) (w 0x22242d18a1707a6 0x13141bf8a5c81af 0xdac4008ba1072e 0x72409d86f10a86)) (q (w 0x2dc2076c9171276 0x3b450b84d106fe 0x203452d895b01ae 0x20c0a080631112) (w 0x52452c8a05004a 0x35e1d687788107 0x1e0452e859f12ce 0x1344513807714b6)))) (q (q (q (w 0x10d20a0c6df0dca 0xb8c098864707f6 0x2c44077811909e2 0x330c3788c49144e) (w 0x1684302859314b6 0x7cc4ad81fb1276 0x50422c859f152e 0x50603189170186)) (q (w 0x2dc44de83fd0651 0x289c4ad875b01da 0xe5c61d40ed8096 0x8fc5398a5c847f) (w 0x3b452d83290c46 0x12c1b58a270b9a 0x50450b86f30a86 0x7ec0f9895b0276))) (q (q (w 0x30c38c8083038e 0x28140128063122e 0x29643da814914b2 0x28d2025ca050292) (w 0x289c03b804b198a 0x330a041c14914b2 0x11d449488fd0b0e 0x3314409874f1902)) (q (w 0x28d40418a590036 0x9406181490096 0x6fc24c81ba804b 0x176457d85b88097) (w 0x246c2a18a1a8107 0x115c1fb808281db 0x1c545104083889e 0xa449741418e2e)))))))) (q (q (q (q (q (q (w 0x1dc15f423f9262 0xb8e0178454857f 0x1a2a194c077143d 0x1bfc448861907b6) (w 0xcae117865d0c1a 0xf4e204822312dd 0x310a1edc30110e1 0x1a2c1f08619045a)) (q (w 0x91c205844f0536 0x2ec431e863b04fa 0x2ccc27042478c1a 0xf8422786a88817) (w 0x1e7c621803d04fa 0x1a2c621403d8dfe 0x12664208a3a88b3 0x2512289c0fb1471))) (q (q (w 0x3c40245158bae 0x15262c484228a77 0x162634d84031109 0x163649780451261) (w 0x28244af81d1112d 0x17363c5873a8b8b 0x2aea0cbc197035d 0x1bf439989fd0ab6)) (q (w 0x266c50441af9472 0x11401381468c0b 0xbec1db4631923a 0xfe44b18481099e) (w 0x1f5453886150cfe 0x4e4272886910be 0x51c37b84c70c46 0xede0a1852b008a)))) (q (q (q (w 0x85c240c3c51121 0x51c37b8632899f 0x23da31ec105008a 0x5ac0e3806d0632) (w 0x282c1c4887f0ada 0x220451d85bb0c7a 0x14ac0a181050c62 0x28b40228147123a)) (q (w 0xcd44da832d0186 0x219c57f4319866e 0xf8c20584268713 0x11c440280091996) (w 0x85c4488619078a 0x4142a08073170a 0x93450584dd0e52 0x197430686ff0eb6))) (q (q (w 0x24742af8daa8c63 0x1cdc318467f8632 0x1ad2318ca0b0cfe 0x33c60188f7095a) (w 0x11ac448822f0062 0x310c239868108e2 0x9f416482d508b2 0x29740d38b630cb2)) (q (w 0x1a34318881b1146 0x1bfc306865d08b6 0x282c26e87290eb6 0xf6a018c24d0606) (w 0xd9c2e383db8016 0xa1c34f8c430d0a 0xda2239c60d04fa 0x2d8c3548ccb089e))))) (q (q (q (q (w 0x116c23983698c1a 0xc6426e87290cba 0x9340188a630dfa 0xcd44da40318606) (w 0x137a018c9cb0062 0x1ca418c80310ab6 0xc45bd8a1c8063 0x28ec03b85cc8633)) (q (w 0x287218cca5d0632 0xc6451680310ffa 0xc6629a89708063 0x3844191899d0619) (w 0x50c3928829103a 0x10f2239c6f905e6 0x119e21d863f08ce 0x24320e2c0e90389))) (q (q (w 0x1e14018463180ee 0x165c2d3853a8c7f 0x21c41a78d248a77 0x53233fc6fd0bca) (w 0x1ccc477414d8d0a 0x1c760ab81308d47 0x36ac2af8557121d 0x113c29d88f88abf)) (q (w 0x2417988050c9e 0x91c1968aff0186 0x131c37f860d0cba 0x148c2b8856d121a) (w 0x1a8c26e875b0e52 0x14ee4ed855f1b56 0x276c19b8ab51215 0x1ca429d855f8cba)))) (q (q (q (w 0x137451e8a908a77 0x144c19b890f0abe 0xc7229dc7290a76 0x157e00183211292) (w 0x6122b8c69b1aa5 0x27820c2c69b0912 0xd8c230471d8e3a 0x2782185c30b0006)) (q (w 0x522230c71d02a2 0x1e4448d471d8f22 0x1cee3c8853a8e6f 0x6460c8845315c9) (w 0x245a3c0c2810602 0x1dc39dc91b0e76 0x17b4481479b866e 0x4cc6bd47b58806))) (q (q (w 0x293c34f83688fd3 0x18621b4c65d0e52 0x238c10b8259156e 0x1ebc42888a3061e) (w 0x12a4270886910ca 0x60a12cc6fb0cb2 0xb3443888fd01ce 0x1d8c66585b51072)) (q (w 0x346c00580090d0a 0xaf412c83c508fe 0x30c17983691b1a 0x2a5419685230ad6) (w 0x24042fa87291b56 0x243420988ff0d46 0x183437f89170f36 0xcdc68c868d0cba)))))) (q (q (q (q (q (w 0x39e19b873b0a76 0x1dc58a855b1219 0x39c48486630dfa 0x39c0a48737066e) (w 0x5c2073c53b066e 0x18e44484171854a 0xa965f78c0a84b3 0x2be05783a70381)) (q (w 0x2bc3a582990509 0xca057c1150312 0xfe42af411593a6 0x1aa416a80d0850b) (w 0x50c66c429993ea 0x12c42258844859b 0x2fbc21d43a7896e 0x3c4ef447f8802))) (q (q (w 0x11a403c84c2801f 0x119a25bc4350876 0x11f2233c04f00b2 0x1f942cb847d802a) (w 0x6423e44c38b4e 0x18341c4824688fb 0x340c1118518848f 0x14f42a389f88713)) (q (w 0x197430682588a77 0x1a6c2f58b2e84b3 0x3e00a800e8c73 0x1a8e502855b144d) (w 0x1cee4e4855b1411 0x1e6e2b3855113f5 0x1e6c4fc855b1419 0x1cec2b38a088fcb)))) (q (q (q (w 0x161c1f5847c8e77 0x6c5fc88fd1003 0x30ec4a9480d8e9e 0x16343f5838d03aa) (w 0x11f42ce8587128a 0x1a6c4068bf907d6 0x4143cd85231a32 0x39c03b87e50df6)) (q (w 0xc43a7801b1396 0x18142b68a1e8f37 0x6ba302c0770eb6 0x188c3cd86050aae) (w 0x27f424181af8eb6 0xd9a3cdc5570ab6 0x1e2c351436787b6 0x254c1c6805087b7))) (q (q (w 0xbcc5ec8b410646 0xf6c0d740518e3e 0x6be3cd860500ee 0x12542498e1500a1) (w 0x18341978d1a80a3 0x98c1b4432f8cba 0x29d40288ae90c76 0x1ca410b8b85102a)) (q (w 0x1dc506865d0c1a 0x14607389cb0606 0xc041a7804b12a5 0x57c415842317b2) (w 0x2c004886909b6 0x22441e283e109c2 0xcbc3b180e900a2 0x215c2fd88310062))))) (q (q (q (w 0x4142ca85a50c06 0x1bf43948a0d0aee 0x58c4e5830300ee 0x6bc209852301ce) (w 0x53c124404b8c1a 0x124c34f8ae904c6 0x346c4488ca10d0e 0x346427685990b56)) (q (w 0x1dc0258563143e 0x78a025c9cb0606 0x1463068009168a 0x11f2074cac901b1) (w 0x98e2ce814f8b62 0xcd40a6836708f9 0x1bf44e583030e52 0x12c2a881af0826))) (q (w 0x11f20a6c65d0c1a 0x2ec434286a90cfe 0x272c18187291886 0xa0432e860d0dfa) (w 0x12c0a68335050e 0x29b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(3,1805979735667294212),(7,981900731069595794),(10,119860593524871),(12,119860593524883),(13,163),(15,10920940892388331790341),(18,917576),(19,37782510927672063031681049),(20,123703179010133),(22,515044718053547161499015979150),(24,139654688727166),(25,8560262142083443769477),(26,7674566192526900969608),(27,116561655931021),(29,73753035303672658330419349),(30,345768261861122557482661083801466269139109),(34,16979255381),(36,9298258018465977278660),(37,1139547610426319062),(40,609136625549304393228386631813),(46,1135033558257049705),(49,1253428),(50,292184982358160568813059514375),(58,3992298951315386838975489700960858755685351440),(59,2072663),(62,74960817064825511073480744),(65,76171403447234030657413276),(73,76776124611458376775385220),(75,59243416400319521383055493),(82,389300641935207681905832873525591345864708),(83,139649050722388),(84,9408839371277886283926),(85,62870046294216368882516103),(87,5172564149018489470253818430251153),(91,9187491980683735875782),(95,123153691910240),(96,138548666638360),(97,1474612),(99,3813531285227820423961981387677833),(100,139104664338552),(101,42374253968667570397734361793106608252),(107,1148555360443547809),(108,6896306499370463381959342223949830),(109,102762974708232078596694035),(110,1139538264241840329),(113,571994494808431418821982707844),(114,140195182403647),(115,16711999512),(116,8458052038851642004603280572973062),(117,812125239024240087946303447065),(118,9298113859841822761049),(120,1008864047334498345),(123,124824616379946375282081811),(125,138555177050236),(134,2352977417163207257737134935973893),(135,972894630655205523),(136,8264848494286016135264),(137,7859245309593845407878),(138,70125999554385140944257157),(145,10920936402532599889945),(152,9798992004),(154,1035947774888738918),(156,11474397279238576349204),(160,126458199482487),(162,139103322169497),(163,138546787311701),(164,16711024712),(166,1139547610426319054),(167,139102852333725),(169,1117016416471720056),(173,1387177408733814804),(176,31133049971380634846961684),(184,73753035303655064600944808),(185,139654621560952),(191,3579051193653321211912),(192,1144040757578834022),(193,76775866388575340004229286),(194,77078097838970448727629990),(195,1270082716897075218),(197,549698878387692532640177594510),(198,1148553159608090783),(199,15237406969484752175126),(200,190836401132477461902091289259966555978208987222958212),(203,465521675725584822268471689356),(206,88521356574736),(208,88517128732700),(211,42208100642531451549375994778061684904),(213,1035950524204638342),(215,1139547610426318920),(218,84628312650749450949697556),(219,9076870067985173766183),(220,1148538315999994006),(222,68010268423848631332905102),(226,2787928028211416341860434942110180330335027342),(235,1148522919883980959),(237,1135017065582633065),(238,1139534414608662568),(240,84627943648308485461057558),(241,4990047236500344315688311944708230),(244,140200551743650),(246,8486204919017993052181),(248,8301967182756440096913),(252,16711868617),(258,42208100642531451327920472706434441371),(259,1391677159399276566),(260,11363757328498918924313),(261,36573843362474464247193631),(262,136350717378613),(264,9298280526568509481108),(266,299617156656059776273454719001),(270,93098061391700600899706884),(271,126457260597391),(273,74357498236005667501834391),(274,117111814070405),(279,810742502202318980),(282,68010047279112320812572822),(287,8301998720048258031644),(288,767611684758568441729719123974),(289,9408979025202230313134),(290,127008022798471),(291,41875671944172213699557085001547317416),(292,95668787273862),(293,126455515512999),(295,102266259734690),(297,15827828880634030923796),(298,851279296895164548),(299,8265109703064537825376),(300,1121530463137669284),(304,2109588490735310581555671108599816),(305,16980230301),(306,11879637126),(308,117277168079803543099482116),(310,8597119579990615269518),(311,154489235947542),(312,981897982156013608),(313,574469468081893935421320233092),(314,53500944979185885357678734),(315,108203214782563847118569513),(316,6287854021928983268854077503799318),(317,1008916275814670423),(319,84628386424209449347653654),(321,1148554810553540809),(322,421996660355402969868866014368298032111638),(324,42374233867021091497122782124558704840),(325,1099002567047127213),(326,105014904504479),(329,8264952076524132671509),(331,139652338819158),(332,76775608026058168688844940),(333,9298258019017209512132),(334,1207024624592855044),(335,9408852906269178667168),(336,9076811514592278274183),(337,9187451443338951557268),(338,609136625549358438073316745351),(339,933483862479563846361383772185),(342,69823399119555766512722052),(346,9408839372927153725590),(347,127008023060646),(348,13209264929842041069615),(349,534850851397385166723711402130),(350,810733705034899477),(351,16980295801),(352,140202632265839),(353,93095184168065989614419993),(354,1013428677844263057),(357,105014636109975),(358,117658347577367),(359,1144045711421718729),(360,549707643026093256057979797638),(361,139654017433791),(364,84628054391823321830498329),(366,1139534414205222940),(369,7637681711578803675270),(378,11363716799951167463444),(379,35062058781549237331288084),(384,102266662445202),(386,139095402348572),(387,36573843357952170841579545),(388,1387141674136010772),(389,419248647587052299629425877107650215428100),(392,1040449724912705683),(393,136905774579798),(394,8523409190731657134287),(396,10330568534579856220180),(397,136350716567577),(398,170428463366166),(402,13872496543862660702281),(403,1103503968993730758),(404,139103255052384),(405,623997043955457796957317431428),(412,31133086873886977241194518),(413,136349642825769),(415,61964864567030738534408327),(416,10330613578271906013204),(417,9408965512753544028359),(419,77078245480481431196590214),(420,2535588431865160322075044725596182),(421,86871619854359),(422,981888634763567250),(424,981889732597473426),(426,9076897086833086128283),(431,299617156656046248980019052552),(436,5132066196105277809248635220033704),(437,702645112270397461),(438,103915527094429),(439,139100905914530),(442,77078097798411661318832287),(443,855783446613852305),(445,16980090932),(447,9408852906269715611783),(450,1139510223473844372),(451,136347764326487),(452,609136625549340423675277000872),(458,11437553347727341248553),(460,31435871735624143372361753),(461,693306874489548260895185092628),(466,3837386686477556195335),(467,68010121084113462272213138),(473,113643491687322915667615769),(474,2804229396311381688324),(475,334876401347877404246840531340951992606740),(476,32039670540121858879045636),(477,138553498476640),(478,70126036425336046155350150),(479,896305396087570564),(480,950348591616016516),(481,616554589065216422738263351321),(485,1013429776952729733),(486,102266460979345),(487,1459212463857246212),(489,4990047236500344324700459672862855),(491,73752444949314405024342149),(496,954875284611965060),(498,1148544363716395151),(501,1148557009912176828),(504,1004398385019617423),(505,11363757365882515595284),(506,10330613578272711319569),(508,84628054382809525103280133),(515,609136323133350497794323972231),(517,1481732661621325844),(518,1035941177416278150),(519,1035945575462789254),(520,1035945575865442438),(523,8302007728900068868255),(524,1148541615004549255),(525,5172564146903238229817440710402198),(533,812120101089506725772176596997),(540,13872496543862660702233),(544,8043748802220925706402),(545,11363757328498919055401),(546,9298172442926566572048),(547,89464347903039054343880711),(548,92367298945064),(549,1013429776953188487),(550,139654889177185),(552,9298258019017209553092),(554,932334193106534532),(556,623995532835135326808100405416),(557,136905171460222),(559,11363757365884663275549),(560,69823657410009289765101700),(561,11400231966485950660616),(562,1117010368754556953),(563,574474001738252496559116836999),(566,609140554521360683072675758280),(569,8681183309035657821821792917069844),(572,1013427027972522024),(574,14631420108),(575,609136625549358438072846942343),(576,136904701149253),(577,109959686398024),(578,981897982156251301),(579,299608088088941545586692374548),(588,139654889996384),(594,123314603042287727034376258),(595,89464680084040121072164881),(597,1013429776953229513),(599,67103463518288104782012558),(603,574471886044236158666949558407),(607,73753035303679256004509896),(609,15101182109),(614,9408960997607634886801),(615,136904700370981),(619,9076770979995400216723),(623,136905708208329),(624,1531272257522401300),(628,1842030525603495980),(631,569520428339955512702639071392),(636,4381530375597318538182288185958533),(637,5132006757146459930840998793650184),(638,84628054391823321897607193),(639,140204712763580),(640,12617996333166656798742),(642,767599901274002910754480922649),(643,232759326963731751916120752148),(644,631425893743940267971311108120),(649,138555176222816),(650,1148544913673773246),(652,999917878962077846),(653,5172623584951930333818784113606856),(655,9408812373322373521543),(658,584371778990724007074964283556),(660,138555176222760),(663,1148541614467711129),(669,954873078675611673),(676,1126036811544223922),(687,767558491579603392993440219140),(693,1121515609998917656),(696,1148544913673674942),(698,77077323035183658147897504),(700,1040455223679312073),(702,77077323035183658147897535),(703,779206857906569349),(704,136904633532440),(705,262470492295739760873408970758),(706,628950012817080541043446350025),(708,1148544913069760719),(710,1139528367697264668),(711,38219868970688424841669504184144355478),(712,138552693874844),(729,343040685466027991641699281211697637982344),(734,59489240967485719974303930397663846438),(735,119688342092277903713206338),(736,130302598029444),(737,19275773565372161259126152270037909533),(738,5679698671254388260722213331869718),(739,1144034165945630846),(740,684608721716158485),(741,86869942411294),(742,139654889087073),(744,1950163647850782745),(745,9408812373322776494230),(746,9408852905719623761991),(755,3210116313280722411545),(756,10330573038178409807879),(761,1693419987324829749),(766,9408852905719624179910),(773,27381252195),(777,136905708282057),(778,8377244302933689243461209834577945),(781,129757942939812),(784,711652314142883973),(786,1148555360644817055),(787,1148553160346525911),(788,7261711771709979369254528056352851),(792,139102583455768),(793,35062058885139174781034516),(794,272253810245628854086970060648013405298708),(795,2941225),(796,9408979023553030185167),(798,3210116314929519992857),(799,1144051210052935777),(801,20106967047813607907254048487318405137),(807,37782178872765186451062813),(818,42374193294771825848162468000550895775),(824,103915527094324),(826,1013431976446238880),(827,5699575001764994823265801988128788),(828,108203399286036679835312166),(829,84628054238687739957616648),(830,1017930627264356516),(833,10921017483819036778504),(837,138554371571884),(843,9150287705672744869909),(844,9371648634557662142485),(848,1144052852139630689),(850,139654017630382),(851,131407076245678),(853,114852565098911132782813244),(859,16913375373),(865,139654957023358),(868,1148536666665394383),(872,130568490055422470280331314),(873,299616552156256480810642956313),(875,17114833087),(880,999917878962077875),(885,810733705035423879),(886,1148553160346550491),(887,5829873772402676318229),(897,534855084371945943980223701127),(899,1035942826683719814),(904,5152358504997413048686683689771154),(910,136897587060808),(923,1134990676565172248),(924,15385435801578570661908),(925,1135044009858662472),(927,9408956494009014149240),(929,139103724478633),(930,76473708689079342333599765),(931,99136086568917154631327761),(933,77075699505508196780597405),(934,75264118773201901591314632),(936,7379400274594278998037),(940,1013428677844271263),(942,1013396785898700828),(949,113643491687314119574593577),(950,36574359943366671908380710),(951,1396172513494868009),(955,1148557009710866622),(957,140203706269886),(958,131401304367238),(960,1563331798077255367901931841617646026573465505333075042436),(967,7637744766371566289032),(970,11363433064927097757716),(971,13208364209916567142441),(972,1751936540138848260),(974,1787965337157812228),(975,1121526065158439108),(976,1117009262330716185),(977,1823994134176776196),(978,1842008532686258180),(979,309511608144956658305802051592),(980,1148541614467752086),(981,1099008065612054692),(982,279796514062316369574277357590),(983,3547445),(984,3247000778284088893447),(985,1008889885388103765),(986,9187518998433075159199),(989,959381083329470617),(990,900805695502098460),(991,3481873),(992,9408956492908697215096),(993,126033542186047456325828627),(994,1751958533056086060),(995,12618144956902162350105),(996,136354475270264),(999,139102516789344),(1001,3514649),(1002,3547417),(1004,3416349),(1005,1116962534630105175),(1006,3514653),(1007,9408884439714182652111),(1008,3514655),(1009,140204712927447),(1010,1121515609998917704),(1012,9076770979996205965335),(1013,1148555360644874399),(1014,257522661258232982506991566870),(1015,11437512807084357656598),(1017,136352864993385),(1021,3481897),(1022,136904701567189),(1023,3547433),(1024,9408979025201760682172),(1025,1783483730447679532),(1026,623995532835135331207757758596),(1027,136347965653089),(1028,19608405122490663825724948915696222233),(1029,1121518367436087446),(1031,117111478493331),(1032,33853833920188962826453008),(1033,17047683169),(1035,103064062397431580375326742),(1036,37783433354946639397535773),(1039,1148557009710989502),(1040,2353014556271264705351282738774036),(1042,8301971678658546483336),(1045,3547447),(1046,126035018231867610875183154),(1047,140204712648866),(1048,1148557008704381135),(1049,1384500),(1050,9408956494009484279928),(1051,136347831435361),(1052,1008928926306238620),(1053,119860593524843),(1054,138551887913032),(1056,138553498525792),(1057,138546988843105),(1059,14362288214),(1061,139654889193569),(1062,4990042282019735149658621567631494),(1064,3481929),(1065,2941257),(1067,1139534415145844822),(1068,262474421489152474352848510994),(1069,1013402285939949598),(1070,89464975092337560468619289),(1072,26599578134324323012624406),(1073,140202833731759),(1077,35062649189963331958652948),(1078,16711999693),(1082,9298118379386046562428),(1083,89464680084040120937947153),(1084,84625951183758698876117000),(1085,574473699433001609407595872390),(1086,84628054328759732505067537),(1088,28413003779760658869198873),(1089,3514721),(1093,1135017065381240904),(1094,70126220951342823417462991),(1095,9076811514592278274198),(1096,136904701411492),(1098,3481959),(1099,84628386370159656816549910),(1101,136905171460294),(1102,5172633493308243056721180897829014),(1103,138553499181212),(1104,9408807865323961368719),(1105,3481969),(1106,1008886589873487968),(1109,968391031363133587),(1110,140204444491977),(1111,1117012568181407864),(1114,83571407331352),(1115,10367615162160190570518),(1118,631425892895642293844636672160),(1119,9150485859658302169097),(1120,299617156656059775173943246868),(1121,1148553159809654974),(1122,2454463747326441646688199405412374),(1123,3416445),(1124,16711122996),(1125,9298280545261616537801),(1129,28413003779759009400406038),(1130,684626311486185496),(1133,3791296842547722409961443992853214910822268932),(1135,13872496542763081990185),(1136,9408960992110882447510),(1137,812122821762973238486863740936),(1149,139648178266136),(1150,9408979025751449460898),(1153,1121518367436087494),(1154,126457259958377),(1155,26599504284276740992450580),(1162,138555109933176),(1168,99135754568056224505602065),(1171,108210298305266003730644999),(1172,1148557007630491810),(1173,26599504284276740992434184),(1180,2352977417163207068572754769002516),(1185,8560262140434176311432),(1186,1148544913472446654),(1188,32038969419713175794016260),(1189,1148557009710727279),(1190,9408979014756534509774),(1196,7785431311701242953865),(1201,12617969311018801217561),(1203,1148541615004549232),(1204,631411988293118629725665968270),(1205,6641530511650326749316),(1206,3210116308882205909012),(1210,126457259827241),(1212,1022571721747150195846537592854),(1214,1387212594783625241),(1216,36574064795469740637470742),(1218,35062058781549237331238932),(1219,73752444949314401802985605),(1220,272378244514438206082045493270),(1221,1144052860461187185),(1222,1134999473195196456),(1223,84629271867924987003453448),(1225,900803498021822473),(1227,1099005315826130981),(1228,75263823593770421912248452),(1231,1787965337627713540),(1238,84628054184642345204613127),(1244,12544673243026466422804),(1245,9150539907249797234761),(1246,631417430082859085714297127046),(1247,9408956492909435781240),(1248,8523368657784918974599),(1249,7895909108658213396501),(1250,1139533865322020892),(1251,140204444418249),(1252,138552828133500),(1253,2039860),(1256,1139547060267761784),(1258,981901280825409620),(1259,84628054139608548155506696),(1266,136902620020760),(1267,126457260343401),(1269,1116994974048518160),(1271,1116972980930379896),(1273,1139547060267057180),(1275,77078282306397989200248994),(1281,93091567993669817861308421),(1290,1117015866312695895),(1298,1017926228882399405),(1305,138555176222744),(1310,136904701649111),(1311,37480611401557445557133340),(1317,123153826127968),(1319,140204444541135),(1321,6198808653876867432469),(1323,732948758678933967724783665156),(1330,954825249919787092),(1331,1008923978503233625),(1332,136903694934217),(1333,12618009843414641926169),(1334,1387155418501259289),(1335,9408812373322977894598),(1336,3383639),(1338,3383607),(1339,2547993),(1340,292180447927016240232135835668),(1341,292180448775607011564763422742),(1342,1013428127551529110),(1343,109962438058089),(1344,140203706269907),(1345,124809201172684),(1346,99516339626118),(1347,1396180759832076310),(1348,1396163717401845791),(1349,9408961008055076266199),(1350,9408839395470833500310),(1351,9408812373322977501337),(1352,1139528367697231896),(1357,1139528367697362984),(1358,1134995625105686558),(1359,51510160965148391581751650419803832326),(1360,16711999577),(1362,2454463750954141532807764686045201),(1363,1116981226327769118),(1364,1139534963693494445),(1365,10268639272),(1366,88520954478622),(1368,463918595274252313),(1369,1139547611433074904),(1370,1121531562716569813),(1372,1099008066618761380),(1374,977365238222078024),(1375,64987179143083960426365063),(1376,1148555360443490463),(1377,16913268857),(1378,1396180759765016614),(1379,3088693),(1380,3416405),(1382,139654687866904),(1383,8560262144832222838920),(1384,9003074081740625051817),(1386,8053391384),(1388,1148557009576886460),(1389,886458764233279465124794974246),(1390,591805464962424588981524570308),(1391,1139527817538895912),(1392,1139515171141845149),(1393,1387175209240657940),(1395,37782178881774034973245469),(1396,136904701427878),(1397,1139547059461750880),(1398,1148541610709139598),(1399,67103020796430335752716433),(1400,8560262140434176327816),(1401,3416373),(1402,10367592619970448998420),(1403,136903425425432),(1404,515045321926098099812703469702),(1405,9076811516241478590662),(1406,3514709),(1407,4990064567963310287404148496597126),(1409,77076954032733892203765910),(1410,3383655),(1411,9334908281994935025824),(1412,2454463750953809558977229491585032),(1413,1135023661914005588),(1414,1040445326731427912),(1415,2531609),(1416,972894631594893460),(1417,64987179116064012466552977),(1419,9002984003701568995476),(1421,1139547059529613432),(1422,17114325164),(1423,7822320290747717984280),(1425,9224480049370997866674),(1426,116556756164692),(1427,139652204601428),(1429,2454463750953809558968432324673544),(1431,1148557009711120606),(1432,127007888842916),(1435,4990042280206309504228332823298182),(1437,126455112474729),(1438,1139547059462455416),(1439,84628386437713650757304337),(1440,1396180759832076326),(1441,1117016416941883512),(1444,12544182333624451244061),(1445,1099005859071565861),(1446,2292130184724220264900957787332628),(1447,138548666441752),(1448,6936768499818081550495),(1449,136905708339416),(1450,117656133574742),(1451,12544308436063620866068),(1452,138555042881657),(1453,139103321096220),(1454,9297969744653746610197),(1455,11363577184513824161817),(1458,9076798001593164415059),(1460,1121531562716471449),(1461,1148555905367113890),(1462,62870636653085369849487502),(1463,3514697),(1464,17047715961),(1465,139646366253153),(1467,1396180759227973654),(1468,12544308436063486369812),(1469,136904701649109),(1470,841892318282209901978952572948),(1471,1117002664724062233),(1472,84628386424209449414762518),(1473,99136086609449551411879961),(1474,1387155418031357977),(1475,119861063303365),(1476,38386641782556556710371353),(1477,9003056067342383816868),(1478,2695449),(1479,12138353934861957496840),(1480,812122821172600858687819816985),(1481,756683907134595081),(1482,262463237744544753136515039236),(1484,67102393472023290916814995),(1486,1144006671912935464),(1487,2433305),(1488,287228688618555550912372457492),(1489,10367592635365759533076),(1491,8265100695865148883040),(1493,1148557009711120574),(1495,3763581683684949934084),(1496,74357719601440902301991080),(1498,69823731201487537983512728),(1499,89464679944432381115809817),(1502,136347965694072),(1503,138555109138552),(1505,103064763441275221303656456),(1507,9076811514592278274246),(1508,292188911588502819581324345364),(1511,12544348968460132958228),(1514,8264789925497070297129),(1516,1396185707030241305),(1521,1148557008100319422),(1522,1135042911354323140),(1524,138552693170293),(1525,2454463750953809558968432727367700),(1526,963880278937100359),(1527,9076843046387410083975),(1528,1144050653183541361),(1529,1135043454063018097),(1530,139648580919326),(1531,139654620749944),(1532,1148557008704086178),(1534,9408852906269715513494),(1536,812120101089506725772176728081),(1538,116556756394068),(1539,86868935499799),(1540,5030552625516973389041000359534712),(1543,71939277553794800009076881),(1544,1134986279256465449),(1545,954842291477291049),(1547,900799095143538729),(1548,103367511432038389325045782),(1551,1950163648924524585),(1552,16711024664),(1553,14610330271413866733609),(1555,1040449725718405270),(1556,109959283810345),(1557,1134993975838171159),(1558,1130537662727880868),(1559,900803496478711893),(1560,124825391327876395779301407),(1562,1148554257240096798),(1564,631425893744318622573121732728),(1565,287228688618465478920227725332),(1566,139102583947348),(1567,1148557005348339736),(1568,140204712845471),(1570,108203214796074095909396553),(1571,65289669037080275546341511),(1572,9408812373322977894601),(1573,7859209291242790887558),(1574,9150589481488032718968),(1575,1008928926440472734),(1577,62871559003799854209179781),(1578,1148521270884950173),(1579,53199119357155448965939336),(1581,88521222373392),(1583,421967749342159459622477478531062644752388),(1584,954829648503144521),(1585,9150553421901131186296),(1586,65289669010057028514816133),(1587,99139259480963673854910472),(1592,108203214755541699262603271),(1593,7822320286348798533641),(1594,103915996545052),(1596,2454463750953809558968432324689928),(1599,1148557009174143191),(1601,130857387614409),(1602,812120101089506725772310945817),(1604,139652204798036),(1605,1117002664724045849),(1606,170432154550294),(1609,10367538570177045381128),(1610,2109588490735310581555671108583432),(1611,11437512777946292805657),(1612,5111771402567281864138860839272596),(1614,1148557009576632508),(1616,981902380337037398),(1618,886400735277397600362400391175),(1623,999917878961037335),(1624,16644751479),(1625,1013428127551529120),(1626,11474018942780788867080),(1628,2109588490735310590562870363340808),(1630,84628054184645643940839441),(1632,13208337187768711561257),(1634,16912425057),(1635,968391031363379333),(1636,66195625320336024197562508),(1637,74357498236005667501834374),(1639,9408965512754081022158),(1642,9335065931073784709160),(1643,1148554810553598168),(1646,102763306749625409193877529),(1649,13872496543862660726837),(1650,7674638256168252850309),(1651,1148538315999994054),(1652,9408852905719624155286),(1653,9408961004756541432034),(1654,1076486768202145926),(1655,92367366135848),(1657,8302007724501753921695),(1659,71939609662750368669941926),(1660,92367500550184),(1662,14020088509751603388476),(1663,139649252040744),(1666,136350716928040),(1670,12544321962255732875284),(1671,1139534963693559972),(1673,999917878961578119),(1674,135805256892580),(1675,123156577624104),(1676,136905171460193),(1677,136905037242564),(1678,136904701411437),(1679,9076770979996407218326),(1682,1148557009912316094),(1684,8486484173537817460935),(1685,13208364209916567166983),(1686,3088695),(1688,1139472281932865557),(1696,84628054238688839737745430),(1699,16040902799),(1700,287228688618465478370337693716),(1701,9408884439714182586569),(1702,68009715161149554038136982),(1709,89767096033440752204529702),(1711,886403455877045606638934573094),(1712,9150292209824074612856),(1713,93091568137790504300855325),(1715,1139547609419669705),(1718,1148548761964232863),(1725,9076770979996205965462),(1726,1008926177124515936),(1729,11437512784544369205273),(1732,9002984002601856114836),(1733,9408879927867479834831),(1737,83571407527960),(1740,1148557008301646014),(1742,9076798002144061571207),(1743,8191327264457945768071),(1748,74357461301979076927676551),(1749,16711999704),(1759,70126220906298579530875015),(1761,1130525566757953671),(1766,1022632168554671295363698442262),(1771,972894630990479507),(1773,5152256986356302143387835222630425),(1775,118211795820692),(1780,711654505246302225),(1782,959382182840967316),(1786,7822320299543273734169),(1787,1117009261793714201),(1790,954848886466486293),(1800,1396163717401845785),(1805,9076870068535266394247),(1809,262463237744553761984097738756),(1813,84628054139606348796665864),(1814,11437445230549153341465),(1821,1148555360645005502),(1828,812120101089506725772176728089),(1831,2576128492272046993798198600974340),(1833,3456788386828252150477609806113915610052214788),(1834,695755551375809803273168797718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2595794 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ed431d833506d1 0x1ca407381630aae 0x6bc209865d0c1a 0x5344e583030aa2) (w 0x1f4c0b5404b8096 0x16ac23e414d9052 0xcbe2c481af8b32 0x782025c04b1b55)) (q (w 0xd9e191834f94ee 0xc4018b95133e 0x2e8c1cd436985e6 0xf6e0f984168737) (w 0x108e09d834f17b1 0x12564d185e71349 0x2bf408286f916ad 0x287a26dcb85103a))) (q (q (w 0x1cec2ad856d0e3a 0x13b6209804b1b56 0x159c2bbc3351345 0xcd44d345999b56) (w 0x148c0738599004e 0x12c6d5873b0ada 0x13b42ccc9cb0826 0x18341e283b68b3b)) (q (w 0x41426d82171122 0x198c07389cb0e52 0x12c6d5873b0a46 0xede276859d0826) (w 0x744069827512a1 0xfd40b488e7038e 0x15419188290fa6 0x2ba466582230462)))) (q (q (q (w 0x1ca4218842d0866 0x148c33189cb05e6 0x50c392859d049a 0x283c4bb80e709da) (w 0xedc306892f0ada 0x5a2111cdab0ace 0x207430a87d30bee 0x224410b830f102a)) (q (w 0x198c17987290446 0x12c39d86f90a46 0x13b40a189cb0826 0x18342b68a0f01ce) (w 0x88e6d58567076e 0xc40f2869d0835 0x14043e389510b76 0x13b40a1852314d6))) (q (q (w 0x3464497897701ce 0x159c1db856d141e 0xc2c19142759b56 0x1be4179882b0f5e) (w 0x75c5b581c48617 0x16ec018877d0d3a 0x14043e3827512a2 0x57c66583e314d6)) (q (w 0x1ca4117800b0012 0x148c331830302c6 0x34644bb824d0ab6 0x183437f856d141e) (w 0x40410b830b10e6 0xedc509822301e6 0x13b439281430ace 0x12c6d5873b0b3a))))) (q (q (q (q (w 0x3ce4e580e70826 0x1d5400883010a91 0xf4421684851996 0xaac0188d1b149e) (w 0x1ca407987850502 0x12c39d86630606 0x18342ce824d0826 0x159c1db856d141e)) (q (w 0x33a079c9cb1b56 0x239c22c86b702e2 0xc8c41487d307ea 0x2ba4665823100aa) (w 0x1864218842d0866 0x1834079889104b2 0x50c1db8a0f0dfe 0x167412684ed0e4a))) (q (q (w 0x272c17983030e52 0x159c2b6866301ce 0x136a067c04b1b56 0xc8c0b58a0f04a2) (w 0x1c940a185990682 0x3f42b3856d0a46 0x20743e9881514ea 0x1cec17980cf0412)) (q (w 0x272c209804b1b56 0x522067c4ed01ce 0x1d843c8829d00de 0x1e643eb87b7030e) (w 0x4dc09f801d000e 0x5a40d2819f0276 0x1f4c3ee88cd02de 0x8241b2881d0f5e)))) (q (q (q (w 0x3f417980030df2 0x1e07381d51396 0x16ec15586650061 0x183468d88910b7e) (w 0x26cc4cf85f912be 0x107409d83c5078e 0x5a4270807300d6 0x1f4c57e888302de)) (q (w 0x265407380030e52 0x12c52880cf1412 0x39c0398528803b 0x1ae02580cf1412) (w 0x85c035848102fd 0x286c00e881d170a 0x12c0ea853b000e 0x272c07380fd019e))) (q (q (w 0x105c16289d4803b 0x25444738557111e 0x2062035ca0f141a 0x138436383c51a3a) (w 0x71c03580f38c9e 0x5ac0b781330276 0x1f4c07e87290f4e 0x144c104881d15fa)) (q (w 0x272c179804b003a 0x3f4079406b81ce 0xbcc104881d15fa 0x15da079c0e71396) (w 0x1ac07989f900e6 0x12c00e8513019e 0x287a00ecaa101ce 0x746d585630aa2)))))) (q (q (q (q (q (w 0x28ac2a3800680d7 0x33c02580e713f6 0x1e00e87fd00d6 0x8946bd87b502b9) (w 0x58c394800b0012 0x76268855101ce 0x14341698205037d 0x69c5da850b0a1e)) (q (w 0x5c41d8406b8c1a 0xe8c1ba836d01e7 0xcd4035869d0bde 0x39c0b1872903ce) (w 0x265406789cb0606 0x197430686ff0096 0x2e142678b9082bb 0xcd457988511366))) (q (q (w 0x7440b487cd0fa2 0x12a40ae895f0276 0x33c50485470bea 0x39c0258a1b020a) (w 0x34643fe8dab1396 0x12c49f804b14b6 0x5fe25f829882bb 0x38e07185ad0031)) (q (w 0x1b04265821906d1 0x2e841a4838f0726 0x1be409d81d11876 0x67448f4187820a) (w 0x5bc09d806f18b6 0x2daa0cec1c702d2 0x18941d1836d01e6 0x1bfc4e583030d3a)))) (q (q (q (w 0x3ce0f3865d0c1a 0x272c181803d0c31 0x197430686ff019e 0x1adc201817e807b) (w 0x33c0258729034e 0x79c32e860d0dfe 0x285a01ec0f3007a 0x5fe3fe815d0f22)) (q (w 0x7440c383c9120d 0x4144ad8a490276 0x18fc00d893b01e6 0x272c126817f0f22) (w 0x33c3fe853b02ba 0x33ba0bfcd1901ce 0x1c740bf815d066a 0x27f20aec00702ba))) (q (q (w 0x109a0bfc0cf147a 0x2bcc4288b85099e 0x15044e587cd0fa2 0xf45d8418781ce) (w 0x1ca40df82d1073e 0x33aa01ec65d0c1a 0x3ce32e860d01e6 0x4360868baf0da1)) (q (w 0x39c0b1872900d5 0x33c02589cb0606 0x3cc6d5865d0dfe 0x100c286803c80d7) (w 0x814035889b1c36 0x1c7c3a0810d098a 0x4fc4aa80f30062 0x674099813b026e))))) (q (q (q (q (w 0x20743d787d303c2 0xc0c00187290c46 0x12c28986f905e6 0x183437f854109ba) (w 0x36ac4d3897f0cba 0x4140bf83351266 0x332201ec9cb01ce 0x3c40c3406b83ce)) (q (w 0x1ac4aa813b03c2 0x332c1f184031afa 0x96401b88050012 0x85c1ac803b1122) (w 0x1cc01e8b8514da 0x12c3948933134e 0x39c0bf84dd019e 0x197430686ff1396))) (q (q (w 0x229201eca3d066a 0xcd41e9888d01c6 0x24cc2a884d1003a 0x197451e897f141e) (w 0x57401e87290c1a 0x169c123401d800e 0x7449880cf0096 0x197437f8b7b000e)) (q (w 0x28aa003c729066a 0x287c025803d96aa 0x642003c01d000e 0x1bfc57481830926) (w 0xcac140830104fa 0x272c181804b0012 0x33c32e8aff0022 0x1ca4306800709ea)))) (q (q (q (w 0x5a4587815a803b 0x38e2eb847c80d7 0x26841e18b7b13f1 0x39c4e589fd066a) (w 0x3c63c88007019e 0x1bfc32e886d048d 0x13d4067804b0e52 0x1aa079cb7b000e)) (q (w 0xcd4079410d8392 0xcac008878081e7 0x146527805103c6 0x1c04306865d08b6) (w 0xcd44d3863d141e 0x1e0c01880f101e6 0x272c18187290f22 0x13d4067804b01ce))) (q (q (w 0x7bc06540f1800e 0x2edc2e28c110b9a 0x20a40b887fb0fa6 0x2fbc191832b104e) (w 0x8c402c80550012 0x1ca4126801d15fe 0x1c944e582f30606 0x33c50480e70286)) (q (w 0x1c27a89c90e02 0x144c68c865d0c1a 0x3c4294804b01e2 0x12c52d401d8096) (w 0x32e3c28055803a 0x1ca431e8ab5142d 0x28d400380e71396 0xcd44d740f1803a))))))) (q (q (q (q (q (q (w 0x32c00e80f101e7 0x740a4865d0062 0x18340288d188063 0xc0c3948a170e02) (w 0x7427a80cf0096 0x14d44e580270cba 0xc4073833500aa 0x18f40794031800e)) (q (w 0xc451a8ab5142e 0x39c00387290cba 0x7450289cb003a 0xe344c24007819e) (w 0x15b414f84c2803b 0x1de4144877a8063 0x12e2ed85570e4e 0x1b54193834308d9))) (q (q (w 0x113c2dc40518bb6 0x16e202ac6ed199e 0x115c227860703ee 0x33e66b89b48197) (w 0xcc443d800904e5 0x15cc00382a312b2 0x39e40783d50cd2 0x144a078c72b178d)) (q (w 0x57c05440f38f06 0x339416482eb0d4a 0x2400580b1093a 0x57e3c1814882bb) (w 0x30a0b8c72f0dd9 0x144545417f86f2 0x14639380070aae 0xf2440e87c504d1)))) (q (q (q (w 0x21844108253047a 0x1bdc082835d06c6 0x2a6c24a84c7028e 0x50c17989ab1346) (w 0x1e9a0c1c9a507d2 0x24944d988dd1726 0x168c23c85a1096a 0x1e0c4d941878c0e)) (q (w 0x61c2f084788323 0x30c0c182f30ac6 0x13d456a832d0a6a 0x7cc00389a90e66) (w 0x1c2778902830f 0xb141cd41a78aae 0x145c1388133098a 0x41437d80f10a32))) (q (q (w 0x1ccc395855715aa 0x1c1a0dfc32d0186 0x37d40df8d290542 0xf6c56a81a71346) (w 0x1cac2ab87590bba 0x1ccc2098187134a 0x33fa0c3c1f3000e 0x9c44d9858b0fd6)) (q (w 0x33cc303846903ba 0x61c4d081f30ada 0x26d454d8190837f 0x26bc0df85e30bba) (w 0x26842b68cf308f2 0x57a0c3c1f3030e 0x19a4067415f8826 0x1c042d089b302be))))) (q (q (q (q (w 0x16840c840cf8ac6 0x12a0afc9af136a 0x29d44d28d83071a 0x82403588150a6a) (w 0x1c8c0e480fd06ca 0x4ec4d080071352 0x168c492419185e6 0x30c2d089b30322)) (q (w 0x57c66b8ad5065a 0x1ccc3808563019e 0x130a067c187128e 0xeb449286070d92) (w 0x176c028804b0322 0x37d406181830aae 0x26a43998ad5065a 0x33c0c38947000e))) (q (q (w 0x176c667404b9342 0x14636c86d51892 0x12e39386130095 0x25342ed857d17c5) (w 0x12c4d98a9b0aae 0x10da025c0cf000e 0x18425883f71372 0x73c0b481671bea)) (q (w 0xb142ec88dd0c52 0x22543e98cd51346 0x208c41388291592 0x360c37d81050c8e) (w 0xe5c4648ab30276 0x1cac2ab85951202 0x251c4d98a9b028a 0x1c6c06789a3030e)))) (q (q (q (w 0x26a402589b50d1e 0x26d43c189af000e 0x2692025c9af0096 0x12c68b40cf80ee) (w 0x60e37d85c282bf 0x61e3d187f10439 0x1ddc579897d1001 0x2e041c687cd1a4a)) (q (w 0x251c0e8813b14f2 0x1c4d487231882 0x12c4d3853d0e56 0x240419680c3020a) (w 0x6460af89b3066e 0x64449481af1345 0x6460af89b312ca 0x6fe3658c4501b1))) (q (q (w 0x269c4d781911739 0x57c4d980cf0096 0x29bc2498b2e8097 0x2b7c067c72f0bd6) (w 0x57e03b89a509a2 0x34120c8c3df162d 0x5645cc41c58096 0x75e0f383a30bde)) (q (w 0x2bba0eec11f1bd9 0x16a44c641e38be2 0x12c4d881c5134e 0x26c46cc898c83cf) (w 0x26d40e289a70096 0x26943c68448840b 0x12c4d88205043b 0x269c2d0898c840b)))))) (q (q (q (q (q (w 0x88e02589b1038a 0x240452985231a91 0x26942ed852f0c0e 0x88c4d180290de6) (w 0x8141c683a3128e 0x7144d3804b1362 0x8160f38925136a 0x1b2413885951319)) (q (w 0x2694102860108d2 0x26c40e289a70052 0x2faa102c9b50096 0x8960e482238e32) (w 0x79c492804b1362 0x26c42a6821c847b 0x268c0e289a70096 0x57c4c6421d840a))) (q (q (w 0x8144d1821d02bf 0x8164da804b1362 0x2cec2aa83fd0711 0x1cbc11e86470fe6) (w 0x294c2a189a50bb6 0x12c4d880290de6 0x240442d81e7136a 0x7144d382050402)) (q (w 0x12c0af89b083cf 0x57e0f389a3136a 0x112409e86f10c85 0x26944d08a7f0e2e) (w 0x57c291854d0ac2 0x240446e81e71346 0x814100885b0406 0x7144d3804b1362)))) (q (q (q (w 0x1c6409d864282bf 0x57e0af89ae838b 0x30a0f3c3f70e05 0x33e40af41298252) (w 0x30a025c04b1362 0x179428d411d823a 0xbfc061415f88ae 0x87636a8c2c840b)) (q (w 0x30a11ec6c90a5d 0x89c06142478706 0x94618b80c2844f 0x30a096c3030259) (w 0x49406142598e1a 0x46608c80c2824b 0x30a095c12b0185 0x1c3c06142698e12))) (q (q (w 0x9ce181838a84e3 0x30a13ac2fd0185 0x8a4061428986e6 0x8b611680c28453) (w 0x30a117c303045d 0xd34061429998ea 0xa7e66380c2853b 0x30a168cc4b0185)) (q (w 0xc0c14942d3987e 0xaf618182bc8527 0x25aa17ec74b0185 0xc0c12a42ff8606) (w 0x43e08780c284ab 0x2d72180c30309f5 0xef4061430b8606 0xcae51280c2862f))))) (q (q (q (q (w 0x30a196c3850185 0xc0c3754331950a 0xd0655480c28607 0x30a1a1c3770185) (w 0x2bc061434990ea 0x13943678b5e815f 0x2842010c0230042 0x57a011ca19000e)) (q (w 0xdb406340c38ab2 0x358a063c01b05ce 0x4fc4d642e785e6 0xaa41028250869b) (w 0xeac146835101a2 0x6f60f880b1037a 0xaa612f81b70851 0x272a1a8c06f0cf5))) (q (q (w 0x824498436394da 0x272c15882f30136 0x23a41618123042e 0xb5c1708af30ff6) (w 0xb343d68823104e 0x20bc51582390a0a 0xe341d081e90746 0x26940038a2112f6)) (q (w 0x6a42d582728563 0x28340c681bb1506 0xc8c53689530266 0xa1c41587af192e) (w 0x18ac353889904fa 0xd6434684971a8e 0xec430487791c76 0x85c16b861f043a)))) (q (q (q (w 0x193437f8123176e 0x1c8c4e582f30562 0xc4c19a89a50472 0x6a60038a21145a) (w 0xd640d78a6d1419 0x11f2139cad90eee 0x287a143c59b0b5a 0x1a3c0d442b18f22)) (q (w 0x182451389fb0c56 0x186c30f86470cd2 0xcd44d282390e46 0x2c1437f80071442) (w 0x6a640d87fb102a 0x343c36e8273052d 0x85c3b287330192 0x28342d08a1f0612))) (q (q (w 0x204214bc35914da 0x97c4718921068a 0x1fec428819f1682 0x1f2c3e887d914ea) (w 0x1cc2a3816f0f9a 0xf141ea89fb0ca6 0x168450f81d5052e 0xdbc53682b3141a)) (q (w 0x25ec51183590752 0x1c51082390e46 0x58c4e189310f2a 0xa5e19a89a51396) (w 0x7542a38b8f11c5 0x17841e5815c8587 0x74c207895311d2 0x24ac00481c70392)))))))) (q (q (q (q (q (q (q (w 0x165450683e10a82 0xb0c50f88570b42 0x104c3298073144e 0x26940038a2102c6) (w 0x57623783c5066a 0x317c51682b30485 0xd341c68137153e 0x20ac3ea8b410646)) (q (w 0x276451184e110d2 0x288411c872305e6 0x388a121c21b000e 0xace1798323072a) (w 0x139c161c6cb0c55 0x208c4138ac9112a 0x137c189868f0566 0xd6c10d82430a46))) (q (q (w 0x28341b186fb170a 0x27ec0a483d50c9a 0x276451183c502ba 0x1c51082390e46) (w 0x58c4e189310f2a 0x57619a89a51396 0x1e740b3819b0f85 0x2edc6958c23133e)) (q (w 0x187433489fb00e6 0x1a3c31586cb0c12 0x85c10d8a270c9a 0x1c8c17989d91446) (w 0x288419a89a50472 0xd6c39980c9000e 0x22543fd88231396 0x66e41487d3104e)))) (q (q (q (w 0x52435c864d1abd 0x1c8c0cd8123061e 0xbcc0038a210472 0x1fec19a89a51396) (w 0x1de20cdc827112a 0x1d3c41787771002 0x90e4bd8a2d0626 0x19343478d5b04b9)) (q (w 0x1a418786b9144e 0x288411c87230436 0x272c1798243000e 0xaca166c335134a) (w 0x2764511835b0336 0x1c51082390e46 0x26944e582430f2a 0x287a0cdc2cd066a))) (q (q (w 0x29b450685a10f16 0x5741218a270336 0x58c49889c3052e 0x2b14159415d9396) (w 0xb0e16184e2852f 0x208c4138ac9112a 0x289c326868f052e 0x2e1414a82cd0486)) (q (w 0x14f41b186fb020a 0x16a42d78a1f141a 0x1c8c4e589d91446 0x288419a89a50472) (w 0x283214bc381000e 0x4144e182cd8b5e 0x1382184c9cb02c6 0x16bc50f8a0d0a7a))))) (q (q (q (q (w 0x2b2418483c50b52 0x208c579815d1046 0xb7c03482b286e7 0x5721bac25b04ba) (w 0x272c0aecb85059a 0x9740b284e0859b 0x5241ea864d141a 0x1fec57e812313f6)) (q (w 0xc24166881b103a 0xbcc1b98323078a 0x269411c87231396 0x5960038a21066a) (w 0x3282166c391153d 0x28b4189818d0eee 0x4fc2378165059a 0xc8c1c68953026e))) (q (q (w 0x288c1b98b41192e 0x1c8c4e582f313b2 0x288419a89a50472 0x6a41394165800e) (w 0x65400582550d0a 0xdbc1b882d50376 0x32841f583af0702 0x4cc3bb8bab031a)) (q (w 0x325c191850512a6 0x1c8c4e582f312f6 0x288419a89a50472 0x59439980c9000e) (w 0x18aa0d4ca2d0626 0x289c34686b90c9a 0x270c1ac8bab061a 0x225414b8243105e)))) (q (q (q (w 0x6a4411882715e6 0x58c4bd8a2d0626 0x8e439189cb05e6 0x1c5108335134a) (w 0xc341ac819a8353 0x1934347862b0d72 0xa5c49889c3144e 0x208c4138af3112a)) (q (w 0x1c8c4e582f302c6 0x288419a89a50472 0x5960d48165000e 0x2d041c88a9f02b9) (w 0x276451181370352 0xbcc0b28323027e 0x269411c87231396 0x5760038a21066a))) (q (q (w 0x48c0a4864d06e9 0x2a7c0ae881b0ff6 0xc8c1c88137027e 0x288c0d481651682) (w 0x1c8c4e582f313b2 0x288419a89a50472 0x1334158415d800e 0x23a462f8391145a)) (q (w 0x21dc16f82db00d2 0x524326825b04ba 0x2764511812313f6 0x206c3fd815d1456) (w 0x4dc64b89531682 0xbcc40a8a750646 0x269411c87231396 0x1a60038a21066a)))))) (q (q (q (q (q (w 0x5264fd86130561 0x414270416580e6 0xed426f85230fca 0x1e440ef419b93f6) (w 0x68e2a0816f0346 0x167c50f854711c5 0x6a622e8a0d079e 0xd140d481050345)) (q (w 0x1f743e98851067a 0x2543cc883f0fce 0x66c10c899f0f72 0x7bc0f18ca108ba) (w 0x59412f82e111d2 0x4cc326881b0ff6 0x325c4a9838d031a 0x2d041668313145a))) (q (q (w 0x1a410d8a2313b2 0x29d41918137027e 0x8e439182f3102a 0x1c5108335134a) (w 0x574515881d15fa 0x59412f8c231396 0x1fec0ae8a2b0c9a 0xc4c10d899f1036)) (q (w 0x4dc09f8069059a 0x1c8c5a082f30646 0x29d40038a210472 0x272c19a89a5102a) (w 0x1a65138a2313b2 0x287a04ac14d0645 0x82449887910b46 0x289c0ae8a2b00d2)))) (q (q (q (w 0x1ad20a6c9cb05e6 0x77c45384ad0ebe 0x1a4c5db8b4d0ffe 0x1e441b487e71846) (w 0x1c8c09d8137133e 0xbcc22182090472 0x86c1ae81050c9a 0xbcc1b38541170a)) (q (w 0xd8c0a482390e46 0x2764511814d141a 0xcd44d280071442 0x272c0ae8a2b00d2) (w 0x4045014069944e 0x1a43c183128203 0x1a60ae8a2b144e 0x8645a083910565))) (q (q (w 0x22b448c41498436 0x31fc34d89d0829b 0x6c494894c82bb 0x168458d815d02cb) (w 0x26120aec8ad14be 0x35c303418d81fa 0x375c1d386e50dbe 0x2c4441a85930036)) (q (w 0x5743ad82110ac2 0x12c425540d78b3e 0x14ac2638cdc82bb 0x9d414482508337) (w 0x42c1b282f68347 0x15e40b841a98dee 0x5c62ed860702ba 0xc5a0ddccb302a5))))) (q (q (q (q (w 0x183432f84350802 0x1ba458841df821e 0x10fc02982d1062e 0x1eaa029c10f086a) (w 0x4ac01f84f30d6e 0x43e08789ef045a 0xab2095c6bf0cf1 0x1dfa0f1c3fd18ca)) (q (w 0x1a6c3338cf70596 0x1ba437285191a96 0x8461fe87310a2e 0x3bc0948df702d5) (w 0x28a46ef8a068433 0x90e39788128437 0x16ac12ac83714bd 0x1f2c53a8e2c84e7))) (q (q (w 0x13c61381671486 0x4ec4c8845500fa 0x32d45ec404f80c2 0x184017804f0232) (w 0x122c21b83970276 0x22bc2208a6112ba 0x13c413989bf189a 0x281c2a7899101de)) (q (w 0x13e0ea85871452 0x312210dc93d0436 0x29f2139c4d10a9e 0x167c2c980191156) (w 0x10dc68982e28033 0x176426883d51622 0x6c23e815d0882 0x642cf85930aaa)))) (q (q (q (w 0x1bbc2a184e08033 0x1b34660428992a2 0x22c44158b05063e 0x136438842979176) (w 0x514418831514fa 0x17943ba42ad8aaa 0x225a158c72f0eaa 0x1140a342b394ee)) (q (w 0xb2e3c38024828f 0xb362d2859508f9 0x32a16dc5db0ae9 0x1c8c14b40cb8962) (w 0xb043cb42978472 0x22c414b8b05071a 0x8fe11f893c852f 0x362160c7db14c1))) (q (q (w 0x27ac62b42e387ce 0x65a184c28111e6 0x1d9a0cbc28106fa 0x2bd40b44281843a) (w 0x2bcc5648b7c82d3 0x6cc5a043138df6 0x138a0d9c2f30646 0x1ebc57e88cd19fa)) (q (w 0x11a42974317903a 0x1a419b890c867b 0xfa1b1ca29068b 0xfe115861f055e) (w 0x29e0538b7117e5 0xfc26e868b0c3e 0x28a201fc70b0dd2 0x9401f82bf00ee))))))) (q (q (q (q (q (q (w 0x1b9426883470826 0xfec08983bf0dbe 0x19a432f844f086e 0x203c4ac8569087e) (w 0x227a01fc01b07aa 0x1dec053411380ee 0x13740f583ad189e 0x15a4275817d09a2)) (q (w 0x9f43538413004a 0x167c23a861f045e 0x16c27c86690b56 0x10fc32f84d10822) (w 0x25642b483d5086e 0x3c38580630036 0x1ba440784d3007e 0x11a42db403f8f76))) (q (q (w 0x134c01f83a700b7 0x1a2a053c01b101e 0x19f4568822108d6 0xfc37483d50e16) (w 0x1e0c3ba8a6083d7 0x47c0738914855f 0x6c01f83a7014e 0x7ac268880f09a6)) (q (w 0x6c1d38ac2814f 0x29c01f880f09a6 0x29e03b8362807f 0xfe01f84d1057e) (w 0x167c2258c4708f9 0x4c403d83d50b26 0x15a401f83d7101e 0x197c6df40e78e16)))) (q (q (q (w 0x6bc2c3805a823f 0xffc0f38519086e 0x16e03d856902ae 0x16c42380771585) (w 0xf5c407813101ce 0xfc0ee870b0ad2 0x1e1453041e787aa 0x137c3768a3714be)) (q (w 0x6bc23e8be50b0e 0x1ec08f842f0912 0xf5c407813101ce 0x79c1ea870b0ad2) (w 0x297a08fc03f08d2 0x28dc0d781eb8f22 0x19a4089834794b2 0xd8c03d811f0876))) (q (q (w 0x4c4073805b03ce 0x1c2c2b483d7101e 0x16e1ea803f03ba 0x10dc33483fb068d) (w 0x39c0f3805b087e 0xf54407813100f6 0xfc2b4870b07ae 0x1354269800e807f)) (q (w 0x16e0a1806a801f 0x16a035c60f04a1 0x16e0ea836501fa 0x28da073c5a31279) (w 0x1cfc5fb41138b46 0x2bac52f8a370ac2 0x44c49e81c912ba 0x201c089c03f1232))))) (q (q (q (q (w 0x62c3e0811f94c2 0x16b425980b11812 0x23cc0e3801b050e 0x24f40e8895d03b2) (w 0xfc48c811303aa 0xc244b4811e8317 0x2c40c481c70036 0x75449e818b050e)) (q (w 0x7444ae81d911e6 0x47e01f89190226 0x3445b681ad16a1 0x12cc058811f018e) (w 0x24f40c58117050e 0x7440ea88f312ba 0x6c0e3811303b2 0x7aa063c03f1232))) (q (q (w 0x168c51b8a590b5e 0x45e3c883868227 0x45c51b411f9452 0x62e08b8a588313) (w 0x104c0278a8d1025 0x37c514854f09a2 0x44c49e803f1232 0x13e0c58a291bbe)) (q (w 0x13c098821b1a25 0x28a46ef854f005e 0xfc48c84130316 0x324c0b3404f8226) (w 0x23cc17081430472 0x14c03c8a430c8e 0x4b403e813103be 0xf5400d80ef005e)))) (q (q (q (w 0x31c01f891914b2 0x5742b0811300c2 0x28dc00c8a290b26 0x35c4c5407d809e) (w 0x28dc52c807d0b42 0x1b8c157407d809e 0x10d414d8be50356 0x2f4044866d15ba)) (q (w 0x642c9815d14b2 0xfc2cf80110016 0x1f42d08a5f0e16 0x13c51b856107aa) (w 0x20d4303407d8c46 0x23cc1018bf1018f 0x164c0ae8a5900fa 0x15842d08a5f0b3e))) (q (q (w 0x290a03ec04f146e 0x167c2d0807d0092 0xf54385804f146e 0x86c12185168093) (w 0xa7c08c8130809f 0xfec087407d9bbe 0x10dc38585a11686 0x1241ea859302ba)) (q (w 0x29640c480d78ac2 0xffc094804e81bf 0x377c268854f00fa 0x35c51b80df1452) (w 0x13e01f89190826 0x1e0c530801d0ef5 0x124c07e86f906ca 0x2d0c49e8a5f0922)))))) (q (q (q (q (q (w 0x10dc51485a30b42 0x15842c9801902ba 0x246452c83d5146e 0x760278049007e) (w 0x204a024ca5f106e 0x12400e8b3d04e6 0x7652c801d023e 0xbe058802f0069)) (q (w 0x1f6123822704a1 0x6ba06bc22904a1 0xa8420640df819e 0x115c395855701e2) (w 0x8b412840f1800e 0x10602080d8821f 0xb2a08cc5551acd 0x11ec23e411f8826))) (q (q (w 0x4b62d2859501b2 0x47c614822511f5 0x47e3b486f30096 0x111a0c4cb79063d) (w 0x1ccc10641ab8cb6 0x7c441d812c835b 0xbbc02385a50b2a 0x70c16b82c704be)) (q (w 0x4cc025828d0762 0xa02023c37b0036 0x76613486870452 0x17740d6837b008e) (w 0x5ac32d86f3078a 0x71c2e5804b00e6 0x1ffc3ea80731656 0x12c32d87351176)))) (q (q (q (w 0xa32023c7130de6 0x6b61bd801b03b2 0x11e6c9811f008d 0x76631a81d311c9) (w 0x7762f98ac715c5 0x5942d2869b08f9 0x20ac13c416598fe 0x88c46088bb0392)) (q (w 0xbcc09d85f303ba 0x32cc2d285c683bf 0x192411141e78b2a 0x298210dc5430de6) (w 0x1a640e3821b03f2 0x58c00c8a1d03f6 0xab42d2847c844b 0x25840f38225148e))) (q (q (w 0x940ae81650eb2 0x59620985550b2a 0x168458d41e78d86 0x211a064c0c90506) (w 0xafc0644225808a 0x22f2064c16503ce 0x1684485856f0402 0x5360a68165844a)) (q (w 0x53410083370a11 0x104c2fa87e302ca 0x11401f8a1c829b 0x53448e8145145a) (w 0x8941b140c98192 0xfc61e414d808a 0x24620a6c631029a 0x51406487870232))))) (q (q (q (q (w 0x5362098025029a 0x1b6c37285ff0a2d 0x16542c241658ece 0x2e005862083cf) (w 0x29d45ec828912b9 0x59c3e687cb1592 0x10d421e83c500c2 0x58c419866d1bfa)) (q (w 0x10dc308843c82cf 0x4408c81670112 0x71c0fd800b0126 0x32cc16287590266) (w 0x79c1fb84b114fa 0x58c06487690d0a 0x462aa8019029a 0x32cc19383af02c9))) (q (q (w 0x442aa83f70bb2 0x442d281e68023 0xafc008c0c90ed2 0x53403b80688113) (w 0x168400880891636 0x1a6199804a8023 0x51415f408980e2 0x2a4447f89288127)) (q (w 0x24c47d85a10126 0xc8c657862e8127 0x97c3fb8a75160a 0x245c46a891d0d1e) (w 0x1c8c2ec88ff1252 0x191c00389110472 0x264c37e872b0e7a 0x2b540088557058a)))) (q (q (q (w 0x16841798a911232 0x51405340c98126 0x27e2049c0930192 0xcd4022804b1562) (w 0x16840088b1b068a 0x7cc11a40a78126 0xc8c4a8838d0266 0x1fdc53a8bd90ede)) (q (w 0x285c6098a1d176e 0x32611c872305e6 0x1314099881709c5 0x1d6424480b70a32) (w 0x41437d85570bb2 0x74c3ae40b78a82 0x23644ad82e1169a 0x4ec1a78c968233))) (q (q (w 0x4142a080b70232 0xb1439182f30192 0x2e12064c2390aae 0x2bcc53a81198292) (w 0x305c12f87f90fee 0x3244fc8a0b1402 0x12c4c989290472 0xcd4162801b13ce)) (q (w 0x443ad80030aae 0x188c04981630b42 0x170430d40c98e46 0x339401b826b0b52) (w 0xbb4068882504da 0x27ca01bc4b50162 0x4b20a6cb890392 0xd4403287cd1592))))))))) (q (q (q (q (q (q (q (q (w 0xbcc2d4893d03a6 0x41437d8a4d0e46 0x2a9c01b88f3140e 0x322c0a6895d0bea) (w 0x24c0b1820d1432 0x24a453080110b42 0x19605380c91322 0x12c21180b712ad)) (q (w 0x27fc4948335148e 0x440038a211306 0x24a053c0450126 0x99458340b78636) (w 0x18ec320828d0d3e 0x2dc12286610e86 0x29840a6895d154e 0x24a430687310806))) (q (q (w 0x2c6c4c88a431916 0x17d40328023014e 0x8e04985a10022 0x35340e081590329) (w 0x2b841b8836f016a 0x1962ec84570762 0x16a46fe8c6103bd 0x152c37a87190eb6)) (q (w 0x168450980230126 0x7cc01b820c814f 0x239c33d8b5a806f 0x1ccc0b1803718e6) (w 0x19541d988bb0faa 0x440538951142e 0x24c2a587190b42 0xd4447640a78046)))) (q (q (q (w 0x4142fa812d060a 0x1f5456480370bd2 0x195421c88bb1166 0x1ccc0b185a10022) (w 0x8c2a586f50e32 0x2d604980a7020a 0x24141e289971709 0xc04579865b135e)) (q (w 0x19ec0e987cd1656 0x4449d88f100de 0x8c2a586f50e32 0x1c1404980a7020a) (w 0x442d480b5006e 0x24c39981630b42 0x6c4948bf50046 0x1be01180a7044a))) (q (q (w 0x2d646c8aa512b5 0x2e240e485a90f79 0x195400d892914ba 0x894049854b0022) (w 0x2de0378023014e 0x77c11181c90609 0x29c082806f016e 0x24c3ad85f50a96)) (q (w 0x1be01186f50e32 0x2392053c01105ba 0x1ccc0b181d3006e 0x28042a181df129e) (w 0x24c08286f50e32 0x8c2d089f90eb6 0xde053806f0022 0x231402180211ca5))))) (q (q (q (q (w 0x29c1ad80371656 0x1ebc5648c411416 0x22cc4a782951056 0x77c46081dd1176) (w 0xbcc3ad80030872 0x89450086f50e32 0x27e408280230a86 0x24c2d0801100de)) (q (w 0xa3413280648043 0x183412287430c82 0x24143f98731161a 0x191c4b9873303e6) (w 0xdc2d48dda806f 0x8942a180211252 0x1bc4fc8973008a 0x442d080930046))) (q (q (w 0x1c09a4021859a 0x14fc4dd4023915e 0x30bc4fc40378e66 0xaf44854037806e) (w 0x8403140439bfa 0x196419804a808b 0x2d6a037c9f90cb6 0x322462089510392)) (q (w 0x37dc025807302da 0x272c50c890b13f2 0x366464440939066 0x37dc04988b7071a) (w 0x1bc022890b13f2 0x8461e89cb1432 0x3104644406f8022 0x2864037813b12a2)))) (q (q (q (w 0x844858c3d1396 0x84419406f808a 0x1be2d0806e8127 0x2e004800b166d) (w 0x29e6178c8b1231 0x1c6411180b5129d 0x84c1078250816b 0x43a05bc455025e)) (q (w 0x22ec3ea816b01de 0x1c64379873511f6 0x290a064c993014e 0x32e4118823919ee) (w 0x296447981d305c2 0x4c40648919127a 0x14644c9813302b2 0x122402587f30dc2))) (q (q (w 0x1d646cf8833091a 0x29c134837b1882 0x11403780211396 0xb142ec85a90022) (w 0x3262d2859508fa 0x7241cb867710f9 0x281c53088f30d2e 0x29c48c893d12ba)) (q (w 0x37a407f88d6821f 0x22ec3ea8c7902d6 0x1c6447d86f30e6a 0x1b2428c8133021e) (w 0x4b64c980a70912 0x1bba09ac2d311f5 0x4d463c8b2b0276 0x264c05387190de6)))))) (q (q (q (q (q (w 0x4ec494810e826b 0x71c09a891912ba 0x12c3f9812d0c0e 0x272c03780450022) (w 0x176400d85a90042 0x16942ca847d058a 0x32601088330192 0x4cc1168c63021d)) (q (w 0x1b943b185210c3e 0x1272087c2690dc6 0x31435a80a30d1a 0x296434084ad05c2) (w 0x1b6c08740a38ece 0x281c03982690146 0x23cc48c893d03a6 0x10a42568a588147))) (q (q (w 0x24a41e280a307c6 0x17ec30089d109c2 0x2b243df88511146 0x74c0b787cd0fa2) (w 0x29c1bd85a9127a 0x246403989910192 0x272c479804b140e 0x84022806f0126)) (q (w 0x1bc4e587450022 0x93a051c021008a 0xb6227802d0166 0xb411485250681) (w 0x1d9c3718753079a 0x5aa016c26906f6 0x4ec0e48c3b04de 0x26441c6828d12ba)))) (q (q (q (w 0x4bc01781928167 0x6f2017c45701c2 0x32540e4895d18c6 0xbc1288217045a) (w 0xb5c1e6827506ae 0x1d8c34380b30762 0x16a449e8697005a 0xdec22b85d9096a)) (q (w 0x264403780a709ba 0x281c022891900e6 0x1fcc05182030096 0x8413489cb0126) (w 0x844e589d10022 0x3400980b68147 0x764496400d802e 0x4e37989090ea2))) (q (q (w 0x1a64051878706d5 0x13742d4800d1252 0xdec134804500de 0x8dc0d540b38042) (w 0x272c05380b301b2 0x1bcc00880450042 0x2b2445d87ff08f6 0x196c03783251166)) (q (w 0x28c38c80930096 0x36411b81888167 0x11401089cb014e 0x22ec41586f30022) (w 0x1bc19288b31592 0x1c64049804b0cb6 0xe341b580b78146 0x12c16b82df0762))))) (q (q (q (q (w 0x11ec06486030126 0xdec022806f0b52 0x3e447c40c58042 0x1600280d901ea) (w 0x28403080d51325 0xcb410b822d04ba 0x9a418f82f104a2 0x182c5b2882c8143)) (q (w 0x1e943a484030e62 0x8dc5ca894903da 0x3bc34c80a10472 0x2dc2af81330006) (w 0xb5c06283b1071a 0x17ec30185a50166 0x3449480c90c02 0x20ac1bd826909ba))) (q (q (w 0x2b2400288bb0ffe 0x12c32d83251166 0x16a423d87190126 0x272c05380a30de6) (w 0x11403780110042 0x40c08488f8800b 0x29c002800101b2 0x4402280211396)) (q (w 0x2b2423d85a90de6 0x196c03783251166 0x28c38c80930096 0x3fc02384e08003) (w 0x44898a55126e 0x196c19288b31592 0x12c00889cb014e 0x24a405187190126)))) (q (q (q (w 0x1bc26e85a9001a 0x841bd8269008a 0xbc03583548003 0x70428883cd06a6) (w 0x2c401681f10762 0x1fcc4a78013035a 0x138c1e2811f098a 0x1bcc4e580a709c2)) (q (w 0x1d4430085fb0c06 0x344948a0b125a 0xdec13484dd0b52 0x22cc6148438800b) (w 0x448480051592 0x1bc02280210022 0x1c64049804b0192 0x16942ca847d0146))) (q (q (w 0x8944e58b1a8003 0x403784dd0042 0x160a185068003 0x20e2006c3e904ed) (w 0x204c47e892904c6 0xff42fe4011946a 0x1bec08281688027 0x42c18988b28043)) (q (w 0xbe39788c2805b 0x3272022ca4b146d 0x11ac21b404786f6 0x9a4023406b88e2) (w 0x191416a80b8808f 0x285a02fc05f080e 0x1e44012406f8f1a 0x28611c89808127))))))) (q (q (q (q (q (q (w 0x12a051c01d1431 0x6cc0cf40a7866a 0x123c05d40b38fba 0x9f4175857f01aa) (w 0x8a03fc07f03fa 0x19ac02540b78b3e 0x207453a80b28173 0x17ac3e740b3902a)) (q (w 0x14744ac84368177 0x1e5c1f1846909ae 0x2eac6be868d07a2 0x28ec39781b90eee) (w 0x18c3b7838d072e 0x224c411832912fe 0x4cc09d890f157a 0x252a062c9fd00ee))) (q (q (w 0x1b3451d862b0e5e 0xc74191838d072e 0x8e438c8329018a 0x8f2062c8931046) (w 0x1c51040e18ab2 0x239a07ac7231962 0x3e647488f30052 0x40e6c18d2d0765)) (q (w 0xd1207ac72501e9 0x14ec58f410980ee 0x47e0cd8146821f 0x1d3208bc793022d) (w 0x1c64543412d800e 0x4d60f2833e825f 0x18e20a6c72f0c4d 0x1cbc0af41658e5a)))) (q (q (q (w 0x59e2f5821082bf 0x2dda0b8c55502e1 0x1d3c47e41898e32 0x3ae2a580ea8327) (w 0x30a0cac6fb05cd 0x122c0c240c38e5e 0x66e00c81a6830b 0x78a0cfc01b08c1)) (q (w 0x2403f41a78aba 0x9e29580268013 0x2ba03fc7190ed9 0x6a40a34017802e) (w 0xbe0f4802e815f 0x25b20d4c54b0389 0x1b042de41ab820a 0x6ce174804a835b))) (q (q (w 0x12a0dec2e50095 0x19b402541c58cc2 0x776333804a83b3 0x12a043c0870095) (w 0x88402541df84ce 0x78e126824a8097 0x8ba0f3c24d0491 0x93433741ed849a)) (q (w 0x22e126808a83e3 0x2042046c24d0119 0x20ac0d48c9705f2 0x7f62a587351176) (w 0x7b2106c54b11bd 0x1e7c30e820f8556 0x83c30b42118dfe 0xa2c054420f8c3a))))) (q (q (q (q (w 0x18345b88c550bde 0x1fc452b8239148a 0x96445d87a30ffe 0x1c644f883250792) (w 0x4cc14c893f00e6 0x4ec4af8a2b026e 0x195c2a58e49078a 0x7c45f240a994b6)) (q (w 0x16b42f685210e62 0x2a450d84d1050e 0x392407583c507c6 0x104c52d86570e66) (w 0x28ac099893f0a96 0x1de2054c13b12be 0xf8c2dd832b13ee 0x140c5c3847d0462))) (q (q (w 0x15c428a832312c6 0x1aec3068a390e5a 0x1cd46628b710d7a 0x29d453888b9071a) (w 0x6c3e587d3116e 0x1c5c2a58a5b0cae 0x3ae5588a450286 0x1454109c59f08f9)) (q (w 0x1b9c06b42218ae2 0x15c43388775163a 0x2dc4431869b0bbe 0x291400d859f08fa) (w 0x5ac07785931562 0x152c0a1807301d6 0x35e5588a4516b2 0x3ae07f81d306bd)))) (q (q (q (w 0x1b9c36a812500f9 0x496003858080fb 0x8966468d0d0641 0x13606a804d01a1) (w 0x96450480d71455 0x164c23e40d18002 0xa94019813081af 0x197c30682cf091a)) (q (w 0x1da41fe87311906 0x283a019c3110aba 0x166c6be85430b5a 0x283c50f89fd04e6) (w 0x89e2a185370a96 0x8be113803f121d 0x65a11ac77704c5 0x28e411a8b1d013e))) (q (q (w 0x1cbc0a882570f1a 0x8bc5338a3503ea 0x8d204fc227121e 0x1e343b78a39071a) (w 0xb8434187f714ea 0x18418888eb145e 0x5f415d8b1300d2 0x27a0a8ca350e5e)) (q (w 0x18c0fa815102aa 0x89c487822f14ce 0x7b430f409f8a46 0x197c0f183d104fa) (w 0x147437486d903be 0x54578806b0e5e 0x55c0dc85190bd6 0xfc20a8c3ff00f6)))))) (q (q (q (q (q (w 0x187c25c81ed04fa 0x147c03583d1086e 0x1cbc28e86e90db2 0x6e428c85eb002a) (w 0x55c03d8abf07fe 0x46c08e815100d2 0x243c291809f0222 0x561178a67044e)) (q (w 0x1de4346838d1311 0x28bc32882390562 0x1d541f183fd0266 0x1cbc67381b90bca) (w 0x1ee6c5828680d7 0x14fc50785af0775 0x28da00ac01513fa 0x44600a809f866e))) (q (q (w 0x137a08dc9c7146d 0x28dc393811d8a46 0x174c6be4151802a 0x65e0dc897f0882) (w 0x23840efc5ad1af9 0x77a0f1c00702be 0x49c4cc41df8bd6 0x1eb40698bd4824f)) (q (w 0xeb41d5808d0472 0x28d43bd80a7071a 0x27f44878a2f07be 0x4b4249821f0266) (w 0x1c9c2688d9d0e0e 0x1c0458b80071206 0x57c4bf81df024e 0x23651b81e3000e)))) (q (q (q (w 0x5444fe8541141e 0x542918111121e 0x46e08d89fc8223 0x287c291890f0a6a) (w 0x28dc19b80150222 0x2ec0c94015802a 0x182410740bb92fe 0x35ec5828b871982)) (q (w 0x4841f98257102a 0x2ec51c8c9901de 0x285450f84d102be 0x24cc2918b69146e) (w 0x4463858623002a 0x1c9c3978a15143d 0x194c20981110243 0x1c2c05d8c988223))) (q (q (w 0xf8c68f8157174e 0x287c0af84d10222 0x540908b69142a 0x2ee29184130c46) (w 0x32641ef82570371 0x2e9c197870b162e 0x28bc088c4d11382 0x2da450a8a1f0176)) (q (w 0x5429184130242 0x2ec01f89fc8177 0x2ec01f81f08177 0x5429181110e66) (w 0x287c01f827a8177 0x37a01fc09f0176 0xfc03140bb89a2 0x11bc23481a6807f))))) (q (q (q (q (w 0x1ac0b38d7d01bf 0x28dc533853f13fa 0xfc5078523000e 0x31439c8c9c8223) (w 0xeec17986510e0a 0x316031810b0de6 0x28e44118af308bd 0x35f409989290312)) (q (w 0x2272090c97f032e 0x17bc0aa83a30dca 0x3144aa8aad151e 0x1ac39780630242) (w 0x14fc517823913fa 0x54499852314ce 0x27c088803f141e 0x5346be403f80d2))) (q (q (w 0x1e3451c832f0b56 0x271c51b8a3504e6 0x2c17f8d8880d7 0x240c53785ef1afa) (w 0x1c04268872f1a3e 0x1032005c00702be 0x3162278d890606 0x3146be80cf113d)) (q (w 0x1c040af89cb0016 0x27f42a58a37000e 0x243c00a852300d6 0x27f2005c4d1007e) (w 0x28dc29a8523138e 0x243c0058a1f0a6e 0x150408d400b807e 0x243c0058a0f0a86)))) (q (q (q (w 0x27f2005c523007e 0x1ecc50f872b023a 0x150c51b854102c6 0x2c3c38a3a802b) (w 0x272c51b803f946a 0xfc5348a3680d7 0x844053403f8a46 0x19a45888d150072)) (q (w 0x148c36e86df07aa 0x28dc00a8a0f00d6 0xe601f8a1f0a6e 0xe429b811d146d) (w 0x255201cc03f143e 0x16ec2f68771072e 0x1e5c09583e31206 0x209c415889511a2))) (q (q (w 0xbcc6bd81330646 0x1cf405c81af0472 0x28d4325868f1082 0x1cac2688a2f0e36) (w 0x28dc50f80070e02 0xe44fe854b0a6a 0x148c00a8a0f00d6 0x11200ac00b1476)) (q (w 0x28ec00a890f066e 0x1ccc04f400b8016 0xe60de824e802b 0x28dc27a83290775) (w 0x2640044015802a 0xfe1ae82f48013 0x3740c985871af9 0x28d432a860d13fa)))))))) (q (q (q (q (w 0x2fc51c832902ca 0x28bc51d864712fe 0x11651a86490f0e 0x64c64e85e51af9) (w 0x25fc5fc81650e0a 0x28e43c38a3b0652 0x35f2035ca350f1a 0xca44bf80471252)) (q (w 0xca44bf89288133 0x1e3451c87871476 0x13fc6be409f946a 0xca4035814d013e) (w 0x1e1c51d878d1472 0x1f3c50740bf946a 0xe0418689330216 0x22ec3d780bf06b2))) (q (q (w 0x1bd400582f30be6 0x1ac194814d0132 0x1e3451c87871476 0x11604f8045146a) (w 0x42035c23100fd 0x2fe43a78705193a 0x137400d87330023 0x1e2452e8cc5057e)) (q (w 0x88a03fc0450f26 0x104c082807f120a 0x74437980250a8a 0x331415f8c4112b6) (w 0x1143c9878914ba 0x11f4008814c80ff 0x245c03f80471252 0x331415f801b0e66)))) (q (q (q (w 0x1143c9878914ba 0xb42f9404789ba 0x16c464e893b06b2 0x442f2890508fa) (w 0x6c39987050326 0xafc01285450826 0x13743c48a5d198a 0x1143c9804700c6)) (q (w 0x331415f801b1252 0x1143c9878914ba 0xb649481ae8023 0x285a023c165035d) (w 0x331415f8011005a 0x1e243c9801b14ba 0x8e456d4011808a 0x22c458288bb1056))) (q (q (w 0x1fe00d8928808b 0x213204cc0010021 0x27e39785db06fe 0x2a7205fc54d0b11) (w 0xd641d881c70446 0x1c5418582f31182 0x17d45228a1b1236 0x31637a80990022)) (q (w 0xd943ea819d0761 0x17cc46088bb06b2 0x245c2e4871505e6 0x3143c68a171482) (w 0x1dcc35381bd00ca 0xdc482809916e2 0x18b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072801),(1,67),(2,28413003779752411122573332),(3,2040039),(4,779209607222534277),(5,15033172057),(6,886400735498763035596462563369),(7,117112150016204),(8,1835129),(9,9408879932815282159817),(10,123155570753623),(11,631416521322206814367086944308),(12,123709488275657),(13,163),(14,136353737678968),(15,10920940892388331790341),(16,217903138801741746367543582742),(17,981897982155620454),(18,917576),(19,4612122915425703338009),(20,123703179010133),(22,1148557007630540962),(23,9408839397120100630690),(24,9408960997607634895005),(25,1040449724912705663),(26,7674566192526900969608),(27,954873082366861401),(28,837766849014022184),(29,73753035303672658330419349),(30,138552827191382),(31,11363757363134139375636),(32,6896353544114934871747662380081172),(33,954848893110493205),(34,113945612425733335698358313),(35,1148557008704299221),(36,1135043459835043960),(37,11611185192),(38,7674638256168252833927),(39,1117009819066105908),(40,631423778013390787634328690889),(41,574469468081925472165463081012),(42,631425591586659710658405892252),(45,37782510927672060884000793),(46,1135033558257049705),(47,40878446666613352337753491002952319111),(49,1253428),(50,426024),(52,1253416),(53,6161757513354412802101),(55,116556622143572),(58,3992298951315386838975489700960858755685351440),(59,2072663),(61,77077544369090395008286877),(62,1130498624762978356),(63,140204712845519),(65,76171403447234030657413276),(67,110511187370024),(68,84117538611209),(69,7379346223155702169641),(70,42373686160250496016286160952893571168),(73,8389402696),(74,292180447484226824620203999240),(75,59243416400319521383055493),(76,2072697),(79,631418941572179510276503748808),(80,36574064795469740637495318),(81,136352931709012),(82,389300641935207681905832873525591345864708),(83,2039848),(84,245461759401818890235176282469130004105052207991414790),(85,62870046294216368882516103),(87,3210116308882205958173),(89,6267556739513480330990207780495380),(90,33233904871903579386868069718716260372),(91,8302016734999878762598),(92,16712015912),(93,1148557007697666261),(95,9408879932815282184399),(96,138548666638360),(97,77077507516136843392909465),(98,41709376433163507002262133574023585832),(99,631424381738367772259096199288),(100,139103322177751),(101,623989790068512244248914501785),(104,4564072063541119138767153475690521),(107,123709354000588),(108,6896306499370463381959342223949830),(109,102762974708232078596694035),(111,1040449725181534361),(112,1148541614467702937),(113,1148541615004565708),(114,140195182403647),(115,1117016416941178908),(116,8458052038851642004603280572973062),(117,299617156656046247330751586312),(118,9298113859841822761049),(120,1121520016971981000),(121,1135044003818774624),(122,1753207),(123,124824616379946375282081811),(124,9150598488138068394000),(125,138555177050236),(128,93091567993669817861349381),(129,299617156655992222279044161561),(132,16980582614),(134,2535519096039215818640572534669332),(135,954873082366664793),(137,136353737318520),(138,70125999554385140944257157),(139,136347025940567),(140,422001312835959619508395266920309451964441),(143,1531271707766267929),(145,10920936402532599889945),(146,16710942744),(148,117108525670452),(151,1396182409099517974),(152,9798992004),(154,7564070381167729320071),(156,11474397279238576349204),(160,126458199482487),(162,139103322169497),(163,8322211925),(164,51510160994871042077944828488549965849),(166,140203169374423),(167,139102852333725),(169,1117016416471720056),(173,1387177408733814804),(174,123709689569481),(175,9408875425917187055816),(176,31133049971380634846961684),(178,1148557008704299215),(179,9408879927867479810249),(180,2352977409606350870395089460576276),(184,1148541614467653792),(185,139654621560952),(191,12684861492),(192,1144040757578834022),(193,1967626490881102020949895972913181),(194,9408947490107824922790),(195,6247192627680624563893411040509956),(197,136347495702615),(198,35062058781549237331271705),(199,15237406969484752175126),(200,9002984003701568602245),(201,1148557008100319394),(202,1387155418501259293),(205,9187491980683735900320),(207,8523395679932774555780),(208,88517128732700),(209,9002853371271070253108),(212,36574286156382128652361745),(213,391859900986597401),(214,7261870235288784176543076104953894),(215,16980287694),(217,11879686184),(218,84628312650749450949697556),(219,9076870067985173766183),(221,74961702819324609671962744),(223,32704890422595256285538104873057226106021265702918),(226,15638257704),(235,1148536113151058067),(236,15638011944),(237,1135017065582633065),(238,128108608430120),(240,84627943648308485461057558),(243,95668719894569),(244,140200551743650),(245,1135043453593198689),(248,1117020816129196073),(252,16711868617),(254,11053922034191296219130084603974067848229511487513),(258,12013690932),(259,1391677159399276566),(260,11363757328498918924313),(261,36573843362474464247193631),(262,113643491678315166656962585),(265,123709689602254),(266,299617156656059776273454719001),(268,5679688754737789145721102657568776),(269,299615645461878242546534260756),(270,138004548583588),(272,1148544913673724094),(273,299616552193149952464716505108),(274,841892921712088517721867862036),(276,11611185204),(278,11074052148),(287,9150598488138068492316),(288,767611684758568441729719123974),(295,102266259734690),(296,9002857882567748780084),(297,15827828880634030923796),(298,138555109081185),(300,2007092),(304,2109588490735310581555671108599816),(305,16980230301),(312,16443416628),(319,84628386424209449347653654),(322,421996660355402969868866014368298032111638),(329,8264825944947502260245),(331,113950667338012690381062185),(334,981888633018662964),(337,9187451443338951557268),(339,933483862479563846361383772185),(340,29964084410450290624274734428778812914859222835208),(345,93997561472173032920522774),(346,9408839372927153725590),(347,127008023060646),(348,13209264929842041069615),(352,1144050652847808599),(353,487340844014216307173459593980685968523284),(354,1013428677844263057),(360,7859209280796557885492),(364,84628054391823321830498329),(365,9408852906269715587232),(369,56494542842847369607546476001073725446),(379,35062058781549237331288084),(382,77075441242078467832651828),(387,36573843357952170841579545),(389,9297843628468399939605),(393,15384980920974245797908),(394,8523409190731657134287),(395,765084727490359029293956694036),(396,10330568534579856220180),(398,170428463366166),(405,1017926228882333748),(408,86321663098932),(412,31133086873886977241194518),(413,136349642825769),(414,1148541614467686553),(417,855779047694802996),(418,16711860310),(420,9298118361792853803060),(421,86871619854359),(422,10330573020586223763463),(433,14362280022),(436,1315888260561409457991978091976343994809597956),(438,103915527094429),(445,16980090932),(447,9408852906269715611783),(451,136347764326487),(460,31435871735624143372361753),(466,3837386686477556195335),(476,32039670540121858879045636),(480,950348591616016516),(481,616554589065216422738263351321),(498,1148544363716395151),(508,84628054382809525103280133),(517,1481732661621325844),(524,1148541615004549255),(533,812120101089506725772176596997),(545,11363757328498919055401),(546,9298172442926566572048),(550,139654889177185),(552,9298258019017209553092),(554,932334193106534532),(561,11400231966485950660616),(562,1117010368754556953),(563,574474001738252496559116836999),(569,8681183309035657821821792917069844),(574,14631420108),(575,609136625549358438072846942343),(577,109959686398024),(579,299608088088941545586692374548),(588,139654889996384),(594,123314603042287727034376258),(595,89464680084040121072164881),(599,67103463518288104782012558),(603,574471886044236158666949558407),(609,15101182109),(623,136905708208329),(624,1531272257522401300),(628,1842030525603495980),(631,569520428339955512702639071392),(638,84628054391823321897607193),(640,12617996333166656798742),(644,631425893743940267971311108120),(649,138555176222816),(650,1148544913673773246),(652,999917878962077846),(663,1148541614467711129),(693,1121515609998917656),(696,1148544913673674942),(700,1040455223679312073),(705,262470492295739760873408970758),(710,1139528367697264668),(711,38219868970688424841669504184144355478),(712,138552693874844),(729,343040685466027991641699281211697637982344),(740,684608721716158485),(742,139654889087073),(744,1950163647850782745),(746,9408852905719623761991),(756,10330573038178409807879),(761,1693419987324829749),(793,35062058885139174781034516),(795,2941225),(798,3210116314929519992857),(807,37782178872765186451062813),(824,103915527094324),(826,1013431976446238880),(843,9150287705672744869909),(848,1144052852139630689),(851,131407076245678),(853,114852565098911132782813244),(873,299616552156256480810642956313),(875,17114833087),(899,1035942826683719814),(923,1134990676565172248),(925,1135044009858662472),(927,9408956494009014149240),(931,99136086568917154631327761),(940,1013428677844271263),(949,113643491687314119574593577),(955,1148557009710866622),(957,140203706269886),(958,131401304367238),(967,7637744766371566289032),(976,1117009262330716185),(977,1823994134176776196),(979,309511608144956658305802051592),(980,1148541614467752086),(982,279796514062316369574277357590),(983,3547445),(984,3247000778284088893447),(990,900805695502098460),(996,136354475270264),(1001,3514649),(1002,3547417),(1006,3514653),(1007,9408884439714182652111),(1008,3514655),(1012,9076770979996205965335),(1014,257522661258232982506991566870),(1015,11437512807084357656598),(1021,3481897),(1023,3547433),(1024,9408979025201760682172),(1027,136347965653089),(1028,19608405122490663825724948915696222233),(1029,1121518367436087446),(1032,33853833920188962826453008),(1033,17047683169),(1039,1148557009710989502),(1045,3547447),(1050,9408956494009484279928),(1054,138551887913032),(1057,138546988843105),(1059,14362288214),(1061,139654889193569),(1064,3481929),(1065,2941257),(1068,262474421489152474352848510994),(1070,89464975092337560468619289),(1073,140202833731759),(1077,35062649189963331958652948),(1084,84625951183758698876117000),(1088,28413003779760658869198873),(1093,1135017065381240904),(1098,3481959),(1099,84628386370159656816549910),(1103,138553499181212),(1104,9408807865323961368719),(1111,1117012568181407864),(1114,83571407331352),(1119,9150485859658302169097),(1120,299617156656059775173943246868),(1122,2454463747326441646688199405412374),(1123,3416445),(1124,16711122996),(1125,9298280545261616537801),(1129,28413003779759009400406038),(1133,3791296842547722409961443992853214910822268932),(1135,13872496542763081990185),(1136,9408960992110882447510),(1154,126457259958377),(1155,26599504284276740992450580),(1171,108210298305266003730644999),(1172,1148557007630491810),(1173,26599504284276740992434184),(1180,2352977417163207068572754769002516),(1185,8560262140434176311432),(1186,1148544913472446654),(1188,32038969419713175794016260),(1203,1148541615004549232),(1210,126457259827241),(1212,1022571721747150195846537592854),(1216,36574064795469740637470742),(1219,73752444949314401802985605),(1221,1144052860461187185),(1223,84629271867924987003453448),(1246,631417430082859085714297127046),(1250,1139533865322020892),(1251,140204444418249),(1252,138552828133500),(1253,2039860),(1259,84628054139608548155506696),(1266,136902620020760),(1269,1116994974048518160),(1305,138555176222744),(1311,37480611401557445557133340),(1330,954825249919787092),(1334,1387155418501259289),(1335,9408812373322977894598),(1336,3383639),(1338,3383607),(1340,292180447927016240232135835668),(1341,292180448775607011564763422742),(1344,140203706269907),(1348,1396163717401845791),(1358,1134995625105686558),(1365,10268639272),(1368,463918595274252313),(1372,1099008066618761380),(1376,1148555360443490463),(1380,3416405),(1382,139654687866904),(1383,8560262144832222838920),(1386,8053391384),(1395,37782178881774034973245469),(1398,1148541610709139598),(1400,8560262140434176327816),(1401,3416373),(1403,136903425425432),(1404,515045321926098099812703469702),(1405,9076811516241478590662),(1406,3514709),(1409,77076954032733892203765910),(1410,3383655),(1412,2454463750953809558977229491585032),(1413,1135023661914005588),(1421,1139547059529613432),(1422,17114325164),(1425,9224480049370997866674),(1426,116556756164692),(1427,139652204601428),(1432,127007888842916),(1439,84628386437713650757304337),(1441,1117016416941883512),(1444,12544182333624451244061),(1445,1099005859071565861),(1447,138548666441752),(1449,136905708339416),(1461,1148555905367113890),(1463,3514697),(1464,17047715961),(1465,139646366253153),(1471,1117002664724062233),(1473,99136086609449551411879961),(1474,1387155418031357977),(1475,119861063303365),(1477,9003056067342383816868),(1478,2695449),(1482,262463237744544753136515039236),(1487,2433305),(1488,287228688618555550912372457492),(1499,89464679944432381115809817),(1502,136347965694072),(1503,138555109138552),(1505,103064763441275221303656456),(1508,292188911588502819581324345364),(1511,12544348968460132958228),(1522,1135042911354323140),(1524,138552693170293),(1526,963880278937100359),(1528,1144050653183541361),(1529,1135043454063018097),(1532,1148557008704086178),(1534,9408852906269715513494),(1536,812120101089506725772176728081),(1538,116556756394068),(1539,86868935499799),(1543,71939277553794800009076881),(1544,1134986279256465449),(1548,103367511432038389325045782),(1551,1950163648924524585),(1552,16711024664),(1556,109959283810345),(1557,1134993975838171159),(1560,124825391327876395779301407),(1562,1148554257240096798),(1564,631425893744318622573121732728),(1565,287228688618465478920227725332),(1568,140204712845471),(1570,108203214796074095909396553),(1577,62871559003799854209179781),(1578,1148521270884950173),(1583,421967749342159459622477478531062644752388),(1585,9150553421901131186296),(1587,99139259480963673854910472),(1592,108203214755541699262603271),(1596,2454463750953809558968432324689928),(1601,130857387614409),(1602,812120101089506725772310945817),(1611,11437512777946292805657),(1614,1148557009576632508),(1618,886400735277397600362400391175),(1624,16644751479),(1628,2109588490735310590562870363340808),(1630,84628054184645643940839441),(1632,13208337187768711561257),(1639,9408965512754081022158),(1646,102763306749625409193877529),(1649,13872496543862660726837),(1651,1148538315999994054),(1652,9408852905719624155286),(1654,1076486768202145926),(1685,13208364209916567166983),(1688,1139472281932865557),(1696,84628054238688839737745430),(1699,16040902799),(1701,9408884439714182586569),(1712,9150292209824074612856),(1718,1148548761964232863),(1725,9076770979996205965462),(1729,11437512784544369205273),(1732,9002984002601856114836),(1748,74357461301979076927676551),(1761,1130525566757953671),(1766,1022632168554671295363698442262),(1780,711654505246302225),(1787,1117009261793714201),(1790,954848886466486293),(1800,1396163717401845785),(1813,84628054139606348796665864),(1814,11437445230549153341465),(1828,812120101089506725772176728089),(1831,2576128492272046993798198600974340),(1834,695755551375809803273168797718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2595794 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c74344804b1571 0x2644458024819f 0x53419e847c81bb 0x2724014806e8223) (w 0xa604c8011108e 0x37406780c50ef5 0x1b540a6847d0222 0x176c3978ccf0dc6)) (q (w 0x2645b880110052 0x4ec576895e80df 0x291448d80a10266 0x1752062c0110132) (w 0x237c05082970266 0x3143c686f11482 0x2dc42ed868d1a8e 0x185a050c0110132))) (q (q (w 0x257a067c68908de 0x46e522891b0da6 0x2843bd80cf1639 0x2645b880290bb6) (w 0x1bc39981f10022 0x333c36a86e30dca 0x11f401b85db0e5e 0x2dc40148111029a)) (q (w 0x1be48280110132 0x2b24528830b01b1 0x1bcc04c87351166 0x22c45828d2b00ca) (w 0x286c38a86f30e6a 0x362050c099148a 0x34ac03280cf820a 0x22cc4588ac9160a)))) (q (q (q (w 0x290448b87150e6a 0x1e343788a49142e 0x38423d868d0142 0x2645b880110052) (w 0x257c38a81028143 0x852081ca451236 0x290448b895b0e2a 0xe8c03281030f1a)) (q (w 0x176c050877b071a 0x4404c8b7101c2 0xdc48280dd0052 0x2645b8806f01c2) (w 0x2282050c0290022 0x2604062838d0266 0x8e458486ad008a 0x1c543798073041a))) (q (q (w 0x296c5228a1b1236 0xa404c8b7101c2 0x31544ad40458022 0xa44338893b03fa) (w 0x6b409180cf19ba 0x2c141f682d70572 0x2c2441587ff1592 0x22ec45988b1052e)) (q (w 0x237c38a823900e6 0x292450b8a41122e 0x6c022878d0de2 0x38423d872f0bb6) (w 0x2645b888630052 0x38401b80a10022 0xa406e890500de 0x116008809916e2))))) (q (q (q (q (w 0x71c0f982030169 0x6cc127406f8022 0x1dec1d887570d3a 0x360c4af40a18ef2) (w 0x1bc050838d0746 0x6c1858a6d06b2 0x1ebc415872f0bb6 0x76c38c87351176)) (q (w 0xdc50d86f31236 0x2dc4014804500d2 0x2d603280110132 0xe341d18d8312b5) (w 0x22ec1ac882b0142 0x6c39a806f1182 0x1bc401b872f0bb6 0x245c50b81050e32))) (q (q (w 0x2dc4014804500d2 0x1e3417980110132 0x12c5c540a1816a 0x1d5c23e869d049e) (w 0x1de44a2877b0daa 0x1382025c60d0036 0x2b243e9898f083e 0x4ec6c188231052)) (q (w 0x12c1c683a312b6 0x37408280a10c8e 0x285c01b872f0bb6 0xa40228069122e) (w 0x1c64008809916e2 0x1f7a05ac0b50f1a 0x28405a86470c1a 0x2dc4014804500ca)))) (q (q (q (w 0xe8c00440a18132 0x11f42608515005e 0x1564297833d033e 0x262ed801b01c2) (w 0xcea017c0990181 0x2405080b58e66 0x2645b88029008a 0x80c1a140c18022)) (q (w 0x2a410c8250818b 0x8dc10b893f153a 0x217407581a9095a 0x31460888f5176e) (w 0x1d5c34e824f0ce2 0x1de43bd86d50dce 0x2dc400d85f50e66 0x26452d80730022))) (q (q (w 0xa12054c7190de6 0xa3c4af80cf8276 0x2a41c68b1d0746 0x20ac3ea87ff16de) (w 0x1c6439a88bb1172 0x13d45288a1b0de6 0x2dc4014872f0bb6 0x4c2054c0110132)) (q (w 0x256c0eb807d1b52 0x23c407581a91276 0x1d5c34e824f018a 0x6c3bc877b0dca) (w 0x2dc439780110bb6 0x256a03ec7190132 0x2c741d1828f019e 0x20ac3ea807d071a)))))) (q (q (q (q (q (w 0x285c38c87351176 0x2a43c686f11492 0x1cc01b8c290182 0xa40228009005e) (w 0x374008809916e2 0xf7410e40378142 0x442022c6890456 0x224214407d81c2)) (q (w 0x58c303849f00ea 0x1d61f482010aca 0x16ec2f18c2b0a01 0x29c45828b6f00ea) (w 0xfa42f988b11172 0x1f44238533148a 0x226008809916e2 0x16ec2f18c070a01))) (q (q (w 0x29c45828b6f00ea 0x2fb42f988b11172 0x14cc044878d1482 0x2dc4008807d108e) (w 0x241401b80dd0132 0x2261d6877a80eb 0x2bec04f849309de 0x176c39784d10a9a)) (q (w 0xdc04c8b710022 0x2a61538a448143 0x2a43c682a71481 0x284423814119c6) (w 0x2dc403a802f0a96 0x19448280dd0132 0x1c543c68a4080eb 0x1cc1c68c790236)))) (q (q (q (w 0x1d643bd81c70a96 0x122424984ef005e 0x2bec03e809f0266 0x1cbc268854d0f52) (w 0x37404c8b710bb6 0x4403a8905006e 0xa5c2f18c2a80fb 0x20ac52283e90fde)) (q (w 0x178c60340a99176 0x29045f687ef052e 0x22ec41580a90f1a 0x211c0a085330ed6) (w 0x2645b886f500fa 0x4403a890501ba 0x2a65588a4480fb 0x2a43c68ab11481))) (q (q (w 0x18c01780a1108e 0x37404c807500fa 0x181c2c9844480eb 0x3f4462806f03a6) (w 0x168c0ed893f0e32 0x1ea409985db0a9a 0x24017854b006e 0x4404c8b7100ea)) (q (w 0x1142037c6f501ba 0x164c385860d170e 0x23040e386470c0e 0xbcc1b280fd090e) (w 0x1bc3c6893b0e32 0x176c2a685a3017e 0x152c01b87a90266 0x2dc403a8009005e))))) (q (q (q (q (w 0x1be06e80110132 0x30ac097407d80ca 0x88404c838d0746 0x17cc45d882b0143) (w 0x2645b8801103b6 0x211c2998075006e 0x42060c0dd00fa 0xdc04c8b710442)) (q (w 0x168c3de40c580ea 0x1f4c034802f05b2 0x256c097820b1052 0x3141c683a3180e) (w 0x2dc400880c10f1a 0x211c29980370132 0x1a603280dd00fa 0x2dc203ec59f0021))) (q (q (w 0x20ac00880990142 0x1ccc658876b1176 0x1aa050c8470a66 0x11f42b88185071a) (w 0x1f44b386070b26 0x1e3405a85650402 0x1bc42385330142 0x1d4396803701ba)) (q (w 0x30a4008809916e2 0x362406b406b80d2 0x2bec05f837f05a2 0x6c2ed84d10a9a) (w 0x344037c2710e5a 0x2645b8803700ea 0x18c017801100d2 0x145423e407d80d6)))) (q (q (q (w 0x204400f40a18ae2 0xbe44a48233197a 0xc8418e828f12b6 0x8841c68b1d0746) (w 0x20ac3ea87ff0632 0x292439a81431176 0x1f4658878d0de2 0xbc2a5806f108e)) (q (w 0x1a4614806b00c6 0x2dc400887330006 0x1d401b80dd0132 0x384061847c803f) (w 0x344844037867a 0x164674400d9222 0xd940ca40598c8a 0x181c2c9815c80d3))) (q (q (w 0x177c071406b8ac2 0xa4035c59f00d6 0x2dc400f801102e2 0xe34025406f8132) (w 0x4ec53d8a450c8e 0x3b438c821b0446 0x20c6fe8a1b12be 0xbc3c685db0e5e)) (q (w 0x104c04c80250052 0x7ec0e386f5003e 0x44037820103e6 0x164c6a5821280eb) (w 0xc1c323805d0c1a 0xbc3c6895f127e 0x7ec2098099004a 0x211c037820103e6))))))) (q (q (q (q (q (q (w 0x176008801f0032 0x3b4111407580ea 0x1e3432b8dfd12be 0x104c04c8025005e) (w 0x7ec0e386f5003e 0x1d4037820103e6 0x2645b8805d0022 0x26f4233851880bb)) (q (w 0x2914323857907fa 0x24fc07f821b0446 0x3b40e381fb03e6 0x15540b88a1b153a) (w 0xa4017878d0bb6 0x104c00885f5004a 0x2fa402e8063003e 0xa604c8b710132))) (q (q (w 0x2912037c05d00c9 0x32e410b82391662 0x304409e806d04c2 0x195c29b8a9d11ea) (w 0x17d4012802f0f1a 0x17403184130132 0x7c0148019108e 0x4410181c700de)) (q (w 0x7c014801100d6 0x287a008c09916e2 0x33b428b4015802a 0x1de43bd86e51b86) (w 0x2b423e401f8e5e 0xa602680d3013a 0xbe25d84b508f9 0x13651c8c4112a9)))) (q (q (q (w 0x1761d185ef003d 0xec43ab81b30071 0xf6404b40398ef2 0x257c0e8891a80df) (w 0x24a40a6814e80eb 0x327423e407d8036 0x6c4948705029a 0x11bc0ec86168107)) (q (w 0x1542dc84750dc6 0x5340b8805103f6 0x15609d827e80a3 0x11f200ac015121d) (w 0x1574673816715e2 0x25e1fe81dd010e 0x45426c84670781 0x15e41fe801317fa))) (q (q (w 0x98c2da40138aaa 0x1c140c98c9d0bca 0x2660b2801b17f2 0x64a009c1dd0025) (w 0x1f448f409d8036 0x5c400440ad9882 0xb6c23e40098402 0x20403740b58cea)) (q (w 0xd64041406f845a 0x30604c8082817f 0x183423f869d03cd 0xf4464182b70cbe) (w 0x19c2c140c38e5e 0x316179844280cf 0x642067c09b0b65 0x4ec4eb40d18e16))))) (q (q (q (q (w 0x35e00d802c81a7 0x19e21080670851 0x3761868a3f061d 0x386488864b1211) (w 0x29d43fd81490245 0x8e438d88151036 0x37657980dc81c7 0x36a2016c02d14c1)) (q (w 0x45f940eb8e62 0x3fe0008bbe81db 0xaa2081c3c90855 0x2872088c7fb10a2) (w 0x1e0c4a04115980a 0x1e2c016411b9276 0xdc5f8402d9432 0x296401bc14514be))) (q (q (w 0x4860048bf0823b 0xb600d802d14b1 0x29d462f802b1709 0x1f2c265836115e6) (w 0x2e8401089070f9a 0x4ec6a08393071e 0x2984620895d1876 0xb437d853d0f16)) (q (w 0x29644f68a4d05e6 0x246452180fd03aa 0x204a015c93d146e 0x12942fc402d808e) (w 0xd8444385bb09d2 0x843ea881f0992 0xe341c9838f1742 0x257461d813b00aa)))) (q (q (q (w 0xbcc4038a611882 0x75452c89ed149a 0x1e8437d873101fa 0x28dc015802d1432) (w 0x28dc0f58919127a 0xe4c06e402194b2 0x74402a8c3b0f9a 0x1f245308c4112ba)) (q (w 0x1d6c0cc8a4d05e6 0x41437d8a370f42 0x246401085af1432 0x8651b8a5903d6) (w 0xae26584c910b1 0x2b02016c1330129 0xb145a140478e5e 0x118c0ad40dd8a9a))) (q (q (w 0x4cc093c36501fa 0x22fc3d4873f1bd2 0x1e0c06e8a6111e6 0x452f89190a9a) (w 0x37649e8a590042 0x71409d8c350095 0x31143fa8a430482 0x40c06c87a308f6)) (q (w 0x2bf435786b10bd2 0x208c3e6884f1126 0xc5c36086cb0996 0x6543278313103a) (w 0x1be44f68a4d05e6 0x1e0c530836501fa 0x298439785db14b2 0x37450c8df70f06)))))) (q (q (q (q (q (w 0x452f8919127a 0x12e5038a590042 0x3761e4840b0205 0x38aa074c0e91045) (w 0x892081c8f3117e 0x1f343e58ac914ea 0x1843c781528257 0xe3409f812a825b)) (q (w 0x132c1e48039030e 0xc4c27184e106b2 0xbcc3e68af31592 0x54a095c01b020a) (w 0x207457e80d908f6 0x297c37c8a4d02b6 0x4146fb80210002 0x4b2097c9191432))) (q (q (w 0x4ec081816b0136 0x7a41d181b312ba 0x17a409783590072 0x28646fb81050256) (w 0x298439785db0b46 0x27b402581fb0f06 0x452f86f91232 0x6c5038a590042)) (q (w 0x4c02840398676 0x1e0c530872f0bb6 0x155452c800114be 0x6c01080390032) (w 0x6600d8b6a8027 0x1152010c01b06d9 0x6c17e40398036 0x6e00d80528097)))) (q (q (q (w 0x49a028c06d10f1 0xcec00940538276 0x1b60fd81ba8027 0x40e2688d7b035d) (w 0x3042dd83590305 0x35c50c8539013a 0x2984620895d039a 0x281c254893d0f92)) (q (w 0x29640f58a3714b2 0xf444a1409d946e 0x5340ec807f08fa 0x21c3c58a61012e) (w 0x2742ae8a3714b2 0x2cc186407f8026 0x8e439180c106b2 0x42c37d84dd05e6))) (q (q (w 0x28dc620895d039a 0x2964521878b14c2 0x28dc04e807f0146 0x274019807f927a) (w 0x37c45740338026 0xcc530816719ce 0x2742ae807f07fa 0xce51b82550026)) (q (w 0x297c09080370025 0xcc0098a59028a 0x297c0b88bf0806f 0x4c52c81450402) (w 0xee2019c033006e 0x1b2c493862d07ce 0x13845a483c9078e 0x208c449881d15fa))))) (q (q (q (q (w 0x1c8c1798313032a 0x2e5201bc5390216 0x358203fc091011e 0x10652680ef0082) (w 0x1e44019807d14bd 0x21e0b98a59146e 0x6ea047c013023a 0xcc043808f03ee)) (q (w 0x7ac04c80878026 0x28dc2a9808f82e6 0x2982048c01314b2 0x134452f878500f6) (w 0x24451b80870b5e 0x23c51b40338066 0x262a019c03314b2 0xcc04381450012))) (q (q (w 0x29c004ca590026 0x52409f80e88027 0x132c1f68e4e8067 0x221c2718c850bf2) (w 0x1f443ea8ac910a2 0x24ac0b783c70f9a 0x25203dc0dd00e6 0x8e45c2847b0066)) (q (w 0x24ec13182f301c6 0x1bec291803383aa 0x1c6c0398a4913d2 0x21e50280071482) (w 0x138c06c86cb1949 0x1f2c2508ac9160a 0x5bc03d84150f9a 0x1ee38d80731256)))) (q (q (q (w 0x172403d80871085 0x29044f48a49140a 0x2c9437d878b122e 0x1c4ba85510a46) (w 0x23e5e184e0810f 0x2144271802b1909 0x23c3e687d11592 0x214c033402b80e6)) (q (w 0x1b2c26483ed18e2 0x19e27180db01b2 0x20ac38d82390231 0xb8c642408f8f5e) (w 0xd34047885510d2 0x28bc51889dd0056 0x24637d8105000e 0x8ec3178637176d))) (q (q (w 0x128c27080d9082a 0x25c0478868812f 0x25d429180910d66 0x243c0828a3113ba) (w 0x154450786fb13fa 0x28bc38d8a350d1e 0x21e0038557010e 0x19c0e18c1f10d1)) (q (w 0x98c23d85ed0162 0x71c0f081330e46 0x25d437d802b02de 0x4140398523000e) (w 0x7544b089410b9a 0x2cfc0b788f703a2 0x1cc25486fb0056 0x29745058a1d020a)))))))) (q (q (q (q (q (q (q (w 0x24745238a3b14aa 0x1c0098975010e 0x242ab85510a46 0x744023895080cf) (w 0x207c3bb8800810f 0x29e40b4838d06b2 0x24617987230276 0x8e409d82b3192d)) (q (w 0x21c4a882f30e46 0x2fc18940879422 0x2b204bc0070f9a 0x25c0b781d103aa) (w 0x1c0398087020a 0x23e2043cc410e9e 0x20c03e8359006e 0xde11c89111226))) (q (q (w 0x13d404389110ad6 0x25d42a88523000e 0x2c2c50b407d800e 0x1e4452240838aa2) (w 0x294401540979482 0x330204cc4a90f22 0x264524802b082a 0x2b2458284e30d96)) (q (w 0x5bc49587cd0f96 0x2c0c353409980e6 0x17bc1d182b50ef6 0x2743c88074813b) (w 0x1c8c11c80950266 0x1d60e3810505e6 0x1c04b809900e6 0x148c04186fb020a)))) (q (q (q (w 0x8e4016809c8147 0x28c4ad82f30e46 0x25c04c81c703a2 0x1cc04186fb020a) (w 0x25d45a78523000e 0x24203ec07d000e 0x1cac620894f03a2 0x41437d800713fe)) (q (w 0x2463c88a088107 0x24244fc8a050106 0x1f62a8852300fa 0x7bc0d087a711d5) (w 0x4ec4aa804d013a 0x1c8c11c80950266 0x1360038a2f05e6 0x283c03980978526))) (q (q (w 0x4c03e890f13fa 0x148c2a8855700ce 0x2e45a940138012 0x19e00980090e56) (w 0x25046bd80fd0059 0x1c8c11c85af035e 0x13443c58a4705e6 0x1cc2a380070e56)) (q (w 0x287437d80d8805b 0x19cc34786911592 0xf8c5c18809109e 0x254099813f0a32) (w 0x151c17987230472 0x17b4131407d80e6 0x1540ea89611282 0x2954015807d02de))))) (q (q (q (q (w 0x1bec082878b148e 0x1c4ba802d164e 0xae25480730a8e 0x151c01580bb010d) (w 0x25409981028057 0x297438d82f30472 0x290403985470e56 0xb605d8d31000e)) (q (w 0x151c38d803300f5 0x27a40038a4100e6 0xce08286fb1492 0x285c019808714b9) (w 0x151c0038975005a 0x4ec04a402b8056 0x257c17987230472 0x1c3c88a4500ba))) (q (q (w 0x1fba016c0730a8e 0x225c0e889570e46 0x4cc0ac882b0faa 0x2384202803910aa) (w 0xf145c38e4914de 0xb407780d10546 0x25d426885cd02be 0xb62548547000e)) (q (w 0x255a019c02b0b99 0x1cc0e8895100ea 0x4ec3f740398a8e 0x29144af80558e46) (w 0x5bc3e5879114ea 0xe603985470072 0x17401c81051615 0xb401580070066)))) (q (q (q (w 0x1744ad402d8056 0x256a019c00703a2 0x1f2c53a805d00aa 0x2904039854702de) (w 0x225a01cc033000e 0xf8c0998427171a 0xf145c38a6f11c2 0xcc01c80ef0546)) (q (w 0x25d43c28a5d02be 0x296c0398547000e 0xe45b9403389a2 0x296c0198a17020a) (w 0x2472015c02b005a 0x2d3c01588b50176 0xac45a402d8056 0x247401b89108067))) (q (q (w 0x242c00389750066 0x245c39b802b005a 0x4c00480670056 0x27e2016c4830057) (w 0x282c05d810f0106 0x24240098009005a 0xac50280910056 0xb607e89c48057)) (q (w 0x8e404a87e9035d 0x2c268872b05e6 0x1c6c0168007145e 0x16840038a2f1476) (w 0xce0398499005b 0x4cc0e381270341 0x84a01bc80b0336 0x14c08d40398bb2)))))) (q (q (q (q (q (w 0x168c01b819b038e 0x3c403980090072 0x4c01685130066 0x19c03980090056) (w 0x245c2d080f2805b 0xac016891d121e 0x2264161402d8012 0x1c6c047823910d2)) (q (w 0x1a3c14980338df6 0x28bc51a8a3b141e 0x25d400589dd1462 0xb40648037800e) (w 0x24009802b00ce 0x17740f9858e8073 0x254099813b12c2 0x150417982390e46))) (q (q (w 0x6043c18a1d020a 0x14e0788073000e 0xfc080813706d1 0x38c04a8695018a) (w 0x1cc17982390066 0x1504082871b0df2 0x27a45248a5d142e 0xe428980531482)) (q (w 0x25d40158013006e 0xb4004800700ce 0x243c06480f2805b 0x4c016891d122e) (w 0x20f2016c0090056 0xb44fe8a0b0192 0x283a016c02b0026 0x3f40264033812e)))) (q (q (q (w 0x1cc005808d1266 0x4c033802d121e 0x1cc01980090056 0xac004800b121e) (w 0x2d2019c02d00ce 0x57c2ed801f075a 0xcc4fe401f800e 0x4c015802d003e)) (q (w 0x7e400483370012 0xb0451440098012 0x3fc51b40138012 0x28da009ca610026) (w 0x7458d401f81da 0x28a200ec00914be 0xb6004802b870e 0x632019c0fd0219))) (q (q (w 0x168c2b8893d071a 0xde0048a291686 0x2f245d081b108e5 0x41426381ab04a6) (w 0xdc00940399432 0x39a01bc9190df2 0xb401b803f86ca 0x45c51b8a43006f)) (q (w 0xe40048a2914b2 0x28a45268cb10286 0x119450380130ed2 0xb437c89190012) (w 0x1362b88b428073 0x24f44bc88150411 0xe8c6b685a30d1a 0xb4232801312ba))))) (q (q (q (q (w 0x281c01c864b07d2 0x28dc48c814305e6 0x29640048a29022e 0x119401980e680a7) (w 0xfc0048a290286 0x28dc48c802d00a6 0x29640048a29022e 0xfe2cf88348067)) (q (w 0xcc50c810510d5 0xb437c89190286 0x281c01c80091452 0x9c0248a18805b) (w 0xce0048a2914be 0x138c2b885d110d1 0x14ac327893d0986 0xdc50c8105098e))) (q (q (w 0x28a403b8a5f0df2 0x4c48c82f30012 0xb448c8033146e 0x245148a4300ee) (w 0x1dc024802c8067 0x28a201bc0091452 0x384201cc0090316 0x20ac3ea8473036a)) (q (w 0x138c5e4886915fa 0x286408284c70a56 0x50c00e86f9006e 0x4c3b48919149a) (w 0x28a40198721005a 0x9c0a3401d8012 0xbcc11c87ec804f 0xce555801c805b)))) (q (q (q (w 0x290a00fc039003d 0x205453a87ef009a 0x32c417b815b071a 0x1cfc4ae814b0df2) (w 0x24514801d0aca 0xcc0008a5f06ca 0x261a01bc039146e 0x2d0c385848d1502)) (q (w 0x22c2cf80c7106a 0x8042b28033017a 0x12601c8a37003a 0x181c3bd848d1685) (w 0xba026c2010aca 0x15942cf80c70b26 0x13dc052402f8402 0x1f843a38053884a))) (q (q (w 0x209c41483c510a2 0x2a04544828f09e6 0x134246838d163a 0x167c06384190982) (w 0x23cc25680490e16 0x41c0be8061005e 0x29344f6803701de 0x8045038a590cb2)) (q (w 0xcc39f895d0296 0xe451b85650026 0x39c0048a29003a 0x17a01bc039146e) (w 0x21bc118885118ce 0x149c2638c1911a6 0x123408888648093 0x173c30384c30082))))))) (q (q (q (q (q (q (w 0xb8425680490b76 0x296432c80bd00e2 0x290c3968d6103ee 0x1cfc4ae814b0672) (w 0x12d406340418a4e 0x23cc024c5a70986 0x290c306804100ab 0x1cfc4ae814b0672)) (q (w 0x7dc293817702f2 0x35b424d84c28083 0x2a2202ec3a315da 0x1a6c1c68111104e) (w 0x20d202fc72d0ae2 0x17c26140678b4e 0x1c402fc2e1095a 0x290c306865900eb))) (q (q (w 0x1744ae814b0672 0xbcc0098ae7127a 0x281c2938039146e 0x28a401b8a19028e) (w 0x1ee0198a590012 0x8458e83ab019d 0x23cc26188630ae2 0x290c58d817d00f6)) (q (w 0x1744ae814b0672 0x7dc65886fb0082 0x51c573893d003a 0xe451b82f30026) (w 0x281c01b8a190a4e 0x8601980091452 0x290c52c865900bd 0xbcc4ae814b0672)))) (q (q (q (w 0x245148039146e 0x1540308033140e 0x290c306802102f6 0x1744ae814b0672) (w 0x2b9c49e81f70026 0xbcc0198a070a4e 0x28a401b8a19028e 0x7401c8a370012)) (q (w 0xe3401f804c8043 0x740048a2905ee 0x452f83650df2 0x300201bc039146e) (w 0x20a442887e100a6 0x2a2414783c5104e 0x2a041c68b1d09e6 0x20d4260848d009a))) (q (q (w 0x12b4385859f018e 0x29344f688f300e2 0xcc32c80091452 0xdc08380ef0402) (w 0x742b2873f12ba 0x281c52c8039146e 0x28dc00e802f01ce 0x5d439f40378072)) (q (w 0x196403a88f2807f 0x257419c8a430c1a 0x149c573893d007e 0x2451482f30066) (w 0x297c09980371432 0x296400f8a610002 0xe451b8021140e 0x5d4024403f803a))))) (q (q (q (q (w 0x149c573893d007e 0x7c53080371432 0x28a4100800114be 0xe451b801d0012) (w 0x4cc52c82f3140e 0x15bc39f401f8042 0xe451b801d003e 0x1fc0d240218026)) (q (w 0x29d407b87dd0646 0x2bc40a881d071e 0x2864263810b00d2 0x452f806b06ca) (w 0x32c4179814b0402 0x245148a4d13da 0xe451b8033003a 0x25740e58013003e))) (q (q (w 0xce49e88f30042 0x2be40668057086d 0x31c2c8847708de 0x21425e856f005e) (w 0x7fc284802103fe 0x28dc00e81630066 0x4c00f84130072 0x15bc06584c28043)) (q (w 0x142403381f700d6 0x7dc00981630826 0x7401c8a370042 0x1e142264013803e) (w 0x4c0048108803b 0x126400e884a803f 0x50c72a401d803e 0x2401e402189fa)))) (q (q (q (w 0x244402d8a44805f 0x140728a788067 0x1cdc07e81430042 0x14b4019864b07d2) (w 0x160098337000e 0x140ea83370e6d 0x7c0178725003a 0x16c61040058026)) (q (w 0xbc296800514b6 0x24fa002c013003e 0x7c002893b0f22 0x140488a04800b) (w 0x2ac40534005803e 0x27f450f8007145e 0x140098009002a 0x4c0048344800b))) (q (q (w 0x7403b844c803b 0x1dc39d84de803f 0x7c00987270826 0x2b3200fc01d000a) (w 0x104c04940218f06 0x29a00fc01f000a 0x1f2c017ca750fde 0x50c0038a2f0e42)) (q (w 0xf8c3348ace8067 0x29c2b3864d0732 0x1c5178147141e 0xbc40a40378016) (w 0x5ac03080370412 0x2c17981430066 0x1c517872101fa 0x2408485128017)))))) (q (q (q (q (q (w 0x287c0058932805f 0x1400f8015146a 0xba002c0130012 0x4c002800b8bea) (w 0x1fbc18c89fe803f 0x205440e8a750fa6 0x1c9407e814302b6 0xd940098007003a)) (q (w 0xbe009801f014e 0xf92019c00b0025 0xd2c57685e30746 0x1b1435540378266) (w 0x231c44a800d1982 0xdc3f78823104e 0x1c8456a8783159a 0x1c07083650df2))) (q (q (w 0xd8c19b890907d2 0xcc00981250012 0xbc6108005005e 0x14ac573400d8026) (w 0xce0538012805f 0xe62b688cb09bd 0x50c103403d8eb6 0xfe179823902b6)) (q (w 0xfc50882f3005d 0x1c392836501fa 0x271c566402f807a 0x74017856d0f06) (w 0x104c01280130066 0x3600f8005001a 0x24b200fc5a10b19 0x24d40538ab10072)))) (q (q (q (w 0xbe19b88f9000e 0x10c01cc161014d 0x23e400f802f125e 0x24d40048931066e) (w 0x140068013000e 0x365328a0e800b 0x142d780a91411 0x1c0198009068a)) (q (w 0x16bc519401f8026 0x7e0098005003e 0x144a017c5af0009 0x159c01789c70d42) (w 0x51c0068013003e 0x360048013068a 0x4c006810914b5 0x12cc23e400d8012))) (q (q (w 0x4c005800c803f 0x287c006c7910017 0x2ac44fe402f8012 0x137a01ec007145e) (w 0xf5433485ad17ca 0x287c01e875b0ace 0x2c019800d0012 0xe6201ec013000a)) (q (w 0x1c520853112ea 0x4c0038a4117da 0x9201fc009144e 0xf451a803f0826) (w 0x3400a40258066 0x30840048025002b 0x142d180250026 0x283c1498038804b))))) (q (q (q (q (w 0x58c017800d145e 0x540128013000e 0x9c610400d8012 0x285c0048a270026) (w 0x360068025146a 0x560038ab11421 0x544fc80310229 0x283457b81fb0066)) (q (w 0x2c00280130012 0x27fa00ac00d004a 0xca013c0070c7a 0x7401383c31562) (w 0x9e00980150066 0x1e0c01680371599 0x4941f48007066e 0x9c1b189e50a4e))) (q (q (w 0x4c003800912ea 0xcc00a800d0016 0x181c2cb815c804f 0x15b40fd88810b76) (w 0xcc00a80050a56 0x740068013004e 0x7ec0188020802b 0x140098027002a)) (q (w 0x2902002c00d0016 0x285c08280070072 0x145138013004a 0x4c0028c210012) (w 0x261d18d6c800b 0x7a002c0110009 0x1e4014400b8972 0x360058c530262)))) (q (q (q (w 0x297a009c00500c5 0x5600280111192 0x4400a80010f91 0x7406b8a60803b) (w 0x144e580150022 0x54008802a802b 0x12da00fc0a7003b 0xf8c0948349113e)) (q (w 0x1144374839909e6 0x1cec1ea86690036 0x14c407d82591412 0x541a280131236) (w 0x291452d864d0a26 0x1400f801d000e 0x246c00a83450152 0x7c00e80070026))) (q (q (w 0x1e00a801d0212 0x1403180111231 0x63c0db831c8027 0x6e0088a58802b) (w 0x14032401d8f22 0x7600e8006803f 0x113c2498089018d 0xdfc04f8afb0e0e)) (q (w 0x2ef4530872f0bb6 0x134402780070c46 0x28a400e8a370a9a 0x2d0a010c0050022) (w 0x15340108a43062a 0x28a4268801d146e 0x2ef4003401d8022 0x4408940218022))))))))) (q (q (q (q (q (q (w 0x25741d18220804b 0x9e0ea81c9146e 0x1a6c3b9800f1645 0xe34190801505e2) (w 0x1cb430687250142 0x114c05b400f94ea 0x1e4451b800f089e 0x2984013816d0f96)) (q (w 0x9449e8a590042 0x50c5bf8ab11486 0x13c5038073003a 0x4c003801f0022) (w 0x144e54007800a 0x144e58006801f 0x5653a8dcc800f 0x30c1fe8ce70045))) (q (q (w 0x30e200eca4302ce 0x297c36b8a2906f6 0x9643c88813022e 0x272c008801b000a) (w 0x140374021800a 0x960a383448047 0x9e03c80810261 0xfec60782c90095)) (q (w 0x4d4055847d0136 0x140f28017004e 0xcc401181308053 0x79400b800d0052) (w 0x2862005c00b000a 0x14128400d8022 0x8e0028204802f 0x8a2014c00504b1)))) (q (q (q (w 0x14116402b800a 0xbe002829c805b 0xd0a018c0050655 0x140bf4033800a) (w 0xe60028330806f 0x28da002c0050345 0x2ac4503403d8022 0xec00b403f9452)) (q (w 0x6e007801a8077 0x84008800f146d 0x1bdc0df8bce8083 0x1262898a5e8087) (w 0x10401080110002 0x12e1fc88da8083 0x102026c00f1485 0x2c6a020c01b0f06))) (q (q (w 0x142012c9c9004a 0x1a5c47984a7173e 0x58c0b8806d0406 0x2572027ca610276) (w 0x8e4326804f0e7e 0x29845038555003a 0x7c009800d0022 0x8400d8041007a)) (q (w 0x1a6c261401d800e 0x5c3738775009f 0x1a7400c4051806e 0x6658e877b0ef2) (w 0x39240918b4b0c55 0x1acc3fd8851112a 0x38b43d688270d5a 0x1c8c09d86590052))))) (q (q (q (q (w 0x73c65c40538472 0xec43ab82d713d6 0x8e4029838d0ef2 0x37dc20981f11486) (w 0x4ec0398659000e 0x13c540805880a7 0xac02880390812 0xdc029860d0032)) (q (w 0x176c397802903f6 0xc400c403992ba 0xf1402680a10c1a 0x30ec4838043071a) (w 0x2f3c37b86c10f62 0x45648b050092 0x72406987cd0f96 0x4ec01c893d0d2e))) (q (q (w 0x37dc0b1800d12ba 0x4c00f801d00e6 0x29842ed872f149a 0x6c020803d0022) (w 0x2bb2000c0070042 0xcc022877d18c6 0xce00c80a101d6 0x704016802f0075)) (q (w 0x2746a38c6302b2 0xe8c003802903e2 0x11c3aa86e70dc6 0xe8c0f986e50066) (w 0x176c00080470012 0x104c0088a610e5e 0x10401e801f003a 0xd400240018042)))) (q (q (q (w 0x3e44f58061042e 0x12c465e825f04b6 0x5435387cb0fee 0x1a346a382d70592) (w 0x1c014877b0762 0x8e4514814301ea 0x7ec01b8a43007e 0x217c17d804a800b)) (q (w 0x76469845d0f96 0x183432f8d4b0985 0x1440778632805b 0x28a4014802d140e) (w 0xac00380250dee 0x24e2016c72d0032 0x1bdc0b1823f0d2e 0x28a4263852b004a))) (q (q (w 0xb6033802c805f 0x12f404d802701a9 0x5c07c89eb0046 0x4e43fd80ef094e) (w 0x2c74716802b104e 0x2984014838d073a 0x7ec01b80250dee 0x28a40a1895d005e)) (q (w 0xfc3268239001a 0x8400d803d0022 0x4c00f8041000e 0x30c400e40178002) (w 0x5c00285bb106a 0x2ac41cc83a507de 0xc52182390c9a 0x14ac5308a4d004a)))))) (q (q (q (w 0x50c4ae802f098e 0x28a40068013003e 0x8400d803d0022 0xb40008041000e) (w 0x298400f895d005e 0xf40088a290286 0x3400980010042 0x2a001c0070082)) (q (w 0x47c07c823f095e 0x543fb885f094e 0xe8c0f9868d1a8e 0x8e4326803f0012) (w 0x3d400f800d1486 0x178c0098a290286 0x40088a610006 0x8400d8041007a))) (q (q (w 0xf440184005800e 0xe8c00c80a10af6 0x14306872d0e7e 0x4453080030bc6) (w 0x4c0b1803d0002 0x3c0208021000e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h27 h64 h92 h96 h110 h114 h120
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2595794 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z822 96),Z4108,(R u96 Z822 96),(R u96 Z822 96)⟩,Z1801,(R u110 Z2472 110)⟩,⟨⟨Z180,Z3760,Z180,Z180⟩,(R u85 Z1062 85),(R u37 Z1969 37),Z2753⟩,⟨⟨Z473,Z3922,Z473,Z473⟩,(R Z1282 u91 91),Z2192,(R u121 Z2975 121)⟩,⟨⟨Z621,Z4003,Z621,Z621⟩,(R u96 Z1542 96),(R u37 Z2290 37),(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u114 Z922 114),Z4126,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1839,(R u114 Z2593 114)⟩,⟨⟨(R Z298 u69 69),Z3825,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1103 85),Z2016,Z2852⟩,⟨⟨Z500,Z3941,Z500,Z500⟩,(R (R u27 Z1364 27) u28 28),Z2222,(R u57 Z3013 57)⟩,⟨⟨(R Z695 u46 46),Z4022,(R Z695 u46 46),(R Z695 u46 46)⟩,(R u96 Z1588 96),(R u110 Z2367 110),Z3323⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨Z959,(R Z4150 u120 120),Z959,Z959⟩,(R u37 Z1873 37),Z2644⟩,⟨⟨Z376,Z3870,Z376,Z376⟩,(R u21 Z1144 21),(R Z2060 u120 120),(R u57 Z2921 57)⟩,⟨⟨Z521,Z3960,Z521,Z521⟩,(R u21 Z1455 21),Z2238,(R u57 Z3106 57)⟩,⟨⟨Z774,Z4041,Z774,Z774⟩,(R u101 (R u65 Z1703 65) 101),Z2387,Z3399⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨(R Z1015 u28 28),Z4166,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R u37 Z1911 37),(R u114 Z2677 114)⟩,⟨⟨(R u65 Z437 65),Z3904,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1201,(R Z2139 u46 46),(R u121 Z2938 121)⟩,⟨⟨(R Z564 u91 91),Z3980,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1517,Z2260,(R Z3183 u46 46)⟩,⟨⟨(R Z802 u32 32),Z4089,(R Z802 u32 32),(R Z802 u32 32)⟩,Z1760,Z2417,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4112,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1811,Z2488⟩,⟨⟨Z188,Z3767,Z188,Z188⟩,(R u85 Z1068 85),(R u101 Z1985 101),(R u114 Z2798 114)⟩,⟨⟨Z477,Z3928,Z477,Z477⟩,(R Z1309 u28 28),Z2196,(R u121 Z2979 121)⟩,⟨⟨Z645,Z4008,Z645,Z645⟩,Z1546,(R u110 (R u101 Z2307 101) 110),(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u114 Z927 114),Z4130,(R u114 Z927 114),(R u114 Z927 114)⟩,Z1843,Z2615⟩,⟨⟨(R Z326 u5 5),Z3833,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1108 85),Z2028,(R Z2856 u120 120)⟩,⟨⟨Z504,Z3947,Z504,Z504⟩,(R u96 (R u92 Z1431 92) 96),Z2226,(R u121 Z3027 121)⟩,⟨⟨(R u110 Z707 110),Z4027,(R u110 Z707 110),(R u110 Z707 110)⟩,(R u96 (R u92 Z1633 92) 96),(R u110 Z2371 110),Z3331⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z983 u91 91),(R Z4154 u120 120),(R Z983 u91 91),(R Z983 u91 91)⟩,(R u37 Z1882 37),Z2652⟩,⟨⟨Z395,Z3875,Z395,Z395⟩,(R u85 Z1159 85),(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨Z530,Z3964,Z530,Z530⟩,(R u21 Z1467 21),Z2242,(R u57 Z3118 57)⟩,⟨⟨Z778,(R Z4046 u120 120),Z778,Z778⟩,Z1727,Z2394,Z3412⟩⟩,⟨⟨⟨Z155,Z3715,Z155,Z155⟩,(R u92 Z1026 92),(R u110 (R u101 Z1933 101) 110),(R u114 Z2687 114)⟩,⟨⟨(R u65 Z449 65),Z3908,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1219 96),(R Z2143 u46 46),(R u121 Z2942 121)⟩,⟨⟨(R Z588 u28 28),Z3984,(R Z588 u28 28),(R Z588 u28 28)⟩,(R Z1523 u32 32),Z2264,Z3211⟩,⟨⟨Z808,(R Z4095 u120 120),Z808,Z808⟩,Z1773,Z2424,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4117,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1817,(R u114 Z2579 114)⟩,⟨⟨Z261,Z3784,Z261,Z261⟩,(R u21 Z1077 21),(R u101 Z1995 101),Z2812⟩,⟨⟨Z486,Z3933,Z486,Z486⟩,Z1313,Z2206,Z2999⟩,⟨⟨Z656,Z4012,Z656,Z656⟩,(R u27 Z1566 27),(R u101 Z2320 101),(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3602,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,Z4135,Z936,Z936⟩,Z1855,Z2620⟩,⟨⟨Z335,Z3858,Z335,Z335⟩,Z1128,Z2042,(R u64 Z2873 64)⟩,⟨⟨Z510,Z3951,Z510,Z510⟩,(R u92 Z1436 92),Z2230,(R u121 Z3039 121)⟩,⟨⟨Z734,Z4031,Z734,Z734⟩,(R (R u96 Z1656 96) u128 128),(R u110 Z2375 110),Z3341⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,Z4158,Z992,Z992⟩,(R u101 Z1890 101),Z2656⟩,⟨⟨Z403,Z3886,Z403,Z403⟩,(R u85 Z1169 85),(R u121 Z2093 121),(R u57 Z2929 57)⟩,⟨⟨Z542,Z3970,Z542,Z542⟩,(R u85 Z1487 85),Z2252,(R u121 Z3137 121)⟩,⟨⟨Z784,Z4079,Z784,Z784⟩,(R u114 Z1750 114),Z2401,Z3436⟩⟩,⟨⟨⟨Z160,Z3722,Z160,Z160⟩,(R u21 Z1044 21),(R u101 Z1937 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z460,(R Z3914 u120 120),Z460,Z460⟩,Z1235,(R u110 Z2161 110),(R u57 Z2947 57)⟩,⟨⟨(R u92 Z594 92),Z3993,(R u92 Z594 92),(R u92 Z594 92)⟩,(R u96 Z1530 96),Z2268,Z3237⟩,⟨⟨Z812,Z4099,Z812,Z812⟩,Z1785,Z2428,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z4121,Z894,Z894⟩,Z1822,(R u114 Z2589 114)⟩,⟨⟨Z285,Z3792,Z285,Z285⟩,(R u21 Z1083 21),(R u101 Z1999 101),Z2832⟩,⟨⟨Z495,Z3937,Z495,Z495⟩,(R u27 Z1355 27),Z2218,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z671,Z4016,Z671,Z671⟩,(R Z1577 u32 32),(R u110 Z2361 110),Z3318⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3612,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u27 Z945 27),Z4139,(R u27 Z945 27),(R u27 Z945 27)⟩,Z1867,Z2639⟩,⟨⟨(R Z350 u69 69),Z3863,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 Z1133 21),Z2050,(R u57 Z2916 57)⟩,⟨⟨Z516,Z3956,Z516,Z516⟩,(R u92 Z1440 92),Z2234,(R u92 Z3088 92)⟩,⟨⟨Z749,Z4037,Z749,Z749⟩,(R u37 (R u1 Z1677 1) 37),(R u110 Z2380 110),Z3375⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1001,(R Z4162 u120 120),Z1001,Z1001⟩,(R u101 Z1898 101),Z2666⟩,⟨⟨(R u1 Z414 1),Z3897,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1188,(R u121 Z2106 121),(R u121 Z2933 121)⟩,⟨⟨Z551,Z3976,Z551,Z551⟩,Z1500,Z2256,Z3155⟩,⟨⟨Z795,Z4083,Z795,Z795⟩,(R u114 Z1754 114),Z2413,Z3452⟩⟩,⟨⟨⟨Z174,Z3756,Z174,Z174⟩,(R u21 Z1057 21),(R u101 Z1941 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z466,Z3918,Z466,Z466⟩,(R u57 (R u27 Z1248 27) 57),Z2179,(R u57 Z2953 57)⟩,⟨⟨(R u92 Z607 92),Z3997,(R u92 Z607 92),(R u92 Z607 92)⟩,(R u96 Z1538 96),Z2272,(R Z3260 u128 128)⟩,⟨⟨(R u96 Z817 96),Z4103,(R u96 Z817 96),(R u96 Z817 96)⟩,Z1797,(R Z2457 u46 46),Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3521,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z823 96),Z4109,(R u96 Z823 96),(R u96 Z823 96)⟩,Z1808,(R u110 Z2474 110)⟩,⟨⟨Z182,Z3762,Z182,Z182⟩,(R u85 Z1064 85),(R u37 Z1970 37),(R Z2778 u50 50)⟩,⟨⟨Z474,Z3923,Z474,Z474⟩,Z1288,Z2193,(R u121 Z2976 121)⟩,⟨⟨Z622,Z4004,Z622,Z622⟩,Z1543,(R u37 Z2291 37),(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u114 Z924 114),Z4127,(R u114 Z924 114),(R u114 Z924 114)⟩,Z1840,Z2594⟩,⟨⟨Z300,Z3829,Z300,Z300⟩,(R u85 Z1105 85),Z2017,(R Z2853 u120 120)⟩,⟨⟨Z501,Z3942,Z501,Z501⟩,(R (R u27 Z1365 27) u28 28),Z2223,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z696 u46 46),Z4023,(R Z696 u46 46),(R Z696 u46 46)⟩,(R u96 Z1589 96),(R u110 Z2368 110),Z3325⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z969,Z4151,Z969,Z969⟩,(R u37 Z1875 37),Z2645⟩,⟨⟨Z377,Z3871,Z377,Z377⟩,Z1154,(R Z2061 u120 120),(R u57 Z2922 57)⟩,⟨⟨(R u27 Z522 27),Z3961,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u21 Z1456 21),Z2239,(R u57 Z3111 57)⟩,⟨⟨Z775,Z4043,Z775,Z775⟩,(R u101 (R u65 Z1704 65) 101),Z2388,Z3401⟩⟩,⟨⟨⟨Z149,Z3710,Z149,Z149⟩,⟨(R u92 Z1017 92),Z4167,(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R u37 Z1912 37),Z2681⟩,⟨⟨(R u65 Z440 65),Z3905,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1206 u32 32),(R Z2140 u46 46),(R u121 Z2939 121)⟩,⟨⟨Z565,Z3981,Z565,Z565⟩,Z1518,Z2261,(R u110 Z3192 110)⟩,⟨⟨Z804,Z4090,Z804,Z804⟩,Z1765,Z2418,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4113,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1813,(R Z2511 u50 50)⟩,⟨⟨Z190,Z3769,Z190,Z190⟩,(R u85 Z1069 85),(R u101 Z1986 101),(R Z2803 u120 120)⟩,⟨⟨Z478,Z3929,Z478,Z478⟩,(R Z1310 u28 28),Z2198,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z647,(R Z4009 u120 120),Z647,Z647⟩,Z1551,(R u110 (R u101 Z2310 101) 110),(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u114 Z928 114),Z4131,(R u114 Z928 114),(R u114 Z928 114)⟩,Z1844,Z2616⟩,⟨⟨Z331,Z3835,Z331,Z331⟩,(R u85 Z1109 85),Z2029,(R u64 Z2861 64)⟩,⟨⟨Z505,Z3948,Z505,Z505⟩,(R u96 (R u92 Z1432 92) 96),Z2227,(R u121 Z3028 121)⟩,⟨⟨(R u110 Z715 110),Z4028,(R u110 Z715 110),(R u110 Z715 110)⟩,(R u96 (R u92 Z1637 92) 96),(R u110 Z2372 110),Z3335⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z984 u91 91),(R Z4155 u120 120),(R Z984 u91 91),(R Z984 u91 91)⟩,(R u37 Z1885 37),Z2653⟩,⟨⟨Z400,Z3876,Z400,Z400⟩,(R u85 Z1166 85),(R u57 Z2074 57),(R u57 Z2926 57)⟩,⟨⟨(R u27 Z531 27),Z3967,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1470,Z2243,(R u57 Z3124 57)⟩,⟨⟨Z779,Z4047,Z779,Z779⟩,Z1730,Z2395,Z3432⟩⟩,⟨⟨⟨Z156,Z3716,Z156,Z156⟩,(R u92 Z1029 92),(R u101 Z1934 101),(R u114 Z2688 114)⟩,⟨⟨(R u65 Z450 65),Z3909,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1222 96),(R u110 Z2150 110),(R u121 Z2944 121)⟩,⟨⟨(R Z589 u28 28),Z3990,(R Z589 u28 28),(R Z589 u28 28)⟩,(R Z1524 u32 32),Z2265,(R u64 Z3221 64)⟩,⟨⟨(R u96 Z809 96),(R Z4096 u120 120),(R u96 Z809 96),(R u96 Z809 96)⟩,Z1774,Z2425,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4118,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1818,(R u114 Z2580 114)⟩,⟨⟨Z262,Z3786,Z262,Z262⟩,(R u21 Z1078 21),(R u101 Z1996 101),Z2813⟩,⟨⟨Z489,Z3934,Z489,Z489⟩,(R Z1314 u28 28),Z2207,(R u57 Z3000 57)⟩,⟨⟨(R Z666 u69 69),Z4013,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u27 Z1570 27),(R u110 Z2356 110),(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3603,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z941 27),Z4136,(R u27 Z941 27),(R u27 Z941 27)⟩,Z1859,Z2626⟩,⟨⟨Z336,Z3859,Z336,Z336⟩,Z1129,Z2044,(R u64 Z2879 64)⟩,⟨⟨Z512,Z3952,Z512,Z512⟩,(R u96 (R u92 Z1437 92) 96),Z2231,Z3052⟩,⟨⟨Z736,Z4032,Z736,Z736⟩,Z1659,(R u110 Z2376 110),Z3351⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3658,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,Z4159,Z993,Z993⟩,(R u101 Z1891 101),Z2657⟩,⟨⟨Z404,Z3892,Z404,Z404⟩,(R u85 Z1170 85),(R u121 Z2096 121),(R u121 Z2930 121)⟩,⟨⟨Z543,Z3971,Z543,Z543⟩,(R u85 Z1490 85),Z2253,(R u121 Z3138 121)⟩,⟨⟨Z788,Z4080,Z788,Z788⟩,Z1751,Z2406,Z3437⟩⟩,⟨⟨⟨Z161,Z3724,Z161,Z161⟩,(R u21 Z1046 21),(R u101 Z1938 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z462,Z3915,Z462,Z462⟩,(R u57 (R u27 Z1239 27) 57),Z2167,(R u57 Z2949 57)⟩,⟨⟨(R u92 Z599 92),Z3994,(R u92 Z599 92),(R u92 Z599 92)⟩,Z1532,Z2269,Z3252⟩,⟨⟨(R u96 Z813 96),Z4100,(R u96 Z813 96),(R u96 Z813 96)⟩,Z1787,Z2430,Z3496⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3568,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,Z4122,Z897,Z897⟩,Z1828,(R u114 Z2590 114)⟩,⟨⟨Z287,Z3817,Z287,Z287⟩,(R u21 Z1084 21),(R u101 Z2000 101),Z2849⟩,⟨⟨Z496,Z3938,Z496,Z496⟩,(R u27 Z1358 27),Z2219,(R u57 Z3010 57)⟩,⟨⟨Z674,Z4017,Z674,Z674⟩,(R u96 Z1582 96),(R u110 Z2362 110),Z3319⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z946,Z4140,Z946,Z946⟩,Z1868,Z2641⟩,⟨⟨(R Z352 u69 69),Z3864,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1140 21),Z2052,(R u57 Z2917 57)⟩,⟨⟨(R u27 Z518 27),(R Z3957 u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u92 (R Z1444 u91 91) 92),Z2235,(R u92 Z3098 92)⟩,⟨⟨Z771,Z4038,Z771,Z771⟩,(R u37 (R u1 Z1678 1) 37),Z2382,Z3384⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1011 u28 28),(R Z4163 u120 120),(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R u101 (R Z1904 u69 69) 101),Z2667⟩,⟨⟨(R u1 Z421 1),Z3899,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1189,Z2112,(R u121 Z2935 121)⟩,⟨⟨Z556,(R Z3977 u120 120),Z556,Z556⟩,Z1506,Z2257,Z3158⟩,⟨⟨(R Z798 u32 32),Z4084,(R Z798 u32 32),(R Z798 u32 32)⟩,(R u114 Z1755 114),Z2414,Z3454⟩⟩,⟨⟨⟨Z176,Z3757,Z176,Z176⟩,(R u21 (R Z1059 u5 5) 21),Z1958,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z469,Z3919,Z469,Z469⟩,(R u57 (R u27 Z1251 27) 57),Z2187,(R u57 Z2956 57)⟩,⟨⟨(R u92 Z611 92),Z3998,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u96 Z1539 96),Z2273,(R Z3261 u128 128)⟩,⟨⟨(R u96 Z819 96),Z4104,(R u96 Z819 96),(R u96 Z819 96)⟩,Z1798,(R u110 Z2462 110),Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3522,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z830,(R Z4110 u120 120),Z830,Z830⟩,Z1809,(R u110 Z2476 110)⟩,⟨⟨Z185,Z3763,Z185,Z185⟩,(R u85 Z1065 85),(R u37 Z1972 37),(R u114 Z2796 114)⟩,⟨⟨Z475,Z3926,Z475,Z475⟩,Z1296,Z2194,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R Z640 u5 5),Z4006,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1544,(R u37 Z2296 37),(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u114 Z925 114),Z4128,(R u114 Z925 114),(R u114 Z925 114)⟩,Z1841,Z2598⟩,⟨⟨Z305,Z3830,Z305,Z305⟩,(R u85 Z1106 85),Z2019,(R Z2854 u120 120)⟩,⟨⟨Z502,Z3943,Z502,Z502⟩,(R (R u27 Z1366 27) u28 28),Z2224,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z697 u46 46),Z4024,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1595,(R u110 Z2369 110),Z3327⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z972,Z4152,Z972,Z972⟩,(R u37 Z1876 37),Z2646⟩,⟨⟨Z378,Z3872,Z378,Z378⟩,(R u85 Z1156 85),Z2064,(R u57 Z2923 57)⟩,⟨⟨(R u27 Z524 27),Z3962,(R u27 Z524 27),(R u27 Z524 27)⟩,(R u21 Z1461 21),Z2240,(R u57 Z3112 57)⟩,⟨⟨Z776,Z4044,Z776,Z776⟩,Z1712,Z2389,Z3403⟩⟩,⟨⟨⟨Z150,Z3712,Z150,Z150⟩,(R u92 Z1020 92),(R u37 Z1915 37),Z2682⟩,⟨⟨(R u65 Z443 65),Z3906,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1213 96),Z2141,(R u121 Z2940 121)⟩,⟨⟨Z574,Z3982,Z574,Z574⟩,Z1519,Z2262,(R u110 Z3204 110)⟩,⟨⟨Z805,Z4092,Z805,Z805⟩,Z1770,Z2420,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3534,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4114,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1814,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z191,Z3773,Z191,Z191⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),Z2806⟩,⟨⟨Z479,Z3930,Z479,Z479⟩,(R Z1311 u28 28),Z2201,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z648,(R Z4010 u120 120),Z648,Z648⟩,Z1553,(R u110 (R u101 Z2311 101) 110),(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u114 Z929 114),Z4132,(R u114 Z929 114),(R u114 Z929 114)⟩,Z1846,Z2618⟩,⟨⟨Z333,Z3841,Z333,Z333⟩,(R u85 Z1111 85),Z2030,(R u64 Z2868 64)⟩,⟨⟨Z506,Z3949,Z506,Z506⟩,(R u96 (R u92 Z1433 92) 96),Z2228,(R u121 Z3036 121)⟩,⟨⟨(R u110 Z717 110),Z4029,(R u110 Z717 110),(R u110 Z717 110)⟩,(R u96 (R u92 Z1638 92) 96),(R u110 Z2373 110),Z3337⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3652,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z4156,Z989,Z989⟩,(R u37 (R Z1888 u5 5) 37),Z2654⟩,⟨⟨Z401,Z3879,Z401,Z401⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R u57 Z2927 57)⟩,⟨⟨(R u27 Z532 27),Z3968,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u85 Z1481 85),Z2250,Z3129⟩,⟨⟨Z781,Z4048,Z781,Z781⟩,(R Z1735 u50 50),Z2399,Z3433⟩⟩,⟨⟨⟨Z158,Z3718,Z158,Z158⟩,(R u92 Z1033 92),(R u101 Z1935 101),(R u114 Z2689 114)⟩,⟨⟨Z455,Z3912,Z455,Z455⟩,(R u96 Z1225 96),(R u110 Z2154 110),(R u121 Z2945 121)⟩,⟨⟨(R Z590 u28 28),Z3991,(R Z590 u28 28),(R Z590 u28 28)⟩,(R u96 Z1527 96),Z2266,Z3227⟩,⟨⟨Z810,Z4097,Z810,Z810⟩,Z1775,Z2426,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4119,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1819,(R u114 Z2583 114)⟩,⟨⟨(R Z270 u5 5),Z3789,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1081 21),(R u101 Z1997 101),Z2824⟩,⟨⟨Z491,Z3935,Z491,Z491⟩,(R u92 Z1328 92),Z2214,(R u57 Z3001 57)⟩,⟨⟨(R Z669 u69 69),Z4014,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u27 Z1571 27),(R u110 Z2358 110),(R u64 (R Z3288 u32 32) 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3608,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,(R Z4137 u120 120),Z943,Z943⟩,Z1865,Z2630⟩,⟨⟨Z346,Z3861,Z346,Z346⟩,(R u21 Z1130 21),Z2046,Z2882⟩,⟨⟨Z513,Z3954,Z513,Z513⟩,(R u96 (R u92 Z1438 92) 96),Z2232,(R Z3076 u28 28)⟩,⟨⟨Z743,Z4033,Z743,Z743⟩,(R u37 (R u1 Z1666 1) 37),(R u110 Z2377 110),Z3352⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3660,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,Z4160,Z995,Z995⟩,(R u101 Z1894 101),Z2664⟩,⟨⟨Z405,Z3895,Z405,Z405⟩,(R u85 Z1171 85),(R u121 Z2100 121),(R u121 Z2931 121)⟩,⟨⟨Z545,Z3972,Z545,Z545⟩,(R u85 Z1493 85),Z2254,(R u121 Z3143 121)⟩,⟨⟨Z790,Z4081,Z790,Z790⟩,(R u114 Z1752 114),Z2409,Z3439⟩⟩,⟨⟨⟨Z162,Z3752,Z162,Z162⟩,(R u21 Z1048 21),(R u110 (R u101 Z1939 101) 110),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z463,Z3916,Z463,Z463⟩,(R u57 Z1242 57),Z2170,(R u57 Z2950 57)⟩,⟨⟨(R u92 Z601 92),Z3995,(R u92 Z601 92),(R u92 Z601 92)⟩,Z1536,Z2270,(R Z3258 u128 128)⟩,⟨⟨(R u96 Z815 96),Z4101,(R u96 Z815 96),(R u96 Z815 96)⟩,Z1788,Z2435,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3569,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z906 u50 50),Z4123,(R Z906 u50 50),(R Z906 u50 50)⟩,Z1831,(R u114 Z2591 114)⟩,⟨⟨Z288,Z3820,Z288,Z288⟩,(R u21 Z1086 21),Z2009,Z2850⟩,⟨⟨Z497,Z3939,Z497,Z497⟩,(R (R u27 Z1362 27) u28 28),Z2220,(R u57 Z3011 57)⟩,⟨⟨Z683,Z4020,Z683,Z683⟩,(R u96 Z1583 96),(R u110 Z2365 110),Z3321⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z954 27),Z4148,(R u27 Z954 27),(R u27 Z954 27)⟩,Z1869,Z2642⟩,⟨⟨Z353,Z3866,Z353,Z353⟩,(R u21 Z1142 21),Z2055,(R u57 Z2918 57)⟩,⟨⟨Z519,Z3958,Z519,Z519⟩,(R u21 Z1449 21),Z2236,(R Z3099 u128 128)⟩,⟨⟨Z772,Z4039,Z772,Z772⟩,(R u101 (R u65 Z1692 65) 101),Z2383,Z3385⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1013 u28 28),(R Z4164 u120 120),(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1905,(R u114 Z2675 114)⟩,⟨⟨Z429,Z3900,Z429,Z429⟩,Z1194,Z2117,(R u121 Z2936 121)⟩,⟨⟨(R Z559 u91 91),Z3978,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1507,Z2258,(R u64 Z3162 64)⟩,⟨⟨(R Z800 u32 32),Z4085,(R Z800 u32 32),(R Z800 u32 32)⟩,(R u114 Z1757 114),Z2415,Z3456⟩⟩,⟨⟨⟨Z177,Z3758,Z177,Z177⟩,(R u85 Z1060 85),(R u37 Z1959 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z471,Z3920,Z471,Z471⟩,(R u121 Z1268 121),Z2188,(R u121 Z2973 121)⟩,⟨⟨Z613,Z3999,Z613,Z613⟩,(R u96 Z1540 96),Z2274,(R Z3262 u128 128)⟩,⟨⟨(R u96 Z820 96),Z4105,(R u96 Z820 96),(R u96 Z820 96)⟩,Z1799,(R u110 Z2463 110),Z3514⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3524,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4111,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1810,(R Z2486 u128 128)⟩,⟨⟨Z187,Z3764,Z187,Z187⟩,(R u85 Z1066 85),(R u37 Z1973 37),(R u114 Z2797 114)⟩,⟨⟨Z476,Z3927,Z476,Z476⟩,Z1305,Z2195,(R u121 Z2978 121)⟩,⟨⟨(R Z644 u5 5),Z4007,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1545,(R u110 (R u101 Z2304 101) 110),(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3577,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R Z4129 u120 120),Z926,Z926⟩,Z1842,Z2604⟩,⟨⟨Z308,Z3832,Z308,Z308⟩,(R u85 Z1107 85),Z2025,(R Z2855 u120 120)⟩,⟨⟨Z503,Z3944,Z503,Z503⟩,(R u27 Z1367 27),Z2225,(R u121 Z3026 121)⟩,⟨⟨(R u110 Z704 110),Z4025,(R u110 Z704 110),(R u110 Z704 110)⟩,Z1599,(R u110 Z2370 110),Z3328⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z981,Z4153,Z981,Z981⟩,(R u37 Z1879 37),Z2647⟩,⟨⟨Z391,Z3874,Z391,Z391⟩,(R u85 Z1158 85),(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨(R u27 Z528 27),Z3963,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u21 Z1462 21),Z2241,(R u57 Z3117 57)⟩,⟨⟨Z777,Z4045,Z777,Z777⟩,Z1723,Z2390,Z3410⟩⟩,⟨⟨⟨Z151,Z3713,Z151,Z151⟩,(R u92 Z1024 92),(R u101 Z1932 101),Z2683⟩,⟨⟨(R u65 Z446 65),Z3907,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1216 96),(R Z2142 u46 46),(R u121 Z2941 121)⟩,⟨⟨(R Z586 u28 28),Z3983,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1521 u32 32),Z2263,(R Z3206 u128 128)⟩,⟨⟨(R u96 Z806 96),Z4093,(R u96 Z806 96),(R u96 Z806 96)⟩,Z1771,Z2421,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4115,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1815,(R u114 Z2574 114)⟩,⟨⟨Z258,Z3774,Z258,Z258⟩,Z1076,(R u101 Z1988 101),Z2811⟩,⟨⟨Z480,Z3931,Z480,Z480⟩,(R Z1312 u28 28),Z2205,(R u121 Z2982 121)⟩,⟨⟨Z650,Z4011,Z650,Z650⟩,(R u27 Z1565 27),(R u101 Z2316 101),(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3598,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z930,Z4134,Z930,Z930⟩,Z1850,Z2619⟩,⟨⟨Z334,Z3854,Z334,Z334⟩,(R u85 Z1112 85),Z2031,(R u64 Z2870 64)⟩,⟨⟨Z507,Z3950,Z507,Z507⟩,(R u92 Z1435 92),Z2229,(R u121 Z3037 121)⟩,⟨⟨Z718,(R Z4030 u120 120),Z718,Z718⟩,(R u96 (R u92 Z1644 92) 96),(R u110 Z2374 110),Z3339⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3653,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,Z4157,Z990,Z990⟩,(R u101 Z1889 101),Z2655⟩,⟨⟨Z402,Z3881,Z402,Z402⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R u57 Z2928 57)⟩,⟨⟨Z539,Z3969,Z539,Z539⟩,(R u85 Z1484 85),Z2251,(R u121 Z3132 121)⟩,⟨⟨Z782,Z4049,Z782,Z782⟩,(R Z1737 u50 50),Z2400,Z3434⟩⟩,⟨⟨⟨Z159,Z3721,Z159,Z159⟩,(R u92 Z1035 92),(R u110 (R u101 Z1936 101) 110),(R Z2698 u120 120)⟩,⟨⟨Z459,Z3913,Z459,Z459⟩,(R Z1231 u120 120),(R u110 Z2156 110),Z2946⟩,⟨⟨(R Z591 u28 28),Z3992,(R Z591 u28 28),(R Z591 u28 28)⟩,(R u96 Z1529 96),Z2267,Z3231⟩,⟨⟨(R u96 Z811 96),Z4098,(R u96 Z811 96),(R u96 Z811 96)⟩,Z1782,Z2427,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,(R Z4120 u120 120),Z883,Z883⟩,Z1821,(R u114 Z2588 114)⟩,⟨⟨Z284,Z3791,Z284,Z284⟩,(R u21 Z1082 21),(R u101 Z1998 101),Z2830⟩,⟨⟨Z492,(R Z3936 u120 120),Z492,Z492⟩,Z1339,Z2217,(R u57 Z3002 57)⟩,⟨⟨(R Z670 u69 69),Z4015,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u27 Z1572 27),(R u110 Z2359 110),Z3317⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3610,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z944 27),Z4138,(R u27 Z944 27),(R u27 Z944 27)⟩,Z1866,Z2636⟩,⟨⟨(R Z349 u69 69),Z3862,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1131 21),Z2048,(R u57 Z2914 57)⟩,⟨⟨(R u27 Z515 27),Z3955,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u96 (R u92 Z1439 92) 96),Z2233,(R u92 Z3087 92)⟩,⟨⟨Z747,Z4036,Z747,Z747⟩,(R u37 (R u1 Z1672 1) 37),(R u110 Z2379 110),Z3372⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,Z4161,Z999,Z999⟩,(R u101 Z1895 101),Z2665⟩,⟨⟨(R u1 Z408 1),Z3896,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,(R u121 Z2102 121),(R u121 Z2932 121)⟩,⟨⟨Z547,Z3974,Z547,Z547⟩,Z1496,Z2255,(R u121 Z3144 121)⟩,⟨⟨Z792,Z4082,Z792,Z792⟩,Z1753,Z2411,Z3446⟩⟩,⟨⟨⟨Z163,Z3754,Z163,Z163⟩,(R u21 Z1050 21),(R u110 (R u101 Z1940 101) 110),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z465,Z3917,Z465,Z465⟩,(R u57 Z1245 57),Z2175,(R u57 Z2952 57)⟩,⟨⟨(R u92 Z605 92),Z3996,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u96 Z1537 96),Z2271,(R Z3259 u128 128)⟩,⟨⟨Z816,Z4102,Z816,Z816⟩,Z1796,(R u64 Z2445 64),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3570,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z908 u50 50),Z4124,(R Z908 u50 50),(R Z908 u50 50)⟩,Z1834,(R u114 Z2592 114)⟩,⟨⟨Z290,Z3823,Z290,Z290⟩,Z1102,Z2011,Z2851⟩,⟨⟨Z498,Z3940,Z498,Z498⟩,(R (R u27 Z1363 27) u28 28),Z2221,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z694 u46 46),Z4021,(R Z694 u46 46),(R Z694 u46 46)⟩,(R u96 Z1587 96),(R u110 Z2366 110),Z3322⟩⟩,⟨⟨⟨Z87,Z3632,Z87,Z87⟩,⟨(R u27 Z956 27),Z4149,(R u27 Z956 27),(R u27 Z956 27)⟩,Z1870,Z2643⟩,⟨⟨Z370,Z3868,Z370,Z370⟩,(R u21 Z1143 21),(R Z2058 u120 120),(R u57 Z2919 57)⟩,⟨⟨(R u27 Z520 27),Z3959,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u21 Z1452 21),Z2237,Z3105⟩,⟨⟨Z773,Z4040,Z773,Z773⟩,(R u101 (R u65 Z1698 65) 101),Z2385,Z3395⟩⟩,⟨⟨⟨Z139,Z3707,Z139,Z139⟩,⟨(R Z1014 u28 28),Z4165,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R u37 Z1906 37),(R u114 Z2676 114)⟩,⟨⟨(R u65 Z434 65),Z3901,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1195,(R Z2138 u46 46),(R u121 Z2937 121)⟩,⟨⟨(R Z562 u91 91),Z3979,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1510,Z2259,(R u64 Z3173 64)⟩,⟨⟨(R Z801 u32 32),Z4086,(R Z801 u32 32),(R Z801 u32 32)⟩,(R u114 Z1758 114),Z2416,Z3458⟩⟩,⟨⟨⟨Z178,Z3759,Z178,Z178⟩,(R u85 Z1061 85),(R u37 Z1960 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z472,Z3921,Z472,Z472⟩,(R u121 Z1271 121),Z2191,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z619,Z4000,Z619,Z619⟩,(R u96 Z1541 96),Z2276,Z3263⟩,⟨⟨Z821,Z4107,Z821,Z821⟩,Z1800,(R u110 Z2465 110),Z3515⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
