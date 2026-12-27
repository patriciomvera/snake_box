import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2506578 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 126454441230366) (lf 286727) (lf 286727)) (lf 26941055115281) (lf 14698602707) (lf 17114783927)) (node (node (lf 7674638256168252850312) (lf 109963377180726) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723570860061) (lf 123710025162959) (lf 70926889394241)) (node (node (lf 53330676293661) (lf 15435915366) (lf 53330676293661) (lf 53330676293661)) (lf 141300197744825) (lf 8781695141208057757862) (lf 3359035)) (node (lf 101716705222823) (lf 647235) (lf 16040960209) (lf 3506553))) (node (node (node (lf 11208302727) (lf 1597603) (lf 11208302727) (lf 11208302727)) (lf 11879653521) (lf 1108003719927611542) (lf 17114816699)) (node (node (lf 100615985488007) (lf 12885778496) (lf 100615985488007) (lf 100615985488007)) (lf 138551150198956) (lf 1843297) (lf 3195139)) (node (lf 1368227) (lf 9445602264933327044768) (lf 128108608659625) (lf 3195211)) (node (lf 1925293) (lf 7315497029) (lf 958515) (lf 3342721))) (node (node (node (lf 11342520455) (lf 17046683683) (lf 11342520455) (lf 11342520455)) (lf 1387172460931489828) (lf 16846119067) (lf 9445872513899808129212)) (node (node (lf 14631026843) (lf 1597547) (lf 14631026843) (lf 14631026843)) (lf 96111964126363120197550110) (lf 6913040483) (lf 3490077)) (node (lf 1368103) (lf 15369576645) (lf 1925347) (lf 3408225)) (node (lf 11879686285) (lf 16040730831) (lf 2023635) (lf 138548129792016))) (node (node (node (lf 87420906365063) (lf 12214255668) (lf 87420906365063) (lf 87420906365063)) (lf 12416639145) (lf 1135030266232520908) (lf 140203773386943)) (node (node (lf 105014032031887) (lf 126458199326806) (lf 105014032031887) (lf 105014032031887)) (lf 140200551768223) (lf 9003074083391570215076) (lf 3309867)) (node (lf 127004935774343) (lf 127008023044231) (lf 9298226494919463764140) (lf 3309933)) (node (lf 4228243471) (lf 123709085556937) (lf 16980549861) (lf 876572)))) (node (node (node (node (lf 1597575) (lf 139648580960286) (lf 1597575) (lf 1597575)) (lf 11215908654132681342992) (lf 1761367) (lf 1056873)) (node (node (lf 47832446984211) (lf 126456051843126) (lf 47832446984211) (lf 47832446984211)) (lf 35738221912093) (lf 123710025097375) (lf 141304359002337)) (node (node (lf 15100813471) (lf 16912449643) (lf 15100813471) (lf 15100813471)) (lf 106115557171377) (lf 1908841) (lf 3211583)) (node (lf 6789194545579406164104) (lf 1794253) (lf 17248919761) (lf 3375485))) (node (node (node (lf 11208417415) (lf 14362632278) (lf 11208417415) (lf 11208417415)) (lf 3691421747) (lf 794697) (lf 70926889492573)) (node (node (lf 1319063) (lf 13422362691) (lf 1319063) (lf 1319063)) (lf 35738356211743) (lf 106390194929471084095471648) (lf 3293443)) (node (lf 29140078370853) (lf 581699) (lf 15638241481) (lf 3178833)) (node (lf 1532067) (lf 15906513101) (lf 1007715) (lf 10939924496))) (node (node (node (lf 13490069641) (lf 105564391079976) (lf 13490069641) (lf 13490069641)) (lf 11437512784544503578646) (lf 68725718605853) (lf 70927023824959)) (node (node (lf 10478164998020239958042) (lf 17046683715) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 106115691372719) (lf 59930430971941) (lf 3178789)) (node (lf 56628540153895) (lf 56630687899719) (lf 68726792429613) (lf 3391845)) (node (lf 15906218149) (lf 16040845519) (lf 2056371) (lf 1335324))) (node (node (node (lf 113811198697607) (lf 13422362676) (lf 113811198697607) (lf 113811198697607)) (lf 4228358203) (lf 53332690001951) (lf 9445881521099197104318)) (node (node (lf 8191075032088930599054) (lf 139652339056726) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9371806279240076607646) (lf 108203214782563847118798918) (lf 3211569)) (node (lf 6715398561535624495238) (lf 1646665) (lf 13503516619794991923246) (lf 3342703)) (node (lf 12819243183) (lf 14027432081) (lf 1040503) (lf 10603487262)))) (node (node (node (node (lf 1105927) (lf 1335348) (lf 1105927) (lf 1105927)) (lf 12953460911) (lf 52232641470535) (lf 8389615675)) (node (node (lf 47832446984199) (lf 139650191573046) (lf 47832446984199) (lf 47832446984199)) (lf 68723570810925) (lf 140202699612319) (lf 141304358772929)) (node (node (lf 15101075617) (lf 139654889193596) (lf 15101075617) (lf 15101075617)) (lf 141300197728417) (lf 7047274569) (lf 3522881)) (node (lf 8560118009301034123400) (lf 1925327) (lf 1153052362330144976) (lf 3539325))) (node (node (node (lf 1122313) (lf 15302156388) (lf 1122313) (lf 1122313)) (lf 3691405331) (lf 104576584825608357357961242) (lf 114852565098911132447113276)) (node (node (lf 1515681) (lf 15033172035) (lf 1515681) (lf 1515681)) (lf 69823350956063) (lf 123709890896033) (lf 3514795)) (node (lf 55528894341157) (lf 1630403) (lf 1049465172316979368) (lf 3490135)) (node (lf 3288703013) (lf 15906611405) (lf 111830139851395718072385586) (lf 9664225296))) (node (node (node (lf 24740957921293) (lf 117659019165736) (lf 24740957921293) (lf 24740957921293)) (lf 7010591510958326464662) (lf 12839366271999406604316) (lf 115457138711704186634747966)) (node (node (lf 52229017165847) (lf 125357748158536) (lf 52229017165847) (lf 52229017165847)) (lf 140200686117039) (lf 107598678076771388835266596) (lf 3408169)) (node (lf 88858040197222780681601030) (lf 118211393167559) (lf 15906676941) (lf 3359079)) (node (lf 1433647) (lf 53331750395921) (lf 9224480056518695862450) (lf 12885426204))) (node (node (node (lf 927837191354318991) (lf 15435874356) (lf 927837191354318991) (lf 927837191354318991)) (lf 12685107355) (lf 69825364451359) (lf 8658083965)) (node (node (lf 18144022470673) (lf 15772418144) (lf 18144022470673) (lf 18144022470673)) (lf 11806492703664705601584) (lf 108203214782563297027211302) (lf 3473717)) (node (lf 1384489) (lf 128106595147913) (lf 16040911023) (lf 3473779)) (node (lf 12819226767) (lf 15101206673) (lf 8523800679) (lf 100066161770526)))) (node (node (node (node (lf 4765048839) (lf 12886237248) (lf 4765048839) (lf 4765048839)) (lf 11879686313) (lf 122609976533143) (lf 17114833147)) (node (node (lf 14429708439) (lf 117660629778496) (lf 14429708439) (lf 14429708439)) (lf 95509714816837451367415836) (lf 140202699514015) (lf 17248821441)) (node (lf 319523) (lf 7121298999747529801888) (lf 7047258153) (lf 3342661)) (node (lf 10994736881380318609442) (lf 1679437) (lf 1153052362061512880) (lf 3441023))) (node (node (node (lf 9740205138888510980100) (lf 1335403) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11363716799950764785700) (lf 14967070931) (lf 139104127525053)) (node (node (lf 32437673631771) (lf 15435874371) (lf 32437673631771) (lf 32437673631771)) (lf 34638307647519) (lf 9445746397716005126304) (lf 3178761)) (node (lf 94569275629730) (lf 55530236715013) (lf 876643) (lf 3178845)) (node (lf 7315234853) (lf 7449731143) (lf 2007251) (lf 123154966773776))) (node (node (node (lf 13691617421) (lf 11275165736) (lf 13691617421) (lf 13691617421)) (lf 9076653869361651826838) (lf 15101305037) (lf 115457101795695841518534718)) (node (node (lf 86441664369572614550798350) (lf 138551887888456) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 140200551866527) (lf 9003074085041039229124) (lf 3162411)) (node (lf 96218610196615) (lf 118210990497927) (lf 15906480301) (lf 3506535)) (node (lf 7449485359) (lf 14027448521) (lf 958517) (lf 14362001436))) (node (node (node (lf 6493974569610265067656) (lf 17046683700) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35738222026805) (lf 105784551419033653416149022) (lf 8658083905)) (node (node (lf 53328528793617) (lf 15301697636) (lf 53328528793617) (lf 53328528793617)) (lf 106115691421881) (lf 128108608413863) (lf 3408183)) (node (lf 10920940888539839889416) (lf 936859236700815496) (lf 140203773452495) (lf 3408249)) (node (lf 35737416622121) (lf 6107586579) (lf 7986798647) (lf 109961766567966))))) (node (node (node (node (node (lf 286739) (lf 10604077086) (lf 286739) (lf 286739)) (lf 35737416605713) (lf 1728709) (lf 16577781975)) (node (node (lf 7674638256168252833928) (lf 117659958689846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738221977645) (lf 140202833862871) (lf 8657838145)) (node (node (lf 53330676293649) (lf 15772467302) (lf 53330676293649) (lf 53330676293649)) (lf 106115691323553) (lf 9076843046387410583718) (lf 3391803)) (node (lf 97318121824393) (lf 12175328519692063703106) (lf 16040960177) (lf 3539321))) (node (node (node (lf 13355786375) (lf 13422362659) (lf 13355786375) (lf 13355786375)) (lf 12953460881) (lf 1108007568553853078) (lf 9372081034554964132026)) (node (node (lf 118208171532423) (lf 15772155968) (lf 118208171532423) (lf 118208171532423)) (lf 1564735) (lf 6510338141) (lf 3227907)) (node (lf 1466531) (lf 9445602263833815416992) (lf 15638257865) (lf 3244363)) (node (lf 1433763) (lf 7315628109) (lf 1007735) (lf 9663905808))) (node (node (node (lf 13490004103) (lf 17046986878) (lf 13490004103) (lf 13490004103)) (lf 1499191) (lf 9224371956933029675162) (lf 9335178535360133824700)) (node (node (lf 14631256219) (lf 1925315) (lf 14631256219) (lf 14631256219)) (lf 106115691405495) (lf 15504023779) (lf 3522845)) (node (lf 30239724216359) (lf 15369609413) (lf 2056427) (lf 3490145)) (node (lf 15906250925) (lf 14966972615) (lf 2023603) (lf 139647641436176))) (node (node (node (lf 113809185431687) (lf 12885426228) (lf 113809185431687) (lf 113809185431687)) (lf 12953526441) (lf 1826911) (lf 9445881521099734106334)) (node (node (lf 122606218043535) (lf 14362173526) (lf 122606218043535) (lf 122606218043535)) (lf 7084410014100092207262) (lf 9003074085041038983332) (lf 3326251)) (node (lf 100617059360903) (lf 7896134315035445444742) (lf 1957999) (lf 3342701)) (node (lf 7449600047) (lf 14027432137) (lf 2072821) (lf 1925148)))) (node (node (node (node (lf 13020446854) (lf 11274616867) (lf 13020446854) (lf 13020446854)) (lf 106114751783081) (lf 6376054855) (lf 1693423836555280488)) (node (node (lf 30238650327047) (lf 12214689846) (lf 30238650327047) (lf 30238650327047)) (lf 68723839311917) (lf 140202833862815) (lf 141304359002305)) (node (node (lf 123708011454623) (lf 16913358972) (lf 123708011454623) (lf 123708011454623)) (lf 106115557171361) (lf 7047274597) (lf 3375425)) (node (lf 8560118009301034123428) (lf 1925325) (lf 15906513073) (lf 3391869))) (node (node (node (lf 13355901063) (lf 15033172003) (lf 13355901063) (lf 13355901063)) (lf 3959857203) (lf 189122443133000) (lf 114852675792889672658419804)) (node (node (lf 1237129) (lf 13423370312) (lf 1237129) (lf 1237129)) (lf 69823350956087) (lf 141302345490653) (lf 3326211)) (node (lf 55528357437477) (lf 680003) (lf 15638241449) (lf 3227987)) (node (lf 1925307) (lf 14027432077) (lf 1007667) (lf 92368640737296))) (node (node (node (lf 13490266249) (lf 11274838056) (lf 13490266249) (lf 13490266249)) (lf 11437512780695877238806) (lf 68725987057741) (lf 70927023726655)) (node (node (lf 10478164998020239958028) (lf 17047249022) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 106115691372703) (lf 107598678076773038304280644) (lf 3211559)) (node (lf 56627600613383) (lf 56630687948871) (lf 13429720636300764741676) (lf 3424613)) (node (lf 12684992653) (lf 14966972559) (lf 1859795) (lf 11274616860))) (node (node (node (lf 113811198828687) (lf 14362001460) (lf 113811198828687) (lf 113811198828687)) (lf 94905178124558541550665754) (lf 69825498701903) (lf 9445881518900173848766)) (node (node (lf 8191210140627843072142) (lf 125359358771296) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1581121) (lf 108203214782563847118798886) (lf 3375413)) (node (lf 8486322024707362447522) (lf 4899528773) (lf 13503584176538449985582) (lf 3482023)) (node (lf 16040468655) (lf 15101206729) (lf 974951) (lf 10940039198)))) (node (node (node (node (lf 4764803079) (lf 12214255651) (lf 4764803079) (lf 4764803079)) (lf 11879702673) (lf 52232641372183) (lf 8523833435)) (node (node (lf 10256777031044682629126) (lf 12885450816) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 68723570810909) (lf 140202699579599) (lf 17249050849)) (node (lf 1008911880453079184) (lf 106115288670369) (lf 7047274537) (lf 3547567)) (node (lf 8560118009301034107016) (lf 1794243) (lf 1153052362330144944) (lf 3359103))) (node (node (node (lf 22541129293831) (lf 15435874339) (lf 22541129293831) (lf 22541129293831)) (lf 12550856883) (lf 14967087323) (lf 114852675792886373586534460)) (node (node (lf 1515657) (lf 15033983072) (lf 1515657) (lf 1515657)) (lf 34638576148511) (lf 1153045214564942032) (lf 3547567)) (node (lf 55528894275589) (lf 1728707) (lf 1925227) (lf 3539287)) (node (lf 4094042157) (lf 8707854109071898083468) (lf 2023669) (lf 13087408144))) (node (node (node (lf 42333143965709) (lf 123156577386536) (lf 42333143965709) (lf 42333143965709)) (lf 9076653869361651925158) (lf 15101305051) (lf 115457138711704186634616894)) (node (node (lf 52229017165839) (lf 126457259802696) (lf 52229017165839) (lf 52229017165839)) (lf 140200686117023) (lf 107598678076773038304034852) (lf 3424553)) (node (lf 88859811084653856798556166) (lf 127007486189767) (lf 15906676909) (lf 3408231)) (node (lf 3288719399) (lf 53331750363153) (lf 2007157) (lf 548892))) (node (node (node (lf 927837191354310790) (lf 876596) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819325083) (lf 69825364418639) (lf 70927023841377)) (node (node (lf 35736342749213) (lf 138553498501216) (lf 35736342749213) (lf 35736342749213)) (lf 11806492703664705601568) (lf 135805726957799) (lf 3506485)) (node (lf 26940786663461) (lf 128107132035269) (lf 17114718415) (lf 3539315)) (node (lf 16040583343) (lf 8265082710607389065360) (lf 8523800663) (lf 105563719991326)))) (node (node (node (node (lf 79187223900077411688054791) (lf 548899) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12953460909) (lf 1108007568553951430) (lf 16980599003)) (node (node (lf 12282159239) (lf 123158187999296) (lf 12282159239) (lf 12282159239)) (lf 139101174472891) (lf 8265145767599913156766) (lf 1157564759124213952)) (node (lf 417827) (lf 9445602264933595545776) (lf 7047028777) (lf 3162439)) (node (lf 1433773) (lf 5436448837) (lf 1153051262549885104) (lf 3506559))) (node (node (node (lf 9731907719) (lf 1925283) (lf 9731907719) (lf 9731907719)) (lf 1387172460931489842) (lf 16846151899) (lf 9445872513900345131228)) (node (node (lf 50029859676187) (lf 15436636262) (lf 50029859676187) (lf 50029859676187)) (lf 69823216672815) (lf 1153045214564843680) (lf 3522833)) (node (lf 1026915284316102818) (lf 11953832472922519257092) (lf 1007723) (lf 3244381)) (node (lf 7315365933) (lf 7449862223) (lf 2007219) (lf 125353990062096))) (node (node (node (lf 1171471) (lf 15771959336) (lf 1171471) (lf 1171471)) (lf 9076653868811560468630) (lf 16980386013) (lf 141304358756543)) (node (node (lf 86441664369572614550765582) (lf 139651399532616) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 105015642808479) (lf 9003074085041039229092) (lf 3195179)) (node (lf 127005338443943) (lf 127007083520135) (lf 139104127590605) (lf 3539303)) (node (lf 4228243495) (lf 15101206735) (lf 8389566565) (lf 15033171996))) (node (node (node (lf 7674566190327676371080) (lf 105565330604086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 68723839311931) (lf 123710025195735) (lf 70927023611969)) (node (node (lf 53330676293663) (lf 15772450916) (lf 53330676293663) (lf 53330676293663)) (lf 106115691421873) (lf 131407143297191) (lf 3424567)) (node (lf 10920940892388331929608) (lf 1044945627757707400) (lf 140203773452463) (lf 3424633)) (node (lf 26941189333009) (lf 12470404365078690807826) (lf 7986667575) (lf 117658348077086))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15771877406) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35737416572945) (lf 1810629) (lf 16577781943)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (lf 35738221977629) (lf 123710025162911) (lf 14167680482238421270592)) (node (node (lf 10805829777) (lf 138553901154406) (lf 10805829777) (lf 10805829777)) (lf 141300197744817) (lf 9076870068535266164902) (lf 3522875)) (node (lf 128104984289447) (lf 1695949) (lf 16040927409) (lf 3187075))) (node (node (node (lf 10134610055) (lf 13423108168) (lf 10134610055) (lf 10134610055)) (lf 7084346957107568115856) (lf 794711) (lf 2072701)) (node (node (lf 118209782210711) (lf 138551351017536) (lf 118209782210711) (lf 118209782210711)) (lf 35738356244511) (lf 6510338081) (lf 3252619)) (node (lf 1859747) (lf 1597507) (lf 15638257833) (lf 3293515)) (node (lf 1532079) (lf 14027432133) (lf 974931) (lf 86871082516496))) (node (node (node (lf 110512261111943) (lf 11274715176) (lf 110512261111943) (lf 110512261111943)) (lf 11437260579116744491030) (lf 1810525) (lf 9445872510601273245884)) (node (node (lf 51131384602653) (lf 16912449603) (lf 51131384602653) (lf 51131384602653)) (lf 106115691405471) (lf 8634112179769926238370) (lf 3408159)) (node (lf 56628003282983) (lf 1026932878649893058) (lf 1941613) (lf 3514795)) (node (lf 12684992677) (lf 16040714439) (lf 2056419) (lf 10603446300))) (node (node (node (lf 113810124972175) (lf 548916) (lf 113810124972175) (lf 113810124972175)) (lf 105565532897448) (lf 69825498701915) (lf 9445881521099734106302)) (node (node (lf 122608365592719) (lf 15772336214) (lf 122608365592719) (lf 122608365592719)) (lf 9371810785588751548590) (lf 1892455) (lf 3457327)) (node (lf 127005875364007) (lf 8486430125394151096454) (lf 69826438291535) (lf 3211631)) (node (lf 91277957943850287122137102) (lf 114912724066449) (lf 2007269) (lf 16912449564)))) (node (node (node (node (lf 4630585349) (lf 11275624488) (lf 4630585349) (lf 4630585349)) (lf 97318524493969) (lf 6376054807) (lf 2056315)) (node (node (lf 47830836371463) (lf 15772074038) (lf 47830836371463) (lf 47830836371463)) (lf 68723839311901) (lf 140202699612375) (lf 17249067233)) (node (node (lf 12953329809) (lf 17046683755) (lf 12953329809) (lf 12953329809)) (lf 106115557105825) (lf 57731273498697) (lf 3408193)) (node (lf 8560081976655523119240) (lf 1695939) (lf 17248886961) (lf 3416479))) (node (node (node (lf 13356032135) (lf 15033720928) (lf 13356032135) (lf 13356032135)) (lf 3557187603) (lf 6376104027) (lf 114852675792889672658419772)) (node (node (lf 10805764233) (lf 14362001475) (lf 10805764233) (lf 10805764233)) (lf 35738356146207) (lf 123710025212065) (lf 3350935)) (node (lf 29139809902597) (lf 811075) (lf 128108474212521) (lf 3277139)) (node (lf 1053944579064430754) (lf 14832738501) (lf 811091) (lf 9664102416))) (node (node (node (lf 1155085) (lf 13087604776) (lf 1155085) (lf 1155085)) (lf 11437512784544503480342) (lf 68725987057693) (lf 69826438225983)) (node (node (lf 1302559) (lf 117661166649416) (lf 1302559) (lf 1302559)) (lf 140200686117047) (lf 107598678076773038304280612) (lf 3227943)) (node (lf 56628540203047) (lf 56630687883271) (lf 13429788191944845393964) (lf 3457381)) (node (lf 15906349229) (lf 8781650092566125265038) (lf 1859763) (lf 426012))) (node (node (node (lf 783713206245908614) (lf 15033172020) (lf 783713206245908614) (lf 783713206245908614)) (lf 12819341499) (lf 69825498701855) (lf 9408965512754617893054)) (node (node (lf 8191210140077751713934) (lf 126458870415456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 70922862583857) (lf 108203214755541699262988326) (lf 3391797)) (node (lf 8486285992611741450374) (lf 40136939708425) (lf 17114718439) (lf 3359091)) (node (lf 12819226791) (lf 123709085524113) (lf 974935) (lf 92369580261406)))) (node (node (node (node (lf 2617434119) (lf 12215148598) (lf 2617434119) (lf 2617434119)) (lf 106114751766697) (lf 103367511432038389123694614) (lf 8523833403)) (node (node (lf 10671546503) (lf 13087801408) (lf 10671546503) (lf 10671546503)) (lf 68723570745373) (lf 122609976598687) (lf 17249050817)) (node (lf 1335331) (lf 141300197695665) (lf 57731273269289) (lf 3227973)) (node (lf 385069) (lf 1925339) (lf 1071986469257216176) (lf 3383707))) (node (node (node (lf 22541129293829) (lf 15436374118) (lf 22541129293829) (lf 22541129293829)) (lf 102266796662946) (lf 16846135515) (lf 139105067180221)) (node (node (lf 101165808402568) (lf 15301640259) (lf 101165808402568) (lf 101165808402568)) (lf 69823216705591) (lf 1013431976714698912) (lf 3383707)) (node (lf 88255274378863047984037892) (lf 1859779) (lf 893035) (lf 3178841)) (node (lf 7315267629) (lf 1695823) (lf 2056437) (lf 109960827043856))) (node (node (node (lf 112711552868493) (lf 125355600674856) (lf 112711552868493) (lf 112711552868493)) (lf 9076653869361651925142) (lf 139103322218715) (lf 115457138711704186097745982)) (node (node (lf 34636696870935) (lf 13422649416) (lf 34636696870935) (lf 34636696870935)) (lf 105015911309471) (lf 130307766132933) (lf 3457321)) (node (lf 88859811120685952352403462) (lf 113812943986823) (lf 16980484301) (lf 3424615)) (node (lf 4228259887) (lf 12396576851988690042896) (lf 1024117) (lf 1597468))) (node (node (node (lf 82209907429036952849072136) (lf 1925172) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 9224227824150620029082) (lf 69825364418591) (lf 70927023841345)) (node (node (lf 53328528793629) (lf 139653010145376) (lf 53328528793629) (lf 53328528793629)) (lf 11806492703664705503264) (lf 131407277777095) (lf 3522869)) (node (lf 26940786647049) (lf 114912455598217) (lf 17114718383) (lf 3252619)) (node (lf 8781505959783715618958) (lf 1728595) (lf 8523800631) (lf 10603749406)))) (node (node (node (node (lf 9597689991) (lf 1597475) (lf 9597689991) (lf 9597689991)) (lf 11879686289) (lf 999917328870719638) (lf 16980598971)) (node (node (lf 14429642887) (lf 125357211287616) (lf 14429642887) (lf 14429642887)) (lf 139101174472877) (lf 9371954918371161129118) (lf 3162371)) (node (lf 811043) (lf 9445602264933595545760) (lf 15638257893) (lf 3293511)) (node (lf 1417379) (lf 5436448781) (lf 974965) (lf 3539327))) (node (node (node (lf 92918464454791) (lf 16912449571) (lf 92918464454791) (lf 92918464454791)) (lf 1387172460461703204) (lf 14967070875) (lf 9445872513900345131196)) (node (node (lf 10404369013426366930962) (lf 876611) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 69823216672799) (lf 1153045214430625952) (lf 3277079)) (node (lf 125355601207458) (lf 13758963909) (lf 1941739) (lf 3211615)) (node (lf 11879686309) (lf 14027448519) (lf 2056439) (lf 126453501706256))) (node (node (node (lf 25840603766799) (lf 138549740404776) (lf 25840603766799) (lf 25840603766799)) (lf 106115288719529) (lf 139103322218701) (lf 140204578824415)) (node (node (lf 88521357582479) (lf 123159664394326) (lf 88521357582479) (lf 88521357582479)) (lf 140200551833775) (lf 8707908163813707907236) (lf 3244331)) (node (lf 100616656707719) (lf 127008023109831) (lf 139104127590573) (lf 3178861)) (node (lf 3154436111) (lf 123709085573265) (lf 8389566517) (lf 15301640220))) (node (node (node (lf 7674638247921714299016) (lf 12214362166) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33539064504349) (lf 140202833862875) (lf 8658067553)) (node (node (lf 35736342732817) (lf 138553766936676) (lf 35736342732817) (lf 35736342732817)) (lf 106115691421857) (lf 9076870068535266394310) (lf 3473719)) (node (lf 10920940892388331913224) (lf 1044949476249747592) (lf 9372022478413690945710) (lf 3449251)) (node (lf 35737416622097) (lf 1761491) (lf 17114783975) (lf 123155906297886))))) (node (node (node (node (node (lf 1335431) (lf 138549069316126) (lf 1335431) (lf 1335431)) (lf 11215841098488869093392) (lf 134155184259268) (lf 16577650871)) (node (node (lf 30238650327059) (lf 125356540198966) (lf 30238650327059) (lf 30238650327059)) (lf 68723839311925) (lf 140202833862863) (lf 17249067261)) (node (node (lf 12953329823) (lf 139653412798566) (lf 12953329823) (lf 12953329823)) (lf 141300197744801) (lf 9076870067985174806694) (lf 3277117)) (node (lf 101716705222821) (lf 1679555) (lf 17248936145) (lf 3219847))) (node (node (node (lf 13355835527) (lf 14362001443) (lf 13355835527) (lf 13355835527)) (lf 1466419) (lf 712777) (lf 70926889607277)) (node (node (lf 118209782145159) (lf 139650862661696) (lf 118209782145159) (lf 118209782145159)) (lf 69823350956091) (lf 6510321697) (lf 3260675)) (node (lf 1351717) (lf 565315) (lf 128108608430249) (lf 3342667)) (node (lf 1925295) (lf 14832771277) (lf 974899) (lf 9663963152))) (node (node (node (lf 11342585993) (lf 100066832859176) (lf 11342585993) (lf 11342585993)) (lf 11437512784544503578662) (lf 68725987057755) (lf 2089087)) (node (node (lf 10478020867438799962124) (lf 16913031292) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 140200686117051) (lf 1876069) (lf 3522847)) (node (lf 30239321546759) (lf 1630279) (lf 68726792429645) (lf 3375461)) (node (lf 11611185293) (lf 13893165199) (lf 2056403) (lf 286748))) (node (node (node (lf 113810124955783) (lf 1597492) (lf 113810124955783) (lf 113810124955783)) (lf 1531963) (lf 69825498701911) (lf 9445881521099733975230)) (node (node (lf 7010483411371519295630) (lf 138552827412566) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 9371810785588751483038) (lf 61029942616103) (lf 3178801)) (node (lf 127005875298439) (lf 8486466157489704943750) (lf 69826438291503) (lf 3285391)) (node (lf 11879702695) (lf 15101206733) (lf 2023543) (lf 17046683676)))) (node (node (node (node (lf 4630814725) (lf 426019) (lf 4630814725) (lf 4630814725)) (lf 11879702697) (lf 5839052823) (lf 8523849851)) (node (node (lf 47832447049751) (lf 138550679928886) (lf 47832447049751) (lf 47832447049751)) (lf 33538661785629) (lf 122610245099679) (lf 17249067201)) (node (node (lf 15100813457) (lf 17047576702) (lf 15100813457) (lf 15100813457)) (lf 141300197728433) (lf 57731273498665) (lf 3440961)) (node (lf 8560118005452542083208) (lf 1794255) (lf 15638077617) (lf 3441021))) (node (node (node (lf 7305658333200028598407) (lf 15301640227) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3959873587) (lf 6241869907) (lf 114852675792889672658288700)) (node (node (lf 1319049) (lf 14362894422) (lf 1319049) (lf 1319049)) (lf 69823350956079) (lf 123710025113761) (lf 3416479)) (node (lf 55528894308389) (lf 1614019) (lf 15638012073) (lf 3342675)) (node (lf 1417261) (lf 15906480325) (lf 811059) (lf 100065222246416))) (node (node (node (lf 15944059559941) (lf 109962437656616) (lf 15944059559941) (lf 15944059559941)) (lf 105015642841239) (lf 68725718491165) (lf 115457138711704186634747998)) (node (node (lf 52229017165851) (lf 123158724870216) (lf 52229017165851) (lf 52229017165851)) (lf 106115691307167) (lf 107598678058756990325784612) (lf 3375401)) (node (lf 56628540137479) (lf 98530627489893313900199942) (lf 16980484325) (lf 3539301)) (node (lf 8707709976289488437388) (lf 1712209) (lf 1728691) (lf 12214255644))) (node (node (node (lf 927828394321764486) (lf 15301640244) (lf 927828394321764486) (lf 927828394321764486)) (lf 12685107379) (lf 69825364451415) (lf 2105473)) (node (node (lf 1318945) (lf 15033262176) (lf 1318945) (lf 1318945)) (lf 11806208975238779502624) (lf 108203214782563847118569510) (lf 3424565)) (node (lf 8486322024707295297670) (lf 4899528713) (lf 16040911055) (lf 3391859)) (node (lf 16040452263) (lf 14027399313) (lf 974903) (lf 10603626526)))) (node (node (node (node (lf 4764917767) (lf 12885426211) (lf 4764917767) (lf 4764917767)) (lf 97318390276241) (lf 135804653068487) (lf 8255135803)) (node (node (lf 12282224791) (lf 109964048269376) (lf 12282224791) (lf 12282224791)) (lf 95509714830349899919622172) (lf 140202699579551) (lf 141304224555201)) (node (lf 303139) (lf 141300197630113) (lf 7047258185) (lf 3293509)) (node (lf 368675) (lf 1053962173398220994) (lf 1153052362329948336) (lf 3408255))) (node (node (node (lf 40134926016521) (lf 1925155) (lf 40134926016521) (lf 40134926016521)) (lf 1387141674136125476) (lf 14832853147) (lf 139104664527069)) (node (node (lf 17044376608787) (lf 15302418532) (lf 17044376608787) (lf 17044376608787)) (lf 69823216705567) (lf 1153045214564941984) (lf 3522823)) (node (lf 125905692598437) (lf 1613893) (lf 909419) (lf 3440987)) (node (lf 4094009381) (lf 6375989319) (lf 2007267) (lf 117657408552976))) (node (node (node (lf 13691388045) (lf 126455112319016) (lf 13691388045) (lf 13691388045)) (lf 9076626847213796245654) (lf 16980353243) (lf 115457138711701987074490430)) (node (node (lf 86441664369572614550798358) (lf 15772221512) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551866551) (lf 128108474179749) (lf 3522857)) (node (lf 100617059377319) (lf 127008023060679) (lf 16980484269) (lf 3457383)) (node (lf 3288719375) (lf 123709085573321) (lf 958565) (lf 13422362652))) (node (node (node (lf 114910844690577) (lf 16912449588) (lf 114910844690577) (lf 114910844690577)) (lf 1548349) (lf 69825364353055) (lf 8658083937)) (node (node (lf 35736342749201) (lf 126459138850916) (lf 35736342749201) (lf 35736342749201)) (lf 11806492703664571285536) (lf 131407277777063) (lf 3359031)) (node (lf 10920940892388331929636) (lf 1044949476249747652) (lf 16040714415) (lf 3375481)) (node (lf 1450033) (lf 6107619411) (lf 7986798679) (lf 13087522846)))) (node (node (node (node (lf 10134560903) (lf 1335363) (lf 10134560903) (lf 10134560903)) (lf 12953460905) (lf 1108007568553951382) (lf 17114816731)) (node (node (lf 14429905047) (lf 126456722931776) (lf 14429905047) (lf 14429905047)) (lf 105565801365676) (lf 9371950412022486253726) (lf 3187075)) (node (lf 1351843) (lf 9445602264933595480224) (lf 128108608659657) (lf 3162443)) (node (lf 1532077) (lf 6241755205) (lf 1007733) (lf 3211649))) (node (node (node (lf 110510650499207) (lf 16912769148) (lf 110510650499207) (lf 110510650499207)) (lf 11363716799950764785700) (lf 14698569883) (lf 9445872513900345000124)) (node (node (lf 12483543195) (lf 1925187) (lf 12483543195) (lf 12483543195)) (lf 69823216607263) (lf 1859683) (lf 3244315)) (node (lf 125355869642914) (lf 125907840344261) (lf 1958123) (lf 3318163)) (node (lf 12685025453) (lf 14966989007) (lf 2023651) (lf 15771762704))) (node (node (node (lf 43432789811215) (lf 139649252048936) (lf 43432789811215) (lf 43432789811215)) (lf 12953526455) (lf 16980353229) (lf 140204310388927)) (node (node (lf 122608365609119) (lf 125358687682646) (lf 122608365609119) (lf 122608365609119)) (lf 140200551833759) (lf 9003056068993060733092) (lf 3260715)) (node (lf 127005875314855) (lf 118211393151111) (lf 139104127393965) (lf 3260781)) (node (lf 7449468967) (lf 14027448465) (lf 7852564533) (lf 15435874332))) (node (node (node (lf 7674638256168252850316) (lf 13087719478) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723570860085) (lf 123710025195679) (lf 8658067521)) (node (node (lf 53328528777233) (lf 139653278580836) (lf 53328528777233) (lf 53328528777233)) (lf 106115691389105) (lf 9076870068535266394278) (lf 3522871)) (node (lf 101716168335525) (lf 1044949476249731208) (lf 17248936173) (lf 3473785)) (node (lf 35737416605737) (lf 1794259) (lf 17114783959) (lf 125354929586206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244e07982a905e5 0x245644c84251135 0x245e44184251109 0x94612885c304b1) (w 0xaf412cc60f0ca5 0xb440d649198bea 0x1a4425e42c7858e 0x1d263c687489237)) (q (w 0x190632285b50c81 0x19162ff84930835 0x247627685af0495 0x246248fc7950ded) (w 0x1e2a490c46d0ce6 0x1d063a089238f1a 0x137626e85b709c5 0x66415d8143048d))) (q (q (w 0x1a9436486dd026a 0x1434e86a30d3e 0x173427f41358bea 0x171c33144e38b86) (w 0x153c1a246c98b82 0x178c30d863b080e 0x16ac124492587fe 0xe5a494c653124f)) (q (w 0x922495c48908fe 0x24be047892d8452 0x24c62f186190c75 0x264499c5ff083d) (w 0x24de3ca8792926b 0x18bc32989398f12 0x24ee30785f308ea 0x108a49ec0950015)))) (q (q (q (w 0xd4420ec41d0b82 0x8cc06144238902 0x25063458930927f 0x2d24a1c5bd0c75) (w 0xb3c0d649458212 0x41c05a42c5858a 0x251e26084e8859f 0x25263c987950eed)) (q (w 0x252e30c868b0c7d 0x1c824a6c78d0e19 0x1d9c3af494f8f0e 0x44408387fc8ebf) (w 0x254e13180b512a3 0x39a4aac3eb0965 0x186431f495785a6 0x1ad43b685b092b3))) (q (q (w 0x256e34884b68edb 0x6b24aec6790ca5 0x1df4377495f85c2 0x214c4a9889a8ddf) (w 0x44408487f292a7 0xba4a9c0b512a6 0x247c375496186b2 0x19924b2c24712c7)) (q (w 0x181430c82cd0ada 0x25a62a784d892cf 0x14b426c496b8682 0x2124130887a92db) (w 0x97c131884692df 0x1d143a1496f92de 0x25c64a686ec8e87 0x25d611b897385de))))) (q (q (q (q (w 0x107a4bbc3570841 0x41c4ab4979890a 0x25ee247844292af 0x18f24bec33d080d) (w 0xd6420e497f8c32 0x260e15586529303 0x26161f5845b0965 0x1c2a4c3c4831301)) (q (w 0x1a244ac49898f2a 0x262e28588ea92b3 0x1c2a4c6c3eb06f9 0x1bbc120498f923e) (w 0x25d417785a10e1e 0x264610a81ac92eb 0x7760f081dd048d 0x12f20f0c6f7048d))) (q (q (w 0x8a411e499387d6 0x9042d08236932b 0x9062a78640846f 0x18fa358c6b10d81) (w 0x98c42246c18bc6 0x1cfc392499790c6 0x26660cc83830dc2 0x2a4cdc21f0635)) (q (w 0x9dc31f499d86b2 0x66435686e2933f 0x25964b289948dc7 0x2686376878d0ef1) (w 0x259611485ef12c9 0x63a4d1c60104a9 0x57412849a5805a 0x26a62d784ce934f)))) (q (q (q (w 0xbd24d5c61d0359 0x125c49a49ad8546 0x21141308860926b 0xdec1d2837c935f) (w 0x26ce0de81ac9363 0x222a4dac78d0dd9 0x10824dbc85904c2 0x55c12849b986b2)) (q (w 0x26f616b81ac9377 0xbd43c9c9890f25 0x26fe08888629313 0xcc44ce49c190da) (w 0x23740888898933b 0x271610f81929387 0x271e08f8121031d 0x1dea4e4c5450c81))) (q (q (w 0x273638789cb8efa 0x274617a89cf8c16 0x12da4e9c47b1301 0x1f5a4eac10908b6) (w 0x121420e49d7850a 0x1d463ca875093b3 0x184c32949db8e8e 0x17042e7825693bb)) (q (w 0x276e4ed84ec93bf 0x25d24f0c61b0885 0x117425949e3850a 0x279e113825693cb) (w 0x12f2370c6e10331 0x116c4ac49e9888a 0x122c25d49eb8bc6 0x7b417449ed8212)))))) (q (q (q (q (q (w 0x10dc25b49ef84da 0x149c0b0819093e3 0x27d61e2857c93e7 0xe5a4fbc3af0b21) (w 0x12f41e18433075a 0x16ec31d49f98976 0x27f610f832093f7 0x27fe2ab82190b35)) (q (w 0x1bb412486af0df1 0x17bc2ec89950452 0x1fac3fb800a9403 0x280e04c809d0fef) (w 0x20a4457893d0ff5 0x181c12b493d9406 0x28160908123102a 0x642503c09b0015))) (q (q (w 0x2242504c52f043e 0x2332503c8cb140e 0xbca505c35d06a6 0x1bbc3c74a0d931e) (w 0x283e3be878e8ddf 0x18ba508c6ef0c5d 0x24e43164a13889a 0x28562d382389273)) (q (w 0xbca50bc2ab048d 0x28341234a198e16 0x1e2a506c5f50556 0x286e179894d929a) (w 0x1b4e369877d0e1d 0x1bfc20a86b30e65 0x1cce1a084de8e1f 0xcf450ec3e306fd)))) (q (q (q (w 0x28465088238943f 0x28862ee8293089a 0x288e1c1894f0ec9 0xac417a4a258ad2) (w 0x18643314a2781f6 0x1e643be86fa9453 0x1a8a37dc653048e 0x28ae00286dd0eea)) (q (w 0x28b6357878b0c5d 0x18b2517c2290471 0x156c26c4a3184ee 0x28d611482469467) (w 0x4bc2674a378bea 0x1aae35686aa9473 0x1cc2356c2330ba1 0x4bc0bb47318e8a))) (q (q (w 0x28ee11981ac8e8b 0x174251bc2ab146d 0x154426c4a3d8c36 0x290650d862e947f) (w 0x8ec521c97105e5 0xef42ac8396948b 0x291e19885990b26 0x29262cc81c30b21)) (q (w 0x1582497c5fb125d 0x6b2525c5911492 0x25343164a4d8c42 0x1a943518004929b) (w 0x78635a81e08d47 0x1a960f681e70635 0x18aa527c6e30ed1 0x28ec12a4a518742))))) (q (q (q (q (w 0x1b5a529c12102ca 0x1acc37f46d78d66 0x1ace35986f48dff 0x18aa37aca2b0331) (w 0x1b740cc4a2b8a8a 0x1c8e39183828dbb 0x6b40b4861d0d59 0x166452481e70302)) (q (w 0x153c26d46ad8242 0x285e2fa8a1694ab 0x194a52bc55d09b5 0x1a740024a598b56) (w 0x1c3417b469d8d3e 0x1b563b586d48d3f 0x9d2526c5431499 0xaa41264a5b8466))) (q (q (w 0x18643324a5d8bf6 0x9342d3824494bf 0x936114824a848b 0x1ad635a86f70495) (w 0x1e2c11d85ab0c5d 0x101a357c6af0dda 0x89c12a46ed8762 0x1e2e16c866c8def)) (q (w 0x92a530c0470101 0xaa451a4a63810a 0x299e521823894cb 0x1cf2534c3fd083d) (w 0x1e2a39ec383129e 0xa4c3e8478b8c42 0x29861108a60929f 0x12d2535c9630475)))) (q (q (q (w 0xef425a4a6d890a 0x29c636b817694df 0x29ce23a82b10ca5 0x29d611e85af0999) (w 0x29de2cc83a90b25 0x165a53cc2110641 0x2ec4cc4a7b87d6 0xfac1bc4a7d8172)) (q (w 0x66c0cf82e694ff 0x1d2e507874a9503 0x120420d4a838c5a 0x100423d841a950b) (w 0x2a261a18406950f 0x95a545c21b0359 0x2662546c02b005a 0xdfa547c5650ace))) (q (q (w 0x7b40b64a9187d6 0x2a5601080b49527 0x95c12a8a8d1525 0x2462549c09f0842) (w 0xf8425e4a9788ea 0x18c43a584cc9533 0x4ae2ed85490256 0x12ea318c5450c79)) (q (w 0x24ac3f7474b88c6 0xb12495c86710ea 0x2a6e18e83230436 0x12ea3abc76b0ead) (w 0x121425d4a9d87b6 0x4ae14a812a953f 0x2a4c502c09f1409 0xf6c24084ba9527))))))) (q (q (q (q (q (q (w 0x79c04d816c9543 0x2a8e12982550242 0x94a552c05d14f9 0x13de166866509ee) (w 0x27c21084f904ad 0x1d363b5874c954f 0xc8c16182c91515 0x283c3bd4a8b863a)) (q (w 0x164a507c62f0ef7 0xb341294aa98d32 0x144c4694aab8c02 0x153c31e4aad8a36) (w 0x2ac631e890a955f 0x140a4d9c1e91365 0xba418c4ab38046 0x2ad62b686628633))) (q (q (w 0x1255bc6030a0d 0x14453e46ab8d56 0x2ae607880c90196 0x107255dc5fd09fd) (w 0x7cc2cb4abd88f6 0x107255fc2110642 0x180c2814ac18906 0xc72561c4c30a3a)) (q (w 0x95a562c2770546 0x17cc5394ac782ce 0x19d4158893a9593 0x26f616e89bc9597) (w 0x94a566c5630cc9 0x13042754acf83de 0x2b4e1ad837c95a3 0x105256ac4831265)))) (q (q (q (w 0x1c4220ac79b0e62 0x79c12847118e26 0x1e6e26084ec8e63 0x18ba56bc5f70692) (w 0x199256cc60f0cea 0x148c1be4adb949a 0x1df43aa4add87d6 0x1df61218a048eab)) (q (w 0xa6c0d682c914f1 0xa6c0d64a05853a 0x6941504a79853a 0x7ac52f4adf8336) (w 0x172433241eb94f2 0x2b8e26184fc95c3 0x1cc616487310641 0x962363c7130d8d))) (q (q (w 0x183c32849399272 0x2b9e1ad8adc95cb 0x2932539c60f14e5 0x2ba633586670aea) (w 0x2622575c2a30ccd 0x2ba24c4ca730562 0x17f42b6878b12be 0x18ec2e284e092bf)) (q (w 0x19a42de866a95db 0x19ae23a82588cd3 0x4ee08f81c70275 0x8d20b5c12102d5) (w 0x150c31142358246 0x15f629f857c8c47 0xd921b3c33106cd 0xcd426243658662))))) (q (q (q (q (w 0xd8e1988362898b 0x5a21a2c32f0689 0x4840b741698242 0x5b6090816c82df) (w 0x4e22b0c53d0ac1 0x47c09e4139823e 0x4fe08f813e827b 0x26ca4fac53f13e9)) (q (w 0x14d42a649b3823e 0x152e29a854a8a9b 0x5520a8c11902a1 0x4640a941558232) (w 0xfee19583fa82a7 0x15aa1a7c329069d 0xc9c19d456b8a6e 0x15a629b85688677))) (q (q (w 0x27ca4cac5d91329 0x210c50349f3808a 0x1cce2f28732940f 0x2b5a52bc5e114ad) (w 0x17a44ae450d8a1a 0x260e2fa898292bb 0x29724b2c5d912c9 0x17845764a5d811e)) (q (w 0x29ce2f98a7295af 0x27e2335c5f30cd5 0x181452949f9865e 0x291e0d08a4694a7) (w 0x1bea492c3931249 0x180c55346fb8bea 0x7ae18781ea954f 0x2622187c60109ed)))) (q (q (q (w 0x14dc54744f78be6 0x2a3e1218a929313 0x1209ac1170269 0x1a8400246a98d52) (w 0x1635380048d43 0x66200dc6b70035 0x1b6c0cc46a78db2 0x66636f81988d6f)) (q (w 0x9aa0f2c6e503c9 0x1c0c13546d98e02 0x9ae382826a8db7 0xe0a36fc71f0705) (w 0x1c941c146e58e42 0xe0e39383828e03 0xfea381c72b07f5 0x1cbc1fd47058e5a))) (q (q (w 0x10c639b843087f7 0x16c238fc76f0b61 0x1dc42d847218ee6 0x1b663ca86d88b63) (w 0x1c7a36dc78d0db5 0x1dac0f2471f8f1a 0x1b0e38986c283cb 0x6a35dc7130d75)) (q (w 0x1c4c135401b8e26 0x1c4e3c2871a84d7 0x1b7a353c7850d4d 0x1e1c35046df8f0a) (w 0x1ade3c386b68d43 0x1b32372c7870dc9 0x1dd438a46cd8eea 0x1c0e3ba87028e2b)))))) (q (q (q (q (q (w 0x662002c7670009 0x1cfc38b41998ece 0x1c6e39f871c8e2f 0x1c02354c73f0d51) (w 0x230c00547018e7e 0xe361c6800a8e3b 0x2a199c3330015 0x2074005432f865e)) (q (w 0x1c9e460800a8e4b 0x2a192c3250015 0xcd400543318662 0xe1e1c3800a866b) (w 0x2a1c9c3930015 0x22dc005472b909a 0x1cbe455800a8e5b 0x2a39bc8950015))) (q (q (w 0x232c005473f918e 0x1dae457800a8ecf 0x2a3b7c87f0015 0x22cc00547719176) (w 0x1dd6433800a8ee7 0x2a3c2c7b30015 0x20841cb400b8faa 0x2600483968f0f)) (q (w 0x1c721cbc83b0f0d 0x494262471d9076 0x1c9608a8724898b 0xc92393c8390e4d) (w 0x49419a4325903e 0x1cae406872a866b 0x1cba396c8310e59 0x206439b472f904a)))) (q (q (q (w 0x1cfe41f873e8e6f 0x1daa3b3c8430ecd 0x20543b7476b9052 0x1dc641a87708edf) (w 0x1dd23b9c82d0ee5 0x1ea43c247759022 0x2e3e4800a8f0b 0x9423c3c67514e5)) (q (w 0xe24492478d94a6 0x7ae17d81ea8f2b 0x2a3a27bc67509ed 0x4bc53a47a98c0e) (w 0x1f26114823a8f67 0x273c17b47d58d66 0x24bc4c782ee903b 0x4bc26948218552))) (q (q (w 0x4bc4d4823889a7 0x19e415889d0909b 0x21fe0218ae690cf 0x225614282870fc9) (w 0x22ae28d851911a1 0x22be116822b0de9 0x22ce11b823b025a 0x22de294834106fd)) (q (w 0x1d2442648bb87d6 0x1332426c5df136a 0x26c19748c18e92 0xaa404782489187) (w 0x232e02588ba918f 0x57c492c6050a05 0x1e7437f82489353 0x23c11482bd152e))))) (q (q (q (q (w 0x16424e8c6710bda 0x22529c55107ce 0x18fa539c47d090e 0x6f409f4a75839a) (w 0x149c4f9818f151f 0xaf449749f382c2 0x182c4d0823a9527 0x26f44d14aed8452)) (q (w 0x2bc64e682f295df 0x182a579c2851039 0x19e41588af195e2 0x2bde297837c95eb) (w 0xd244384af987d6 0x15b42c94afb90d2 0xaa44484afd8a4a 0x273c4894aff8562))) (q (q (w 0x230c198837a939f 0x145c47f4b018136 0x145c3fc4b0391b6 0x145c4404b058ffe) (w 0x19e44884b07910e 0xa343e64b098cfe 0x5741994b0b850e 0x175c47e4b0d93be)) (q (w 0xf6c2594b0f8baa 0x2202589c4871623 0x21ba58ac7f90552 0x21ba58bc5d70bb2) (w 0x236258cc8690a2e 0x138a58dc8fd0a2e 0x36a58ec56d0a4a 0x36c02f80d7154a)))) (q (q (q (w 0x35e142882080bf 0xaa41148a6b125d 0x29ae04d872a9043 0x244a552c09b0ee9) (w 0x56c5264b1f850a 0x2bf433284ff0aa6 0x14ac26185fd0ada 0x2c860af84fe82b7)) (q (w 0xb441904b238ada 0x7ae18e8a7903d6 0x26aa592c5630ca1 0x70e320863f0386) (w 0x52e0a2814b0de9 0x277237ac6190ccd 0x171c210446588ca 0x27760a48ad09357))) (q (q (w 0x1bd2593c6d50efd 0x6643834b298bfe 0xb4c59442998532 0x13b2595c68b092e) (w 0x11b432b4b2d8292 0xd541bc4b2f857a 0x2cce1a886449663 0x1cda59ac45f12f9)) (q (w 0x16ac1234b378012 0x2cee0a3824a9673 0x2cf648780090ecd 0xc7a59fc68b0de9) (w 0xadc3294b4185a6 0x474266882e9687 0xd5c3ef4b45822e 0x29c3b34b478fae)))))))) (q (q (q (q (q (q (q (w 0x260605189809693 0x14d429d862d1211 0x2d3605189b89697 0x18ba5a7c4950839) (w 0x106a140c2810c22 0x7643284b518c06 0x1a2c4bf4b5383aa 0x2d5e163855716ab)) (q (w 0x7540e98b3916a5 0x2d063478b409673 0x82610486a70dcd 0xf561ea86df0e51) (w 0x1b9e30183570835 0x1c622a6c1b50a99 0x28a238cc33b0d56 0xb7c37a47298d0e))) (q (q (w 0x2d6e3438b2896b3 0x13b25aec5af09d9 0x74c5684017802e 0x1d343bf4b5f83b2) (w 0x5e00a801696c3 0x2d8e4888497100d 0x132a5b2c56d0b31 0x2f406c4b678982)) (q (w 0x223c34a887a817b 0x231434a889281b3 0x1534371876296d3 0x14dc32747638a6a) (w 0x18544ae4b6b8a76 0x15b43344b6d854e 0x2dc61ab84fc96df 0x13325b9c56d0a46)))) (q (q (q (w 0x17ac3cd4b75897e 0x9ec15282f28f37 0x2f60eb80bc84f7 0x2b420ebc0090e59) (w 0x1a1c31f4b778bd6 0x2c9c0be4b798c32 0x2dee0b3825a964f 0x96a5bec11f065d)) (q (w 0x118c20e4b7f814a 0x2cde4518b369703 0x22925c0c3471701 0x194a5c1c6830cfa) (w 0xab417a4b8588d6 0x2e262b98a28970f 0x25fa5c5c7570efd 0x50412d4b8d8aae))) (q (q (w 0x15c40b284fe971f 0x2394004876a9723 0x19542f885689727 0x1b4c0bd4b958ca6) (w 0x29c21046d385ea 0xbca5cbc60706b2 0x18545ca4b998e22 0x1b944cc8765054e)) (q (w 0x195c2d18654972b 0x9242d589828cab 0x277232bc91f126e 0xb1c5744b9b8bf2) (w 0xb1c56d4b9d8d1e 0x2b6e347821b0422 0x143c4ee83b909d9 0x27760a485f90982))))) (q (q (q (q (w 0x2b6c291856d14ed 0x1b9a5cfc68f0ada 0x1d4c27646e787fa 0x2e8e1ab837c9743) (w 0x2e8a5d2c3470839 0x158c32c4ba38a46 0x286e50d8ad8974f 0x24425d4c61d0c79)) (q (w 0x18f25d5c80708da 0x245be4bad8aae 0x198c2e284fc975f 0x2ece37f875a9763) (w 0x1a04226828d1481 0x25364a682f28d03 0x29062b78a0b0a09 0x19420f0c1e10d9d))) (q (q (w 0x125c3fc4bb58bea 0x24dc12c4bb791b6 0x123c24a8b369773 0x86c10881ac9777) (w 0x150c331890e977b 0xd842104bbf8a7e 0x2f0e2fc8b2c9783 0x2f16385891f0491)) (q (w 0xe5a32bc5f50cad 0xcd41988123147a 0x195e1558656947b 0x140c27e81ef02d1) (w 0xfc1f7837c978f 0x13162a084c49793 0xde2369c1490da5 0x9dc3184bcb803e)))) (q (q (q (w 0x2f36307864e8c63 0x292a5e7c1bd00f1 0x15d43324bd18ae6 0x155422f893097a7) (w 0x2f5e171866c97ab 0x15aa5c3c1fd170d 0xd12527c14d149e 0x53c1254bd9875e)) (q (w 0x2f6e246841a829f 0x2c8a5b9c5ff16e5 0xa1c3164b238a4a 0x13d41e2836497bb) (w 0x2f7e015833089eb 0xac1e1841906c5 0x2f8604881528833 0x12ea5f1c05900fd))) (q (q (w 0x1e5a5f2c48907ae 0x940394be78e3e 0xf0c1b340738796 0x2fae3008a5e97d3) (w 0x25724c6c5091319 0x1a4c31d4bed88c6 0x2fc6173825497df 0x2fce2f0854f0c75)) (q (w 0x7ae166860103d5 0x12da502ca051515 0x18145634bf58d1a 0x17f42b68ada958f) (w 0x2fe6011836497ef 0x2aca4bcc09912f1 0x1d042544ab38042 0x1f2c226885c8e83)))))) (q (q (q (q (q (w 0x2ff604f841e97f7 0x29e418d858316a9 0x297c2f185838aea 0x160e2c18a5e97ff) (w 0x1e5a600c16304a1 0xa4c12c860f145a 0x155c3204a2d889a 0x7ae34581ea9807)) (q (w 0xb40f784fb02d9 0x13ee3458a5e83df 0x1082602c6951409 0x1caa603c09f13be) (w 0x10c1994c098046 0x30361e183649817 0x2d2607c421083e 0x144442b4c11812a))) (q (q (w 0x1a544244c13909e 0x305e2718252982b 0x96260cc4c309b5 0x7cc5674c1b8be6) (w 0x30761fe8420959f 0x307e30082cd0b05 0x5942bd8ae11555 0x308e014816c9843)) (q (w 0xc6a612c3fd080d 0xd042034c278422 0x30ae22d86409853 0x3072616c3eb0b35) (w 0xfac25d4c2f814e 0x46408d82469863 0x30d648f87769867 0x105250dc6751435)))) (q (q (q (w 0xca4047878708ea 0x132a20ac5fb0656 0xfac3ca4c3796c2 0x10f43498c398966) (w 0x30dc3054c3b886e 0x22b4042841e986f 0x30f615488c70492 0x183c155876d1431)) (q (w 0x12cc077868d1192 0x8a4196832b096a 0x10a44544c3f850e 0x310e21288ac9883) (w 0x133a622c35309f9 0x17f455a4c478a32 0x24d61fe8934956b 0x302537c48114dd))) (q (q (w 0x180c5b84c498212 0x312e21388a896e3 0x15cc626c4870cd1 0x2abe2f08aae989f) (w 0x232446285ff17fd 0x207c33786770cfa 0x41c0604bff917e 0x314e21488b098a3)) (q (w 0x311a62ac6030841 0x17641968327025e 0x315e3bc860a988f 0x316630786710e3e) (w 0x316e26c81c90271 0x130c2f283410e66 0x146445c88b518bb 0x317e42585090a26))))) (q (q (q (q (w 0x2cb24bbc60312ed 0x19a2596c32d0652 0x13ea630c5730932 0xa7431e4c63858e) (w 0x31962ae85e10c32 0x28e619683271471 0x2322538ca710e9d 0x183430c876d0bea)) (q (w 0x1d3a633c32d0656 0xf0c2104c698d66 0x1bac11d4c6b883e 0x31be1f884bc98db) (w 0x31c621083c30939 0x2cb2639c2210105 0x219263ac5f90a2a 0xbca63bc71f0452))) (q (q (w 0x81417a4bc5978a 0x183c33a898298f3 0x24bc2fd870e98f7 0x1fd445682a9011e) (w 0xcac194848b0906 0x2f9c63d4c7d88c6 0x31f446485f50c1e 0x8a4196832b08c6)) (q (w 0x18345754c7f8bba 0x106c015841e95d7 0x320e1af841c9903 0x3ec17a40a38146) (w 0xa42104c858552 0x32261f384bc990f 0x153c645c5550689 0x312404a80ea991b)))) (q (q (q (w 0x32461a084d8991f 0x324e11485dd0475 0x325602082630321 0x2264bc2850475) (w 0x178c59a4c99892a 0x30a64dc3fd166b 0x302220c61d0882 0x326c20e843d1932)) (q (w 0x8ea64cc09d06b2 0x144c5964c9d8526 0x98c38f884b0ea6 0x314446480b50c1e) (w 0x17542ff88b90452 0x10844bb8865087a 0x32641fe841d118a 0x10a445483590086))) (q (q (w 0x17bc196832b117e 0x31dc3cb4c9f813a 0x1754464860f18f6 0x108446284630bfe) (w 0x22fc1ac8c99083a 0x2742f7832d0656 0x327c4498c4107fa 0x3252620c87d064a)) (q (w 0x31046214c99843e 0x9c461d80c29883 0x178c22d84410c7e 0x30ee1ad837a8883) (w 0x310445886930881 0x10f424280c08883 0x182c5c584e8993f 0x16f42e38c809943))))))) (q (q (q (q (q (q (w 0x1a5c08884b69947 0x182c63b8778994b 0x22e430788a90a22 0x2af430188c906b2) (w 0xcac04e8c811266 0x19fc2ea85ef065a 0x12d41f58c4a98ef 0x231420a87f50212)) (q (w 0x2fd220ac437087a 0x231a5fac437087a 0x1fd43e98913131e 0xa1c5fa8ca78212) (w 0x105446488650452 0x22b4462867f0bde 0x10f421f88c518ee 0x10fe2428980882b))) (q (q (w 0x21925facc9f0839 0x26c40044c7798fe 0x1424647802700ce 0x30c5858aed04e6) (w 0x17bc45f88650182 0x31dc021867f0baa 0x22c42208415118a 0x31de43e83251882)) (q (w 0x31fe04e84271159 0x116464f83e70969 0x22b45fa835f0012 0x31fc62488bf084e) (w 0xc9420a8c771152 0x110462088b110fa 0x109c5fa88ac882b 0x31d2624c023003e)))) (q (q (q (w 0x212c30785b10eae 0x98c46482291172 0x2d456a886506c2 0x22b404e83fd17ea) (w 0x17bc196832b084e 0x16c62ea8c490222 0x2fc15182710639 0x2d404280950492)) (q (w 0x311c45d88b497eb 0x1a445fa82631096 0x1db43a6860f1192 0x8ec37586f1123e) (w 0x21943e982290526 0x17542f7832d0656 0x16c445480430222 0x10f621e89f08b63))) (q (q (w 0x27c61f0833f06f1 0x231420a85b11125 0xc9462088b10882 0x87c2cd441590fa) (w 0x16c61fe8c288883 0x225fac0090649 0x25da4e9c42313a6 0x22ec4544c4187fa)) (q (w 0x2ea62a78ba89893 0xf6c5fac8bf17e9 0x2be263bc3a718eb 0xaac50d4c7f8096) (w 0x320e04e8c829437 0x27c44e94c8f8902 0x274e021809d06b2 0x2fd24f8c4890969))))) (q (q (q (q (w 0xbc264fc47b0902 0x187c2214ca98556 0x14bc4254cab88fa 0xefc1e08668995b) (w 0x32c61ff8caa995f 0x144c45a88cb1095 0x232e1a988b90a16 0x22d428c804b1095)) (q (w 0x232c1bb837d0682 0x142422c845317ea 0xff42408b509197 0x109c45c88ad06ba) (w 0x2fd446588a90a22 0x3162465c45908a6 0x273a5a8c32d0656 0x4443fa88930cfe))) (q (q (w 0x1a3424384bb13da 0xa4c4658b511192 0x11644628bf50fa6 0x8a42f7845b08a6) (w 0x114c63b48cb8bb2 0x27419248cb9196 0x109c456841d18b3 0xefc1eb83bd1152)) (q (w 0x22e43018c3c98ef 0x273c3858511123e 0x224c3fa82851226 0x19bc08881090fa6) (w 0xff424084b3096a 0x8a42f78427115a 0x30f64658c770bb2 0xd44659c04b06f9)))) (q (q (q (w 0x273c456850918be 0x224c3fa8285194e 0x17bc08881090fa6 0x19bc43285d90452) (w 0x232c63b84b3096a 0x30f64328c3d1152 0x1c3e047870f1525 0x12043fa88c9115a)) (q (w 0x30f42318489090e 0x21942f7832b0652 0xcac194870e987b 0xc04449470f8bde) (w 0x9c57680e7050a 0xdfc1bc89450a12 0xc943378043012a 0xf8419e84bd0fa6))) (q (q (w 0x1054084847f17ea 0x219446585d90bde 0x109c454887d187a 0x1a440888a988603) (w 0x31f423e889317ea 0xc043fa870f1192 0x219446584271152 0xc06231887d187a)) (q (w 0x183c3388be71231 0x1c3e2f7832d0656 0x1ddc13b8c670c85 0x8a42f7860b15da) (w 0xe9425e4be78bb2 0x19bc33c88930222 0xd0c45a851717ce 0x178c4548407075e)))))) (q (q (q (q (q (w 0x2fd438788c51936 0x120c23d87f51192 0xc0445683fd090a 0x232c2ec822908c6) (w 0xc0643e8c3d10ca 0x1c3e20385c70c75 0x31de2f183a50752 0x31f65fa83ff13c1)) (q (w 0x32c463a4cb598ee 0x23145a888c907ce 0x19bc30484b3196a 0x8ec14987d28c13) (w 0x110c306876d0dd6 0x1764196832b07fe 0x12cc34c889298eb 0x17642f783e7187e))) (q (q (w 0xc043048c7517ea 0x8a42ec88cb187a 0x105443e85ef10ca 0x2f9c28484d8987f) (w 0xd0c2ad84070b96 0xa146534c758bc6 0x329425a87d31126 0x17bc21388a907c2)) (q (w 0x2f9a653c8cb0452 0x101c45483af0a2e 0x329c45683fd1936 0x178c4658c75116a) (w 0x182461f88c518fa 0x17bc20a8c3d0602 0x219446585d90452 0x2be4425430190fa)))) (q (q (q (w 0x14243bc87491472 0x232e08884ba8c13 0x92251cc5f91659 0x10046404b2d8556) (w 0x30f6143823897cf 0xdda61fc3d90b31 0xf642948c758682 0x15dc2c94c7d86a2)) (q (w 0x32c60b88530994f 0x24f265ac10105e5 0xefc1bc4cb7857a 0xe3404e841d0086) (w 0xe3265cc351080a 0x32e44564cbb8086 0x2fd421484251152 0x22c440f845708be))) (q (q (w 0x14241bd4cb98602 0xa4c021835915da 0x101443283250fa6 0x23142ea887d0bde) (w 0x22b421488a91972 0x32e618088b1084a 0x1e6c2748131149d 0x1c7c3a884cf0c22)) (q (w 0x2d443bc87770e92 0xe04194850b0c16 0xc9c45e881b0656 0x8a42f785d5065a) (w 0x104192438190fa 0x206e1b2841a8c23 0x2cca45eccaf0b2d 0x22a44568a4f87fa))))) (q (q (q (q (w 0x117c5fa8429084a 0x19f446488c508ae 0xc044588cb90cee 0x32e61808c5296a3) (w 0x22a462c89b90649 0x22d24dcc3fd1972 0x101c45c83410702 0xff44dc85b30c06)) (q (w 0x2314432867d16a2 0x32e445483011162 0xe0618088b11886 0xcb4193850b0995) (w 0x310e21288b09373 0x28344644c598602 0x123413b86830206 0x98c221863f1126))) (q (q (w 0x64c20085b70282 0x2fd43d884fd0a0a 0xfbc2c085890b16 0x12c1ab8ba307b2) (w 0x145c30188a90aaa 0x212c45c81270a12 0x26e426884cb0c1a 0xcac3a4871f188e)) (q (w 0x22c420a832d064e 0xe045a885ef0602 0x8a42eb8c59115a 0x25da4dcc54510fa) (w 0x1004531c14114c6 0xf642c08bf50a0a 0x155402583571746 0x212c28485171152)))) (q (q (q (w 0xcb41938c470996 0x8a42eb83810bde 0x26e437c854510fa 0x32e662c88ad0c06) (w 0x13f428285cb14c5 0x142428b88a906ae 0x180c43e82290bde 0x2322531cc59115a)) (q (w 0x1a0c33b889318c6 0x22fc40f8a630c16 0xe042f783011162 0x1de437c887d0bae) (w 0x298e62c88ad0c06 0x2cbc200897b0fe9 0x15bc4648bf50cee 0x155c53185630ada))) (q (q (w 0xc0445884150aaa 0x31644568b510bde 0x1d1c63389b90f2e 0x175c1c082291972) (w 0xb1c5ff441590fa 0x212c44988c904c6 0x182c51c86830cee 0x155c20a88b90a16)) (q (w 0x207c4dc87530ef2 0x17bc18088b1117e 0x175c62c88ad0702 0x17fc5e9441590fa) (w 0x29e414e82c70c32 0x19dc32088931192 0x22fc40f866f0d06 0xe045a883011162))))))))) (q (q (q (q (q (q (q (q (w 0x24c24bdcc59115a 0x26e61c08b510d0e 0x319c14281011431 0x22c42f186430fa6) (w 0x8a41c08b510602 0x2324155897b10fa 0x21f42eb84151372 0x1f4c0808a449433)) (q (w 0x22c41558a1904ee 0x25ec43e82290602 0x175c20a89b91192 0x18ec6338c6c92f7) (w 0x2da432082770bc6 0xe043128b5112f6 0x105443e82290bae 0x22a220ac8b510ca))) (q (q (w 0xc0445884290b62 0x178462c88ad16a2 0xdea180c381082a 0x207c4ce8bf51976) (w 0x10565cb83248703 0xe0618083810802 0xe0243ec2a304b5 0x10c1924381943a)) (q (w 0x100420f43818702 0xf845fa8c9f12f7 0x314a4dcc3010c0e 0x27c5344a19993e) (w 0x28641808a1d8c0e 0x314a50cc3811152 0xff42f2840708b2 0xe044548a191473)))) (q (q (q (w 0x172c62d84de8703 0x31244584a198b72 0x22b40598425084e 0x310c45640b38702) (w 0x8cc5514a638702 0xc845fb8bbd043e 0x19c44648601059a 0x22fc40f8a05118a)) (q (w 0x28625a8c66f0602 0x207c61480a9161a 0x2da62f280b30602 0x2da425880af06fd) (w 0x26c02180b48963 0x22a4258832516d3 0x22b41808a63084e 0x277a059c0b30702))) (q (q (w 0xe0656a8ac109f2 0x107c21983c317e9 0xff451c84070842 0x12c6180809f0c0e) (w 0x2cc25885291151 0x312c29480b28963 0x2ce2f284b1115a 0x96a258c6930481)) (q (w 0x97c5a844f98c0e 0x18ea51cc3010222 0x178430c854f0d0e 0x15ae0ef856a94c7) (w 0x105645483fd0829 0x109445683010852 0x2ffe166825096a3 0x146445c815f1095))))) (q (q (q (q (w 0xdfa621c3010a16 0x212c1f58c498096 0x22d428b85191152 0x314e5a888b10166) (w 0x81462cca391125 0x1b5c3bc817d0c16 0x311c097874f0e92 0x12c024884b0f62)) (q (w 0x175c5a888b10062 0xc9262dc0b3116a 0xc0405a8c638136 0x22c433f8c5898cf) (w 0x316c5484c6d96a2 0x32e66298b511162 0x10840c7802d0649 0xff4303809f0c22))) (q (q (w 0x32e44548427115a 0x2134267884b024e 0xc9c30587790e92 0x22d42eb8301065a) (w 0xa1c6298c6d0166 0x32ee1fe8ad49973 0x22b44648cbd813e 0xc0465c85ed0bd2)) (q (w 0x95265ccb511162 0x27c1668ad50b9e 0x17b42f488ad1192 0x2d4445883010bce) (w 0x10840118324997f 0x22b41fe8607013e 0x32fc62d88a9084e 0x32e4449811118ce)))) (q (q (q (w 0x2d44458830118a6 0x2bcc1028cac9973 0x43c44987b10fa6 0x316c63380ef0222) (w 0x22d42eb8b511162 0x32e42848c6d0166 0xc942dd8a8c8f63 0x108464f8459080e)) (q (w 0x181c04f83fd083e 0x1ec44548427115a 0x1ec65a888b10602 0x232445c809f0701) (w 0x17b42f485eb115a 0x22c41808cb90f62 0x2854305438196a2 0x21343a787790d66))) (q (q (w 0xa1c28c8c47025e 0x97c13088931096 0xc041938c6d0702 0xe0605988b50bae) (w 0x26f422e855f0c75 0x16e42008b2917ea 0x2b04241868906ba 0x22e404f861915aa)) (q (w 0x17a42f588ad1192 0xc0445f881f0bda 0x314a2afcb511162 0xa1457a47b18a12) (w 0x3bc08888930fa6 0x22d42eb8b511162 0xe04462855f0166 0x285430880b4942b)))))) (q (q (q (q (q (w 0x1d24623884b04c2 0x22d42eb860b0ef2 0xe04462855f0166 0x27c56a88c90f62) (w 0x22c41fe89790fea 0x1846180860716a2 0x2324308867918b1 0xc0404f83fd15aa)) (q (w 0x312a308cb511162 0xe04462855f18b6 0x184630888ad0f62 0x312e22d85e3080d) (w 0xe044628b511162 0x2c4c2aa8bf498a7 0x314c22d893107fe 0x28e444986791192))) (q (q (w 0x23145a888b10cde 0x1a244984a398702 0x28544648c5388b6 0x98405a89450fea) (w 0x311c265884b0a8a 0x28e430587790e92 0xc0419683270c22 0x22d42eb8b511162)) (q (w 0xe04462855f0166 0x2ce1808c630f62 0x21921c0c15f04ad 0x144457a40b38166) (w 0x232445488b90bd2 0x30bc56a8b9706c2 0x224c3e982850806 0x251407781110fea)))) (q (q (q (w 0x181c43285d9016a 0x157e0598301013e 0x181c0108023180d 0xc04192855f0c23) (w 0x12cc33782f28abf 0x26d424383d70e1a 0x7c411d82e700e2 0xbc11382330546)) (q (w 0x2e820f8c25704a2 0x310c42588b9109a 0xca40a0815d02ce 0xc9e180832d064e) (w 0x232445c850b15e9 0xca618086010c0a 0x142c6558af51191 0x8cc45c8bf5017e))) (q (q (w 0x7c412b835b06aa 0x1f4c14283270652 0x100c20287f51126 0x25140778111021e) (w 0xcf42ec804316d2 0xc044618341116a 0x22a419280b3103e 0x157c45685ed084e)) (q (w 0x1d2462340bf90ca 0xd0c30588b50ef2 0x232464f85e90cf2 0x182a0f8cad5083e) (w 0x22d42f486790c12 0x26e4464898d06fa 0x108c4c3835913a6 0xc0404d85d9117e))))) (q (q (q (q (w 0x29cc4c243278086 0x19e433f88c9118a 0x1d243bc860b0cde 0xd0419e88b5188e) (w 0xc9c45685ed18be 0x97c44980b3117e 0x21942ec82611096 0xc9e1928301017e)) (q (w 0x22b430383fd03e1 0xc9c45484270a36 0x212c2ec83250136 0x97c130889310ca) (w 0x2ce0598301017e 0x109421484151159 0x2ce18080b31162 0x29a205fc3890939))) (q (q (w 0x12c05a41f18c0e 0xc9e2418662864b 0x552194c4871711 0x71c09c41558d9a) (w 0x157e2a984da882b 0x1a341c283db17a1 0x107c1b083328c13 0x26423d8c603083a)) (q (w 0x181412947d38416 0xf1401183668feb 0x13f2449c37706fe 0x180c1b148b58bfa) (w 0x54245cc4ff0a02 0x230e27484ed03be 0x1e92462c4c31351 0x922081c10301f6)))) (q (q (q (w 0x30a2cec5a10b3a 0x26f45f5427384e6 0x73413681ac930b 0x8ea4c3c63f0c76) (w 0x17942d848af915e 0x17fc2008bda8b63 0x9ce13980e8931b 0x183c4c8c2931425)) (q (w 0x284e04f841c9373 0x25f2462c5211189 0x172c2db897d88b2 0x45c08d8c3c942b) (w 0x17741438a431473 0x177451c4a43901e 0x2d46349882a9473 0x10825c4c0a50fd1))) (q (q (w 0x2a9c3d44ba1813e 0x2a9e57a88168f53 0x2f4614680f315e1 0x2e2e3058b8b09d5) (w 0xbca5edc5451689 0xfac2ca4beb81e6 0x310e307884097eb 0x3102515c4451455)) (q (w 0x43c0404c47813e 0x1a5441e4c5987e2 0x317e539872498b7 0x2f1a631c6110169) (w 0x120c37a4c678c06 0x21041518c6d8bfe 0x46c08c8a171866 0x116c31d4c9f8bde))))))) (q (q (q (q (q (q (w 0x32e62138822995b 0x1c924eac48b13a9 0x17f452f4cbf8012 0x46450b4cc18ada) (w 0x125465f4cc38236 0xc82662c837091e 0x13c44194cc78222 0x1c92664c5630ada)) (q (w 0x332e411883310fe 0x22666c3fd12f1 0x2d845a24ccf8792 0xef445c4b458c16) (w 0xa4c3e348b98a02 0x45c08d823f847e 0x2d864da880f0bba 0x203a4fec2cd13f9))) (q (q (w 0x15cc61f4a399472 0x9440ae8724987f 0x9c57c4cd1859a 0x122c02580eb0e4a) (w 0x109c41588230212 0x28dc4208265084a 0x30cc151880f102e 0x92c04787e9010a)) (q (w 0x4645b086f91026 0xfac4f64c338236 0x109c420882b1046 0x182c33786710cfa) (w 0x20ba669c80f0bba 0x208c62ec83318ba 0x142428d85130a32 0x30cc131880b19a6)))) (q (q (q (w 0x204c125808f0fd2 0x1de437c811b0232 0x332c4154c3396c2 0x182c21284270a26) (w 0x97c40588170cfe 0x203c2ee8c3304c2 0x20aa619cb610ef2 0x146462e4ccb884a)) (q (w 0x3176284880b0a26 0x142c41989f30e49 0x317402588bb105e 0x32e4212882b1866) (w 0x12ec22c8c5e9867 0x208c08883eb1236 0x19fc2138841102e 0x182c415866f0ce2))) (q (q (w 0x177441b8c33084a 0x30ce5b08779101e 0x27224b3c9671081 0x1d0c3ac49c984ee) (w 0x3176359875a8eb3 0x210421289d51055 0x203c619883d146e 0x464125808f0fd2)) (q (w 0x11fc65f49d58236 0x12f425b8c770912 0x29e265cc83708b6 0x32e46654cd38aea) (w 0x20f44ea8817020e 0x92c04787e91866 0x316a4eac11b0232 0x1a1c4204c5b9866))))) (q (q (q (q (w 0x275462d8817146e 0x203c619883d0232 0x1be44da899493ab 0x2756407811713aa) (w 0x19dc12f8c1f1081 0x20dc08a8683102e 0x316e1df84bc983f 0x205c0048111194a)) (q (w 0x1f1c6258285075e 0x18fc2e3861b0e4a 0x203c41b82771856 0x2812652c45b0bc6) (w 0x20dc08a811104be 0x19e415882f299ab 0x155441b8c5e99af 0x24c40e689bd0dea))) (q (q (w 0x20dc08a860112b2 0x32e262fc45b0bc6 0xfb43d34cb98212 0x335c07780f7097a) (w 0x109c4118cb90fd2 0x335440b8c5f1082 0x329411c89b50e1a 0x46c212882b08b6)) (q (w 0x1764619883d022e 0x27564ea8813101e 0x275461986931079 0x181457149d59996) (w 0x57c64a87249867 0x275264ac21f0a4a 0x20dc65f49d58bda 0x26c42008cce9973)))) (q (q (q (w 0x2745598977083a 0x130c1ab84fd0e4a 0x275441388370c06 0x204c2f7824a997f) (w 0x46c08c8085013e 0x2102665c9d5104e 0x17a462fc81318be 0x203c2ec860b0bde)) (q (w 0x45c6528238999f 0x329608d880f0bb2 0x164c2cd83c10af9 0xb2416181ad0aae) (w 0x29e266ac837022a 0x335418d825102ae 0x20dc08a821f19a2 0x1acc11e4cd184be))) (q (q (w 0x3366305878319ab 0x17ac668880b0a26 0x176408b811b1066 0x4444158c1f101e) (w 0x20dc08a825f140a 0x32fc4114cd18bc6 0x32fe28c851b105e 0x32fc30585e912cd)) (q (w 0x202c11e89b50ef2 0x20ac60f8cd1192a 0x46c12f8a050222 0x176408b8837022a) (w 0x1fa24b3c5e3101e 0x28164208107057a 0x1db43f483f512f1 0x19dc32482bd1056)))))) (q (q (q (q (q (w 0x1de4660860b1082 0x259437589b50546 0x46c08c8cbf047a 0x203c2ec811d022e) (w 0x180c4b388130bde 0xc821fac9d5104e 0x25941518cc1140a 0xfd44058263043e)) (q (w 0x204c40781170232 0x10a441543f592ce 0x17fc2c146499046 0x41c3f482bd1082) (w 0x87c4b282a30642 0x20dc08a811904c6 0x2754413880f022e 0x28164b388130bc6))) (q (q (w 0x192c42085ff14bd 0x1de4275860b0ac6 0x1bac4da82a30ea2 0x46c08c823d12ca) (w 0x2754413811d022e 0x32562f7880f0bb2 0x29e465c855516a9 0x2ca42ba8573091a)) (q (w 0x209c41b811514be 0x192c3054cd193aa 0x202c2898c9499b7 0x204c1fa8833140a) (w 0xa143e343f592ce 0x1be44da89678472 0x46c08c85ef146a 0x281640785d9022e)))) (q (q (q (w 0x176408b811b12cd 0xa1465a4967901e 0x2a7a64ac80f0f8e 0x3cc3d387e907e2) (w 0xa1417980ef01fa 0x1e9e4ea8827101e 0x1c3464a882b0f8e 0xfd440b8967136a)) (q (w 0x261c1d38cb892cf 0x123452482dd0926 0x15b466089850cc6 0x17ac42088330c32) (w 0x181c41b81150bd2 0x332266ec9d5104e 0x1bac1a386630ea2 0x18646528ac10906))) (q (q (w 0x19e460f88411056 0x204c3038cdd12ce 0x209c08e8119140a 0xfd440b85e313aa) (w 0x2104636882a92cf 0x275441386790d06 0x155422f863a940b 0x1864249848d1972)) (q (w 0x1a7a560c9d5104e 0x1f1c4da81f70202 0x9dc1d382390b36 0x45c08d863d0c76) (w 0x1a7e2aa880f0bb2 0x79c32081bf0449 0x1ab453b83a707d2 0x96c130802d03de))))) (q (q (q (q (w 0x171c2e4842104aa 0x20ac2aa869f0b8a 0x204c2428cc50c0e 0x210415882ab0fd2) (w 0x275441388371582 0x259c1518a050bc6 0x204a0f7c3f5102e 0x2d6c42082ab03e2)) (q (w 0x205c4b382a303de 0x7be4ea882707ea 0x21042ff8b5719a1 0x4543418677102e) (w 0x7c64ea8827106e 0x209c0f7809d0e49 0x17645a241ef93aa 0x287441343f5901e))) (q (q (w 0xa8c594469f93aa 0x1bfc6618a351082 0x464341860b0f06 0x14242ec89d5104e) (w 0x1ab62f7880f03de 0x171c5578bdb0c79 0x8e42f1841f04ee 0x1bfc35987491996)) (q (w 0x45c08d87830ef2 0x203c2ec89d5104e 0x7c24b3c1ef0a12 0x21042f18b9d053a) (w 0x4544b3860b0cee 0x142440785d9106e 0x2e94276496783de 0x1ddc37f87511996)))) (q (q (q (w 0x20cc33b860b0f06 0x259c2ff86031082 0x204c2f786ad102e 0x209c08e81190d3e) (w 0x142440785d913aa 0x12ea34fc82b03de 0x32e2356c10f07e2 0x12dc550845d08aa)) (q (w 0x259e4ea88270d3e 0x333c64f867918bd 0x1bac4da891f0ef2 0x7bc28489d5104e) (w 0x1a7c4b38111102e 0x205c3e382850472 0x46c34f89670222 0x1a7e40785d9022e))) (q (q (w 0x20cc24185230c91 0x209c2f485eb1082 0x192634f81ef13aa 0x1d741dc8713069d) (w 0xe842a684ed09d6 0xfd44198177099e 0x14a4291880b105e 0x1d4421488230a5e)) (q (w 0x1de43bb86d70e92 0x408c860b0f06 0x17644ea811d022e 0x19240f78509101e) (w 0x15d452f4001907a 0x45414e8a79058e 0x275441385ff106e 0xee42f181f08773)))))))) (q (q (q (q (q (q (q (w 0x19dc3418841102e 0x2a9a000c83d0002 0x1904077811104ee 0x11742aa83e7097a) (w 0x11ec4208cb90fd2 0x20ac2418481090a 0x142434f86490002 0x2754413883d03de)) (q (w 0x164a000c80f0bb2 0x193c17b856303ee 0x128c25385090a8a 0x183c56c860b0c5a) (w 0xa1c33f85d90bd2 0x1c343758937101e 0x1acc3c889b50ef2 0x31020f7c0011472))) (q (q (w 0x209c21488231996 0x7dc53b41f193aa 0x13c417b85090ac6 0xd1c07d85eb09da) (w 0x1fa4419848d1972 0x7c45348b330842 0x208c665893507fa 0x7bc42085ff0852)) (q (w 0x2754413811d0232 0x247c40782870cfe 0x26d438686eb0ea2 0x18ba0f7c0011472) (w 0x3bc2228a4315d6 0x17fc2418c310966 0x19fc2ec89d5104e 0x1acc3c8880f050e)))) (q (q (q (w 0x20ac1f580011472 0x11142d843b983de 0x208c1dc884115b2 0x182c2858511105e) (w 0x17644ea88270bd6 0x1de440782870cfe 0x28e43598791136a 0x2e2462043b98002)) (q (w 0x145c3d388230562 0x1d7c39d854b08a2 0xe8c21787050e06 0x182c316876d1026) (w 0x17a43078cc315b2 0x65c08e80030236 0x19fc2ec89d5104e 0x1bac48f880f050e))) (q (q (w 0x1e444da87790e1a 0x20ac0008a390d66 0xe1dc883303de 0x15b43648ccb15a9) (w 0x20cc00188410906 0x247c4ea88270772 0x20ac0008a390dd6 0x28843e3400383de)) (q (w 0x19f440781170236 0x1d6c359823e832f 0x332c210834709e2 0x47408b811b0232) (w 0x203c2ec89d5104e 0x142456d8a7683df 0x7bc65c84ed0ac6 0x24cc210848d068e))))) (q (q (q (q (w 0x45408c85ff1666 0xc40b811d106e 0x275441383fd1046 0x20cc2f58ccb0ea6) (w 0x10a45b086f903e2 0x40cb8c430002 0x11642298cb88003 0x11ec1f38cb8823b)) (q (w 0x209c55084b7097a 0x209c550811d13aa 0x444000882b13aa 0xc40b80011056) (w 0x205c51c883c8003 0x28e434788168007 0x7be34a8000823b 0x183c34c81971055))) (q (q (w 0x65e00081ef107a 0x9420f7c09f18d5 0x8fe05a81f1860e 0x28e441e8c9516a1) (w 0x247c15889b50e16 0x26466587e90df2 0x433789d5104e 0x208c2888832860f)) (q (w 0x27544138b9706c2 0x1de430584210e4a 0x433785e9136a 0xc1c4ea88270c0e) (w 0x1bac48f8a171026 0x46c08b85d9047a 0x203c0cb88170232 0x204c1838261161a)))) (q (q (q (w 0x8f4375891f142e 0x46c08c8197102e 0x203c2ec8117022a 0x27541fe8826832f) (w 0x32e40ae8386860f 0x196c246849304a2 0xc1c04f82611266 0x44ea8827022a)) (q (w 0xa08ac1971082 0xe00086890d22 0x65c42086870001 0x208c1ac8724860f) (w 0x92c04284290842 0x46c08c86eb123e 0x17bc0cb88410bfe 0x209c1fe81151026))) (q (q (w 0xc1c41e811d13aa 0x65c42080011056 0x21435a86ea823b 0xff408e8ad50006) (w 0x210408a88130bde 0x209c08d8119032e 0x32fc419400393aa 0xc40585090a26)) (q (w 0x43378cd88007 0x45c407811b0bb2 0x1a3442041158006 0x45600081150bd2) (w 0x209c2148c471045 0x204c08a882b13aa 0x33642f588330bde 0x46c2ec80010cde)))))) (q (q (q (q (q (w 0x60018117101e 0x3192001c0e300e5 0x1a1c66040738d16 0x4563468b1281c7) (w 0x2dda08bc50b0f35 0x17f459141198a16 0x4762f28c288237 0x2ea20cbc3a718ed)) (q (w 0x181c61743078bc2 0xfd622b87948773 0x231a217c5f5165d 0x177c26944a38bf6) (w 0x35e07980d6894f 0x2e1a269c607180d 0xe4430444f181ee 0x18262ee89b88a9b))) (q (q (w 0x1a02324c5ef15d9 0x17f45cf46818202 0x1ad62fa8b388d3f 0x2bca381c6051841) (w 0x17a457a47058bb2 0x1cee2f789ce8e4b 0x219a3afc5df0f65 0x19cc51647958bd2)) (q (w 0x160e34585828f37 0x140628085bf0a09 0x1822282c50f1735 0x1144f946098ce6) (w 0x19262ec86488f4f 0x1c0a34fc38b0d3d 0x17743cd470385ba 0x144c28c88f68f37)))) (q (q (q (w 0x4bc2ef84ce8f67 0x2ab460947c78982 0x202e1148cd48fd3 0x2d7c0f181e102ed) (w 0x14140a485f90a1e 0x1b444da823c83c3 0x203e09782290bbe 0x341b683a10675)) (q (w 0x202c3a784cf099a 0x1b8438b880f02f2 0x52428784ed0bbe 0x8a40f084c10bf2) (w 0x42828537025e 0x185c1fc872083c3 0x1c8c38a833a87f3 0x1c6230bc3a10677))) (q (q (w 0x6d40f0861707f2 0x133c266836d0742 0xc042ef880b0e9e 0x141429b89dd0486) (w 0x13b40bc801302ee 0x13042fc81490a1e 0x4cc11e40138002 0xfe63448a2886db)) (q (w 0x185e2ab821d0b35 0x133a38ac3af0c81 0x1c5e2ef823d18d2 0x13a238cc60116b1) (w 0x19dc47f47218692 0x23ec0eb472391d6 0x186430085d083af 0x204e24186ac901f))))) (q (q (q (q (w 0x205e020815d031d 0x1d9a411c52306f5 0x146442f4827813a 0x20be06180ec9057) (w 0x22604482310495 0x8c6236846911d1 0x8c43fd84671011 0x17a42f788908463)) (q (w 0x17b42f7888288cf 0x20ce21488cc88d3 0x3fc3e24837884a 0x3e43d140ff8f4a) (w 0xe0207cc0ff01ea 0x3fe2dd85b304c2 0x1e8e3df80090f09 0x1d7a41ecc5b096d))) (q (q (w 0xb420e48418e92 0x8c20e48678052 0x252430548c7803e 0x259e2f489191293) (w 0x26e63018357150d 0x423784731331 0x275638882f0939f 0x29f24f9c6890e31)) (q (w 0x455c4a058002 0x26260008988945b 0x52a459c0011165 0x434e414b8002) (w 0x1600080048d3b 0x1aaa350c0010d41 0x435146ab8002 0x1aa600086a88d47)))) (q (q (q (w 0x17a370c0010dc1 0x4371405f8002 0x1b7600086dc8dc7 0x1ada353c0010d4d) (w 0x40cc46b78002 0x28e60008b948333 0x8224ccc0011331 0x414c42098002)) (q (w 0x1d8e00087628533 0x126a000c001115d 0x169c52c48af8866 0x1040ae81909487) (w 0x290c07d8a4494b3 0x19ec23686530b3e 0x142c4444a7d8562 0x10cc24e4aa7910e))) (q (q (w 0x2b0629487329573 0x31c2575c6a90dc1 0x148427f4af388ae 0x214257ac4c302be) (w 0x29f2589c8df025e 0xf4c3e04a7d8bd2 0x2e643ce43d391b2 0x19ec1588a7d1647)) (q (w 0x6f42ca4a7d81f6 0x1a7435c4b298392 0x1b8435f80bc8d3b 0x54205ec6a90d46) (w 0x1dca0a8c6dd0d9a 0x164235cc8f10012 0x1c5235fc55507c6 0x4bc11e43ad875a))))))) (q (q (q (q (q (q (w 0x2cbe66984fa8e2b 0x241a4fdc5c913f5 0x12f2599c5e90bd6 0x97c12a4b398222) (w 0x2d162e785c1013e 0x114636f873908a1 0x1b7e3d883650839 0x6960cd81a5053d)) (q (w 0x180c0b083610a05 0x2d460ec85688e73 0x94457781571475 0xe0630283809477) (w 0x14645abc21f10b5 0x14fc1f5859096b3 0x178431e4b618a7a 0x2e4a5bbc53d0a86))) (q (q (w 0x2bd25c3c90f0906 0x147c6484af58c0a 0x2e262a0853d0bca 0x31045cac42911ad) (w 0x1e0c37f8249010a 0x176411485ef0c16 0xb2c24e8a1c9733 0x2e6e1ca8391059a)) (q (w 0x2e4c5cd8b991119 0xe4435c82a3084a 0x18f25ccc3950716 0x2e6e29e85430bc6) (w 0xe2c35c867d1731 0x2e6c48583950722 0xba25ccc30505f6 0x21420f8ad5090a)))) (q (q (q (w 0x182c3c186ff0492 0x69c44682290bde 0x16cc2ec82a30356 0x118c12c4b9f8b72) (w 0x182c3bb8937143a 0x2e7c166890f0bd2 0x1f8a5cfc5d90546 0x248c3178ba58526)) (q (w 0x19ac25b8797088a 0x243c402849f0c1e 0xe541c882cd0596 0xd8a5d4c8e50546) (w 0x141c1b88bdb8046 0x504042894509fe 0x24bc51a8249100a 0x8a430587830dfe))) (q (q (w 0x23942f68ba9111a 0xe4429f85b3173e 0x2e7e2ec82a30a82 0x2ea44468ba50c91) (w 0x8d25d4c5d90812 0xd8438e42358356 0x174411a824f0842 0x2ea45c9860307fa)) (q (w 0xe441c58543173e 0x2d8211ac541072a 0x239421388d70a46 0x243c2fe8bbf0906) (w 0xbfc5cc82350ce2 0xbec5cd890b0606 0x87c09c4235860a 0x2d6447d85e509b6))))) (q (q (q (q (w 0x14f40d082350a12 0x181459042358a82 0x2c863358804849f 0x23ec5acc51d09fd) (w 0x13fc01684fc9733 0x2ea62a0853f173f 0x95a11ac23510e9 0x2e944854bbf813e)) (q (w 0x26d447d823b16ee 0x91c4b286f9025e 0x17642f582290292 0x304e21388e4980f) (w 0x26c46b80b50c22 0xa8c603888d16d2 0xc1418182ff16ae 0x21d411a890305f6))) (q (q (w 0x26c38e42358e3a 0xc1621388d685ff 0x2d5a603c1491469 0x179426c4b578a26) (w 0x307e2a0853d0682 0x684610c13909b5 0x1ae2617c5410a7a 0xe541c8838b0852)) (q (w 0x311e2ec88749887 0x183c507ca0f0c15 0x120c485890f0ce2 0x12ec222845b04ee) (w 0x2e4c0888b39063a 0x235c6218c47084e 0x8d4617858f0a52 0x17ac1c583950722)))) (q (q (q (w 0xd045ca4c5b96ae 0x316c2c68c2098bf 0x316e2a0853d0342 0x109c3388b870975) (w 0x23c436a877f0c16 0x235c01b842902fa 0x13842c78529024e 0x150429e81f709b2)) (q (w 0xe541c882230f46 0x259a3d1cc470716 0x2014487888d0ce2 0x118c242848304be) (w 0xe2c21384bb1726 0x30825c3c3950722 0x23c446b8b870b1e 0x242c3d18c5f0682))) (q (q (w 0xc4c1848c4716ee 0x14f40d08c5b062a 0x2d5c2f5885b0a82 0x27438e43138bca) (w 0x23ea3d1c0b5062b 0x116c49843138626 0x21d414987d496af 0x175c1a381170eb6)) (q (w 0x10c38e47d58292 0x1f54202837916ef 0x264c3f1845b1216 0x235c47883eb0222) (w 0x23944468427084a 0x216c33285ff0c02 0xc4c2a1853f046a 0x259c44647d58d1e)))))) (q (q (q (q (q (w 0x1274485846d143a 0xc340838b9b100a 0x12841ca8391062e 0x1e8a18bc90f0cee) (w 0x10a446b831716ee 0x2e1e0a4817a862f 0x175c42d850f062d 0xe545c987d50626)) (q (w 0x21d218bc38b0722 0x316e287817d025e 0x1e8e01881110f45 0x19c448585e31959) (w 0x1b543bf860b0cde 0xc5c47887a318b6 0x143c29e854303ee 0x1f5448785f110b6))) (q (q (w 0xe2c1c883951726 0x141218bc3130bae 0x1d443bf8c0719b6 0x5dc36786d5123e) (w 0x223443a8149025e 0x7dc2eb831704be 0x17c442d83130a1e 0x78218bc7d5121e)) (q (w 0x301c11c82b50376 0x247c4da85f10452 0x1d2426686cf0ea2 0x143c260812f0da2) (w 0x94c61182548717 0x1b3e53884cc8a0b 0x2da40b682ff04a1 0x109c47888d70222)))) (q (q (q (w 0x139411a81a7084a 0xe2c0bb4235862e 0x8d4446814905ff 0x7dc43a85df025e) (w 0x243c42d83130a1e 0x97c44642358faa 0x1b462eb838b062f 0x1b440bb8149062d)) (q (w 0x216c28781f7025e 0xc4c11a87d5121e 0x14b460f423590ea 0x8d610f82348627) (w 0x18aa18bc5fd0cc9 0x13ea315c60f0ce2 0x9c41744fb8bfa 0x20ec19846d18056))) (q (q (w 0x10a466688f08f47 0x1f561ab860311ae 0x1e0c417c6b31329 0xc144724a718c16) (w 0x240c3d1836106b6 0x2b9c4784c23846a 0x109c46b8043084a 0x316e38e82351206)) (q (w 0x1acc62fc12f1329 0x27c014816898cb 0x141c27e8421030a 0x316c472860307fa) (w 0x240c2a081a70a7e 0x2a5211acc23046a 0x3cc3ca4a958052 0x243c2eb87e30f2b))))) (q (w 0x163428e881311f6 0x7dc0d381a1044a 0x149428482351146 0x23c41fe8979100a) (w 0x235c213842911ca 0x2ea43d148138a46 0x150429f881309fa 0x1027)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51177630859696522518938014279056539652),(1,122607224676495),(2,1805979735667294212),(4,1053962173398220935),(5,1097756),(9,59488956659663841706005026728650768388),(11,108203214755541699262603271),(13,130868802688602808906743815),(47,3189150858733424164177580376726053472253952017),(57,1148557008569901229),(68,11437512798288398827539),(81,999917328669073543),(89,67),(94,1753254225954763819422961832527388271059811970501207703556),(95,9371954918370355814558),(107,26296534901074886576562205),(108,1157525168114368566),(113,140204712976574),(124,86871083065377),(127,1103508914581086358),(129,711647912471830561),(138,140202833838287),(139,1612345298226036774),(140,1612349146651205670),(141,1148544913740587177),(142,125908847050953),(149,2535603289261842429467073706270749),(154,28318010464902690997973752619012672195767316824068),(156,11544101029),(157,125355601207437),(158,15302197413),(159,15302230181),(165,2150190453584585897409895756611588),(167,93696104915636158038458375),(168,262460819745340580137078677510),(169,10847144907794660253702),(170,14647174191377277050886),(173,633902377658542324192136994978),(180,819750800968704134),(181,1035927981531660455),(182,1035923583082487942),(183,1035927981531652230),(203,140754468610253),(204,1806001728584532012),(210,12886450351),(225,5192923329947815094563755007525026),(235,1026940575633997924),(238,11437512780695877312527),(240,886396201694690895436865437737),(242,128452426897000134244352014),(245,631425893227580087885358186656),(247,1108003719927685303),(248,77680605182215324253298838),(260,32038895664264827462058000),(280,1144031963700273247),(282,15772164273),(283,169328817643556),(287,77680605182215324253208712),(288,1153060608197492924),(290,1396149973036613654),(294,11437512780696078565398),(295,8781695141208057634985),(296,855785096552431766),(300,115457138711705835902058558),(309,130870721258093759498174490),(313,67103426629303556990222478),(317,96718788498638895130607647),(320,114852675792886372512522269),(332,307041168527758110209454997532),(354,8633945526239057166495),(355,9408893426020367302818),(359,869295893823799432),(383,172882718311401265674824244039521663238180),(384,1491011),(386,15772221527),(387,1153060608197230779),(391,5192928283521324121560996096958642),(393,129207985840297),(394,15772344471),(395,9445881521099197178046),(396,42206903836746260348224330628091609246),(402,905324691513933974),(403,77380661420849021799112919),(404,9445881522749001441487),(407,13221773446),(408,13355991174),(409,14161297542),(410,1859718),(413,262470492037476336092465086468),(418,125358017413317),(423,12027664488512367419398),(433,963883583378350214),(434,1035941177416278150),(435,1035945575865442438),(438,11363716822490753155077),(448,8523224525002509721750),(449,15053020595190753755202),(451,13758644358),(453,735374771010397199157640470569),(454,13892862086),(457,14698168454),(459,119860593524899),(470,1153060606586691772),(476,118210789040263),(489,9298059812248247607377),(490,262470492148165809933201719312),(506,140754468692168),(508,9408979023553500029150),(509,1837518131762454546),(522,11275640973),(524,122608969900183),(526,122060220711062),(529,1013428127551529110),(535,115457138711697588155244575),(536,126941712488478997090025498),(542,1153045214363123867),(543,1013428127148531847),(544,9445795942808658911401),(552,262472305979671133941301526556),(562,115457138711701986202050622),(563,17047142519),(564,14362787959),(593,11437373174605322534943),(595,107598382910851808959569961),(600,1139536614907412668),(610,15436906723),(617,968382783885336742),(622,1062977070777794724),(625,1071984270166614182),(632,11806492703663698731025),(634,1076488417469587590),(635,38388006850631808615448607),(636,7932955736241568268438),(637,9408979019154983493822),(640,1071984270166769830),(642,609136019573626447386241253544),(646,13208332683068834390054),(677,1639370194458083372),(678,9408974512256620175567),(687,9003056068993060544676),(688,1135037413527748780),(692,1648378493358686254),(693,1648386740299874343),(702,1144045712428351662),(705,5172640920948995331881740969377954),(718,1396180210076278806),(728,125908847091913),(772,14020097521897922011165),(776,968375087236456583),(779,9445872504002324045969),(785,1144052860663316666),(789,14020097521899197530204),(792,9445872513900344090685),(800,1153060608667254972),(802,1148536116574019782),(804,576517930935050293),(810,14093889002892771967038),(811,124826313813702166018711574),(820,1153061708313116862),(821,115457138711705833821421599),(832,37783433390982034291671069),(846,1193490186344906756),(847,9408879921819226218658),(848,1769950938648330244),(849,1787965337157812228),(850,9445602263833815408807),(851,1751958533056086060),(852,1823994134176776196),(853,1842008532686258180),(854,140752589668497),(855,126035239624321692378562613),(856,3514653),(857,3547445),(858,115463853331053361089617967),(859,1769972931565568044),(860,1008926177124515936),(861,3547409),(863,9445872507302469804233),(864,1153060609606779068),(865,3547421),(867,3547423),(868,1153061708313116883),(870,3252519),(871,2353026940507877404979661744947236),(872,67103426665348848495616135),(873,21269757558192729165186067342448394248),(874,3481897),(875,3547433),(876,124826092160020613624643610),(877,126035017979635242799349786),(878,1783483730447679532),(879,67103316016415099577352326),(880,1819512527466643500),(881,1842030525603495980),(882,14499618272979467206722),(883,127008492937417),(886,1099008615300833476),(887,3121461),(890,9445881522749001416894),(891,9076653869361651695667),(893,316951037953259041289128001574),(895,3547447),(896,14942340130748496445506),(897,77380661335251488196714671),(898,316948317205951512382475075613),(903,9445872510601273245892),(904,3547457),(905,3187015),(906,11363716822490753155113),(907,31435797993673398306619428),(908,9445881522747390484639),(909,3318087),(910,1925254),(911,126035018231867610875183154),(912,886400735498763035597200875593),(913,1144039664711114852),(914,38387674885799676314124319),(915,1097835),(916,1148557009711120606),(917,11275386920),(918,15301918820),(919,13422870600),(920,77378373727311667563593878),(921,1044961022799585444),(923,12885999680),(924,8560329705974398263431),(925,316947712743041708916648173597),(926,12950091770787864870978),(927,16912531580),(928,115154907121677145612091424),(929,3514721),(930,89464348029142593159110694),(932,3416421),(933,1153045213624926303),(934,3481957),(936,3383655),(938,3449191),(939,3481959),(940,2941281),(943,107605761626497342771732521),(945,37480722140567033904218156),(947,17046749310),(949,14362394710),(950,124826092412252981700476978),(951,12214911030),(952,15436136550),(953,15033483360),(954,1097780),(957,3121529),(958,118209849516195),(962,9664774160),(963,14093884498192089227295),(965,9408947493956987871391),(966,70730683699002957085638806),(969,3137857),(970,38387674885799675508809757),(973,314474553264218049226603929629),(977,15772213382),(979,8523422693282121326727),(980,70427862038360933633769640),(984,1040453574143000726),(985,126459138875433),(995,107598235332395619655786537),(996,1387172460931506229),(1001,8633945523490613698722),(1002,1058472920455110815),(1012,126457260343401),(1018,8523251547150365376678),(1019,10604298270),(1029,1950122414017257508),(1031,77078356151936474907336882),(1033,135255702692017),(1035,8560118013149324804231),(1037,609136020754357694537387278470),(1038,316948317648849017134846967840),(1040,35062058795060036347797535),(1041,1040442028130336904),(1043,139652406370430),(1045,1144006672785416293),(1047,238047958835236),(1049,117661166739542),(1051,14362935393),(1054,1153045214430617760),(1056,126041880375620437686001705),(1062,126034354072493372836585513),(1075,122060220457095),(1086,9076622340864584368191),(1087,127008694149255),(1097,72241878047169870420320452),(1098,138542827675701),(1109,125357748199465),(1111,8265145769249180598430),(1113,51177630859696522518938014279056826374),(1114,9408911461862038323398),(1115,125908041670792),(1116,589329584920792349826102902918),(1117,125909182521480),(1118,77380661366800326631866544),(1120,126034796825896133218549796),(1121,59488916131983744046680402108340305926),(1122,1040457421293019305),(1123,122060220211335),(1125,1153045214564843713),(1161,96718788228420168440864797),(1162,123159665180736),(1163,123159665098806),(1164,115457138711705834291126303),(1165,9408852908468268966048),(1166,7261870196598804012851693875413014),(1167,3383607),(1168,14093884498192760234015),(1169,3416445),(1170,8560329705973257527462),(1171,11437535333329435811862),(1172,7748648030109607269857580502409238),(1173,1013432525395492894),(1174,11437512784544503603222),(1175,11437373172956055117855),(1176,1153061709319864540),(1177,1148539965200285846),(1178,17114521759),(1179,3383679),(1180,21270224108100204141402147512174231612),(1181,2596462903820604222816333502840863),(1182,10134143006),(1183,119859049816219),(1184,1148557009039884481),(1185,9445872512251077689564),(1186,1013411081899655304),(1187,108203214782563847118823494),(1188,1724949033946873960),(1189,9408979022452780179644),(1190,2596457951153752788629761435336736),(1191,864759852227338293),(1192,106113677393950),(1193,55616122338037385077784606),(1194,1153045214564942025),(1195,9408708759741464232078),(1196,9408979022453115945148),(1197,9408852909568585900192),(1198,14093884496543291547710),(1199,633902377769231813425566597279),(1200,64987179143083960426365063),(1201,2548021),(1202,279253417023815716),(1203,316951038064038608015548932127),(1204,9335151507164830122180),(1205,9335151507164830122185),(1206,73753182891143743537709225),(1207,101709120978984),(1208,2629941),(1209,11400380605617169367072),(1210,19647332235247981995261984),(1211,1040449725517078678),(1212,1108009217821393055),(1213,1108007568822427798),(1214,1099002018231066825),(1215,9445881522748867313852),(1216,999917328266420359),(1217,115457138711704185023766583),(1218,633902378470239620021729198242),(1219,5192923331761572821935160869372066),(1220,314470321470415540720478142508),(1221,1026943867390058592),(1222,140202431144134),(1223,2629943),(1224,940873120095352198417036517405),(1225,1153045214430568608),(1226,169328482099236),(1227,101709120962600),(1228,262470492037476332793191841836),(1229,9445602264933595545769),(1230,118210990497954),(1231,9445872513900344999997),(1232,3088693),(1233,9408695262688423854230),(1234,70125040170545079710187655),(1235,7010591510957722353799),(1236,8560329705973257527465),(1237,1130538760830238870),(1238,11806776465076047446048),(1239,101708449873960),(1240,1044947826982305928),(1241,1053947328648847525),(1242,3416373),(1243,101712006660136),(1244,1040455223679312073),(1245,7010591510958125162646),(1246,9408893424920318804130),(1247,123705863176244),(1248,88517129011252),(1249,963858837386477632),(1250,8560158546095726952584),(1251,1044936279962443912),(1252,1153060607592603709),(1253,3449209),(1254,3088705),(1255,2576128491667288936085707345477676),(1256,4686035992508094652447),(1257,8634107674520226177159),(1258,15975456864323064266800),(1259,900759512255275061),(1260,1013428126947205270),(1261,107900983300638041969311782),(1262,13208332683068297371689),(1263,950360688727212182),(1264,9335052421375286984858),(1265,19647332203720035019259933),(1266,9445872500154973159629),(1267,9076626847212990808115),(1268,1153045213624926301),(1269,140204712927420),(1270,1153061707440586911),(1271,9371806280889343991966),(1272,8302025739450421870751),(1273,9408979012007553851551),(1274,1144045712428294318),(1275,9445804950007913750725),(1276,77379886544987041975279776),(1277,1153060608667254963),(1278,77380661164109754487087264),(1279,9445872504002324045993),(1280,279253417023799318),(1281,14429642782),(1282,2150128559605231334346751075393563),(1283,139648111198262),(1284,7416460413525734768776),(1285,1040445326731427912),(1286,316951035850177090650282180640),(1287,316950433490457350055700168764),(1288,2596457951153752716569418014277668),(1289,122060220711095),(1290,124809670926537),(1291,11437553318590417354790),(1292,1044961021792911528),(1293,314474553190408538990576066592),(1294,14899929271),(1295,127557107785864),(1296,316950433490362739825284775965),(1297,13540387581146570522690),(1298,274854729019115366590001463342),(1299,96718788507663686974177311),(1300,9445881522749001547998),(1301,114856697615446604707217524),(1302,386578382959305069783817540949021254983697),(1303,11363716799950899028004),(1304,114854926309179113775988844),(1305,76473561146694288360972484),(1306,11437512784544503603238),(1307,11437553318590417379366),(1308,4259616578594857141790073091914923799635935276),(1309,5172593862300327173842513933123734),(1310,626472017819265695948599779462),(1311,9003056068993060806852),(1312,74357498235995219993215048),(1313,14093889002891697963059),(1314,316947711304182160368286973984),(1315,77380034150470326601253037),(1316,1153052362061512877),(1317,633901471222454571343560704204),(1318,1148555905367113890),(1319,140202162643145),(1320,940873120095352198416701169733),(1321,9445804950009323200717),(1322,9335151507164830122148),(1323,9335097462319832473764),(1324,8560118013149794607239),(1325,9224227824150620070042),(1326,11437373174605322436639),(1327,9445881522749001547966),(1328,936841641964216462),(1329,140204712960220),(1330,93696104744499372399837215),(1331,2596435651003860257737006890909728),(1332,135254830145686),(1333,100616589467688),(1334,8302025743298779676831),(1335,8302025743298712887456),(1336,38689980181744264115822628),(1337,9408893443614701092999),(1338,77380587633871627382128813),(1339,1153052362061488304),(1340,9335106449725394895010),(1341,9445804952208077824176),(1342,4685909879624235917343),(1343,1013420430366113928),(1344,1144019871287582878),(1345,107901352330105554903859260),(1346,9076811512392852299974),(1347,1108009218089869510),(1348,1099004217925451981),(1349,633896029395852146904256495776),(1350,9076694401758298259591),(1351,15302271141),(1352,1044958822098567304),(1353,11437553330685045284895),(1354,101166278246535),(1355,115457138711705833821364255),(1356,9445746396615486808224),(1357,633896029395852146902847193247),(1358,1153045214564835488),(1359,9445746393866908729503),(1360,1153045214095073440),(1361,609136019573626447386241278120),(1362,12282159156),(1363,1035953270835454006),(1364,8781713156156255903920),(1365,9408708773487305965734),(1366,126457259827241),(1367,1153060609606852796),(1368,77380476926381189179605116),(1369,9076843046387410083975),(1370,1153061709118496990),(1371,8781690634858913120422),(1372,9371954918371362455710),(1373,9408911461862038323366),(1374,1013430327111630998),(1375,77379960255393895804166304),(1376,125909249630372),(1377,1040457422433992870),(1378,9445602261633180622909),(1379,8523224525002509566087),(1380,115457138711704184554004511),(1381,314474553190408551085539557407),(1382,9445881521099733713007),(1383,9076874545743393079471),(1384,108203214782563847118823462),(1385,8560329696077853819015),(1386,1148541614467727510),(1387,77380587570812985120686244),(1388,114852638899398225093468220),(1389,77078097870502242115002530),(1390,1040455222471213192),(1391,16912982191),(1392,9445881518900173586611),(1393,9076870068535266418886),(1394,115457138711705835902189630),(1395,1040455222470705287),(1396,77380661402821425928437922),(1397,262463237744553761983627837444),(1398,38689980181744264451383349),(1399,631420148985217471730276384918),(1400,316948317648849017134981283872),(1401,42208120924935010239861917906332008598),(1402,1071983720276615337),(1403,936859236700594312),(1404,1013420430365892744),(1405,1035937871297044532),(1406,9445881513402145570985),(1407,1144014365272825887),(1408,8560194574342520234120),(1409,1144039663100477545),(1410,1026930676807311390),(1411,1026930678417924150),(1412,139654889218113),(1413,8389140541),(1414,7785354762053523619990),(1415,16913301621),(1416,1153045214564942031),(1417,8412679160296561352741),(1418,7379517371482253041727),(1419,1867893),(1420,125357748199476),(1421,1135032463845720169),(1422,1148544910586355878),(1423,96718788228417419527577629),(1424,945857220235680547358844313662),(1425,14130782456952109105184),(1426,115461233893394898830147646),(1427,13909313432329279275016),(1428,1071984268623061157),(1429,1148557007630377119),(1430,93696437024588977114857494),(1431,631425893670486598187381924002),(1432,7674777890300112208007),(1433,17047535735),(1434,139102315454665),(1435,981897982156210240),(1436,1153045214430625985),(1437,93696104699460626541625351),(1438,1144034165945630846),(1439,9408979023552426025150),(1440,9408708775685859311775),(1441,945824880326280696910781571103),(1442,968389931314954423),(1443,968383328137314332),(1444,1144032515134251134),(1445,14020660473501886275644),(1446,9076766473647195152519),(1447,968387732626989206),(1448,1648378493358686257),(1449,115457138711704186634248239),(1450,9408979022453853921468),(1451,1153061709319864545),(1452,9076870067985376362662),(1453,1148557008100319422),(1454,108203214755541697383784486),(1455,108203214755541699464142895),(1456,1153050712794210505),(1457,9298163434072474353694),(1458,9445881511203122577584),(1459,107598678076773038438522948),(1460,905324692453458055),(1461,14093889002893308944478),(1462,1720444882952659003),(1463,1153061707843354814),(1464,8781695141208057897161),(1465,1148544913740849353),(1466,107602773289988398068310052),(1467,15772229769),(1468,1148557009576755388),(1469,74357461157846294518218887),(1470,13221798022),(1471,74356870862035935812698271),(1472,118207567093831),(1473,138551351058529),(1474,945824880326280696910983061566),(1475,89464348038150891925479432),(1476,129208120287433),(1477,316948317648876060175974023206),(1478,9445881522748866920621),(1479,9076653868811560337447),(1480,9076843046387410460847),(1481,981902380337037398),(1482,15772221537),(1483,968389382095954055),(1484,74357719614951701184036964),(1485,140754468823228),(1486,77078097852481246535712930),(1487,9076870068535266394247),(1488,1108003719927611575),(1489,1040449725382860936),(1490,129201005371445),(1491,115461233888888550155075646),(1493,9372080983420290474079),(1494,9445872513900344737965),(1495,8634058124478226407589),(1496,633902378211985201893505482950),(1497,2941239),(1498,115457138711704186097483831),(1499,8228216240753963761694),(1500,124826313813719212006031422),(1501,8228216242957416915008),(1502,1053948428160475298),(1503,9076766459352336187558),(1504,9076838533990616055943),(1505,108202698242201285109932073),(1506,2596440602764017399259205999001622),(1507,609136625549358428175966994566),(1508,1044945627757289607),(1509,7674750867053080666247),(1510,115457138711705835902189662),(1511,52292129844532700460974216),(1512,2596457949944826951000733750911005),(1513,9445881521099733713071),(1514,140754603188429),(1515,42374213577183544972308164667814297758),(1516,130307430351045),(1517,963883583378350217),(1518,940873120095352198417774813237),(1519,13355991191),(1520,727939573918184966781059522583),(1521,62871669684270893737582734),(1522,9445746389468392456351),(1523,1108007568822427783),(1524,1035950524204638342),(1525,96718788228421268288036893),(1526,14094316844858177232958),(1527,9335178535360133865692),(1528,42207978814358774201044346730741743766),(1529,1153060609606852828),(1530,8781713156156255969456),(1531,9408893446911222489250),(1532,1035941177416278153),(1533,1134999471584419880),(1534,1108007568553951415),(1535,9408708773487305867414),(1536,7010591510958125006983),(1537,1153060607593250989),(1538,76473192036147686804832416),(1539,93696104915640006664953897),(1540,109412682375208),(1541,116011966939273),(1542,1035950523265114246),(1543,74357424376962982666748038),(1544,828750303037816967),(1545,15772336201),(1546,1157564203729944616),(1547,609138438975003851867372839078),(1548,9003074085041173471396),(1549,115457138711705834291388478),(1550,135254360244374),(1551,129208187396297),(1552,73753182904656193364787368),(1554,134155184300228),(1555,9445602264933595545775),(1556,1099004217925451977),(1557,1153060608667295932),(1558,9445795942809799827632),(1559,1099007517265797288),(1560,1153045214564786336),(1561,8781695141208259084471),(1562,3088695),(1563,316948317648867052976585064516),(1564,9445872500154973257947),(1565,8560329692229227577479),(1566,93091900318798168300339236),(1567,9445881511201511907504),(1568,127008023060630),(1569,15772418121),(1570,74357719601440902302261449),(1571,1925237),(1572,1044949476249731241),(1573,139103322128580),(1574,9445881514501254799550),(1575,1153061707440578750),(1576,119859720757403),(1577,140204713017569),(1578,1040449725517054102),(1579,1873567821650100328),(1580,1013406682913554568),(1582,2941237),(1583,1387164214258737193),(1584,1153061706232479903),(1585,7932928714642595954823),(1586,1950114167680049193),(1587,574474002033395896488501248134),(1588,2924853),(1589,1108003719927685270),(1591,1153045214430232721),(1593,7674606730970861240456),(1594,1044961021591625926),(1596,96718788228421267012976657),(1597,14093884498192558989367),(1598,125908511482057),(1599,123708548628649),(1600,1108007568553951367),(1601,122060220784775),(1602,96718788372538105295929375),(1603,9076766473646993891463),(1604,1153045214430601376),(1605,1139541013155086533),(1606,139104127353029),(1607,123709488226439),(1609,1387177408733831221),(1611,11363716802699543855133),(1612,1044941227764793479),(1613,139102650998985),(1614,11363757363133736697885),(1616,316948317648876060175974023238),(1617,138003609215111),(1619,9445795942808591663279),(1620,96718788507646094452645936),(1621,9408852908469007302810),(1623,1153061706366836926),(1624,1049465172316979241),(1625,1044949476249747625),(1626,96718788372538105765789725),(1627,680113368493187127),(1629,140202833797270),(1630,140202833797303),(1635,9445746381771073061040),(1643,11806488200064943783967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506578,get4 s2506578 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506578 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12443f87a306f9 0x69c0d0822507da 0x148c21288f1046a 0x180c472842711ae) (w 0xd6c3d14ba99026 0x180c472842711ae 0x2ea40258add1026 0x109421388f111ae)) (q (w 0x1e8e409860311ca 0x2012409c09f0169 0x1b425d4c2f501f6 0x69c0d582e5072a) (w 0x316e33c8ca89847 0x14f42a185e30c75 0x150429f824e98db 0x24dc5218246849f))) (q (q (w 0x31c63c187770dfe 0x21d463bc2850fc5 0x32561fe8c4a9923 0x18f264fc0971289) (w 0x9dc48586430956 0x14f42a182f104b2 0x118c11a88a303ee 0x242c1438874994b)) (q (w 0x1efc07e87e29953 0x7dc15582f50442 0x1e0c38882351146 0x98404b8250995b) (w 0x243c24b866c9973 0x150c241866c997f 0x104c1224cc18a7e 0xaac65f88048827)))) (q (q (q (w 0x14fc2a182a30552 0x6dc0dd84cc997f 0x33162ff890e9987 0x228c0fb8cbf18b6) (w 0x12c46b4cc9846a 0xaac6624ccb884e 0x19244464cbf997e 0x4fc0c78261198b)) (q (w 0x31dc60f88fb0a16 0x23942138ccb11ae 0x21d43d189030342 0x942665c2351146) (w 0x3324446809f04c2 0x228c0fb82f10546 0x307c46b4cc9846a 0x3336285851111f6))) (q (q (w 0x182c3c187111991 0x240c2f58c77199a 0x228c43a85d90f46 0xc9a664cccb046a) (w 0xc9e29f85430bfe 0x23c45b088d71826 0x19bc33c8683121e 0x304e11a88a31992)) (q (w 0xbfa4b8c97105e1 0x143c0a4812f0bbe 0x3326024837c85ff 0x332e115822d0295) (w 0x285a667c5e509b5 0x1bfc2f8814916ba 0x2d763bb87510f06 0x118c40282b112b9))))) (q (q (q (q (w 0xff43038a1d12f2 0x2e1c1b78b5c99a3 0x109c4728cd1111a 0x1b5c30781f711ae) (w 0x182c3bb89370f06 0x1644349890b0baa 0x14fc29e822507e2 0x144c47881a70342)) (q (w 0x1e8c48185f110b6 0x8d445186791826 0xddc5e4832e86df 0x334c1ac871c99a7) (w 0x8941f8836f1076 0x304c47881a70342 0xd9c664483b846a 0x21d2664c7a30722))) (q (q (w 0xcdc60f88fb0f8e 0x20ec664803f1522 0x182c3bc874906de 0x1644349890b0baa) (w 0x14f429f88f107e2 0x17c40d381a1044a 0x240c609885b0a26 0x8d445186790f46)) (q (w 0x20ee21288e486df 0x1f8c664c70510e9 0x4046644cd381de 0x1f8c11a88a303ee) (w 0x240c42d85130be2 0xdbc45186790f46 0x23ea1b7c2351826 0x23ea60fc5d7183e)))) (q (q (q (w 0x16ec43a8c2f025e 0x2ea2617c85b04b6 0x228c0fb82a305be 0x27c24d4ba9846a) (w 0x33261ca8391012e 0x14fc1f8868d0b21 0x243c6218cd58a7a 0x684609822506de)) (q (w 0x21d2621c235034e 0x8d44518cbf146a 0xe634e803899b3 0x240c2f58cd91075) (w 0x3324617469d8f46 0x18045d4866d185f 0x150c0bb869d111a 0x1bfc388853f03ee))) (q (q (w 0x307c30587830dae 0x216c2898c4311ae 0x1a0c3d189030bd6 0xdbc4878cd511e2) (w 0x69c0d08c13044a 0x21d20bbc2351146 0x30bc12d8227187a 0x18045d4866d1992)) (q (w 0x1acc0bb8149111a 0x1a1c3c1890b0e22 0xfbc60f85910c16 0x144c3418c4311ae) (w 0x14f429f85430bd6 0x216c3d189031146 0xdbc4878cd511e2 0x68411a8c13044a)))))) (q (q (q (q (q (w 0x17fc41d4177834e 0x22340a4869c86df 0x1bfc1b786651752 0x175c30587830e22) (w 0x14a447d85eb0d06 0x14fc2a1842911ae 0x1e8c48182351146 0x5da1b7c1770a12)) (q (w 0x2e541b7885b0a5e 0x19b62eb860a86df 0xdbe0bb858d06dd 0x201234ec58d02ed) (w 0x1804245888d0552 0x150c15186650cd2 0x14a41824b958a7e 0x1a7419388e502ee))) (q (q (w 0x27525d4c36f11e2 0x182c3f18783051a 0x14f45ab890b0cfe 0x23942fb850903ee) (w 0x2e543d18903064e 0x23ec2eb82351146 0x2d5e29788d693ab 0x27540bb4c13884e)) (q (w 0x2ea41b788f10d3a 0x1a7604f825086df 0x2d5a5d4c0990839 0x19e46564b578852) (w 0xdbc48782351146 0x175c29588fa985f 0x5dc2848c2f0c16 0x19e43d189030be2)))) (q (q (q (w 0x8d4451836f121e 0x14a42eb88fa985f 0x308c5ae83650c16 0x5dc2848391068e) (w 0x19e43d189030be2 0x228c121836f121e 0x30bc20e823510b6 0x16842cf86fa9847)) (q (w 0x308c2318c710c16 0x1424617885b0292 0x1e8c48185f102ee 0xdbc48782ab0cf2) (w 0x168604c82351146 0x216c231814918e1 0x16342c782210976 0x3bc07b88f10f7e))) (q (q (w 0x1e0c38882f5144e 0x240c2f8817703ee 0x243c15586790f46 0x1bee11a88a306de) (w 0x142437d8c470c15 0x1e8c48185f102ee 0x228c1b7890f0cf2 0x168440246fb846a)) (q (w 0x18f465445a18df6 0x14f42a1841f0b72 0x1f8a37dc2770c0e 0x2a7c4788c238202) (w 0x3bc0bb858f0b1a 0x228c33c81f705ea 0x1c441b7890f046a 0x16ec6524c2f8f06))))) (q (q (q (q (w 0x23c404f86fb04b6 0x30bc40282e7144e 0x17c40fb81ab05e2 0x228c33c87a31206) (w 0x2234303836f121e 0x24dc3c187110b42 0x69c11a858d0eee 0xa1c55846fb82ee)) (q (w 0x8ec29e854304ee 0x89c2dd88750bb2 0xac440280a504b6 0x5dc2c686fb0546) (w 0xdbc48782351146 0x1acc2d0888d0c0e 0x324445145a18f06 0x14242d0860a8df7))) (q (q (w 0x1e8c48185f102ee 0x243c11a88a30cf2 0x104a2d0cc4706de 0x1e0c5ae8c710dfe) (w 0x104e0a482ab0be2 0x2c3c307828d141d 0x111422d87e31216 0x235c08784bd0a52)) (q (w 0x1424212842711e2 0x16342c78a0f8cf2 0x5dc0d381a1044a 0x228c3d189030be2) (w 0x23941b7890f046a 0x16844728c130b42 0x27c0b7417782ee 0x20721b7c0b5152a)))) (q (q (q (w 0xee447245a198ee 0x2f242c68a0f144f 0x89448185eb07de 0x5ac11a88a30342) (w 0x1e8c0d3816d005a 0x109c513458d82ee 0x5ac016858d11ae 0x5dc3d181a702da)) (q (w 0x2394669836e8b1b 0x7dc0d38511084e 0x19e43d189030bd6 0x6040c182351146) (w 0x21d2507c1770b1a 0x69c1b780ef0b42 0x5dc11a88a303ee 0xdbe3d189030bd6))) (q (q (w 0x23c457c802d06cd 0x1e8c1c888e5084a 0x235c0bb858d0306 0x33341b74391941e) (w 0xe4460f87a31206 0x60c0c08a0f11ae 0x228c33c858d030a 0xc9a0c0c177046a)) (q (w 0x287417141858d1a 0x6ac0d384831982 0x5b2171c9350bfe 0xee2193c0210306) (w 0xdbe0b6816b005a 0x1c741c8c02d190d 0x243c0bb85ff07fa 0x27545b0458d8302))))))) (q (q (q (q (q (q (w 0x1094478868d1176 0x5dc193858d11ca 0x60448781a70f46 0x239417188f082ef) (w 0x5dc46b84270852 0x5de11a8181121e 0x18b20c0c02d06c9 0x50451b42358c1e)) (q (w 0x14fc12784ff111a 0x49c11b424f8a82 0x16361a2840685c7 0x6ac0d082a10635) (w 0x2643d841a182ee 0x1e8e01d80b48b43 0x275609785df0471 0xd92369c2ab0da5))) (q (q (w 0x49c2704a0f804e 0x2ac61158238944f 0x11ae23585650c9d 0x1b8a57cc6a70eb9) (w 0x2e2447d4b6183be 0x2f2622d8c6c9713 0xd8a609c2770c81 0x252412c4c1f8056)) (q (w 0x1992617c5d50bd2 0x14fc2a185ff0d16 0x30f612e83208a87 0x54e0a986b70d95) (w 0x310e15782a70dc1 0xbca61ec2cb1879 0x235a636c7bf01fa 0x1a4c5e44b899712)))) (q (q (q (w 0xb2c5904c879216 0x1922590c6710546 0x321c4784c9184ee 0x8dc09488b2990f) (w 0xabc2ec88bf0a66 0x3296008867905e2 0x32940ff8b531165 0x22fc299871d0022)) (q (w 0x183c3c186b30e22 0x182c3bb8937050e 0x17a443a85d90cf2 0x22fe130853390b6) (w 0x14ce4518533190d 0x14cc05a80410e39 0x201404b8109117e 0x182c3bb89370f0e))) (q (q (w 0x228c2f485d90cf2 0x14ce4788c8710ea 0x24dc2998cd111c9 0x19e4305860f0eee) (w 0x17a447888750bb2 0xa1c6628c871146 0x21d44518679190e 0x1a5e34b8bc88a67)) (q (w 0x24dc59086990341 0x242c338860b0eee 0x17a443a85d90d2e 0x184438e41a184be) (w 0x684472809f016a 0x19220d0c11104be 0x21d434b890b0ce2 0x242c5d281a1111a))))) (q (q (q (q (w 0x29a20d0c8750d2e 0x68429946978c06 0x1a245e441a191e2 0xfc45ca8c6c8a67) (w 0x1c443f1868d0b2e 0xa1c33f860b0f06 0x14fc45185331216 0x243c47881770a7a)) (q (w 0x21d42ec85ed0342 0x109c53d88d68a67 0x1a440bb853d0a7e 0x68448788f10a66) (w 0x6160c288e48a67 0x23c40d0890f0a66 0x14f429f8bf48343 0x68428488f102ee))) (q (q (w 0x22fe5fa88d68a67 0x5dc29e853f0a36 0x29ee0d0850911e2 0x14f429f8511117d) (w 0x68428488f102ee 0xc162998304917f 0x5dc29e853f1551 0x14ce0d0850911e2)) (q (w 0x1efc63b80f719ad 0x16543ea83f1100a 0x93c27e891f0e16 0x14fc18288e50c06) (w 0x23c40bb85410a7a 0x29ec42d88bf1206 0x228c43a81a10a12 0xc140c241a18a66)))) (q (q (q (w 0x61647881a1121e 0x13aa0d0c2050e09 0x5cc51a424f8b52 0x78c275430585e2) (w 0x10940c2453383b6 0x1f561138b8e8f7f 0xdba45fc2270475 0x22fc12a825b04c2)) (q (w 0x17ac30587830d66 0x10a446b8c411206 0x61434181a70546 0x2394303809f188e) (w 0xdbe45188750f7e 0x1e0c3888c2305e5 0x240c2f588f18c16 0x1a0c21488d71882))) (q (q (w 0x239404f8c47030a 0xdbe1b788a30f7e 0x235c1fe8b970e39 0x5cc11c4a7b8852) (w 0x1acc1788a351553 0x182c3c187110dfe 0x1a0c43a85d90452 0x239465f85ef030a)) (q (w 0x228c1b7888d0f7e 0x23ec2eb88f09643 0x216c21488d70626 0x22342f78cbf1642) (w 0x614451868306de 0x5b2189c7bf11ca 0x10841c888d706ae 0x2d1412f82510852)))))) (q (q (q (q (q (w 0x6140d3809f0c0e 0xdbe18987bf11ca 0x19dc4858543121d 0x21d22a1c1850cfa) (w 0x150c1b7888d0c92 0x1efc47283130546 0x9440ae871c9147 0x1efc47282a3013e)) (q (w 0x331418988a304c6 0x1efc47282a30a86 0x2e62451c8750626 0x504481812f0c06) (w 0x1acc51a8c070472 0x8a430587830dfe 0x23942a0853f0bde 0x8ea478c5d90f7e))) (q (q (w 0x1ddc35989371486 0x243c2f4860b0f06 0x23c4446836f059a 0x216c2ec88a30626) (w 0x2ddc46b436f90ea 0xbf417c8429016a 0x19f42a1890b1736 0x23940c2836f0cde)) (q (w 0x239418a83130f7e 0x29ec0c243138f7e 0x21d43df88e5198a 0x19bc5ab859286df) (w 0x14f429f831306de 0x4fa0bbc18502ee 0x1bec0bb43138a56 0x150e097880a86df)))) (q (q (q (w 0xa4c48586951735 0x21d40bb82770fc6 0x1b4438e417786de 0xe540d581a705ca) (w 0x1efc4728463143a 0x5dc487846d100a 0x9c07441a7830a 0x41c38e80c305cb)) (q (w 0x243c2368805034e 0x6ac1fe841d1266 0x1efc4728185072a 0x239418a817708c6) (w 0x146c5c441778f7e 0x142466689030a32 0x20ec0c241a782ee 0x13645be84da830b))) (q (q (w 0x235c28b88fb0bca 0x216c0c2873916e2 0x14246668903034e 0x14fc29e854102ee) (w 0x61624589f282ef 0x2f320d3c5490c59 0x52452e41ab8ce2 0xdbe1428236862b)) (q (w 0x6643834395825e 0x4c411b4199852e 0xa2c0d342978506 0x14f63498992834f) (w 0x148c29fc3eb06ed 0x1b4629183768a83 0x1b7237dc25f17fd 0xb3412a415582aa))))) (q (q (q (q (w 0x59c281470784be 0xb2409081ac8e3b 0x5dc12a82570586 0x4a414182368f7f) (w 0x201630a8b428fc7 0x202e1f5852906ed 0x4bc11481290269 0x19e433888a4826b)) (q (w 0x216e030802e9077 0x14742b684c31169 0x1c1e300870690eb 0x5dc16688191379) (w 0x153c29484dc911b 0x235e13f8ab09147 0x2b5a472cc590f59 0x153c120827705c6))) (q (q (w 0x23c608487c485c7 0x23ee34986951135 0x240e30082cd167d 0x242e34586891135) (w 0x243e094828f046d 0xc5a4f9c22b0ed9 0x15b45ac4a7b8ada 0x199a558c5fd0986)) (q (w 0x13ba56bc601059a 0x97c5554b218292 0x2d0e04d8772967f 0x2d5e343869311e9) (w 0x5f25acc69310d9 0x171426c417d8372 0x2dde28e84d896e3 0x3c5c4c00d02f1)))) (q (q (q (w 0x4e25c7c0890d56 0x130c5bb455d8aba 0xb1e0bb82c696ef 0x27e20d6c1770359) (w 0x5dc16249f982ee 0x1e360bb878c858b 0x2a6a525c1771495 0x5dc4af4a9b82ee)) (q (w 0x26ce0bb89b292bf 0x2a2a4dec1771379 0x5dc53c4a8b82ee 0x2bbe0bb8aee94f3) (w 0x220e1c1770385 0x5dc539400982ee 0x2b6e0bb8ada94e7 0x160a5cac1771739))) (q (q (w 0x5dc5de458382ee 0x2e6e0bb8bf69733 0x7aa5cec1771809 0x5dc4e941eb82ee) (w 0x261e0bb898693a7 0x1f4a4c2c1771309 0x5dc5d747d382ee 0x2cbe0bb8b2e974b)) (q (w 0x1f6a0bbc1771475 0x2cfc3b74a3b8222 0x27b634689ec967f 0x30f25d7c0090ee1) (w 0x14bc5484bbd843e 0x243ba4bc98096 0xc8c10a82c697eb 0x4dc2af4bf7863a)))))))) (q (q (q (q (q (q (q (w 0x48459f455f8a56 0x2ba259fc123000e 0xc82446c601111a 0xa7414d82c70fa6) (w 0x1f125ffc68b17ee 0x13042664c05820e 0x19c13980ea9847 0xa1c3194067812a)) (q (w 0x18ce2d5823884e7 0x1b8261ec0090e7d 0x1f2a623c2790506 0x18cc3174c6d851a) (w 0x251c2b581168c67 0x31de26084ce8ad7 0x31ce08783f118e5 0x30b2478c8f10fb5))) (q (q (w 0x26c4d34c2d8a5e 0x83c10c81ac934f 0x7ae59f81ea990f 0x2ffa652cab511d9) (w 0x4443e84bff84c6 0xb6c16a81ac9953 0xb6e2dd858285ab 0x126a2c1c52f06f5)) (q (w 0x32b637a8a5f0792 0x2a0bbc9bd02ed 0x7dc4d64cbf8012 0x124424c86b8935b) (w 0xfac29785989983 0xa0c0988238998b 0x15b410c85929993 0x243954ccd8a4a)))) (q (q (q (w 0x334e004876e99a3 0x26a266ac2c30359 0x33661c085cd0a4a 0x87c29788931989) (w 0x336e15180ea998b 0x62266ac2c919a9 0x64266ec1590082 0x1fb2189c1890626)) (q (w 0xb5465c4cdf8e4a 0x19445a882f085ab 0x33865a982f09973 0x14ac2a785e116e1) (w 0xf642be4b7197e6 0xd2e1a58a0499c7 0x295a5edcbdb0321 0x5640c84a57826e))) (q (q (w 0x15dc2cb4159841e 0x339e3498bf299cb 0x33a62a7852b09b5 0x12c63f852f1349) (w 0x33ae0208766934b 0x33b6328856309fd 0xb92677c549139d 0x1bfc2ce42e58056)) (q (w 0x4441f589f88b3b 0xfe2678cbc918fe 0x13721fcc5790bfa 0x321a679c551067e) (w 0x11745fa42d985b2 0x321c5ed4cf588aa 0x336411984e3078a 0x33825edc15f0702))))) (q (q (q (q (w 0xef41b34cd9855e 0x1d9a670c37b06fe 0x2a341984cf7812a 0x2be657c854a99f3) (w 0xfac63f89f91791 0x33f61f1859a99f7 0x62a67fc09b0e5d 0x2cb2680c11f0242)) (q (w 0x155c0d64b2d8452 0xe02682c6411a07 0x6dc0cc4b1d963a 0x47c674419984d2) (w 0x4d60968134836f 0xb1a0e1c1e90385 0x33a6333826980e6 0x1bd22c2c58515b5))) (q (q (w 0x2b6e30c86650792 0x1412683c277046d 0x22ca684c2530d4a 0x34363598d0b921e) (w 0x1d7e11b89c90ebd 0x1402390c5f70e41 0x155c16349c98ade 0x38c2ab89bc9a1f)) (q (w 0x344e08587ec9a23 0x34560718d0f12fd 0x137a68bc56f0b31 0x15762f084d90aba) (w 0x15b40718d0f0b25 0xa42814d199736 0x2e941ec859a8053 0x136430d8b99067e)))) (q (q (q (w 0x14644754ba589b6 0x178452a4d1b90a6 0x49440685191062 0x2f6a52ac509023e) (w 0x57c0c8804b015a 0x8cc3fa4d019a02 0x271c3e981909a3b 0xc1c2e28ba49a3f)) (q (w 0x2e962a785e1155e 0x13ea415c82b11fd 0x12c4e344fb8af6 0x1464422457b904a) (w 0xb6c68449c790de 0x259216dc2cd0c02 0x1cc2690c141024e 0x28b2398c107012e))) (q (q (w 0x3462029c0cb00a6 0xb1c27d4a2d8a46 0x2e9227dca79053a 0x233c4758ba58a52) (w 0x3496004872e9a47 0x2cda693c3071731 0x2abc2c9861b0ade 0x13640e281bd075a)) (q (w 0x153c26184db1842 0x144c44e889f0bc2 0x34a628481710a32 0x1fd24e4c3531391) (w 0x34ae643826f04da 0x28ca666c5571999 0xf6468b4a33867e 0x18745c88d049a2f)))))) (q (q (q (q (q (w 0x164a682c63f0b8a 0x3112696c557037e 0xf645fa4c458ade 0x308e2878c229a5f) (w 0x290a698c2a312e9 0x28341798d338f26 0x25c12d4a0d8556 0x193c15389889a6b)) (q (w 0x24dc4c14d378ca6 0x306628e8c189307 0x1c62623c6a9188d 0x1c0462147199982) (w 0x18ec2e28c209887 0x34e6136829e9983 0x8e269dc60d133d 0x34cc5224d3d8252))) (q (q (w 0xaac4b8823a9a67 0x79c1934d3f8452 0x269e13089a6864f 0x2722679c52919e5) (w 0x98440b49c98a46 0xca63448328902f 0x2223e3c50f0f8d 0x98452c40898bf6)) (q (w 0x6ae2f481aa94b3 0x31ca315c5d50c55 0x17d45964c73808e 0x6de09281b6965b) (w 0x2e423e4c5d90f91 0x148c6224b918c0a 0x1d8e0da8762988b 0x2e1a1b6c5df06d9)))) (q (q (q (w 0x17e46034b878a26 0xe60598038980f 0x2c82617c671185d 0x17c42354b218bf2) (w 0x33262ef8cc888d7 0x7aa4fec68f13f9 0x17745ee41eb8486 0x9ce2ee827297bb)) (q (w 0x1c6268cc68f1a31 0x17d46384185830a 0x259e2ec89668e33 0x4a5edc52517b5) (w 0x3c402f4013825e 0x31c62f88d3680bf 0x27f20dbc5e1036d 0x97c0f549fd84ba))) (q (q (w 0xe2e2ef838a83d7 0x259a033c38f00cd 0x4245f249678ce2 0x190430e8d0297cb) (w 0x15dc2cc4d038c7e 0x224c2c84d3787b2 0x35064b18c069127 0x4e3a886d50025)) (q (w 0x1d4c125840f1641 0x13b26a1c1490df2 0x1be43a98245081e 0x2ecc5904d458bee) (w 0xb643344d47848a 0x307a16cc573187e 0x2bd44628bdb078a 0x25a62948968918b))))) (q (q (q (q (w 0x5a257ac04306f9 0x148c4e48d1703ce 0x352612f8b9c983f 0xbca6a5c40506f1) (w 0x29cc3ba4d339a66 0x353e455884e9a9b 0x35463f685190ffd 0x1ecc42a850b10ad)) (q (w 0x214c28988ec9aa7 0x353c28b88549aab 0x144c4834d4f9156 0xf5c4f84d5790be) (w 0x16fc2e6825493e3 0x30640e28c209ab3 0xd6c1984d5b8986 0x38c66689bc9abb))) (q (q (w 0x49408d4ccd8d0e 0x142c483411b999a 0x142c4384ccd91fe 0x9840bb4d5f90de) (w 0x262e4c588ec82ef 0x20d26b0c10919f5 0x234a6b1c8310a16 0x23da6b2c5170a16)) (q (w 0x35966b288d10a22 0x494421856d1575 0x16dc31f4abb8242 0x1d243af45b78b8a) (w 0x23afc12f136a 0x177c14b82370266 0x4ce4da88408003 0x12c214bc61b0c75)))) (q (q (q (w 0x210628e854f1ab6 0x359e22b845f19a1 0xd6c050803f10b5 0xb3456d403f82ce) (w 0x5d60ba823690b7 0x178c30c8a751261 0x35a6108831e94eb 0x1bde11d82a30ded)) (q (w 0x1cca420c5e11081 0x13826b5c4c30a3e 0x156e2f1855b0686 0x70e18e81c30645) (w 0x35b60c581c9027d 0x32fa6b7c1e90359 0x26a26b8c45708be 0x101a6b9c3350662))) (q (q (w 0x184c2184d75875e 0xd121fbc46f07ee 0x171c5f74431874a 0x8ea309c555166a) (w 0xfb41bf4d778456 0x6c417b4d798682 0x1c526bdc283046e 0x13ec68a47158bbe)) (q (w 0x2cb45f08a3689f7 0x17143068cec97c3 0x241974ced8b7a 0x213268ac343072e) (w 0xe2424d484d866e 0x117c5fa4d7d870a 0x1b345f04d7f88ae 0x50c51a46cd8dba))))))) (q (q (q (q (q (q (w 0x97c05a4be18576 0x360e14287c89b03 0x226c2c76f0016 0x1f6a6c3c3a50782) (w 0x362e3e48d89850a 0x35ca048c0911675 0xfd41f383970012 0x116c67d84bd107a)) (q (w 0x2b2259dc5250d26 0xa1431f88f10c1a 0x34ac6804d8d84ee 0x57c1308b3b1a0a) (w 0x1a4c22d85e30a4a 0xcbc6254b3b8c0a 0x241cb8d018666 0x12f441e83f507ce))) (q (q (w 0x3416349845b1326 0x23ac695c12f0999 0x8da6c7c5450a9e 0x214c4758d91825e) (w 0x365666a878c9b27 0x30626cbc3451895 0x25c44ea4d998bc2 0x366e11489d492e3)) (q (w 0x367637c89b50e29 0x307a6cfc229125e 0x351260fc35315ea 0x27544da8d430c96) (w 0x524114850f0982 0x29e417e8c008c97 0x18e41868ce49803 0x314413a4d4394f2)))) (q (q (q (w 0x2e64181861d0466 0x103c02f4da19a92 0x180442d4da38742 0x3514176874490b7) (w 0x52437889b50daa 0xa144ea42ed8982 0x36961ff84069a8b 0x36726d3c5e308ae)) (q (w 0x1b545c74d9d8452 0x1a841b687170de2 0x13046ce80910112 0x524114812f0a1e) (w 0x2e3e1df85968d43 0x343e5aa8d0f0635 0x126a6d4c2770f91 0x19a422b8639117a))) (q (q (w 0x148c1e18362917b 0x4840928abb0a0e 0x12c5044507800e 0x98c18d4dab84c6) (w 0x14746ad4dad843e 0x1c8a6d7c54f1ab7 0x1c8e33782410ebe 0x36c63418677114d)) (q (w 0x13ec2b685071569 0x36ce2fe86190c8e 0x36d60cd819f05d1 0x2cbe14e82c7165d) (w 0x4941cb83ff0ba1 0x8cc4074db78246 0xa7c13785d0901f 0xffc5318a75098a))))) (q (q (q (q (w 0x178c0718cad08ae 0x6fc2cb4db98c32 0xa143e74dbb8aae 0x36e431f4dbd90f6) (w 0x18642f18cad08ae 0x36e61df8dba995b 0xb8630c82e1130d 0x1d3c6dfc6b30e29)) (q (w 0x8a42ef812f1846 0x82401a86a29b83 0x2f840da82b50dba 0x28d40bc80890122) (w 0xbfc2878d9d1b82 0x8a42fd81490716 0x22609782430602 0x2752048c2770c79))) (q (q (w 0x18c61148dc10c62 0x2fcc5b8861b1a29 0x3704300888496e3 0x214c47588ed165e) (w 0xc2c682886d105a 0x178c498894b0a8a 0x1a8442d88849b87 0x214c47588ed0d72)) (q (w 0x116c22b886d1162 0x2f546d985ed1b86 0x1e843cf85e30812 0xf9c1fa8b3c9b87) (w 0x116c25e8993107a 0x371e47a81111b8b 0x1a8440a4dc39b86 0x37263d0879f0602)))) (q (q (q (w 0x20d46e481231555 0x484408880d1062 0x180459782da9557 0x23ac47686a1110a) (w 0x21b4458882d10a6 0x331a16dc7a10f3e 0x314c2ab82c71732 0x178c22d89590536)) (q (w 0x36cc2f682db1556 0x370c6e385e30812 0x15cc63088bc85b7 0x115c17c83090d72) (w 0x2f545318b5518a6 0x371217cc54f0bc6 0xbe447a8c2b0616 0x2afa17cc54f0812))) (q (q (w 0x6b41348caf1a86 0x115c14d882d0d72 0x1cc5318b5518a6 0x9a62a785e317aa) (w 0x23d4185c1111a09 0x1a1416d82f904d2 0xbac212866f0c4a 0xb6e19b84a684d3)) (q (w 0x369a17cc75f0ef1 0x164c35c854505b6 0x148c2b88d370d7e 0x192c37888ed0e9a) (w 0x9dc1848a790472 0x109441685f30cde 0x23b216dc229025e 0x155435c8dc1188a)))))) (q (q (q (q (q (w 0x19042de861b0a8a 0x221416d863f0b6e 0x19bc21388cf04be 0xb6e2ec84250bc6) (w 0xf64184c427119d 0x15de2bb85970c97 0x233c1ec8523183d 0x221404488ed084e)) (q (w 0x214c47782eb04be 0x115c22f86b90113 0x214c4758d1b05b6 0x9a4212866f10da) (w 0x1a1622d875e85b7 0x2a4a16dc30b05b5 0x1ff4350c23912c6 0xc8444282c50452))) (q (q (w 0x2e6414e8277173a 0x1a8235fc82d0536 0x1acc11b46a18452 0x214c475812f0ebf) (w 0x1e862e384068f3f 0x1f1c6c783370e1d 0x178c260879f0e9e 0x1c3e68d88eb10a6)) (q (w 0x15c40b28523182d 0x221438788ed0c0a 0x1afc4a882fd0d42 0x4bc416827714f2) (w 0x214c4758427119e 0x2a34034802e8d43 0x2a405786a5110a 0x6b454986b90ee6)))) (q (q (q (w 0x1be42aa855712a2 0x16f42e4861d0c36 0x18fc39186410386 0x191c2f1866f0d42) (w 0x109468d8853105a 0x1afc3258d4280d3 0x1ff20e1c12f105a 0x2e7454d88851526)) (q (w 0x3674442464b905a 0x192e4168b9d0c96 0x1a8644282bd1b3d 0x2e9a352c6051889) (w 0x2e6468485970546 0x1724306861d188a 0x1afe31e85bd0b8a 0x308c25f86a511d9))) (q (q (w 0x1afc09785451b1e 0x24dc21388cf07b2 0x17cc3bc87770e92 0x1a8423a8d1b105a) (w 0x23ac58b864b12a2 0xc6a352c86d10a6 0x20b42ab8cd51b42 0x1f1c6d189468d7f)) (q (w 0x1b1c3a487551846 0x19643ce87970f32 0xa8c66a8563035e 0x2e644768d090b2e) (w 0x1724306861d188a 0x1afc31e85bd0b8a 0x1a8421388cf07b2 0x254408684750f72))))) (q (q (q (q (w 0x20b447788b10be6 0x2c5c325812f1a36 0x70c436885311d6 0x115c22f87db0d72) (w 0x214c4758b1700d2 0x10942f1866f10da 0x1de2034c2db04d2 0x31a411b42698d0a)) (q (w 0xcdc2a284a705b7 0x178c30d8da717de 0x1a2325c12f08b6 0x14a418440698616) (w 0xa742a78cc10cb3 0x117c2bb86b88d43 0x109c691457788ae 0x2e642bb86a08d7f))) (q (q (w 0x20b42f1829b14f2 0x131c41686bf0a9e 0x1a861e485968aef 0xa6c53c8b9919c9) (w 0x1a418585768537 0x32b2034c4250cde 0x20b43008185137a 0x128c3fe418597aa)) (q (w 0x38c48f82e10d7f 0x370411c88ed0dd6 0x15140c288850452 0x178c2048a751262) (w 0x21b4097889b105a 0x26146dc8a288e1f 0x3292391c5730c02 0x128c3fe82ed0932)))) (q (q (q (w 0x8a411c86eb123e 0x115c35c8723110a 0x176441682770e1e 0x19e447a8bd50c32) (w 0x21b4097866f1136 0x126435f42ed884a 0x23b43758ab5123e 0xa141148dc10472)) (q (w 0x6143ed86b9110a 0x18fc2a2855708ae 0x346c09782ed12fe 0x214c2f1840911d6) (w 0x2f5430c886d0bb2 0x109444d867911ea 0x7dc06b42ed8cde 0x32bc63085970ffa))) (q (q (w 0x196469646bf8ae6 0x1c8c44286bf1a72 0x115c3ed86b90ae6 0xbb42a78a63155e) (w 0x19e447a861917aa 0x19bc436882d1136 0x3412176c069084a 0x11f461c46598162)) (q (w 0x1d5622d885f0e1f 0x1d54325870f11fd 0x2ad23aac27708b6 0x20ac6a9879f88fa) (w 0x340231ac6350eaa 0x116c08a47558012 0x50432c8250917b 0x224450384c10d9e))))))))) (q (q (q (q (q (q (q (q (w 0x81429180d7120e 0x1f9c11287c30b32 0xf2440481a51a72 0x12cc46d8109021e) (w 0xf6c22d84271b8a 0x20ac42f812f114e 0x18d43aa88bd11fe 0x2c5c2a285550aae)) (q (w 0x2cf41e48dba8c6b 0xcf41f58955053e 0x186c2138c4b11b6 0x24c431d85c70c3a) (w 0xa7a32cc45b0bc6 0x155c31a86cf8352 0xb6c61146358cb2 0x16642a28523113e))) (q (q (w 0xf246dd82250b2e 0x42408781a5093e 0x225c68283eb12aa 0x34a4325812f084e) (w 0x191c33c8849113a 0x1a433784090c6a 0x2c5c13b82ed08b6 0x22f43878bf4844b)) (q (w 0x218c33c887917aa 0x116c034866f044a 0xa14686422585da 0x129c3f380110e9e) (w 0x74462583370ece 0x23fc453882b035a 0x232442f8843121a 0x21ea16dcb1710f2)))) (q (q (q (w 0xe34549802f02c6 0xf0c05480af0fe6 0x12cc41e84890796 0x6b41ed86850df2) (w 0x206444e8b371a52 0xb6c33c88631092 0x187430d845b0cde 0x15142aa85570b8e)) (q (w 0x8944ac8c2b0c7e 0x116c03485e30cde 0x109c46d422585da 0x171c08e8a6305b7) (w 0x225a253c45b17e6 0x196633c864b884e 0x2fcc2e3811d094e 0xbb4112845b0cde))) (q (q (w 0x524286406980d2 0x165c1ef87b8844b 0x34da176c1f7040a 0x29e468144a78a5e) (w 0x1dcc09f8cdc8a1b 0x14340cd821f04c6 0x233a387c5e3105a 0x1ae410f8427094e)) (q (w 0x1662253c45f08ae 0xf6468b837d13ea 0x109c467852f0096 0x98c2538a791a1e) (w 0x115c35c882d0bc6 0x3182253c21f08be 0x1094253475585a6 0x1a4337870f0cde))))) (q (q (q (q (w 0x9dc41048bd884a 0x258e2f186190c7e 0x1ae41ff849113c1 0x9c44b187fd18c2) (w 0x22140d28987035a 0x20b4204886d030a 0x2f5444d88eb0bae 0x178c30c863f14ea)) (q (w 0x6143918b8c92c7 0xdf20c2c82d0bc6 0xd4c02589e187b2 0x142428b898b119e) (w 0xb643fe4a9b91d6 0xdf40fb83c301ae 0x14bc02583d9187e 0x6144428427119e))) (q (q (w 0x226c416840910da 0x115c3ed86b911ea 0x19e447a8bd512c6 0x1a433788bd1136) (w 0x117c35c40d7884a 0xb665b8818588ae 0x295c6438ca70359 0x14ac2a785c50c3a)) (q (w 0x87c6538a78917b 0x32bc1368c8692c7 0x23d42b985910b26 0x2abc4b1889b0cf2) (w 0x153c29582d9117a 0x1094337882d01ae 0xb6618580d780d2 0x32aa4b1ca730661)))) (q (q (q (w 0x2fd414f83ff04e2 0x21e45ea895914ea 0x236a52bc45b0bc6 0x2aae1fa8d2517aa) (w 0x1f9c40482851041 0x2f2419e8963114e 0x2554682810918fe 0x2c5c22d84271556)) (q (w 0x5dc6694abf94ae 0x12ca0bbcbd514ea 0x2cf424f8ba787ce 0x4241fa80a902ee) (w 0xd9a0bbc45b1a0a 0x258c4488b3b102e 0x2f244ff833d027e 0xfac297895518fe))) (q (q (w 0x116c2048abf02ee 0x25624b1c66f02ef 0x6740d48843053e 0x256622d85e312c6) (w 0x4fc05889a50661 0x14bc4ff896398fe 0x116c32583eb1326 0x256433c89a59032)) (q (w 0x45416d49598cde 0xf0c63f4abf88b6 0x116c55f8c1792aa 0x19bc4ac8659157f) (w 0x116c3378959182e 0xb6603480d705b2 0x2fcc32cc8bd16e1 0x116c16c88bd836e)))))) (q (q (q (q (q (w 0x1a6337806901ae 0x20f206bc1111235 0xf5c25942d98222 0x305e1f084b292b3) (w 0xcca60fc57d0b2d 0x122425d4c4b872e 0x4446a44c5387b6 0xfe624383f898c3)) (q (w 0x2d52318cd410c61 0x4bc26685451a0e 0x1d243c186b30982 0x17b4034860b0ef2) (w 0x10941844b558bb2 0x126424881d68613 0x275414287de98d3 0xa143e24c8790ae))) (q (q (w 0x3342652c7ed13aa 0x12441708d711a8a 0x15b42838ca50932 0x321c2fe8ab501c6) (w 0x2f5430c86470bc6 0x1ffc6348ab485c3 0x8a425182e111ee 0xb865ea86190812)) (q (w 0x84e0cd821317c5 0x23b224cc1f905e9 0x178c516886d16aa 0x23ac429882d0612) (w 0x148c68b4a2d9a36 0x1266157849896ab 0x61404481c30d49 0x1a4305886d05f2)))) (q (q (q (w 0x346c42985ed0bc6 0x28b447a88eb0bae 0x1acc1ca4089884a 0x175c0e1c60b0f06) (w 0x1a442987db10da 0x226c4758d1b0bda 0x2f8a044c4250112 0x39a03fc07f0396)) (q (w 0x87414f8d3904e2 0x22203fc09700fe 0x301a17cc4250aee 0x355430582a3186a) (w 0x36bc2ec86bf11da 0x1f6c391888510da 0x1a4531897f030a 0x2242a785ed0bc6))) (q (q (w 0xbe444d8853105a 0xd041844577884a 0x182c3c186b305c6 0x1a42ec8daf1aaa) (w 0x22421285ed0bc6 0xc22171c42510da 0xf042cd86a58a52 0x1f6c38281f705da)) (q (w 0x19403f46bf8bda 0x3cc3dc87fd07be 0x221435f80ef01fa 0x23b46aa860b0826) (w 0x1a44368daf0bb2 0x226c429854f0bda 0xf64467407f8fb6 0x1afe284851b0b22))))) (q (q (q (q (w 0xb8c22f807f0309 0x23d417c80890bc6 0x2aa203fc4250aee 0xd2439084ef0b5e) (w 0x23b42cd8529119e 0x1d442b1856f0782 0x1ddc0fb82ed0d66 0x17b4305881d0f06)) (q (w 0x15bc35f42e38bb2 0x185a176c8531aaa 0x19410981ad0d4a 0x3cc3dc87fd07be) (w 0xa1417180ef01fa 0x1f6c416854f00d2 0x117c0c282ed10da 0x226c03f83070482))) (q (q (w 0x153c212885305f2 0x97c39840658112 0x2262a284d880ff 0x84e2f187a10c7d) (w 0xbda171cb6b1219 0x192144c28903fe 0x59c01742ed8d2a 0x4846d5882485f3)) (q (w 0x3160628648860f 0xf7e32a81df0d99 0xdfa220c6950881 0x13be1a0804b0a5a) (w 0x13a22bbc5cb1465 0x1d9a208c5ad0822 0x35741bd45ad80c2 0x227230bc04b0682)))) (q (q (q (w 0x225a352c89f0a16 0x2cd235fc89d0a2e 0xef41b380090aee 0x12c2778da706f6) (w 0x13622bbc3410bc6 0xf0468a8009066a 0x11042c983f5032e 0x153c2f1821f0d2a)) (q (w 0x205c10c813e832f 0x144446d46cd94b2 0x14444344721920e 0x5fc12d473190e2) (w 0x5fe2e685bf1ab2 0x347216ac2d50225 0x22723d0cd1f0586 0xc2c4e0884904d2))) (q (q (w 0x2c5c30588fb1a0a 0x23ac2a1886c945b 0x21a2519c853110a 0x2184438886f044a) (w 0x9a44684225908a 0x8942138693109e 0x1e0c3bb87511466 0x17b40348b170c16)) (q (w 0x28b2112cd53084a 0x23ec03285ed00d2 0x2f8e6a98aa9884a 0x21143e58b1f0fd9) (w 0x8a425187fe963f 0x1a4c3c186ff04d2 0x21c418a87ee84d3 0x1c440348b1f04d2))))))) (q (q (q (q (q (q (w 0x218218ac7830dfe 0x1a4c42388870d0a 0x264c084831498d3 0x28cc634845b0d26) (w 0x2c5c30587830ef2 0x354c21285ed00d2 0x182a112c22517c6 0x176443643158e32)) (q (w 0x23ec5ab84130c16 0x1944298d55110a 0x10942f6806911da 0x28ce21388688827) (w 0x30ac13b80690c92 0x2fbc2e3811d0d26 0x2d5e22d85e30a9e 0x2d5c643c4271101))) (q (q (w 0x2fbc2e3811d0fd2 0x116c11285e30a9e 0x36246c842258826 0x182c3c186b3084a) (w 0x104e2f680690bb2 0x228c093836f0fb5 0x104c47583090682 0x176430587830d66)) (q (w 0x214c2f6806910da 0x3554212806511f6 0x2a45f84065884a 0x6942de861d0162) (w 0x12c46738a6313f6 0x28b4084836f8a9e 0x1a4c22d830b1a0a 0x1a42f684250fd2)))) (q (q (q (w 0x2de2209c22500ca 0x213a258c85f0c6a 0x1a143dd4635884e 0x84a342c6930f5a) (w 0x207413b8c2b1916 0x1de431a8685040a 0x17b40348b170c16 0x43c077869308b6)) (q (w 0x4241b787bb9a0a 0xbac349845b1a0a 0x104c3f48065044a 0x104e689884886df) (w 0x153c1a085291125 0xdbc1f58be31127 0x228e20480650d26 0x1a4c22d85e30961))) (q (q (w 0x363466f44b1908a 0x1ddc49b80ef0212 0x12c42f680690c16 0x264c21285e3108a) (w 0x2c5c175845b0d26 0x2c405482548963 0xa8c31f85bd0b92 0x81440e82f504ee)) (q (w 0x116c2f1810f0d0a 0x1c443bc80ef0d26 0x12c458b860b0f06 0x1a4c4c985ed00d2) (w 0x178c30944b188b6 0x34ec564461388b6 0x228a516c06919ae 0xfac4498d530962))))) (q (q (q (q (w 0x894032869306de 0x8c1bb40658812 0x28412d422586fe 0x23ec253870e8143) (w 0x1941b7c4251136 0x23ec18589a4894f 0x129c032870f884a 0x14bc3668772894f)) (q (w 0x1e0c3598d8b110a 0x1a4184886d0c16 0x109447585d70bda 0x224e1428bea8d9b) (w 0x194212898b0d99 0x2afc0bb46cd894e 0x1fac0bb48a38d26 0xbac15582a9157e))) (q (q (w 0x1c45141778d26 0x2afc5558c7f06ce 0x1a4c21380650812 0x24dc6c682f291f7) (w 0x182c3c187770e22 0x3bc2f680690bb2 0x182c2ce879c934b 0x195c3858777145a)) (q (w 0x26943f78475011e 0x3bc084817711f6 0x178c03486931a0a 0xbac03284250bda) (w 0x167636684a708b6 0x18645ea86011b6d 0x2afc45188151086 0x31fa40ac6930bc6)))) (q (q (q (w 0x28b247dc95517d2 0x3bc349845b0bc6 0x24dc3c187111a0a 0x23442eb860b0eee) (w 0x258a4d2c5ed00d2 0xfac47d89ff000e 0x3414349845b0a5e 0x23ec4d287f891f7)) (q (w 0x10246828109084e 0x19440a84a700ca 0x167436684a705d6 0x167667580b4894f) (w 0x1b3425388fb1ac9 0x339a253c0650812 0x6de0db845b0cb2 0x1024184852d0aed))) (q (q (w 0x6da2bbc4a700ca 0x1942bb81b78d26 0xbb444d4065894e 0xb0c52d42ed884a) (w 0xbb61b782ec894f 0xbc466180f30531 0x13fc01683628533 0xa6417a436f89fa)) (q (w 0xaa42d7822f0286 0x364a14cc4a314ba 0x1e0c359886d1b12 0x175c2f680690c16) (w 0xbd621282ed11d6 0x15de35984251b15 0x20b413087a71ae5 0x15dc44246598a4e)))))) (q (q (q (q (q (w 0x19443683090cb2 0x182c3c182f505da 0x23ac2eb85ed00d2 0x160414b42ed884a) (w 0xdf428086b90b0e 0x1dcc1ad81611362 0x178c54d804b030a 0x145c4678d1b0a12)) (q (w 0x19421282ed11d6 0xbac1708a56852f 0x13941fc86890c8e 0x21bc14c892a85c3) (w 0x1a141718269040a 0x43c3098463163e 0x34143dd89550212 0x24dc22d86250d26))) (q (q (w 0x1d2455482e10eee 0x1c4437f86b30ef2 0x17b4034860b0f06 0x9a60328297162e) (w 0x1de463484b10f75 0x17b403482970c16 0x9a61348aa9162e 0xa5a14cc2af05e1)) (q (w 0xe5a170c2690e1e 0xfe45ea88a307ea 0xa5c03286470d12 0x10345b683de85db) (w 0x2cb451b82ab1992 0x235443488db0452 0x1394176842711a2 0xbac0b8806500d2)))) (q (q (q (w 0x191c55d88a285eb 0x267a1efc29700ca 0x5dc24f82f30c36 0x358463f80ef0786) (w 0x10243498d0512aa 0xa5c22d85e300d2 0xbac032852707be 0x1bfc359893705ea)) (q (w 0x182c3c187770e22 0x9a40348b170bda 0x2cec440417785c2 0x1942048427104a) (w 0x5de0bb8269052e 0x186c4b186cf0c7d 0x31fc1e1849f13fe 0x34144aa8d6107d6))) (q (q (w 0xf7c22d85e30d26 0xbac0bb852705eb 0x194204826905c2 0x59c0504177852e) (w 0x109c4eb8d328143 0xbb458184750562 0x3bc0848b050c96 0x2c5c58c830b1a0a)) (q (w 0x5dc6a7829700d2 0x20c428b882484d3 0x2bc1988adc85c3 0x2954349899310fe) (w 0xc2c17a42ed88b6 0x9a417685090812 0x5de032829702ee 0x116c0bb884100c9))))) (q (q (q (q (w 0x5dc18481b70612 0x147c2f1896a84d3 0x5dc03282690986 0x217c155884680cb) (w 0x9a604f897682ef 0x6b214bc4830835 0x18845c884fd148e 0x2e6c18b85c50c3e)) (q (w 0xbb6166868f0ada 0x94217acd2b11f1 0x176430543df8302 0xff45cb87268963) (w 0x238c2bbc42911aa 0x32f444546599116 0x1b363bd860a8d0b 0x238c32c868511dd))) (q (q (w 0xff420d4659921a 0x21cc5ee88a08d0b 0x1c3e30887268d9f 0x19dc4508c6111dd) (w 0x2d2393c8390cf2 0x2352387c09f0e1e 0x144c28d890112ee 0x2dac3cc89cb0c16)) (q (w 0x1dee2f4841f08c6 0x14e429b85131715 0x1eee2898ca08f4f 0x176433c83fd0ef5) (w 0x97c4db88731142 0x1dee445809f0c0e 0x224c3c9c7930ca1 0x42440187e10562)))) (q (q (q (w 0x44445085370a76 0x23ba387c5e90e1e 0x15de439870f0aee 0x15dc33887271211) (w 0x2b8a2bbc88b0ef6 0x16e420d470f8ade 0x1c9e0528a688b73 0x15de47185770cb1)) (q (w 0x9d618d82751731 0xe141f1857d1651 0x2e436d46598336 0x11fc22984b48db7) (w 0x1f8650c84068ef7 0x236240ac09f04b5 0x222e47988fd1176 0xd92451c6991779))) (q (q (w 0x23e620f8421092a 0x13fc27e802d02d1 0x23ee22a8c3889fb 0x22624b1c2850e49) (w 0x9744dd496b80ca 0x26962e08442933f 0x17420d0c0fd0341 0x300a2e8c123024a)) (q (w 0x11ec47d49b7853a 0x275e23e8ad69377 0x106a4ffc0651051 0x12044ac4a1986a2) (w 0x28b62f488e892b3 0x150250cc4811431 0x245d7832f133a 0x214428c88de94af)))))))) (q (q (q (q (q (q (q (w 0x29763038ba094b7 0x2a6e1de800906c9 0x250a554c3e717e9 0x16cc2dc49438b66) (w 0xa5e2ff82968b73 0x13724d5c5bd1355 0x22d226ec3410a5a 0xcba45ac57906ba)) (q (w 0xf2c0384aab814e 0x1eb4024886880e3 0x21d40168ab0957f 0x2b8e22c84069593) (w 0xa4469e4b1f9a2a 0x18345f6841e9653 0xe0a59dc5bd0b8e 0xccc20d4447888e))) (q (q (w 0x118c6174b578662 0x1a6e34d859a96d7 0x29f25c5c9350ecd 0x9bc1874a7d850a) (w 0xc740df81ad149a 0xc3e16687030642 0x228a381c2331731 0x205c6b948a38216)) (q (w 0x172c51382369743 0x18b422285451852 0x289e1a085e50c5e 0x4dc181807705a9) (w 0x269c40b8a5916d2 0x13bc1bd8ce1005a 0x98429683410c2e 0x49428140778096)))) (q (q (q (w 0x20a430183570242 0x124c2468bf485ab 0xddc1c8832e8a07 0x21aa30bc3570c06) (w 0x118c50e481780ca 0x1ddc49b865514b3 0x2aec2f486790c16 0xa8c19a84ff0ac6)) (q (w 0x48c0908605102a 0x2064185883e977b 0x19dc33c8671105a 0x2fae1b4830697c7) (w 0x2ade0928121156d 0x1dba5f6c54f1b31 0x1acc0978bbd132a 0x1c2ec860b0f06))) (q (q (w 0x295440886790bd2 0x2fb439688430e56 0x1c08f80650ed6 0x2ef6130877c94ab) (w 0x2fc61fe85e30ba1 0x182c3bb893719da 0xb845de876f0556 0x2fb439685d714aa)) (q (w 0x47c42185e90cf2 0x20fc032876b0c06 0x13fc2b68121000e 0x20fc032876b0c06) (w 0x295600381250242 0x20543b782ab1575 0x180c00381230546 0x12cc4164c038242))))) (q (q (q (q (w 0x160421484350876 0x30642b686230afe 0x47c17085e50ba2 0x1c39788350352) (w 0x252432842e18c4a 0x10d62ea860f0bd2 0x300c1fe82e11576 0x48430184ff0ac6)) (q (w 0x20d452a867f024a 0x10ee213882885c3 0x1c397873705c2 0x17465858ad885c3) (w 0x1cba311c2871021 0x11424a4c0070876 0x244c49084710746 0x1dbc49e8ad90c5a))) (q (q (w 0x107c3888923126e 0x1e0c3bc8777143a 0x30bc30584630776 0x1754311860f086a) (w 0xff42048839103e 0x295633c85e9000e 0x24dc3b7809f1675 0x182c14287770c92)) (q (w 0x156c39685d70eea 0x178c5f88a3d0016 0x17a433c8a55107e 0x1c1fe8125023e) (w 0x300e30c8bf094ab 0x1a043b78cbd1059 0x18343ba800b0c92 0x30a633f85d5000e)))) (q (q (q (w 0x20b42418a1d17ad 0x20fc3118c290852 0x29543b389351806 0x1c39b81a90346) (w 0xaac5c587ea94ab 0xa8c40a876f0552 0x1cdc090812314aa 0x1cf423c4a55800e)) (q (w 0x2adc1ae8a5488f3 0x1cbc41a89490c06 0x1cf61708509000e 0xa8c15588150edd) (w 0x210c1588434902b 0x1a142108483127a 0x19fc214882d07fa 0x102427985630a12))) (q (q (w 0x10840548d049293 0x2956214882d07fa 0x48400381231029 0x252452a883e902b) (w 0x13d441a84f30e6e 0x1c397873d05c2 0xb86003872f0876 0xabc31683a319dd)) (q (w 0x183c56c81ab054e 0x248c49b8abb086a 0x182c39687790eee 0xb542f686231ad6) (w 0x207c08f80070a46 0x10ee33f85d51072 0x1dbc155879318b5 0x15ec0c6826103ee)))))) (q (q (q (q (q (w 0x2aec406860f0096 0x188c6b5872d0a32 0xda4090811f000e 0x142416a85ed0cfe) (w 0x181469a443b8876 0xaac158876f0fd6 0x48400381230546 0x10ee21d88348247)) (q (w 0x13ce17080070e6e 0x19416ac52305a9 0x20d42b184f3107e 0xd5c55b44f385c2) (w 0x2d442a38a2289eb 0x248c39682f10c5a 0x1e0c3bc8d6b0e22 0x182c311847308de))) (q (q (w 0x20e440f811f185e 0x10ec33c85e90baa 0x20fc30788350246 0x34fa091c00700ca) (w 0x6340fb8775050e 0x1754090811f0096 0x19e40038065107e 0x14646b58830831b)) (q (w 0x148c091818d0e56 0x1c27a8829023e 0x1424091418d906a 0x18140c6876e8247) (w 0x484003812309fe 0x20d427a8829024a 0x17f429184fe8247 0xb8427981230ece)))) (q (q (q (w 0x1cdc0928121106a 0x14bc4064123800e 0x16ac513872d025e 0x1c3ba823b046e) (w 0x1e0c3bc86b31246 0x17ac284860b0c46 0x20fc33f85d50246 0x636003873700ca)) (q (w 0x20343b782610af5 0x8dc003812f0452 0x182c3c186b30476 0x1ccc3ba872d1ac6) (w 0x49408f818d0c46 0x175409185eb09ca 0x1cdc032883f0cfe 0x333a0c6c369000e))) (q (q (w 0x1cba170c125023e 0x1c0c6843b884e 0x28746068420831b 0x13ce1fe8607013e) (w 0xeb4142866f0c91 0x365c64a800b053e 0xff439b81a9033a 0x13cc3b7850b098e)) (q (w 0xeb6003812309ca 0x20fc33f86230c91 0x1dbc214882d075a 0x1cdc272836909e6) (w 0x48c28580070ed6 0x4bc5de880c875b 0x1c32482370ede 0x188c30587830d66))))) (q (q (q (q (w 0x1c3b585eb0cfe 0x192227ac50b0bb2 0x17fc3b788430cf2 0x28f22bdc0070c0e) (w 0x20b2311c00706a2 0x2a4699807b0206 0x120424a83bf0156 0x205421084630006)) (q (w 0x188c20d83970cf2 0x2fc4601861b1086 0x16400582850af6 0x13d441f8c9b0bc6) (w 0x67428583ad104a 0xff439b81230346 0xe2ec80070ed6 0x20fc0d1c5ff1805))) (q (q (w 0x1c33c867f0ece 0x14443998824875b 0x13d6092811f0a12 0x2b0400384f31b09) (w 0x13d430587830d66 0x47c2ec80031062 0x48c2f584e5024a 0x1c39b876b075a)) (q (w 0x2d7430540039022 0xeb628985eb0cf2 0xeb43058b810e31 0x5242f586790556) (w 0x18643438aae8af7 0x11e62b284788c47 0xa1dbc3b71331 0x13d46b14003831a)))) (q (q (q (w 0x30c074418d89ca 0x105c1b2838f078e 0xe5a061c1a9000e 0x1cca074c48f092a) (w 0x107420f80c306e2 0xa4c41f855b01d2 0x1c05a800b0476 0xc0838125023e)) (q (w 0x47c56040c387fa 0xf1c07541a9824a 0x6a447c8365082e 0x105e1fe84e5000e) (w 0x3a468a86ed09c1 0x105c20e848f092a 0x98c3958c070546 0x49408f85e50186))) (q (q (w 0x13941fe81070452 0x2a061c0070006 0xa4c00540e9993a 0x3a600380e8882f) (w 0x52427acbeb1019 0xc15e846d0e32 0x1cb42a184f48ab7 0x156c3f5893d0186)) (q (w 0x182c3c186ff0d66 0x6340d1884317c6 0xc2c4168429104a 0xc00380650ed6) (w 0x3a2061c5d90bf2 0x63430587830d66 0x20fc2ec82290bf2 0x20fc33880e98186))))))) (w 0x1a38186 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6247244631740855199448113017634822),(1,1573027),(2,1805979735667294212),(4,119860593524871),(5,1097756),(9,8621046651157975999391358970568708),(11,108203214755541699262603271),(13,130868802688602808906743815),(20,74357498236005667501695111),(28,2656412220204165152772),(31,8523301086194899755143),(41,386578382959305066761281567925472439017489),(47,389300641935232441916208542080267184160785),(50,2072663),(51,999912927468445831),(52,16979599447),(56,1004398385019617423),(57,1148557008569901229),(59,69219268278163375589236898),(63,1153027619761283231),(68,9003056068993060733037),(72,9445872513900345131069),(80,74357461157846294518292615),(81,999917328669073543),(89,67),(94,1753254225954763819422961832527388271059811970501207703556),(95,9371954918370355814558),(97,1139500322835062837),(98,38689463569300470649593885),(107,1148541614803255489),(108,1157525168114368566),(113,140204712976574),(116,734157114918232117),(124,86871083065377),(127,1103508914581086358),(129,711647912471830561),(138,140202833838287),(139,1612345298226036774),(140,1612349146651205670),(141,1148557008704037033),(142,125908847050953),(145,12886237286),(149,2535603289261842429467073706270749),(153,15385071003414905135145),(154,421971238626495623837783361260723659489286),(156,11544101029),(157,125355601207437),(158,15302197413),(159,15302230181),(165,2150190453584585897409895756611588),(167,93696104915636158038458375),(168,262460819745340580137078677510),(169,262474118076930293647676858374),(170,262474118076966323544475885574),(172,8560118008751278063751),(173,633902377658542324192136994978),(180,819750800968704134),(181,1035927981531660455),(182,1035923583082487942),(183,1035927981531652230),(186,11363464594523072831497),(187,9371765736939972976680),(190,89464532510091380156342280),(191,8375677594009993519254),(192,1035941177416278183),(194,1139533865859792992),(198,10939605095),(203,9335097462318087807145),(204,307041168638461097597651427356),(208,316948317205951512382005288977),(209,734156565162418229),(210,12886450351),(211,940873120095352198417305051181),(212,15369576611),(213,1720444885033402462),(214,102266259734690),(219,139103590686889),(225,2596440618179371310501002060570653),(235,1026940575633997924),(238,11437512780695877312527),(240,886396201694690895436865437737),(242,128452426897000134244352014),(245,1148557006153900192),(247,1108003719927685303),(248,77680605182215324253298838),(260,32038895664264827462058000),(265,1153060607593316540),(274,1044949476249731207),(280,1144031963700273247),(282,114852675801898521180602428),(283,169328817643556),(287,77680605182215324253208712),(288,1153060608197492924),(290,1396149973036613654),(294,11437512780696078565398),(295,108203399286036679835312166),(296,855785096552431766),(300,115457138711705835902058558),(308,1040449725517078711),(309,130870721258093759498174490),(313,114852675792881974466060341),(314,5192915886892151724599710162632858),(317,96718788498638895130607647),(320,114852675792886372512522269),(324,96718788228411921164140573),(331,1148541614467727558),(332,96718788507646094452588591),(333,633901773380005391369460228258),(354,869299742987010207),(355,1148524020670759074),(359,869295893823799432),(362,127007083225174),(364,1153045214430617793),(365,139651399532631),(368,129757943210147),(369,14094456456996113440862),(370,8191250673024489439367),(374,77078097843478995083387042),(378,7221102354620742551817084098486313),(380,69822771817639228533178503),(383,38387195256937462955900969),(384,1491011),(386,435612939840078501487211919295455374417957),(387,106114214813768),(388,15034024023),(389,16980385985),(391,5192928278383315430080793556566176),(393,6789194547228874948744),(394,2596462901704984092537776266207270),(395,9445881521099197178046),(396,42206903836746260348224330628091609246),(402,905324691513933974),(403,126455716831369),(404,1148557009711014095),(407,13221773446),(408,13355991174),(409,14161297542),(410,1859718),(413,262470492037476336092465086468),(418,125358017413317),(421,144296839149681463164869650319338067173403),(423,12027664488512367419398),(433,963883583378350214),(434,1035941177416278150),(435,1035945575865442438),(438,1387164214124494853),(439,609138438975003871660595593416),(448,8523224525002509721750),(449,15053020595190753755202),(451,13758644358),(453,89767428043307229095829545),(454,13892862086),(456,1108003719927357575),(457,14698168454),(458,11363649248705133223965),(459,119860593524899),(470,38387674881298825801556009),(475,2150170653798176453410861072367660),(476,118210789040263),(489,9298059812248247607377),(490,262470492148165809933201719312),(495,569514685130579030131716055190),(506,140754468692168),(507,15495837029652341907482),(508,1148557008704381135),(509,1837518131762454546),(520,886400735498763035596999549011),(521,8301791526421677801502),(522,11275640973),(523,73675668168757),(524,122608969900183),(526,122060220711062),(529,1013428127551529110),(535,115457138711697588155244575),(536,125358352957637),(538,4722938508749180829758),(541,13422870615),(542,1153045214363123867),(543,1013428127148531847),(544,9335115478366401601705),(547,1010196854899879905402200621122),(552,262472305979671133941301526556),(562,115457138711701986202050622),(563,17047142519),(564,14362787959),(565,115457138711704185628008527),(572,172881887584468717800025651669693069017118),(588,96718788507646093580116000),(593,11437373174605322534943),(595,9224241334949502181530),(600,1693423836555182133),(610,15436906723),(617,968382783885336742),(622,1062975419631083684),(625,1071984270166614182),(631,125908041670825),(632,11806492703663698731025),(633,1035946125218472070),(635,38388006850631808615448607),(636,7932955736241568268438),(637,77380661434358720699572386),(638,609138438975003871658447847592),(640,1071984270166769830),(641,1148540514956050484),(642,609136019573626447386241253544),(643,74357719596932903822712958),(646,77380587606836832525205666),(665,108203214755541699262930991),(670,1139534415548457120),(671,1044958822098583748),(672,1040455222471213252),(677,1639370194458083372),(678,9408974512256620175567),(686,9335097462319832662184),(687,1099004218327802025),(688,1135037413527748780),(692,1648378493358686254),(693,7424248318090156925334729075048518),(699,7181353014),(701,4361089485184569641051696134545449),(702,1144045712428351662),(705,905332389907341448),(706,9408947491206262562978),(710,9003038049645675249864),(718,9371774744695359586430),(720,1040453574143000735),(726,1144001726258471038),(728,125908847091913),(731,1153060608063275196),(732,134705074331846),(744,14020097521899197399105),(772,14020097521897922011165),(776,968375087236456583),(777,139103322087625),(779,574474001627545014367587459234),(785,140204712960188),(789,1711437685778645084),(792,42540427933790799723709891247849513001),(793,7708078259142072991503992664530980),(794,109962437779496),(800,1153060608667254972),(802,1148536116574019782),(804,576517930935050293),(805,109964048392256),(810,14093889002892771967038),(811,124826313813702166018711574),(812,76775349870719781553152165),(820,1153061708313116862),(821,115457138711705833821421599),(822,1693423836555182181),(832,37783433390982034291671069),(834,135254830145734),(843,127008492937366),(845,628949710991517062350482440368),(846,968378385838825638),(847,9408879921819226218658),(848,9445795937860856701104),(849,1787965337157812228),(850,1035953271506542656),(851,1751958533056086060),(852,1823994134176776196),(853,1842008532686258180),(854,140752589668497),(855,126035239624321692378562613),(856,3514653),(857,3547445),(858,115463853331053361089617967),(859,1769972931565568044),(860,1008926177124515936),(861,3547409),(863,1026930679089012800),(864,1153060609606779068),(865,3547421),(867,3547423),(868,1153061708313116883),(870,1715941834692132968),(871,114855036989643556033233003),(872,1040445876622377156),(873,21270224056100978138143382098443239432),(874,3481897),(875,3547433),(876,124826092160020613624643610),(877,1032478867289171909012273487901),(878,1783483730447679532),(879,67103316016415099577352326),(880,1819512527466643500),(881,1842030525603495980),(882,14499618272979467206722),(883,127008492937417),(887,3121461),(890,9445881522749001416894),(891,6247591280041382783878643505922101),(893,1148524020133838998),(895,3547447),(896,14942340130748496445506),(897,869295345410384034),(898,316948317205951512382475075613),(899,1148524020133937302),(903,9076843046387611984070),(904,3547457),(905,3187015),(906,1387164214124494889),(907,31435797993673398306619428),(908,113945981437170503245029414),(909,3318087),(910,74357498236005667501957255),(911,126035018231867610875183154),(912,1144040762612105321),(913,77380661434338376915804322),(914,38387674885799676314124319),(915,1108007568553730207),(916,1148557009711120606),(917,11275386920),(918,15301918820),(919,13422870600),(920,126457259827252),(921,1044961022799585444),(923,12885999680),(924,8560329705974398263431),(925,316947712743041708916648173597),(927,16912531580),(928,115154907121677145612091424),(929,3514721),(930,89464348029142593159110694),(932,3416421),(933,1153045213624926303),(934,3481957),(936,3383655),(938,1153061706232504479),(939,3481959),(940,2941281),(943,238048294379556),(945,4575283464424686755886),(947,17046749310),(949,14362394710),(950,124826092412252981700476978),(951,12214911030),(952,15436136550),(953,15033483360),(954,1097780),(957,1013430326641557663),(958,118209849516195),(962,9664774160),(963,14093884498192089227295),(965,9408947493956987871391),(966,8523251547150365327510),(970,38387674885799675508809757),(973,314474553264218049226603929629),(975,9445881521098727366875),(976,574474000815771167788012716168),(977,828750302433910919),(979,38689980181745916604391462),(980,70427862038360933633769640),(984,1040453574143000726),(985,126459138875433),(989,316948317648876059625882435625),(991,74356059178275094828253334),(995,13134545706772720951337),(996,169328817659957),(1001,869296994543542434),(1002,9076653868809680478247),(1008,9003056068992658079912),(1009,1387144422915153961),(1012,126457260343401),(1018,8523251547150365376678),(1019,10604298270),(1026,115457138711701986000461855),(1029,1031448023216472260),(1031,77078356151936474907369655),(1033,968375087236645000),(1035,16980295732),(1037,609136020754357694537387278470),(1038,316948317648849017134846967840),(1040,35062058795060036347797535),(1041,1040442028130336904),(1043,139652406370430),(1045,1144039660952993897),(1047,238047958835236),(1049,117661166739542),(1051,14362935393),(1053,138551351058559),(1054,1153045214430617760),(1056,9335092958720138379432),(1062,126037785180420023637155881),(1069,9445881522746383933623),(1075,122060220457095),(1082,140203236565190),(1086,9076622340864584368191),(1087,127008694149255),(1093,9297771570875368996936),(1094,77380661294713593186762816),(1097,96718788228421267818274845),(1098,138542827675701),(1105,1013416031312748703),(1109,125357748199465),(1111,8265145769249180598430),(1113,51177630859696522518938014279056826374),(1114,9408884439714182652111),(1115,125908041670792),(1116,589329584920792349826102902918),(1117,125909182521480),(1118,1153060608197492905),(1119,1387207099305918517),(1120,126034796825896133218549796),(1121,59488916131983744046680402108340305926),(1122,571997517049125909164161573026),(1123,122060220211335),(1125,1153045214564843713),(1131,11363757363134139375652),(1138,8301827544778168238096),(1144,88517128732700),(1149,1153060607929073883),(1153,1148557008100139191),(1157,1157565308946088000),(1159,1387137825308483613),(1161,96718788228420168440864797),(1162,123159665180736),(1163,123159665098806),(1164,115457138711705834291126303),(1165,9408852908468268966048),(1166,7261870196598804012851693875413014),(1167,3383607),(1168,14093884498192760234015),(1169,3416445),(1170,8560329705973257527462),(1171,11437535333329435811862),(1172,7748648030109607269857580502409238),(1173,1013432525395492894),(1174,11437512784544503603222),(1175,11437373172956055117855),(1176,1153061709319864540),(1177,1148539965200285846),(1178,17114521759),(1179,3383679),(1180,21270224108100204141402147512174231612),(1181,2596462903820604222816333502840863),(1183,119859049816219),(1184,1148557009039884481),(1185,1153060609405583580),(1186,1013411081899655304),(1187,108203214782563847118823494),(1189,9408979022452780179644),(1190,2596457951153752788629761435336736),(1191,864759852227338293),(1192,106113677393950),(1193,55616122338037385077784606),(1194,1153045214564942025),(1195,9408708759741464232078),(1196,9445746396616157946057),(1197,9408852909568585900192),(1198,14093884496543291547710),(1199,77380661335267430309839007),(1200,64987179143083960426365063),(1201,314471832664470944517015724061),(1202,279253417023815716),(1203,38388006927208945669283871),(1204,9335151505515361149124),(1205,139102583783488),(1206,73753182891143743537709225),(1207,101709120978984),(1208,2596398512802681696328759917281321),(1209,11400380605617169367072),(1210,19647332235247981995261984),(1211,1040449725517078678),(1212,1108009217821393055),(1213,1108007568822427798),(1214,1099002018231066825),(1215,9445881522748867313852),(1216,999917328266420359),(1217,124826313813717561127739447),(1218,77380661434355418943291554),(1219,633901773896676362166604251298),(1220,314470321470415540720478142508),(1221,1035953273654026336),(1222,140202431144134),(1223,2629943),(1224,940873120095352198417036517405),(1225,1153045214430568608),(1226,169328482099236),(1227,101709120962600),(1229,9445602264933595545769),(1230,118210990497954),(1231,7121298996998146695318),(1232,3088693),(1233,9408695262688423854230),(1234,9224484548023292747930),(1235,104465886945415),(1236,8560329705973257527465),(1237,138003139313814),(1238,11806776492018310324256),(1239,101708449873960),(1240,1044947826982305928),(1241,105015844151461),(1242,3416373),(1243,1153060607593291949),(1244,1040455223679312073),(1245,1153060607929049303),(1246,1148522920622260386),(1247,123705863176244),(1248,88517129011252),(1249,963858837386477632),(1250,8560158546095726952584),(1251,125355600715828),(1252,127007486189734),(1253,3449209),(1254,3088705),(1255,2576128491667288936085707345477676),(1256,4686035992508094652447),(1257,1031448024156020871),(1258,11363649245956354228265),(1259,77380661420837475651690679),(1260,1013428126947205270),(1261,107900983300638041969311782),(1262,13208332683068297371689),(1263,950360688727212182),(1264,1044948926493933704),(1265,19647332203720035019259933),(1266,9445872500154973159629),(1267,9076626847212990808115),(1268,1153045213624926301),(1269,140204712927420),(1270,140202833739935),(1271,9371806280889343991966),(1272,8302025738900263403679),(1273,1022575349041176426090307477557),(1274,1144045712428294318),(1275,9445804950007913750725),(1276,9445746390018014355616),(1277,1153060608667254963),(1278,1148524020133863584),(1279,16980295843),(1280,279253417023799318),(1281,14429642782),(1282,2150128559605231334346751075393563),(1283,139648111198262),(1284,7416460413525734768776),(1285,1040445326731427912),(1286,316951036920110767672687640608),(1287,1035941177416278159),(1288,2596457951153752716569418014277668),(1289,122060220711095),(1290,124809670926537),(1291,11437553318590417354790),(1292,9076811512392852299977),(1293,314474553190408538990576066592),(1294,14899929271),(1295,127557107785864),(1296,316950433490362739825284775965),(1297,13540387581146570522690),(1298,274854729019115366590001463342),(1300,9445881522749001547998),(1301,114856697615446604707217524),(1302,139652338999382),(1303,11363716799950899028004),(1304,114854926309179113775988844),(1305,13422485556),(1306,11437512784544503603238),(1307,11437553318590417379366),(1308,4259616578594857141790073091914923799635935276),(1309,106113677393948),(1311,9003056068993060806852),(1312,74357498235995219993215048),(1313,14093889002891697963059),(1314,316947711304182160368286973984),(1315,77380034150470326601253037),(1316,1153052362061512877),(1317,77380550686333686760734924),(1318,1148555905367113890),(1319,140202162643145),(1320,940873120095352198416701169733),(1321,9445804950009323200717),(1323,557138912068617926376649146470),(1324,14429904991),(1325,1026938374059794518),(1326,118211594469559),(1327,9445881522749001547966),(1328,936841641964216462),(1329,140204712960220),(1330,93696104744499372399837215),(1331,2596435651003860257737006890909728),(1332,135254830145686),(1333,100616589467688),(1334,8302025743298779676831),(1335,8302025743298712887456),(1336,38689980181744264115822628),(1337,1148541615004549255),(1338,1153061709319733421),(1339,1153052362061488304),(1340,1139516821281816738),(1341,1153061709118496958),(1342,4685909879623765975069),(1343,1013420430366113928),(1344,1144019871287582878),(1345,107901352330105554903859260),(1346,9076811512392852299974),(1347,1108009218089869510),(1348,1099004217925451981),(1349,77378373745326616365777056),(1350,9076694401758298259591),(1351,15302271141),(1352,1044958822098567304),(1353,11437553330685045284895),(1354,101166278246535),(1355,115457138711705833821364255),(1356,9445746396615486808224),(1357,8486484173537817460935),(1358,1153045214564835488),(1359,9445746393866908729503),(1360,1153045214095073440),(1361,609136019573626447386241278120),(1362,12282159156),(1363,1035953270835454006),(1364,1013429776953229364),(1365,968382234062241943),(1366,126457259827241),(1368,140203236565158),(1369,9076843046387410083975),(1370,1153061709118496990),(1371,1071983719337214115),(1372,9371954918371362455710),(1373,127558852305022),(1374,1013430327111630998),(1375,75321378766864),(1377,1040457422433992870),(1378,9445602261633180622909),(1379,8523224525002509566087),(1380,140203236565127),(1381,314474553190408551085539557407),(1382,9445881521099733713007),(1383,9076874545743393079471),(1384,108203214782563847118823462),(1385,8560329696077853819015),(1386,1148541614467727510),(1387,9445881521098123124919),(1388,114852638899398225093468220),(1389,9445881522749001294014),(1390,1040455222471213192),(1391,16912982191),(1392,9445881518900173586611),(1393,1099002018231066820),(1394,115457138711705835902189630),(1395,1040455222470705287),(1396,77380661402821425928437922),(1397,262463237744553761983627837444),(1398,38689980181744264451383349),(1399,77075810226508334890238102),(1400,316948317648849017134981283872),(1401,42208120924935010239861917906332008598),(1402,1044949476249747591),(1403,936859236700594312),(1404,32947139744644019507281964),(1405,1035937871297044532),(1406,9445881513402145570985),(1407,1144014365272825887),(1408,8560194574342520234120),(1409,1144039663100477545),(1410,1026930676807311390),(1411,1026930678417924150),(1412,139654889218113),(1413,8389140541),(1414,7785354762053523619990),(1415,16913301621),(1416,1153045214564942031),(1417,8412679160296561352741),(1418,7379517371482253041727),(1419,1867893),(1420,125357748199476),(1421,1135032463845720169),(1422,77077544224957611793236118),(1423,73752924618707915652055245),(1424,108202919607636518030991401),(1425,14130782456952109105184),(1426,115461233893394898830147646),(1427,13909313432329279275016),(1428,93091900318791571029205033),(1429,1148557007630377119),(1430,11437553318590417379350),(1431,9408979023550479835298),(1432,7674777890300112208007),(1433,17047535735),(1434,139102315454665),(1435,981897982156210240),(1436,1153045214430625985),(1437,115461677007078480159449150),(1438,1144034165945630846),(1439,140200685887542),(1440,9408708775685859311775),(1441,123157584470112),(1442,968389931314954423),(1443,968383328137314332),(1444,1144032515134251134),(1445,14020660473501886275644),(1446,9076766473647195152519),(1447,968387732626989206),(1449,115457138711704186634248239),(1450,1153048512093036720),(1451,1108007568553558150),(1452,141304223498292),(1453,1148557008100319422),(1455,108203214755541699464142895),(1456,15089936610131060293671),(1457,9298163434072474353694),(1458,9445881511203122577584),(1459,107598678076773038438522948),(1460,905324692453458055),(1461,1004372544281444414),(1462,1720444882952659003),(1463,1153061707843354814),(1464,9445872502353862181033),(1465,1148544913740849353),(1466,107602773289988398068310052),(1467,1099008066954502340),(1468,1148557009576755388),(1469,74357461157846294518218887),(1470,13221798022),(1471,74356870862035935812698271),(1473,138551351058529),(1474,945824880326280696910983061566),(1475,10920936392637465042952),(1476,89464347885020807342358533),(1478,9445881522748866920621),(1479,9445804952207943655600),(1480,1044962122311065775),(1481,981902380337037398),(1482,9408947485158948569250),(1483,968389382095954055),(1484,106115355779234),(1485,1148544911525945506),(1486,9334921797192467628192),(1487,9076870068535266394247),(1488,8560329682331811217570),(1489,1040449725382860936),(1490,77380587539272392754299042),(1491,1153045214564942029),(1492,122060220711071),(1493,9372080983420290474079),(1494,9445872513900344737965),(1495,1035947774888738918),(1496,633902378211985201893505482950),(1497,2941239),(1498,115457138711704186097483831),(1499,8228216240753963761694),(1500,124826313813719212006031422),(1501,8228216242957416915008),(1503,9076766459352336187558),(1504,9076838533990616055943),(1505,108202698242201285109932073),(1506,2596440602764017399259205999001622),(1507,609136625549358428175966994566),(1508,123708548612265),(1509,7674750867053080666247),(1510,115457138711705835902189662),(1511,52292129844532700460974216),(1512,2596457949944826951000733750911005),(1513,9445881521099733713071),(1514,140754603188429),(1516,130307430351045),(1517,571992983060721462096155656342),(1518,114852675792889672121196597),(1519,13355991191),(1520,93696437024583479422476329),(1522,1153045213558153375),(1523,1108007568822427783),(1524,1035950524204638342),(1526,139103724937380),(1527,9335178535360133865692),(1529,1153060609606852828),(1530,119860593524788),(1531,633902376256405123706484179104),(1532,1035941177416278153),(1533,1134999471584419880),(1534,1108007568553951415),(1535,9408978994411810865312),(1536,5131927531707570976902922313580679),(1538,106113676853276),(1539,11437445230550093045801),(1540,109412682375208),(1541,116011966939273),(1543,74357424376962982666748038),(1544,828750303037816967),(1545,1153060608667254845),(1546,1157564203729944616),(1547,9445746397716005101769),(1548,1099008066954502308),(1549,115457138711705834291388478),(1550,135254360244374),(1551,633902075611559374769184178350),(1552,73753182904656193364787368),(1553,107598678076772488547999780),(1554,134155184300228),(1555,9445602264933595545775),(1557,1153060608667295932),(1558,9445795938959898312873),(1559,572025879132880958),(1560,1153045214564786336),(1561,8781695141208259084471),(1562,3088695),(1563,316948317648867052976585064516),(1565,8560329692229227577479),(1566,1135026966690889852),(1567,9445881511201511907504),(1568,127008023060630),(1569,2576128490155799620174094575067180),(1570,1108012517094449353),(1571,2150098845719558045365482201071620),(1572,1044949476249731241),(1573,981900731069595782),(1574,9445881514501254799550),(1575,1153061707440578750),(1576,119859720757403),(1577,1153045213557817503),(1578,1040449725517054102),(1579,1873567821650100328),(1580,1013406682913554568),(1581,11806488200064943972400),(1582,2941237),(1583,1387164214258737193),(1585,7932928714642595954823),(1586,1950114167680049193),(1587,574474002033395896488501248134),(1589,1108003719927685270),(1590,756673461237555240),(1591,1153045214430232721),(1592,519972726879294638992658886025393591558188),(1593,123706400710796),(1594,1044961021591625926),(1595,107598678058758090038738980),(1596,96718788228421267012976657),(1597,14093884498192558989367),(1598,125908511482057),(1599,123708548628649),(1600,1108007568553951367),(1601,122060220784775),(1602,96718788372538105295929375),(1603,109963377303606),(1604,1153045214430601376),(1606,139104127353029),(1607,123709488226439),(1608,851250705296973877),(1609,1387177408733831221),(1610,139103322169540),(1611,11363716802699543855133),(1612,1044941227764793479),(1613,139102650998985),(1615,1013411083510341768),(1617,138003609215111),(1620,123705863176220),(1621,9408852908469007302810),(1623,1153061706366836926),(1624,1049465172316979241),(1625,1044949476249747625),(1626,96718788372538105765789725),(1627,680113368493187127),(1628,4259940559476237568243381470343512272650354748),(1629,140202833797270),(1631,119860593524764),(1634,5192866378962872400102625258250409),(1635,9445746381771073061040),(1636,11363649248705133297709),(1637,2150190453584401461496005454520324),(1638,1144040764491153513),(1640,981897982156013608),(1641,981897982156128310),(1642,869299743725289634),(1643,11806488200064943783967),(1644,7748672788910392995490671335276591),(1645,8191075032088662097983),(1646,6789194548878142374023),(1648,70126184003803232857030790),(1649,9372022476213258363054),(1651,1139548160047980764),(1652,5192928284428645743144262272819362),(1656,1153045213155434665),(1657,125907840344228),(1658,1139534415615606836),(1659,139648648274046),(1660,9076694401758298259618),(1661,1153045213155238048),(1662,9445795942808457650352),(1663,109963444936776),(1666,16980385952),(1668,42540285907390561996526975170991505576),(1669,51177630859696522518938014278855401478),(1670,71946818293835833033059999595735785478),(1672,9408979018605227597986),(1674,125908712800453),(1676,9408979015856448610466),(1677,1026943871617933408),(1680,752191851641364533),(1682,981897982156275784),(1683,77380587539267994372153506),(1687,981899631423725620),(1688,57728606233573243255816224),(1689,2596462901099709350333240670855200),(1699,2231322579062277784231813463719958),(1700,1139516820879065248),(1701,995409880348672136),(1702,1148541615004549172),(1703,125357748715625),(1704,1026913084621266974),(1705,126459139391593),(1706,1035951070872674400),(1707,1144040760464621673),(1708,1022421581367271574),(1709,9003074084491283112104),(1711,126459138875444),(1714,126459139653737),(1715,1139532215585407016),(1716,9445602264933595472032),(1718,71637415128338861756063910),(1719,860289795288826018),(1720,139103053660188),(1722,1099008615971963085),(1723,1387172460931538997),(1724,8560320698224447987848),(1725,96725429340016229048754208),(1726,1008928926440464542),(1727,139103053660212),(1728,869295344135094408),(1729,1387144423049437213),(1731,1076480171736342663),(1732,1008859097451700277),(1736,1387164214594281513),(1738,69822587354720235020370070),(1739,9335079445721226248392),(1741,11363649245956488470569),(1742,1400675013140848681),(1746,134155184332996),(1747,16980336836),(1748,169337474703413),(1749,110513871986854),(1750,1153027620231151785),(1751,9335151506615074005160),(1752,139650862686305),(1754,1144019320927789214),(1758,864791188107345973),(1759,1950114167545806889),(1760,3984960646211910934569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506578 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda434283bd06c9 0x30c441244f5800e 0x1a4424184bb09ea 0x13d62ff80030222) (w 0x13d4416867d01d1 0x139400381a30ece 0xe5a074c0c3107e 0x12ec229845907ae)) (q (w 0x116454c41a3896e 0x121c23e839709eb 0x264a2a1c6910346 0x12241cb84590d32) (w 0x156e001811108fe 0x1fac2ad86990345 0x4442a1884313a2 0x1094213882d104a))) (q (q (w 0x30c41f80e91052 0x105c6c840c38006 0x3a630587830d66 0x19441f85d90e56) (w 0x19c41838007031a 0x20a41b48065107e 0x1c3b7825f0efa 0xc59f88430be2)) (q (w 0x6340d48830831b 0x97c3be88290876 0xc00380c30ede 0x32dc12440c39022) (w 0x68e0888542831b 0xc1e34884830975 0x1bc220bc25f0ef9 0x4e11486eb0026)))) (q (q (q (w 0x12da2a1c10b153d 0x114c25b455b874e 0x18aa39ec47b0ddb 0x114c1cb477d8a8a) (w 0x259c3fb479388b2 0x27623f5c463090a 0xa1c5e248158132 0x424033481f8452)) (q (w 0x120464040678912 0x20e623d8c809063 0x13da47cc11112b5 0x1a2447d493d81ee) (w 0x8040be862c8d13 0x320419a417d852a 0x1daa100c5cb0b7e 0x1043b542958136))) (q (q (w 0x14cc5af82ee9293 0x1d443c187110982 0x248c31942ef8eee 0x224411487168c67) (w 0x18ce4da863292b7 0x266610280f705ed 0x5ec1a683490071 0x217c6ab814b09da)) (q (w 0x241c2f688c9121a 0x52e1ae870e8073 0x1e20bdc1490499 0x25ea03cc1050b5a) (w 0xa1c5334349891e 0x33dc2ce434d8bba 0x71418c45ad8212 0x2cf20cfc19b033e))))) (q (q (q (q (w 0x8cc0d64319891e 0x1424305470f8f7e 0x10c1ac8b3306f6 0xff4413876712ee) (w 0x1ce442f47bf8682 0x1424390851b0986 0x2f0459949d991b6 0x176443c4a278bce)) (q (w 0x34545718b3c947b 0x17941fe848108f6 0x299e4ec876694ab 0x29543058a1d08cd) (w 0x2a6621488f5147a 0x369c22f8c7d1679 0x1efc2ea8aaf9222 0x299c3dfc3410b62))) (q (q (w 0x2a643df88da94cf 0x2e5c44847bf94ce 0x49c43c89950ece 0x1efc3c186b307fa) (w 0xd0433e8aae94cf 0x209c2114a998b62 0xff44be8453167a 0x23d454c8a66955f)) (q (w 0x299e2f285b1155e 0x23d20cbc52b032d 0x287452a8a998852 0x114c22c8a9a955f) (w 0x339a560c4b70976 0x4444538b0908b6 0x10743d88ca31582 0x19bc21488f514aa)))) (q (q (q (w 0x26544da87790f7e 0x21e43b38aaf1122 0x236c0938843104e 0x10a446d47bf94ce) (w 0xa60148bc69087 0x299e301835d1509 0x1c5a542c7bf0279 0x50443c826113ce)) (q (w 0x181c210834709da 0x1d445998a8507fa 0x241c26084cf0e8e 0x23fc2eb8337024e) (w 0x13044ad49e78f7e 0x23fc093890713ce 0x256e43c87bf066e 0x180c21083610ecd))) (q (q (w 0x33344ad49e787fa 0x1c5a4adc7bf13ce 0x209c4ad49e78982 0xdec00f876692b7) (w 0x2c0c6668c4106ae 0xd643b34aaf8a12 0x256c297804b06f6 0xa4c3f34ae3950a)) (q (w 0x6425a8c237167f 0xd840b08421003e 0x21e25aec6030a4a 0x1e0c359812716a2) (w 0x175c4ad8aaf0c16 0x3222557c7bf11fe 0x1cf459e4b5188b2 0x4445afcaa116a2)))))) (q (q (q (q (q (w 0x19fc33e88a711ea 0x2a62557caaf0cde 0x236c5578911192a 0x2cf254cc95b15c6) (w 0x101c22f8b4918d6 0x2abe1fe85e31b4e 0xec41d381bd0d35 0x10cc59e813f08b2)) (q (w 0x101c5a4841f18d6 0xec6557852507fa 0x3fe1d8882701fd 0x87c12e8b5d0ecd) (w 0x179c2338b3301fe 0x2a144ad83fd1532 0x130c49240ff8f7e 0x269c5be8bc88763))) (q (q (w 0x1a6e44882f30546 0x26d4093823710f1 0x194584869b0e1a 0x333234dc0ff11d2) (w 0x182c3b388bb10fe 0x21e451789b50ef2 0x236c47a804b0d36 0x17b40938427084a)) (q (w 0x24441468b090baa 0x1a6e07f88e900ca 0x22ec3dfc0430ecd 0x43c0248082924b) (w 0x20740fb82050f86 0xfac492882b0276 0x109447a408390be 0x2c2414680830277)))) (q (q (q (w 0x17b403289110baa 0x3fc474869b05b6 0xb6e02482da8107 0x1f9a34dcb270c15) (w 0x1845e740838106 0xb6c3b384150272 0x3f407987c31012 0x3bc07f88e90fce)) (q (w 0x13bc46d42db8106 0x16409f84270756 0x16b40c38079038e 0x1f0c40488f5008e) (w 0x1f9c07e80f30202 0x3fc474808305b6 0x98c503859c80f3 0x87c13183128107))) (q (q (w 0x6f40cf4187826e 0x2a540c3813e833f 0x90c0cf87670082 0x98c08885ad0106) (w 0x23a409d8079114e 0x4ec474407981fe 0x249446d408381fe 0x20c09e813b884e)) (q (w 0x1e607f88e900f2 0x114c2028b311679 0x236c02183eb1326 0x1d9c34c8b51084e) (w 0x3f417b40838222 0x4ec41540ff851a 0x2c242f680fd0e0a 0x61e42f820500ca))))) (q (q (q (q (w 0x17b409d882b0c15 0x4ee03289110baa 0xe4151860516f5 0x224450381f905e2) (w 0x89c2d7822b045a 0x440c38d0b025a 0x1f9c11b823b0f92 0x21e43f182870ece)) (q (w 0x1c4436b86b30ea2 0x2c2409d87830eee 0x24442ea8083114e 0x217c464890d00ca) (w 0x276432488908073 0x20e52a89d3143a 0x20c47f882b0385 0x1d9c3f38a27050a))) (q (q (w 0x28f41fe885f10f2 0x20e01c88e9104e 0x224457f89730f91 0x29545ec89fa8277) (w 0x28745cb83b9151a 0x1f0c102813b0c0e 0x2c414287671012 0x1f9c0778109021e)) (q (w 0x325422d8d0510f2 0x217c041866f1612 0x20e01c88e907fa 0x2d7a09dc25f18c5) (w 0x20c45381110d32 0x279a01cc03911d2 0x11ec4bd4083825e 0x67e2478d14830f)))) (q (q (q (w 0x1d9a0dec3570a81 0xc620e1c3fd172e 0x2bd44d8811307b2 0x1d9c192835910ce) (w 0x884025852f104e 0x12c0c78193043e 0xf8c59e41c78a5e 0x101c1bc843307b2)) (q (w 0xd0404188fe845b 0x10842d9822d066e 0x21e41ac8229083a 0x241c0e188910ece) (w 0x1efc1fe882712ee 0x217c41389771aae 0x236c47483fd038e 0x128403c8429084a))) (q (q (w 0x2cf421982008387 0x172c2038cf318fa 0xd0403c85290e66 0x109447441c78bca) (w 0x5244ed41c7838e 0x8b628784c10f8e 0xb6e1fe882712ed 0x1bc400986d51711)) (q (w 0x52428787150106 0x109447482db120e 0x8a40e388ff025e 0x1acc1ca87e68627) (w 0x20ac599860b0f06 0x97c16d88a71b62 0x70c0b883131122 0x23fc2ef842511d2))))))) (q (q (q (q (q (q (w 0xa143f34313838e 0x36c428586490633 0x98445389071122 0x23a40e1826305b6) (w 0x217c0e388ff084a 0x4a0e1c8790626 0x8a44ea822d0672 0x70c42141c78bf2)) (q (w 0x8b61148a448387 0x177433a82db8556 0x3dc63c4313851a 0xeae3468b64864b) (w 0x28ca20ac55919f9 0x4444c9459d985a 0xd2a2d6c4591466 0x1b0c14480c705de))) (q (q (w 0x1f3458587bb0e22 0x1343f784c10f06 0x3bc245886f0c16 0x2554294867f0766) (w 0x11642ea833d1326 0x21dc4228a3310c6 0x17dc40b859d0b5a 0xe6443988650812)) (q (w 0x21c42cd85090ac6 0x1361f385970ada 0x2fd2063c4630dbd 0xa2621983bf074e) (w 0x2a721a5c5cf12f1 0x11645fa43b3890e 0x16b60878c6e8b3b 0x1dd236fc2051279)))) (q (q (q (w 0x195c3854733813a 0x33d46448bf48f77 0x2aa23dfc9bb1542 0x12f423d87c387b6) (w 0x2a842ce4827896e 0x209e4138453104e 0x6aa415c3eb1465 0x102440b88770e96)) (q (w 0x1ddc49b85910ac6 0x19c42ea85f10c16 0x144c204881710ee 0x27a4315474b908a) (w 0x444415874b0a8a 0x144c30587791246 0x175443885f1108a 0x102440b88770ce2))) (q (q (w 0x248c518831e8e97 0x182c21a87790546 0x232633885d50c1e 0x158c4648cf10e61) (w 0x17c42cd85990a8a 0x102440b887710e2 0x444415874b043e 0x232610a813e8e97)) (q (w 0x1c9a3a5c6990e95 0x44441347278c0e 0x24963a5886b0d32 0x24f622d895917e9) (w 0xc6a4adc3610771 0x29e469349d38e06 0x270441349d98422 0x1ccc4bb482790da))))) (q (q (q (q (w 0x179458f8bf493b7 0x52e301814a93cf 0x27a668a855116ed 0x130c42287390ee9) (w 0x142443487310a36 0xd5c14483768e73 0x1143ba4a078dce 0xe4c5fa4a3186f6)) (q (w 0xd6463e881107c6 0x211427783411462 0x16c450388710a26 0x1ce628487390682) (w 0x1ce458c89db1abd 0x140c499473987fa 0x28c6214886c940f 0xd9251ec42910d1))) (q (q (w 0x18aa52ac98d17ce 0x6dc5184a858d9a 0x2a665d487ee952b 0x2ff254ec7330839) (w 0x2b241b14aa98c0e 0x114c3e1436390ea 0x2b8e0168582955f 0x34ba57fc68f1569)) (q (w 0x2c2c39d4b19874e 0xd641c94b1f8baa 0x21a454e8b191022 0xa24212842910d6) (w 0xa24557886c8513 0x1b2636486448513 0x2ed2557c3c1077a 0x1b3456c4b198556)))) (q (q (q (w 0x2a62593c5d50bd2 0x21da54cc46308da 0x133c34a87471772 0x49c09f81c90b26) (w 0x13040ac81930afa 0x56643c886f10e2 0x56218ac1490629 0x56605a8113043e)) (q (w 0x9dc31f85890c85 0x265c617872510ee 0xfbc18a884502b2 0x1fbc33b80f5057a) (w 0x2fd423d848f10da 0xdcc39c8b170eea 0x1f3419b833d06ea 0x181c203887910c2))) (q (q (w 0xefc2d985e70bfe 0x10844d5887108c6 0x16c43998977083a 0x2bdc0acc3fd0512) (w 0x7dc3ca43758096 0x16442cb87cd0a12 0x18342b18ce70512 0x218c158895d0caa)) (q (w 0x133e43b854f0616 0x21dc40b81090f7d 0x5e00b814e8b13 0x53e34a8a791749) (w 0x15fe321857f0c7d 0x1d1e247849517e9 0x205c4368b591375 0x2bde39c88168f2b)))))) (q (q (q (q (q (w 0x35fa4ecc69513b1 0x2cc640b85b118fa 0x2d2634585ff19d1 0x2c625aec04306f1) (w 0x2df41bd4927924e 0x2dde64d881696bf 0x2dee04c87470839 0x1ca205fc385017d)) (q (w 0xd643ba47298bfe 0x304c3924b81902e 0x1e545bb893c9713 0x1e5640b886d16b2) (w 0x20446bf85b9130d 0x1ca45ad81f31702 0x21e43438619102e 0x16e464d85028b73))) (q (q (w 0x2112281c81710f2 0xc521bac31506ea 0x14bc4308845057a 0x1fbc57a8871172e) (w 0x2a640ac89db0eea 0x205c1fe8c9b16f6 0x2e045988b1715ee 0x1e5428186770bd2)) (q (w 0x205c5c08a9c8a07 0x205c30381ee8b73 0xdd443841ef8a06 0x17a42318b8115ee) (w 0x2c5c0f78861057a 0x124c43c86771662 0x16e424a87ef0f2a 0x29020f7c8170a06)))) (q (q (q (w 0x7bc30185230c2e 0xda440b84091022 0x1ca20f7c50307b2 0x7ba281c5730926) (w 0x52a0f7c81707fa 0x7bc51e414b8a3a 0x3bc2aa8b888b73 0x1efc3f7886317ea)) (q (w 0x16241858cf51376 0x145c2dc886d16b2 0x205c43781ef10d2 0x12ca2c4c625162e) (w 0x33d424186890f86 0x28c430bc687102e 0x7bc434858910f2 0x644464818e8b13))) (q (q (w 0x1ca6212886a8d13 0xa2625d8289096d 0x31523cac5ff1729 0xaf41ba48c986c2) (w 0x1d1c2ea86710fde 0x118c19e850910f2 0xde457a85f90bfe 0x5644388421083a)) (q (w 0x218402189db013a 0x7bc43b8b9706b2 0x30ba0acc86907fa 0x24944314375857a) (w 0x218458b85310af6 0xee4240887113ce 0x231c4648abd108a 0x1dd404e80410046))))) (q (q (q (q (w 0x2b52298c73907fa 0xff429888790e66 0x10a40ac87748a63 0x1d1e02187748af7) (w 0x14c62bd886d0a62 0x1f322bdc57b10d9 0x2702492c67f163e 0x2b542bd493d8852)) (q (w 0x21da4edc3fd0e66 0x339c51845b98b72 0x21dc0f78869162e 0x345430d8a418baa) (w 0x174c1fe8d7f080e 0x2a6658b85d510ee 0x21a4520845b1461 0x16f42ea887703de))) (q (q (w 0x1ccc54c83fd18d6 0x24dc12c85b89463 0x17a443082bd0eee 0x2fba2dcc9db10f2) (w 0x116c64a84cf17b2 0x178c2dc886d16b2 0x194c43b860d03de 0x17a43bb893704b2)) (q (w 0x276c43c82bd1462 0x265c16744cf90c2 0x2a242c445b990c6 0x15ea4cbc5e308be) (w 0x118c26787ef090a 0x21e42f48a310c16 0x336a2bdc73913b6 0x16bc3ba8247004e)))) (q (q (q (w 0x16e4083814909da 0x2392123c34710c6 0x2bc417880fd03ee 0x1c44340828d10da) (w 0x9c3e6860b0f06 0xaac2f4860f0eea 0x320c54a85888b73 0x21dc0f788690eea)) (q (w 0x91c1d688450b72 0x1e0c37f88610a62 0x28c430587770ea2 0x1ce44ed88790bd2) (w 0x180c438841d068e 0x1ccc1fe857b083e 0x116c5f98588848f 0x209a1d6c86d16b2))) (q (q (w 0x16e643688630d32 0x9dc5ac845b0c7d 0x1f34492873b10ee 0x133c236886d0b72) (w 0x16cc2de82470fde 0x2184305857b083e 0x17a439c873307fa 0x91e51889db10f2)) (q (w 0x2fd430d8a3d0759 0xeb61fe81ef132e 0x2d4198893d02b1 0x14c4408886304be) (w 0xff439986070842 0xa342268b2682b3 0x21dc0ac87390f9a 0xff43038c6b075a)))))))) (q (q (q (q (q (q (q (w 0x276c43c82470e66 0x2c2c0798724883f 0x21b44bc87ef0f9a 0xeb443b8159083e) (w 0xff4123860718d6 0x276c43c87390e66 0x19e443c41599462 0x56443685b915aa)) (q (w 0x281a123c3fd0e66 0x19dc43b887917aa 0x56433782470cfa 0x2a7a0acc73307fa) (w 0x2d42123c10b0d32 0x175411a43ad8d32 0x5fe0bf84d8846b 0x2f5220fc68f16dd))) (q (q (w 0x7cc51444cf8d0e 0x1a1c30c8667130e 0x114c2ce41f38bc6 0x10c1ad82f88a63) (w 0x15ee1ab8b5e85f3 0x35ba2cec099059d 0x2fe20dfc26d037e 0xdc6635842106e2)) (q (w 0x138c280841904b5 0x1066302852502be 0x1a9a2dcc5ed1459 0x1c72340c2ad054a) (w 0x1dca399c60506b6 0xd8438e4739884a 0x117c321471d8c0a 0x28630280a0904f)))) (q (q (q (w 0x3de3dc80f70ff9 0x23962f28d1509b1 0x1794295817f09b9 0xcb44f9417f8682) (w 0x1d9437286b70656 0x7641d181b50ad2 0x2f745a583bb085a 0x257432882f115b2)) (q (w 0x1acc49b870d0f22 0x17a433c86eb136a 0xa1c30785d50c4a 0xeec2168a248657) (w 0xbc44ae865103b2 0x24dc3c187110bd2 0xe8c3128b4b0eee 0x2b64338860f17ba))) (q (q (w 0x1de449185d5050e 0x114c22c8cd083b3 0x13762128852865b 0x1cac620885110fe) (w 0x1b9611989b28ad3 0x12c1c082510322 0xe062938ba104c2 0x1ce23b2c20501fd)) (q (w 0x24f6198832f0a82 0x265e28483b11aa1 0x148c12d85cd0e65 0x59c3028af10546) (w 0xfac2128d1a9367 0x26cc2848af50762 0x17b40b3835b02e2 0x38407284429367))))) (q (q (q (q (w 0x172c6c384050142 0x14041bd85c50b9a 0x59c1ad873315ea 0xbe429180e18086) (w 0x2bd428f87fe81cb 0x1e9435983ed072a 0x40407e87830ffa 0x1fbc4cb87c50c16)) (q (w 0xd6c0b889b301ca 0x19fc2ea85ed02ce 0x4243bd40e59616 0xcc4197882287db) (w 0x334072893c8887 0x3961758003012e 0x148c3b580e105f1 0x38604b8c4101ca))) (q (q (w 0x15a4072c15f0701 0xbac001809701c2 0x182c61a824481c3 0x17bc2ea8671057a) (w 0x32e41d18a2285f3 0x17a42ea8b270c5a 0x18bc216860f0ce2 0x248c3c187110c1e)) (q (w 0x182c3bb89370ef2 0x30bc1dd85d50bd2 0x23e21c0c67f086a 0x10a441684830f26) (w 0x2adc5b9835d104a 0x49406188350ada 0x15a62918aba824b 0x109439781a31059)))) (q (q (q (w 0x1c0928829084e 0x17ac2b54125858e 0x2ad40f48a4c8347 0x109c435456b8756) (w 0xbc40da862c8e67 0x78c5e641b58516 0x3cc27b41e39836 0x13de04b8d808517)) (q (w 0x1d52411c68b10b5 0x116c0c247558d1e 0xa5604f8294830b 0x267a393c4850e4d) (w 0x116460b485b8592 0x265e34c8cf0927b 0xc1a4cfc6871719 0x187c4eb43078222))) (q (q (w 0x20e620088389367 0x2dfa4ebc493155d 0x19c411a49db8c0e 0x209e2f18826846b) (w 0x13ea27bc10709ed 0x17846d744fb8d16 0x143634a850c93e7 0x1042391c6870e45)) (q (w 0x180417644118b4a 0x16962ee8b2885db 0x4ea21ac6710869 0x289c2dc413b8136) (w 0x1b2624986c8940f 0x300214dc6950535 0x17ac3d34a23800e 0x289e1cb8a568f4f)))))) (q (q (q (q (q (w 0x18ca11fc25f047d 0x143c04146338bba 0x28b633a8b268107 0x2c7a3f0c5e50fc1) (w 0x17e400b4a318cfe 0x14e0788052802f 0x241218ac5130629 0x1ffa51ec8d90a22)) (q (w 0x23f2520c8010a16 0xeaa52bc9050a16 0x3945ed4a8987d6 0x2204288888881cb) (w 0x1a640888c30952b 0x1b3e29a86ce9533 0x1e7e346861f0f3d 0x44454c84331325))) (q (q (w 0x18044de8ae8953b 0x49400189bc955f 0x27de4fb8a4a956f 0xeaa55dcb09114d) (w 0x79c27f4ad59736 0x79e2fe85c5149a 0x3492526c3db0799 0x1f7a574cbaf0a22)) (q (w 0x211257ac7d70a22 0x207257bc8690a36 0x2c262f585130cfe 0xcc41998a5d0edd) (w 0x23ac3e388ec94bb 0x19e43dd8cd6963f 0x2c9e04e87728f77 0x5e4009800d0e2d)))) (q (q (q (w 0x8a40a4838b145e 0x3202006c12f0982 0x3492009c5ff0906 0x30aa38bc45308b2) (w 0x2c942ca4b298d26 0x1c2c2848545126e 0x183c1798af1129a 0x31e22cac5d50cea)) (q (w 0x156c54f4b2581fa 0x194470455b890a 0x2c462408b109663 0x13e22afc55f0359) (w 0x8cc2af44f9814e 0x115c574455f8b9a 0x164c1e08b7108be 0x14242a784410d2a))) (q (q (w 0xf063f4821f1aca 0x8ea220c06510b9 0x2b161148249158a 0x12ea376c47f0dd9) (w 0x27e454849d793ae 0x1bfc3a8891c95d3 0xc1248ec7830eee 0xc82182c6ff0e22)) (q (w 0x4925acc21f04c6 0x1a3c57e815b0aa6 0x109c46c415b843e 0x2d7e3478b6496b7) (w 0x15825b2c09d0e7d 0x13562cb859909aa 0x24a25b7c42911b1 0x27341924929857a))))) (q (q (q (q (w 0x2dc615485ef0c16 0x175c28584c1186d 0x1e860af87a096e7 0x27b2394c1590e51) (w 0x1ca44364b7787d6 0x1d1e3a3886896f7 0x151c4c48a0507ed 0x18ac0d581e30256)) (q (w 0xed424388790c1e 0x14c4231892b0502 0xa241d687cd088a 0x56443581111326) (w 0x21dc43288730d32 0x14bc422850903de 0x148c43884c10bd6 0x24dc3bc89231396))) (q (q (w 0x56443541ab8eee 0x7be5b0876883c7 0xa0627283690e61 0x1a345a88d4d0511) (w 0x21b4241873287ef 0x1da61028b088e67 0x2f24291884510e2 0x21a43a3833d06fe)) (q (w 0x21dc58587330baa 0x11f4243881717ea 0x27040778483095e 0x1cce436810f0f5a) (w 0x19a43e18a490ad5 0x1a34408856d0f3e 0x1d1e3a388ba8ad7 0x21c43988d5f0502)))) (q (q (q (w 0x2552140c5090ad6 0x2b3c2824a058d1a 0xe142b98a4a959f 0x13be27788449613) (w 0x30625b0c2ab1969 0x16ec2af4b7f8bca 0xd742408a128abf 0x33d442085889703)) (q (w 0x16260b888171702 0x1eb422283f10969 0x1f341468765145a 0x2bdc30587830e22) (w 0x5c42f480e10212 0x162443b86710baa 0x2afc6bc484190f2 0x1eb4284851b15ee))) (q (q (w 0x11d415886df185e 0x2843ba46df82e2 0x30bc4f382a30b9e 0x2bdc231848908fe) (w 0x1b7c3f780e11082 0x162443b817110f2 0x9440b387748143 0x1b7e12f80970596)) (q (w 0x2bdc12882a3185d 0x2a943ba8b6902ce 0x1fbc23a825f10f2 0x28443189c10dbe) (w 0x21dc0b8815910d6 0x28643c886d0b12 0xc8410d8aa51b29 0x2704151825f0d32))))))) (q (q (q (q (q (q (w 0x20443c3866b10c6 0x21ac43c867110da 0x384519466b82b2 0x19ac3f786df10c6) (w 0x1ddc49b815910d6 0x19c405089c70c16 0x162443b85d502e2 0x1ca443c85e910da)) (q (w 0x134c1b087748143 0x21140af8243135e 0x204407244d38142 0x2844228243135e) (w 0x2c74050caa509a6 0x5c44d78aa502be 0x1ccc33440e58486 0x1ca4436868d07ee))) (q (q (w 0x14c2269c0a10ada 0x1f0c34284b306ba 0x21b43cf84830d1a 0x1ab43d645898e52) (w 0x182c3c18711064a 0x17b4346856b0a12 0x21dc33f85d510d6 0xc943d6456b902e)) (q (w 0x1e0c0268711043a 0x14245fa860b0ab2 0x1f0c2b58a49090e 0x17b42b6879f0d1a) (w 0x21dc33f85d510d6 0x21142c48b7b102e 0xb3443182df0fde 0x39426982a3156e)))) (q (q (q (w 0x185a026c0a10c0a 0x21b4050c8170a06 0x19e4341887710f2 0x2f2409c40e58cfe) (w 0x14a4679833f0cb2 0x144c2778d5e843b 0x109c43483eb0c16 0x39402688710bd6)) (q (w 0x205c43b85d510d6 0x11143be42df82b2 0x357c422811d02fe 0x21dc02688710a26) (w 0x1c7a0bfc159102e 0x1de42608ad10faa 0x1742192c7770ea2 0x21bc08e84d3888a))) (q (q (w 0x17540bf8411064a 0x21ac3a887791246 0x24dc32882a3179a 0x17ac07282df0eee) (w 0x21dc307804d10e2 0x21ac5198159102e 0x28cc435417f82b2 0x12d2208c159064b)) (q (w 0x306c231810909a6 0x21dc3c387ef0baa 0x134e0ac886b102e 0x47451c81a710dd) (w 0x2b642228449089e 0x219443987cd1616 0x205c43b860f0baa 0xfac269864d02b2))))) (q (q (q (q (w 0x5fc2b385650822 0x1de43bb8923126e 0x134072887105be 0x16cc4be841082ff) (w 0x5fe394886d02fe 0x24ac0d3c82b0969 0x2b64222810902fe 0x1e1c3f787cd051a)) (q (w 0x1de43bb8923126e 0x21ac394886d05be 0x56440b88770baa 0x1da4422417f954a) (w 0x14c4585854d0a5e 0x1d1c50280ef0f5a 0x175434683f70d5a 0xfdc399886910ee))) (q (q (w 0x5644358817084e 0x5fc43c804d10e2 0x2c320bfcb7b0942 0x90c4088845135e) (w 0x100c1bc42df82fe 0x20441a38afb1816 0x1f0c1fe886b009a 0x21e2201c17f07fe)) (q (w 0x43c15183f709a6 0x1d940a087ad04b6 0x22ec43787cd022e 0x173c2e088111816) (w 0x1c4420183ff0f86 0x1d443bc89230f06 0x17ac3058777126e 0x13443882df0a26)))) (q (q (q (w 0xff440b88770baa 0x21ac51980e502fe 0x2dec552817f07fa 0x5fe5a28aa881cb) (w 0xb7e42d855f04a9 0x39443189970e61 0x1344388513108a 0xc8419382508807)) (q (w 0xb2c12f8097128a 0x218c08883f6864f 0x1046394886d01ca 0x28cc0d5852910dd) (w 0x182c20888790e96 0x175402688710bd6 0x394431830b10ee 0x78c394886d0806))) (q (q (w 0x19c41fb8878809b 0x218c026830b10ee 0x15cc29841ab81ca 0xb340d584ad0cd2) (w 0x21dc337867110f2 0x13407288630616 0x246c07289be8357 0x21e44d987c30356)) (q (w 0x218c18588770ce2 0x2dec026866f01ca 0x3963478b58809b 0x21da0d5c3f716f5) (w 0x1fbc14089250142 0x21840d581090e66 0x2865bd84a1009a 0x11d443b8b0b0f75)))))) (q (q (q (q (q (w 0x5644358817011e 0x218407781090fde 0x28443c804d16f6 0x118c0d341e390c6) (w 0x56449b886b04b2 0x286c17984450e16 0x21841558b7b0bde 0x28443c8679009a)) (q (w 0x1dd20d3cb0b0baa 0x1eb41f88a6100c2 0x69c07980fd0fde 0x1efa0d3c7cd16f6) (w 0xa065bd88170d26 0x78c14081a710ed 0x21fc3ba41a790c6 0x109c289886910e2))) (q (q (w 0x13443085ef0c16 0x78e2ea884516f6 0xaac5bd83eb09a5 0xc9433c804d10c2) (w 0x1de43bb8923126e 0x21ac40b887703c6 0x21e433c81a702b2 0x78a050c8630142)) (q (w 0x1e6443489cb19f6 0x21ac4958a97084e 0x1344308159075a 0x21dc33886990512) (w 0x27040d588790502 0x2dec25080a105d6 0x2861e38a0e809b 0x12f416c83e71725)))) (q (q (q (w 0xecc47441598cde 0x11644738b930ce2 0x566337815908b6 0x23a433883f511cd) (w 0x114c1ff843d1956 0x19bc41b88dd02b2 0x19bc54e8158834f 0xcdc04188de82b3)) (q (w 0x6ae22b8da714c6 0x237a0f1c29b0c79 0x78c2a2854f1b82 0x8a40d58b9307b2) (w 0x13ec441885111c2 0x7ac5ff84cf009a 0x23a447386190bc6 0x56446e86770cfa))) (q (q (w 0x5660d3866f1052 0x1a0c4738d0511b9 0x5660ac88990cfe 0x155432081bf0b2d) (w 0x6ae14987c8834f 0x15b4261851d09f9 0x1c0c55141eb8bfa 0x23e2140c25f0642)) (q (w 0xa6e229828988fa 0x1f22192c11102b1 0x101a1e3c74f0d66 0x220c1e38b67066e) (w 0x2cbc4c2850b0b82 0x15142ba88e104ee 0x24c428684fb16f2 0x19bc41485e314ea))))) (q (q (q (q (w 0x298c58b88df009a 0xc9446e867711d2 0x18dc5c788ae878f 0x15b45cd8aff05a6) (w 0xfc630c80e309f6 0x32bc0f186391b59 0x117c22b8b930c32 0x19dc47483c70bc6)) (q (w 0x20a4337832511ba 0x21446e0804c87ef 0x15142a788df07ee 0x238430c8caf03c6) (w 0x237433b88e907e2 0x178c414866f064a 0xf1c22f84571726 0xbf44cf82c687e3))) (q (q (w 0x56441485e307e2 0xc9446e867711d2 0x10cc22f8b92858f 0x220c411890307e3) (w 0x19dc47483c7058e 0x2b52163c32511ba 0x270a192c3eb0a46 0xb1c473867d05d6)) (q (w 0xfac662415982b2 0x12bc25681a6878f 0x15b41fc8ab51726 0x186441480e30f3e) (w 0x11544d286f4834f 0x8ea1fbc61908fa 0x100e114828512e6 0x104622a845d1725)))) (q (q (q (w 0x313c13883f71725 0x133c53a8987035a 0x20a42f1845b13d6 0x186434188dd0cde) (w 0x19fc473867911d2 0x27aa138c1591132 0x239c46e8271034a 0x19e433f868311d2)) (q (w 0x23ea138c1591132 0x9c457843f788fa 0xe7e1cf8a50887b 0x115623e84871725) (w 0x12ec22983db1725 0x164222ecb51096e 0xf6c41e83c91456 0x20e44188008895b))) (q (q (w 0x134e34989e4895f 0x13be23f848903ad 0xc163598305145d 0x2cda27dc0651199) (w 0x2322298c5e513d2 0x10c608455f813a 0x183c33989388ad7 0x141616685048b13)) (q (w 0x17462cd8ce30b25 0x79230bc2930c91 0x7742b3814d0d6a 0x12344bd41dd8576) (w 0xd541bb41e58bfe 0xb4010837886ab 0x18f64e98d088c6f 0x190611a86710d99))))))))) (q (q (q (q (q (q (q (q (w 0xf361a884810799 0x1902326c6711509 0x2382335c5d90526 0x105235ac5ed0bd6) (w 0xd4c2a046df8436 0x12ec21984bc8e07 0xf1c08882808e3f 0xe5c0048325065e)) (q (w 0x180416689b3189e 0xc9c24f43c78d32 0x150434c81111532 0xe5c004832f0662) (w 0x7c1284327878e 0x15bc6a945418042 0x97c18e47299496 0x1de4491862f04ee))) (q (q (w 0x1754617860b0546 0x1ca2398c60f0ce2 0xe32394c50918ea 0x20fc399c25f16d2) (w 0x118c1e187290e62 0x4444c984bb088a 0xfac34c830b0072 0xf1c19389970bda)) (q (w 0x2a7201cc699153a 0x44439943278d32 0xe41938b931052 0x20e421180088073) (w 0x2972193c607014e 0x2552193c3270486 0x28641cb879308f6 0xe4303832707fa)))) (q (q (q (w 0x156460f40398d32 0xb0c66a82c91732 0x44427a4327870a 0x2d4201cc6990072) (w 0x34921e3c6990222 0x1ca634c89b3189e 0x16cc2df8c210b19 0x1740fd80748b1b)) (q (w 0x1cbc020884f1a16 0x21404680b50062 0x1ed41e780f100be 0x1acc35d85ad097a) (w 0x1e74222844f0d8e 0x11d433882591276 0xb340d787f911b6 0x22a41518cd50596))) (q (q (w 0xc2c46c85d511aa 0x9dc3eb804d0bda 0x1a64412825f1516 0x163467f870e80bb) (w 0x34942c7858b07fe 0x2a2c56f82d9097a 0x86c5ac88250616 0x1d634c825f0642)) (q (w 0x14243f48c331155 0x272c1e483c30c16 0x18bc1ed878f0976 0x19c403a84450e2e) (w 0x2d6446d884f0c1e 0x2a2c13b805d0e52 0x17b41e3811104be 0x17544128699119a))))) (q (q (q (q (w 0x176185803911b2 0x2a845a8873d1a49 0xe434c805d0222 0x1d618782ec80bb) (w 0x233c41b813b0e5d 0x2eb446c408d80ba 0x16ec15182fd0f36 0x59c56382510b92)) (q (w 0x209467f872f1b2a 0x1fe423687d704be 0x59c0f840f1820e 0x17a467f872f01e2) (w 0x1ea441b40f184be 0x106433285c70b92 0x1a3c20f856d05da 0x209407888db059a))) (q (q (w 0x234026860504be 0x2872046c05d119e 0x181c1fe809f15e6 0x23642f184fb0a1a) (w 0xb2446d846d0f36 0x233c41282a3059a 0x3c63eb81070ff2 0x236434a8a231759)) (q (w 0x182c3bc89230c12 0x58c4d3870f0fd2 0x9442e485bb0e5e 0x97c4128cff04aa) (w 0x17643eb88d30bd6 0x181c41b41638cee 0xe4437d416382c6 0x18041fe809f09e6)))) (q (q (q (w 0x3c40b188db106e 0x13446985eb119e 0x236c300850481e3 0x1f5c46c860915be) (w 0x21a430587791246 0x236433e87e90baa 0x97c41280f1173a 0x234c2f5805d119e)) (q (w 0x18243eb4163811a 0x2a2c34781f191b6 0x182c3bc892302c6 0x19f43f485d510d2) (w 0x2e7446c88d30bd6 0x97c412808d01e2 0x7c20b1c05d119e 0x21a430587791246))) (q (q (w 0x236433e87e90baa 0x233c12f80f1173a 0x23446985eb00ba 0x1a3c19041f1904a) (w 0x8cc5cc81f1059a 0x3c412f882502c6 0x20da0b1c05d011a 0x1f5a0f8c9a709e6)) (q (w 0xb2c3fc846d0f36 0x27f446d81f10546 0x2e7446c886902c6 0x23446985eb01e2) (w 0x174467882504be 0x3c612e899a811b 0xc9a0b1c1b9046d 0xb341f184150a46)))))) (q (q (q (q (q (w 0x73c08680568373 0x2e6466a81b9027a 0xb240a78b9d0586 0x97c34a8cd50aae) (w 0x12741ec86a080af 0x53e03482c6827b 0x1e8202bc0570119 0x97429785d10096)) (q (w 0x33545cc855700ae 0xb241618695011a 0x19420b882880af 0x6e453c80568373) (w 0x19446e40578592 0x143421b8c50839f 0x2e642d985bd094e 0x97c6a4831b0c7a))) (q (q (w 0x3c634a805701e2 0x86c3c680ad1601 0x1a5412f8d490636 0x97c18d40ad8a46) (w 0x15c05680f083e3 0xfbc03740ad811a 0x166412d80dd004a 0x5945aa85cd03ea)) (q (w 0x148c3028b910ae2 0x2b410881f080df 0x3522056c0570d2a 0x1be108869500de) (w 0x214446f8b131845 0x182c3bc8749084a 0x17640a78b31039e 0x267421040dd9aa6)))) (q (q (q (w 0x59630380f1813e 0x4f412a843313f5 0x3745a28164827b 0x37653c806f1666) (w 0x1fc0bf809f0279 0x181c108869504be 0x10946d38b92827b 0x165c1ec83e306e6)) (q (w 0x237a0b2c1cf0b26 0x16ac4ea417f80ca 0x109447488510c9e 0x24dc0b2856302fe) (w 0x182c3c187770d66 0x4f40a781cf0462 0x354c06e854500fe 0x23402e806f1666))) (q (q (w 0x9dc02b86950bb2 0x1340568a790422 0x173412f8ace80df 0x27cc61085930b7e) (w 0x1bc29485e10a9e 0xa7402b8695011a 0x15e0568a790422 0x29e402b81571b55)) (q (w 0x15e0dc808d015a 0x1be35b87090581 0x232203fc9f119a5 0x3aa014c3610052) (w 0x16ac5ee408d8056 0x15e41ae86c8815b 0x6008800081bb 0x3342056c0ad0475))))) (q (q (q (q (w 0x26d411b413d867a 0xf24280414f825e 0x6e61f58ae882cb 0x7c62b685c5062d) (w 0x14020fac67519b1 0x15820fdc56f06ba 0xa1c64941cd839a 0x9ce491827284b7)) (q (w 0x152a160c5791899 0x1d840ca81f912e2 0xe8c1dd8701144a 0x2f7463d8651085a) (w 0x1e443ce8ad91696 0x17d43078675060a 0xa1c11482430602 0x2645a741958bba))) (q (q (w 0x65615581948587 0x652163cab315a5 0x31b442e41958c4a 0x70402c42d99092) (w 0x312a02cc08100f6 0x9e40a9407b8012 0x70619784068103 0xdea17ec2a9103d)) (q (w 0xd0439583590086 0x14246a9842510a2 0xc3e23d8cd08603 0x3342193cd670d81) (w 0x314c668435d891a 0x1fb420986ed075a 0x3454203436185d6 0xb96172836686e7)))) (q (q (q (w 0x124c32283c51451 0x2cbc19343bb8bfe 0x21442ff83fd0776 0x2034345861900ca) (w 0xe9c1ac8b5c864f 0xcf41fe84070e56 0x104e04e872a878f 0x354c3244415983a)) (q (w 0x10a4427867d06ae 0xf1c2f284150526 0x3344214884f009a 0x217c2ff885d091a) (w 0x1056640872a878f 0x213a20cc5ff07fa 0xf1c20c442d8852 0x1052193c85f064e))) (q (q (w 0x17fc1fe83270926 0x1094428432790be 0x354a193c327078f 0x105630587e90b62) (w 0x1caa193c3270f95 0x180404f86fb0722 0xc9c1e3884707fa 0x121c196432790be)) (q (w 0x12da20cc4bb097a 0xf6c1968cd108fa 0x444253cb510832 0x217c19388530d22) (w 0x2a74256849e864f 0x248c28481111532 0x2a5c15e8797185e 0x183c1b080cd08ea))))))) (q (q (q (q (q (q (w 0x214422086710baa 0x211c34c83270c8e 0x4f40de43618072 0x4744aa8d5308f6) (w 0xd8434c83fd065a 0x24f45b5885c827b 0x4f419382bd0c26 0x150c3f68039108e)) (q (w 0x4f61b0869907d6 0xcb409e830f12a9 0x2a8209ec3610d32 0x1a641b0813d0222) (w 0x4f41e38852827b 0xc3c641872a861f 0xdf4021872a861f 0xc3c1e1850907b2))) (q (q (w 0x18fc6d4804c861f 0x305402b85e3108e 0x964329885d0c1a 0xda42f4864705d6) (w 0xc9c09e88530cee 0x1ddc49b87830d66 0x211c02b8bfa86c3 0x191c2228361057a)) (q (w 0x4f4429846d06d2 0xe6c19d43c3864e 0x12a426684cb001e 0x1f2c0f180f50a8a) (w 0x18342d48c150bc6 0x964329846510ba 0xbac40688591096 0x11b41ec83b506d2)))) (q (q (q (w 0x24dc3bc87490bae 0x19b43c087430eee 0x4f44298677061e 0x307219dc3270bd2) (w 0xaf4423809f0c0e 0x215433683c30676 0x1094428835118fa 0x4f442986770bd2)) (q (w 0xb0a187c30f064e 0x1fb41e3833b86a2 0xc3e09e8853061e 0x10541cdc4131881) (w 0x16c442a85d70786 0x214c33b85e9088a 0x1caa1e1c327027a 0xd8415e8847172e))) (q (q (w 0x19dc2f4839b082a 0xc9c09e885308da 0x16c442a85d707fa 0x804044862a86c3) (w 0x354c49185e50682 0x248461787970a12 0x2aa43738847057a 0xd846b3885d1572)) (q (w 0xc3c32383fd0786 0x4f4429846d019a 0x4f442983c7064e 0x123c4c081c08113) (w 0x21441fe8c9b19a2 0x21742208d670bc6 0x4ec4234201901a 0x1e44359872b0356))))) (q (q (q (q (w 0x13408383270c12 0x1fb4100842510a2 0x4f4429830f0112 0x52c6a740898f96) (w 0x133c1ae413d8fd2 0x17fc406850303e6 0x12d41f5863483e7 0x8064298109065a)) (q (w 0x874395800110a9 0x213c07082d9009a 0x5dc15786b3084e 0xeb430588490f06) (w 0x217c6688671185e 0x804231848b08fe 0x17542f688591096 0x214c0848d0510ba))) (q (q (w 0x26c41ad8d528003 0xcf439580430fc2 0xd043f041778a12 0x8762918a888403) (w 0x1ddc37f8937124d 0xc3e2fa82ab0f06 0xd7642a8d530cd9 0x21742ea83010c15)) (q (w 0x31f41968d6710a6 0x202a180c35d0b62 0x182c2848a911812 0x110421285d510a6) (w 0xd741a0830110a2 0x176402643018bea 0xc043f4860b06c3 0xa439543018bea)))) (q (q (q (w 0x14246a780298986 0xff402685d90c16 0x180c01443c38c06 0xff428487e91a9e) (w 0x214464872a8053 0x1e0c11486ff0492 0x1fb41e182bd009a 0xff4121860312f2)) (q (w 0x19c418043c38bde 0xa4c11d89b50ef2 0x8a400987cb10be 0xff4422872b0bba) (w 0xc2c338885c8603 0xf9c26943c7864e 0x120c2818cd10827 0x19e442e885f1376))) (q (q (w 0x212220ac66f0cfe 0x21221e3c415078e 0x19fc3388415864e 0x1a41e3885088eb) (w 0x10521e3c47510ba 0xf1c42986830cee 0x10562ee86ae878f 0xe3e1c7848d14a9)) (q (w 0x27a223ac49519a1 0x1554594447f8bca 0x12b613b82d9093f 0x13445f80b11345) (w 0xa8c3c186b314d6 0x21442f68af10c16 0xf9c20c84b30906 0xf1c3e5873b108e)))))) (q (q (q (q (q (w 0x12b4392885f0d1a 0x1a544db441985d6 0x134e04e8c40895b 0x264a17ec08f05f9) (w 0x4441f586991a96 0x150e0f588e08a0b 0x24c15982b90dc1 0x1600286a90d7a)) (q (w 0x214446f825d1189 0x144428d851711c2 0x2d2049c3691052 0xe8c02f80851292) (w 0x248c3db82350c5e 0x1e743cb8c730d8e 0x335412c81af0396 0x228c5ac87fb0546))) (q (q (w 0x175445688e302b2 0x2a2c13b84630fb2 0x183c2dc882904be 0x1a6422e845511d2) (w 0xc2c4738111075a 0x23840be898880bf 0x99c3db8d5b006e 0x88c224844f0bca)) (q (w 0x18bc46f8bcd1732 0x248c0a789370642 0x1ddc2a282a30dae 0x19ac61787830ef2) (w 0x183c02f88510c16 0x115413b85b911d2 0x117454587d908c6 0x564088825f075a)))) (q (q (q (w 0x175434c88ad1052 0x174049830b11ce 0x24e46e805f809a 0xdca0acc5d912c5) (w 0x93a0bec3fd0bca 0x1d0430441cb8b46 0x2b2127c673089a 0x2b62ee89b51246)) (q (w 0x8a44a684c90699 0xa1c30785db0556 0xd3634c8b3884cf 0x354a1b9c4831409) (w 0x297222ec5091892 0xff45cb82430006 0xcc454340398072 0x26e441a83fd095e))) (q (q (w 0xd6404e841c8aab 0x20d42aa85b30382 0x7061fe89b908f6 0x10d444f830b1209) (w 0x14242b1866d061e 0x20041be83cd057a 0x1dc421f88c7004a 0x19bc04288f71112)) (q (w 0x299c1a889071666 0x256421183d70902 0xe42d883fd149e 0x26d40d587de804b) (w 0x42c536430f8df2 0x2cb415e889f1002 0x259a1e6c5ef125a 0x118c242880108ba))))) (q (q (q (q (w 0xc3c1e6808514d2 0xf8401c88890b62 0xcf40268c9b120a 0xe61fe897d0b66) (w 0xe601c8373120d 0x9601281c1144d 0x9419e81bd0072 0xd645e58c1c804b)) (q (w 0x6f614987c48073 0x70633889670c92 0xe1a187c0c30661 0x25f42d980390186) (w 0x941fe83e1067a 0x108c55e80088073 0x2ac53f437386b2 0x12bc187832f183a))) (q (q (w 0x94061803907fa 0xcbc04e83728157 0x30c05585b3080e 0x9601c802507fa) (w 0xe630584150ef1 0x30b2055c34f1785 0xe32187c699043e 0xdce2028379118e)) (q (w 0x299c1f58025106a 0xf361fe83510902 0xf34061835106e5 0xd461f580250902) (w 0x248c31782930099 0x183c338860b0ef2 0xa5c1bb8b3d0a12 0x17ac198832f0baa)))) (q (q (q (w 0x243c98c3d197e 0x11641f58351144e 0x94222845b08a6 0xfac123402587fa) (w 0x30bc2248478848f 0x28b214bca2d086a 0xa5e1468297089e 0xd4630586330ef1)) (q (w 0x366a1b9c5d50526 0x123433143cd9342 0x32521f0c5ff0c3e 0x10fe0128b29191a) (w 0x325463581871a29 0x114c59b445d87fa 0x120c4eb447988b2 0x35606a8a34895f))) (q (q (w 0x51e0a3808b0495 0x35611480d50495 0x120c18383a711f1 0x8ac6658154860f) (w 0x1acc3a28715132a 0x1e0c01a80330dae 0x14642ec866d0d36 0xa145e24033825e)) (q (w 0xa143ec41558452 0x2f741d1854a8aab 0x152e14385dd0c5e 0x270a2b8c68f184d) (w 0x263c53245798852 0x6fc2c9458b9226 0x1cc58941bf94be 0x20a43478bf680e7)))))))) (q (q (q (q (q (q (w 0x144c2a18a5a8b1b 0x1cc11e454390a2 0x1e0c14986b311ce 0x16342a1860b0c92) (w 0x1342ec82290fb2 0x4942f7824304e2 0x150c324407385a2 0x9dc12182710b1b)) (q (w 0x163e1688073009a 0x19244a485090325 0xbec0e2858f04e2 0x4940398277009a) (w 0xbee47480e500e7 0x16322c7c1ab0fb1 0xc8418e821104ee 0x1cc12182710d1e))) (q (q (w 0x1ce02682fb11d2 0x237a0c6c0850319 0x142428e860b079a 0x2d045c9827714ee) (w 0x107c5cd856d0922 0xb4c138868f1052 0xbee2f785d90eaa 0x238413885131921)) (q (w 0x394428804d05f6 0x239a18ec10705a6 0x237c18e86230b1e 0x182c3c186b318be) (w 0x17bc17d88e10a26 0x39442885d904e2 0xbee083804d05a6 0x180412f80750501)))) (q (q (q (w 0xb4c07282fb1106 0x1d63478829020e 0x20a417685231065 0x2c4c1b940e58126) (w 0xbb6138852f0a52 0xf3c27587590951 0x1bec260859b0282 0xa542b188df039a)) (q (w 0x187c21c8665023a 0x118c6be849b115e 0xb34049807504e2 0x2cbc07286b511c2) (w 0x1a3c61f86011052 0x187c36f8b9285f7 0x30fc17d8ad7111a 0x1134466804d05da))) (q (q (w 0xc3459788e70af2 0x17c049868f1052 0x3bc07286b50c02 0x18f202fc8990fb2) (w 0xb7a176c25f1b5a 0x142c42888df052a 0x238412f805f0a26 0xb3430080e505da)) (q (w 0x17e41488990d1e 0x39402f89fd0501 0x1a3c41482cd0c02 0xd4002405f9132) (w 0x239c5c387b70b4a 0xc7c31181f70446 0x21c46f864904ee 0x301c126814718be))))) (q (q (q (q (w 0x1e0c37f86d70d66 0x238c0a485130c16 0x1764138868f115a 0x15146ad40358452) (w 0x248c11c862d1626 0x9dc3c187790d66 0x29dc6578b9281cb 0x394305850916be)) (q (w 0x239c2da860d0c3e 0x15b40718317063e 0x20a401a88e11736 0x8a42ec82710d1e) (w 0x1c5446f403590a2 0x1acc60388e103d6 0x150c30587830dfe 0x214401a82a305a2))) (q (q (w 0x1cc2ec822904c6 0x1fec1388647009a 0xd6234888300ea 0xb440f58b131329) (w 0x18344c840739106 0x1cc071831711ce 0x1e0c3bc86b31246 0x9c434785d90c16)) (q (w 0x270c026856d08d2 0x1ce44c80350fb2 0x2654094812d0009 0x301c1268147010e) (w 0x182c3c186ff0d66 0x52402685d90452 0x22b4471807311c2 0x11a403a87fb04e2)))) (q (q (q (w 0x1ce44188511132 0xc5c53b861f1725 0xb4410885751416 0x150c28d88e110ea) (w 0x1cc284851314b6 0x1ce44c868f10a2 0x7240c9804b106d 0x149453b8d190ac2)) (q (w 0x20a42b6815b15fa 0x38e10f82630d1e 0x28d412680870009 0x35b426681410262) (w 0x3962ec85930a8a 0x5c072852f106d 0x1acc3a4875106da 0x1e0c3bc87770dfe))) (q (q (w 0x237c28584c10c16 0x9c434788ad11c6 0x87c13180750ff6 0x238402682290bb2) (w 0x5e44c89c301c6 0x22bc2f283411b49 0x19a465788371726 0x166453b8553024a)) (q (w 0x1a3c00b852b0b26 0x87c4e1811100ea 0x2b8c67040179132 0x20dc1a08dab0096) (w 0x20da03ac0e30a56 0x1d4408c81411b56 0x237c285860b0eee 0x238400b856300ea)))))) (q (q (q (q (w 0x1cc02685d901c6 0x220c23480351386 0x5e44c827100be 0x18b201ac5551131) (w 0xa4c447405f8b56 0x302c45b40738f9e 0x14a410040758352 0xe9c1ec807a81c7)) (q (w 0x1052072c3ff00ea 0x38a100c293089a 0xef403d40e381ca 0x14b44b6837b0752) (w 0xffc2e583410bca 0x38c03a81a91816 0x1f6410088e680eb 0x147c61d40e391ba))) (q (q (w 0xddc021833081cb 0x278c44c421186fe 0x278c4a942238fb2 0x49c11184250fb6) (w 0x2c40c8818f03ee 0x3b417282a301de 0xbf2076c171019a 0x1ff4442867f01fa)) (q (w 0x222c3ed87b91136 0x1c34489422391ba 0x1f6407180350ff6 0x2e0c2128915122e) (w 0x1dc6d580ed0446 0xfac0268369098e 0x115c21b843307de 0x8441ec83a70012)))) (q (w 0xac03a811d0352 0xd6435a8027005a 0x10c072852906f6 0x144c62b40358682) (w 0x109442888e101c6 0x3bc6b50bb2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,62265878532291690706427944),(1,1573027),(2,17614015394803177156301048845757890564),(4,119860593524871),(5,1097756),(6,2576153253188748146221171624812585),(9,1148541614467727495),(11,140202094542912),(13,130868802688602808906743815),(18,15101255881),(20,7933000771687414571048),(25,174244180126643822626617436624411148230673),(26,125907571646599),(28,316950433342874383668893679669),(31,8523301086194899755143),(38,52),(41,47189744013587044282383003897085272081),(43,1144053406526529608),(44,7674764356957819224200),(46,123708011634760),(47,114852675792886373586272307),(50,2072663),(51,123708950962311),(52,16979599447),(55,262462633466165444101101944862),(56,1004398385019617423),(57,1135007165749575733),(58,15369658569),(59,623991301299564707436408086581),(60,17047003262),(61,119860929085644),(63,4564086920332895758612042070876214),(64,17614339910880350967769306588158156806),(65,3800484180133484576809),(68,110513871978536),(70,67102725648525156399825031),(72,9445872513900345131069),(73,963876435411075158),(80,126457260597391),(81,999917328669073543),(85,487338517581237759051095552266591724183558),(86,126035239624317292520112181),(89,67),(94,1753254225954763819422961832527388271059811970501207703556),(95,1144037465621373086),(97,1335399),(98,38689463569300470649593885),(99,64987363763653682459099231),(106,93696104699462275607814171),(107,1148541614803255489),(108,1157525168114368566),(110,1153061707843297487),(112,8523301086194899591233),(114,8523427196882553733255),(116,2718159837322666711192601169928233),(120,9076766473647195349154),(123,8264852992934283845665),(124,86871083065377),(127,96718788498638894392385553),(129,711647912471830561),(138,140202833838287),(139,1612345298226036774),(140,1612349146651205670),(141,1148557008704037033),(142,125908847050953),(145,12886237286),(146,140200686117036),(149,2535603289261842429467073706270749),(153,15385071003414905135145),(154,421971238626495623837783361260723659489286),(156,11544101029),(157,968380035038969991),(158,968387732761280617),(159,15302230181),(163,93696104699460626541699079),(165,127008962699471),(167,1878056573977665577),(168,262460819745340580137078677510),(169,262474118076930293647676858374),(170,2596440602764017376740107142537238),(172,38387231988294922868613149),(173,9408879935012828684450),(177,1387168612640792621),(178,8560329704324594188454),(180,819750800968704134),(181,1035927981531660455),(182,1035923583082487942),(183,1035927981531652230),(186,11363464594523072831497),(187,8117490740868007403560),(189,93696104915636158239940630),(190,1031445275578392782),(191,139103523487844),(192,1035941177416278183),(194,139103053660256),(195,1108009218089869462),(198,93697322508866050958221362),(202,38388006918185803495940137),(203,1139536613229469865),(204,307041168638461097597651427356),(207,8449613206687204286623),(208,316948317205951512382005288977),(209,906280312266801808104976138310),(210,12886450351),(211,633902378470208089878615564374),(212,15369576611),(213,1387177408398270493),(214,102266259734690),(218,7708107969703015867665382482886701),(219,139103590686889),(220,77379812758006898846072968),(222,711637464695349278),(223,5192928284428498133166724539195554),(224,47757255910779708961644597),(225,17046683745),(227,255046176163273525740431646761),(229,13208422760010325221414),(230,1135037413527748797),(231,139103255052384),(235,1026940575633997924),(236,933445177628094913627862581301),(238,70622985924103765355284612605228236847),(240,886396201694690895436865437737),(241,5192923331761572830935764128243874),(242,140202431144086),(243,631425288912419899384035377314),(245,9408879935012090527912),(247,13540410107939457957927),(248,1153061707843395774),(249,9408979009258304897064),(250,7748672788608087753610719203393583),(253,1044962121573064870),(256,15385161086952056201245),(260,32038895664264827462058000),(264,1044949476249731234),(265,1153060607593316540),(270,1148544913673625776),(274,1044949476249731207),(278,316947711304182160368421216288),(280,1144031963700273247),(282,1711437685778645052),(283,169328817643556),(287,9482495749231247278216),(288,1153060608197492924),(290,1396149973036613654),(291,1013428127148810399),(294,11437512780696078565398),(295,314474552489441279634735104029),(296,855785096552431766),(300,115457138711705835902058558),(301,1387177409069375541),(307,2596462903820198434967013441314848),(308,1040449725517078711),(309,130870721258093759498174490),(312,14362353750),(313,126035239624317294332092469),(314,5192915886892151724599710162632858),(317,96718788498638895130607647),(324,1148541614803345601),(325,38388006850631808615440413),(330,12282159190),(331,1416267478904535608512830372912762623734562845),(332,96718788507646094452588591),(333,140202833830081),(352,9445881510652964102334),(353,118211393142943),(354,869299742987010207),(355,74357498236005668173193351),(359,869295893823799432),(362,127007083225174),(364,1135012670488420392),(365,316951037731767506915908034592),(368,129757943210147),(369,14094456456996113440862),(375,7646760605861822893731833157378080),(378,7221102354620742551817084098486313),(380,38388006927187504051511318),(382,2596457949943756864198574967357471),(383,38387195256937462955900969),(384,69521536631040634094280744),(386,71947061712476749553207377256276992041),(387,1148541614467686593),(388,15034024023),(389,16980385985),(391,1062973220608024745),(393,38388006751547119590703133),(394,2596462901704984088034176638836777),(396,1143983578947231797),(402,9408879932814342496418),(403,106114147401768),(404,1148557009711014095),(405,93394205601230858849075253),(406,1013431426019033128),(407,13221773446),(408,13355991174),(409,14161297542),(410,1859718),(413,118211393167519),(418,125358017413317),(420,1108005919286091926),(421,1108009217821139103),(422,123709823779009),(423,12027664488512367419398),(424,2596457949944826951015577023848484),(426,8560226112736668975239),(430,113647513572962131424231464),(432,117),(433,9408879935014238273736),(434,1035941177416278150),(435,1035945575865442438),(438,1387164214124494853),(439,609138438975003871660595593416),(440,74357535124984168784773257),(441,316950433342820333873678024733),(442,4686036001856560750623),(448,2576175536713955090868480648921148),(449,15053020595190753755202),(451,13758644358),(453,89767428043307229095829545),(454,13892862086),(455,9408947489558740263112),(456,1108003719927357575),(457,14698168454),(458,11363649248705133223965),(459,119860593524899),(461,1040449724912828456),(463,114852675792889672658165829),(469,9408884439714115485872),(470,123708817023136),(472,8560329707622524969126),(473,1153061707440578720),(475,2150170653798176453410861072367660),(476,118210789040263),(477,9445881522746920943823),(480,1139537162985283689),(481,4685793756448356547646436279771176),(483,11275345960),(489,9298059812248247607377),(490,262470492148165809933201719312),(495,569514685130579030131716055190),(496,1153061708313092311),(502,123709756670111),(504,9335056925524334592086),(506,140754468692168),(507,1153061709319774427),(508,1148557008704381135),(509,1837518131762454546),(513,287221736446420953760455196701),(520,9335065932723589333078),(521,139103322226893),(523,118210453495971),(524,37389000019169757564455604298321231903),(526,122060220711062),(527,1148544913472233662),(529,1013428127551529110),(534,109962437861416),(535,115457138711697588155244575),(536,125358352957637),(538,572025879535616062),(541,13422870615),(542,4340727844093414899406471864746016),(543,139103322169532),(544,92367298945064),(545,1040442025713926278),(547,1010196854899879905402200621122),(552,262472305979671133941301526556),(554,9408852910117939150934),(558,9335160512714548895894),(562,115457138711701986202050622),(563,17047142519),(564,14362787959),(565,115457138711704185628008527),(570,67405658192317795200655400),(572,1013431426019229760),(575,1040457422635385037),(588,96718788507646093580116000),(591,139103322087612),(593,11437373174605322534943),(595,9445881507350603628584),(598,139102986444973),(599,9445881507353758130336),(600,1693423836555182133),(610,15436906723),(615,17114833101),(617,127008023060615),(618,633901471222337462358005645484),(622,123156577312808),(625,1071984270166614182),(631,8412728730136951906404),(632,11806492703663698731025),(633,1035946125218472070),(634,1153045213423935648),(635,106115154305160),(636,7932955736241568268423),(637,139102583849032),(638,609138438975003871658447847592),(640,1071984270166769830),(641,140204712845519),(642,1013420430366089352),(643,74357719596932903822712958),(646,9335151500565344010402),(664,8523427206229074116672),(665,108203214755541699262930991),(670,1139534415548457120),(671,1044958822098583748),(672,855785096552194183),(677,7708216908426472981120777512722476),(678,9408974512256620175567),(682,963817603619856437),(685,9445746393866707402911),(686,9335097462319832662184),(687,127008023134343),(688,1135037413527748780),(692,127007083225214),(693,905324690909945991),(696,9408708776786176442543),(699,7181353014),(701,70126220901794977823129734),(702,1144045712428351662),(703,9335178535360335151292),(705,905332389907341448),(706,9408947491206262562978),(708,2576175540341175298608779342889020),(709,2596440602763943589763812707000349),(711,11364158188450589630517),(714,4219176990841382892281190762905632),(718,968380035106070664),(720,1040453574143000735),(722,11363757328498919055401),(726,140752589652113),(731,1153060608063275196),(732,17047404663),(772,14020097521897922011165),(776,968375087236456583),(777,139103322087625),(779,4722929490001362591773),(789,1711437685778645084),(792,42540427933790799723709891247849513001),(794,109962437779496),(795,936859236566360199),(800,38388006990271438637563964),(804,576517930935050293),(805,109964048392256),(806,38388006990271438637563996),(810,14093889002892771967038),(811,124826313813702166018711574),(812,76775349870719781553152165),(822,1693423836555182181),(832,14352044306644888551455),(834,135254830145734),(836,70126110122241998183514248),(843,127008492937366),(846,968378385838825638),(847,9408879921819226218658),(848,9445795937860856701104),(849,1787965337157812228),(850,1035953271506542656),(851,1751958533056086060),(853,1842008532686258180),(854,140752589668497),(856,3514653),(857,3547445),(858,15436791927),(859,1769972931565568044),(860,1008926177124515936),(863,1026930679089012800),(865,3547421),(867,3547423),(870,1715941834692132968),(871,14020390257524848148587),(872,1040445876622377156),(873,21270224056100978138143382098443239432),(874,3481897),(875,3547433),(876,124826092160020613624643610),(877,1032478867289171909012273487901),(878,1783483730447679532),(879,9445777913566272692397),(880,1819512527466643500),(881,1842030525603495980),(882,860288146155643045),(886,1153045214363123871),(887,3121461),(890,9445881522749001416894),(891,6247591280041382783878643505922101),(893,1148524020133838998),(895,3547447),(896,14942340130748496445506),(897,1040455222873891012),(898,316948317205951512382475075613),(899,1148524020133937302),(904,3547457),(905,3187015),(906,1387164214124494889),(908,113945981437170503245029414),(909,3318087),(910,8560329705974398378119),(911,1153045214363517088),(912,1144040762612105321),(913,9408979002109734609058),(914,38387674885799676314124319),(915,123709488029855),(917,11275386920),(918,15301918820),(919,13422870600),(923,12885999680),(924,15033483351),(925,316947712743041708916648173597),(926,1153045214363574432),(927,16912531580),(929,3514721),(930,89464348029142593159110694),(932,3416421),(934,3481957),(936,3383655),(939,3481959),(943,238048294379556),(945,4575283464424686755886),(946,96718788498638893922623505),(947,17046749310),(949,14362394710),(950,124826092412252981700476978),(951,12214911030),(952,15436136550),(953,15033483360),(957,1013430326641557663),(962,9664774160),(963,14093884498192089227295),(965,9408947493956987871391),(969,123709890871459),(970,9408839394919600980130),(973,314474553264218049226603929629),(975,140203236532443),(977,828750302433910919),(979,4722888959257204826150),(984,1040453574143000726),(985,126459138875433),(995,13134545706772720951337),(996,169328817659957),(1001,869296994543542434),(1009,1387144422915153961),(1012,126457260343401),(1013,4564094347063854228714687981609013),(1018,8523251547150365376678),(1019,10604298270),(1026,115457138711701986000461855),(1031,77078356151936474907369655),(1033,968375087236645000),(1034,123709488152735),(1037,609136020754357694537387278470),(1038,316948317648849017134846967840),(1040,35062058795060036347797535),(1043,1139548160517578940),(1047,238047958835236),(1051,14362935393),(1053,138551351058559),(1057,139651399532641),(1062,126037785180420023637155881),(1075,122060220457095),(1086,9076622340864584368191),(1087,127008694149255),(1093,9297771570875368996936),(1097,96718788228421267818274845),(1098,138542827675701),(1109,125357748199465),(1113,51177630859696522518938014279056826374),(1114,9408884439714182652111),(1116,589329584920792349826102902918),(1118,1153060608197492905),(1120,126034796825896133218549796),(1121,59488916131983744046680402108340305926),(1123,122060220211335),(1124,1040449725516660871),(1125,1153045214564843713),(1131,11363757363134139375652),(1138,8707908163813708087502),(1144,88517128732700),(1157,1157565308946088000),(1159,1387137825308483613),(1161,96718788228420168440864797),(1163,123159665098806),(1164,115457138711705834291126303),(1166,933442456770242035414397665302),(1167,3383607),(1168,14093884498192760234015),(1169,3416445),(1172,7748648030109607269857580032450582),(1174,11437512784544503603222),(1175,11437373172956055117855),(1176,1153061709319864540),(1177,1148539965200285846),(1178,17114521759),(1179,3383679),(1182,1153045214564819145),(1183,119859049816219),(1184,1148557009039884481),(1185,1153060609405583580),(1186,1013411081899655304),(1187,108203214782563847118823494),(1189,9408979022452780179644),(1191,864759852227338293),(1192,106113677393950),(1193,55616122338037385077784606),(1194,1153045214564942025),(1195,9408708759741464232078),(1197,127008022913159),(1198,14093884496543291547710),(1199,77380661335267430309839007),(1200,64987179143083960426365063),(1202,279253417023815716),(1204,9335151505515361149124),(1205,139102583783488),(1207,101709120978984),(1210,19647332235247981995261984),(1211,1040449725517078678),(1212,1108009217821393055),(1214,1099002018231066825),(1215,9445881522748867313852),(1216,999917328266420359),(1217,124826313813717561127739447),(1220,314470321470415540720478142508),(1221,1035953273654026336),(1222,140202431144134),(1225,1153045214430568608),(1226,169328482099236),(1228,96718788228420167501340689),(1230,118210990497954),(1232,3088693),(1235,104465886945415),(1236,8560329705973257527465),(1237,138003139313814),(1238,11806776492018310324256),(1240,1044947826982305928),(1242,3416373),(1245,1153060607929049303),(1246,1148522920622260386),(1249,963858837386477632),(1250,8560158546095726952584),(1252,127007486189734),(1253,3449209),(1254,3088705),(1255,2576128491667288936085707345477676),(1256,4686035992508094652447),(1260,1139536612759576738),(1261,7932955736241568268447),(1262,13208332683068297371689),(1263,950360688727212182),(1264,1044948926493933704),(1270,140202833739935),(1271,9371806280889343991966),(1274,1144045712428294318),(1275,77380550686333686760734917),(1276,9445746390018014355616),(1279,16980295843),(1280,279253417023799318),(1281,14429642782),(1282,1148541614937571529),(1283,1144029764140458103),(1284,7416460413525734768776),(1285,1040445326731427912),(1286,316951036920110767672687640608),(1288,2596457951153752716569418014277668),(1289,122060220711095),(1290,124809670926537),(1291,11437553318590417354790),(1294,14899929271),(1295,127557107785864),(1296,316950433490362739825284775965),(1302,4686036001856426614844),(1303,11363716799950899028004),(1304,4612154428526453579805),(1306,11437512784544503603238),(1307,11437553318590417379366),(1309,106113677393948),(1310,1135033563357347945),(1311,9003056068993060806852),(1312,1035953269224841246),(1313,14093889002891697963059),(1314,316947711304182160368286973984),(1315,77380034150470326601253037),(1316,1153052362061512877),(1317,77380550686333686760734924),(1318,8781663611061588770958),(1319,140202162643145),(1321,9445804950009323200717),(1323,1135033565236396137),(1324,14429904991),(1325,1026938374059794518),(1326,118208372719670),(1327,9445881522749001547966),(1329,140204712960220),(1330,93696104744499372399837215),(1332,135254830145686),(1335,8302025743298712887456),(1336,38689980181744264115822628),(1337,1148541615004549255),(1338,1153061709319733421),(1339,1153052362061488304),(1341,1153061709118496958),(1342,4685909879623765975069),(1344,1144019871287582878),(1345,107901352330105554903859260),(1350,9076694401758298259591),(1351,15302271141),(1352,1044958822098567304),(1353,11437553330685045284895),(1354,1035937877672665142),(1356,123709957939393),(1357,8486484173537817460935),(1359,9445746393866908729503),(1360,1153045214095073440),(1363,1035953270835454006),(1364,122060220809399),(1365,968382234062241943),(1366,126457259827241),(1367,9445881505702342918306),(1368,140203236565158),(1370,1153061709118496990),(1371,140200551833772),(1372,9371954918371362455710),(1373,1144052856703164542),(1376,77379738971042148947386528),(1377,1040457422433992870),(1378,422001315452576172962174286968881255194646),(1380,140203236565127),(1381,314474553190408551085539557407),(1382,9445881521099733713007),(1384,108203214782563847118823462),(1389,9445881522749001294014),(1390,1040455222471213192),(1391,16912982191),(1392,9445881518900173586611),(1394,115457138711705835902189630),(1395,1040455222470705287),(1397,262463237744553761983627837444),(1398,38689980181744264451383349),(1399,77075810226508334890238102),(1400,316948317648849017134981283872),(1402,126457259827228),(1404,32947139744644019507281964),(1407,1148555359436914881),(1408,8560194574342520234120),(1409,1144039663100477545),(1410,1026930676807311390),(1411,1026930678417924150),(1412,77380661429848523801231567),(1415,16913301621),(1416,1153045214430683343),(1418,7379517371482253041727),(1420,115457138711704186097508407),(1421,1135032463845720169),(1423,881482829618542753614930550825),(1424,108202919607636518030991401),(1425,14130782456952109105184),(1426,96718788228421267012952081),(1427,123159731953760),(1428,139104060448956),(1429,1148557007630377119),(1430,11437553318590417379350),(1431,9408979023550479835298),(1432,139103657705574),(1433,17047535735),(1434,139102315454665),(1435,981897982156210240),(1437,115461677007078480159449150),(1439,1143983582973763637),(1441,123157584470112),(1442,968389931314954423),(1443,968383328137314332),(1444,631425893818038048723517841570),(1445,14020660473501886275644),(1446,9076766473647195152519),(1448,140752589529248),(1449,115457138711704186634248239),(1451,1108007568553558150),(1453,138551887888471),(1455,9408884439712974512304),(1456,792320315454780923693266034717),(1457,9298163434072474353694),(1458,138552894742652),(1460,905324692453458055),(1462,1720444882952659003),(1463,138551887888481),(1464,316947712743041706166929580049),(1465,4722897967006215872580),(1466,107602773289988398068310052),(1467,140202833682591),(1468,1148557009576755388),(1470,13221798022),(1471,129757876101284),(1474,945824880326280696910983061566),(1481,981902380337037398),(1483,968389382095954055),(1484,106115355779234),(1485,1148544911525945506),(1487,9076870068535266394247),(1488,8560329682331811217570),(1489,1040449725382860936),(1491,1153045214564942029),(1493,9372080983420290474079),(1495,1035947774888738918),(1496,633902378211985201893505482950),(1497,2941239),(1499,8228216240753963761694),(1501,8228216242957416915008),(1503,9076766459352336187558),(1505,108202698242201285109932073),(1508,123708548612265),(1510,115457138711705835902189662),(1512,2596457949944826951000733750911005),(1513,9445881521099733713071),(1516,130307430351045),(1518,114852675792889672121196597),(1519,13355991191),(1520,93696437024583479422476329),(1522,1153045213558153375),(1523,1108007568822427783),(1524,1035950524204638342),(1526,139103724937380),(1529,1153060609606852828),(1538,106113676853276),(1539,11437445230550093045801),(1541,116011966939273),(1543,74357424376962982666748038),(1550,135254360244374),(1553,107598678076772488547999780),(1554,134155184300228),(1559,572025879132880958),(1560,1153045214564786336),(1566,1135026966690889852),(1567,9445881511201511907504),(1568,127008023060630),(1569,2576128490155799620174094575067180),(1570,1108012517094449353),(1571,2150098845719558045365482201071620),(1575,1153061707440578750),(1579,1873567821650100328),(1580,1013406682913554568),(1581,11806488200064943972400),(1582,2941237),(1583,1387164214258737193),(1586,1950114167680049193),(1587,574474002033395896488501248134),(1589,1108003719927685270),(1592,519972726879294638992658886025393591558188),(1595,107598678058758090038738980),(1599,123708548628649),(1600,1108007568553951367),(1601,122060220784775),(1602,96718788372538105295929375),(1603,109963377303606),(1606,139104127353029),(1607,123709488226439),(1608,851250705296973877),(1609,1387177408733831221),(1610,139103322169540),(1611,11363716802699543855133),(1612,1044941227764793479),(1613,139102650998985),(1615,1013411083510341768),(1617,138003609215111),(1620,123705863176220),(1623,1153061706366836926),(1624,1049465172316979241),(1625,1044949476249747625),(1626,96718788372538105765789725),(1629,140202833797270),(1631,119860593524764),(1635,9445746381771073061040),(1636,11363649248705133297709),(1638,1144040764491153513),(1640,981897982156013608),(1642,869299743725289634),(1643,11806488200064943783967),(1646,6789194548878142374023),(1657,125907840344228),(1660,9076694401758298259618),(1663,109963444936776),(1666,16980385952),(1669,51177630859696522518938014278855401478),(1670,71946818293835833033059999595735785478),(1672,9408979018605227597986),(1674,125908712800453),(1677,1026943871617933408),(1680,752191851641364533),(1682,981897982156275784),(1688,57728606233573243255816224),(1689,2596462901099709350333240670855200),(1699,2231322579062277784231813463719958),(1703,125357748715625),(1705,126459139391593),(1706,1035951070872674400),(1708,1022421581367271574),(1714,126459139653737),(1715,1139532215585407016),(1716,9445602264933595472032),(1720,139103053660188),(1722,1099008615971963085),(1723,1387172460931538997),(1725,96725429340016229048754208),(1729,1387144423049437213),(1732,1008859097451700277),(1739,9335079445721226248392),(1741,11363649245956488470569),(1742,1400675013140848681),(1747,16980336836),(1754,1144019320927789214),(1758,864791188107345973),(1759,1950114167545806889),(1760,3984960646211910934569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506578 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de03b842504e1 0x23c375891f0499 0x22143fe81490f92 0x23d444d86fb12ae) (w 0xa4c01c86710cfe 0x355444588ed0fb6 0xd403b88dd10a6 0xac01680270d6a)) (q (w 0xdec21b845706b2 0x131c021800901ca 0x4741d3844506d2 0x14a410883d907d6) (w 0x1d402685d90352 0x12c2ae402b8682 0xe4c19a837b08c2 0xe9c1f5802b0662))) (q (q (w 0x1d408e85290422 0x73a015c3410352 0x20ec55d402d88b6 0x241ec8354806b) (w 0x1d41f1822480eb 0x23cc33888f480eb 0x19dc33e891080ef 0xffc03d407780ee)) (q (w 0x38e3478bd280f7 0x1fa2072c9bd0cc9 0x3342076cd530056 0x334208ecaa116a2) (w 0x1fa46a7813d08fe 0x6a60548cba827b 0x84642f868d094e 0x44434c847b0239)))) (q (q (q (w 0xac44238849143a 0x4761e38c2f1232 0xc2c07781591091 0xc02111c04d1a0a) (w 0x118c55488470786 0x24dc111885d023a 0x8442f4860b0eee 0xff401283c70f96)) (q (w 0x9944a2411d86c2 0x1cac56088c70d32 0x121404c88150c06 0x1fb4084872712f2) (w 0x4761fe8025023a 0x4f4301809f030d 0x9408e87e90052 0xec03180588053))) (q (q (w 0xe14406838d021e 0x1a34627405987ba 0x113c2248c4280c7 0xa8c031885f145a) (w 0x3f407f82f30406 0xf1c42c884905b2 0x3fe3e583b51096 0x476014863510a1)) (q (w 0x19407f813d8112 0xf1c30587830e22 0x21442f684410baa 0x16602c87ab0052) (w 0xa2c15881f70b29 0x4243f640ff8bda 0x84622080ef01fe 0x12243f680f301fd))))) (q (q (q (q (w 0x212416c8211096a 0xf6c08a885f027a 0xa442880650882 0x3840b441158f96) (w 0x2b2c52687ed00d6 0x27dc010885f0956 0x272442482d90a9a 0xac1a9870315ba)) (q (w 0x11042ea80650112 0x1114284802910a2 0x3b42b783db022a 0xa4428863500b2) (w 0x18d41f580fe80b3 0xa4428844101e6 0xfb43f6406b8f96 0x214403282d900d6))) (q (q (w 0x3fe09e88490052 0x3fc66881770001 0x1fb402c832d0942 0x214403282d900d6) (w 0xfac09e88490052 0x601488510c6a 0x1fb466881770831 0x474502848b08fa)) (q (w 0x217c34684a701de 0x175409e88490002 0xcb401488510882 0xa626e800180b2) (w 0x442983c70401 0x213c62080ec80b3 0x182c4238429013e 0x16438687791226)))) (q (q (q (w 0x18bc2d189350fda 0x442983c7089a 0x217c2ea802910a2 0x1f2c1938849050e) (w 0x1ae247847480b3 0x1f2a07fc46d1009 0x442980590c12 0x9a442b4059809a)) (q (w 0x4562f785eb108e 0xac08a839b06b9 0x214c1e38429109e 0xa442883fd0002) (w 0x16602c878f1396 0x21440f985031acd 0x45602c885d0052 0x39a08ec5d9192d))) (q (q (w 0x12740138107058a 0x274640842118d6 0x42168852827b 0x214c53e804c82ef) (w 0x5dc04488490002 0x608a885f0f96 0x1fb403589810e55 0x21740bb8b350002)) (q (w 0xa442883fd00b2 0x1e1c1588b228003 0x6600c81508053 0xe0a02cc1b1145d) (w 0x24b2035c47108ee 0x5a044ca35002a 0x98c000411585d6 0x5de0848d0482a3)))))) (q (q (q (q (q (w 0x134213855512d5 0x9c432441b18616 0x6c446f8517009a 0x167c4c141b1884e) (w 0xefc35041f38e16 0x19fc2ea8bd08403 0x88e15581d88423 0x18ba112c2631389)) (q (w 0x2d82131c4450526 0xd8439242818cf6 0xa2c0bb87fa8517 0x23a413b88cd0a36) (w 0x3bc53182410056 0x2e4a120c69308b6 0xfdc5bc84cf0e46 0x1a4c2f1845b1052))) (q (q (w 0x115450288cc8517 0x116c53184cf0362 0x54c664804c85b3 0x290c32a801503be) (w 0x24dc32b89b516da 0x1c2c38685190a16 0x9dc179843d141a 0x2264155827111c6)) (q (w 0x5646f85d70616 0x2e4c5b98c451661 0x15142de861b066e 0x2ca42db863f0426) (w 0x25540778463002a 0x6c446689930c26 0x178c22d827111be 0xb6447484690d26)))) (q (q (q (w 0x90468240159106 0x116c00a88bd0002 0x5618588990d26 0x22640db82410001) (w 0x264a0a9cd050616 0xf1463f41b7821e 0x14bc1ed86930b22 0x132c19b8bc88427)) (q (w 0x1d2410985450bae 0x54c46f866d0ef2 0x285c441421384e2 0x140447489a90282) (w 0x2cc41fc83530ade 0x84c2d784bf0982 0x19b43c186ff0a5e 0xc2c44c815311be))) (q (q (w 0xd9c659421384e2 0x2b6c08d89a70a5e 0x23a444180010c02 0x335c48989990546) (w 0x1a4c13882851126 0x1edc07787d907d6 0x46e08487fb021e 0x2cc435a850b0cd9)) (q (w 0x1c3408d804c8483 0xa2c2dc42d99a0a 0x233428b80150c16 0x175c138877905b2) (w 0x1f6216cc15311be 0x1fec07788e902b2 0x5dc682828b009a 0x6c444188df0a2e))))) (q (q (q (q (w 0x46a0d8c8cd02a6 0x90402687830e22 0x9c4208853d034e 0x6c40a988df0d26) (w 0x2dc410980008237 0x2cc444187b70a16 0xfe42f386010d5a 0x1fec08d8329090e)) (q (w 0x175c349827113da 0x6c41f5815311be 0x69e1428d328237 0xb44aa804d08c6) (w 0x2f943fd82b101e6 0x175c34984a104e2 0x6c43ec815311be 0x52016c11b11d2))) (q (q (w 0x151426881271742 0xcdc2d485630b22 0x2cc45e4895d0caa 0x14242858a5b126e) (w 0x20a466b87250e16 0x54c46f85d704e2 0x118c07782d90e92 0xac41f586930966)) (q (w 0x6c429e81090ff6 0x13208dc11b11d2 0x1f64208811b050a 0x5c474402d805a) (w 0x64e0c980008237 0x1f9a0d8c21f0001 0x84e3e287cf06ea 0xa2e4558ac31559)))) (q (q (q (w 0x248416cc4290ff1 0xb96061883485bf 0x110a176c4291101 0x2ecc5e142fb85aa) (w 0xc3649087f88603 0x3372086c10d0f45 0x15a4172420b8416 0xc7601588ce862f)) (q (w 0x218fc1070ad5 0xac44040418082 0x71c4754327910e 0x2e5c42141c7910a) (w 0x2212194c89111ea 0xd064ce832d85da 0x17fc1c88c1d0df6 0xd561728a5d013a))) (q (q (w 0x27d41aec5530b2d 0x94466a82c90606 0x444172832d047e 0xfcc2038345016a) (w 0x31ac05f899d1572 0xd546408391183a 0x27405a8111021a 0x8fe2ce82e514ba)) (q (w 0x243c1d087630065 0x82c00087c70266 0x2cc0cd81d1027e 0x1d2019c749009a) (w 0x14342978457080a 0x1c44b0816b03a3 0x1824402888f0066 0x1ddc3598923126e))))))) (q (q (q (q (q (q (w 0x10242bb87830ef2 0xda419387cf1112 0x267420e802b154e 0x13433b846d05da) (w 0x16743f8810d0f5e 0x27405a8111110a 0x82a0b5c2e514ba 0x7440cdc19b027e)) (q (w 0x2a9c0b5860a8417 0x176433b82ed0056 0x8fc2f38607110a 0x2d408883550652) (w 0x1341728a5d013a 0x1dbc20b8a5c82d7 0x307467c8340847f 0x5ac08885b30b76))) (q (q (w 0x1c04e855f016a 0x704421416b847e 0x10a43eb42c996de 0x19f432482930653) (w 0xfea1a0c04d16de 0x3243b686ab0176 0xce43148627010e 0xa8c63b84cd1402)) (q (w 0x158c0c48665024e 0x19bc0008947043e 0x71c3a8874d0d62 0x1bac37886f30c92) (w 0x6ac14984c111ea 0x254451d88eb0382 0xd0447988ed119e 0x90c05985ef1aca)))) (q (q (q (w 0x444077804d0452 0x118c1a3899d0383 0x17946408391183a 0x16cc2da85d30bc6) (w 0x1c0b5859d0812 0x27405a855f0022 0x18ec1888642843f 0x13b41b584ca8623)) (q (w 0x63e0c780008673 0xd562848c9901d9 0xb24188cc8d0621 0x30121b0c355009a) (w 0x1924421829308da 0xd8418880771756 0xd861aa804d0222 0xdae03b861711e5))) (q (q (w 0x4441b08a3b0622 0x328c4338355009a 0x2d42af859d1266 0x87c203816b013a) (w 0xd8621488d28623 0xaf460381970001 0x1bfc16c8843009a 0x17642f7860b0f06)) (q (w 0x16f409e4197809a 0x12b41fa8bf30182 0xd141b081970cde 0x157c00380bf0592) (w 0xd0209ec463009a 0x124c00483af1282 0x16741aa813d03ca 0x2d4088855f02d6))))) (q (q (q (q (w 0xc4410f8407013a 0x182437781aa832f 0xf0451e872115ea 0x65c1c885ff027a) (w 0x157c0b5859d009a 0x101c04e80b50222 0x165a09ec311043e 0x188432e80010fa6)) (q (w 0xe941d781c1163e 0x118c2ec83371a2a 0x1d3433786b906d6 0xa4c32481ab0de2) (w 0x23b446785111476 0x65e08888f3009a 0x13c028814d15d5 0x32c05c80b701aa))) (q (q (w 0x65c20384450192 0x307448f86b1068e 0x124c37586f30722 0xa4c0d585ff03ca) (w 0x102405988f306d6 0x3bc00880070b3a 0x28ec4a8804d0bde 0x1444477810d0f72)) (q (w 0x2d408888ed119e 0x24c2027c55f013a 0x242c35c81851aea 0xce2028c1e50926) (w 0x1bf426087490eae 0x153c51a88eb0df2 0xbc0f181410a8a 0xd7c1e583bf0b7a)))) (q (q (q (w 0x1a541fa849d18d6 0x13c02888f5057a 0x23b446789510a22 0x157c003859d05d6) (w 0x17bc04e80b50222 0x19b2027c04d0bb2 0x70c3bb88d10cee 0xa8c51a891f0852)) (q (w 0x78c2a7863904ea 0xbc0a085ef0d2a 0xefc1e085bd0b86 0x1184635835f0796) (w 0x157c00380bf1572 0x13c02680b50222 0x2742ce84330182 0xf4c14987d6816f))) (q (q (w 0x1e043a184a90852 0x17642f786490c16 0x30433e8b6e8183 0xe44004835508be) (w 0x10cc05b85ff0926 0x118c027813d088a 0x2d4077810d0abe 0x1340b5821f013a)) (q (w 0x192423681bc809f 0xb245d580771086 0x117c22b8008816f 0x2dc1b58a3a8183) (w 0x320c18883550182 0x134027893310ce 0x4442af816b0b3a 0x2027c09d016a)))))) (q (q (q (q (q (w 0xaf434a86310416 0x23d4475898b06d6 0x1c47689511476 0x2de026802b0222) (w 0xbc000819b00e1 0x1c640438141026a 0x13405982bd1252 0x1e0c37f84630022)) (q (w 0x2017c777126e 0x1ffc0f0803303a2 0xb8c01788010f4a 0x1acc3a88937132a) (w 0x9f43c187790eee 0x19dc324860b051e 0x1764015810d0b3a 0x107423180b7009a))) (q (q (w 0x26ac60e85e70bfe 0x27405a8007133a 0x17fc05b81c30c4a 0x1c4ce89ab183a) (w 0x2019c09d016a 0x1c6418a81411412 0x301433b82bd0c16 0x1342ec87e70fbe)) (q (w 0x2444017882e80e3 0x9f43c188071212 0x1dc324860b0526 0x4342ce80710066) (w 0x1342ec802b0222 0x17fc20e8463016e 0x26744d58c1d0bce 0xbe04e80b5000e)))) (q (q (q (w 0x1a2411282bd1a41 0x14240768a41199a 0xac2ce804d005e 0x1c4ce8c1d0bfe) (w 0x157c10f804f013a 0x1d8c3a2402f82d6 0xacc15c86d50067 0x259431283a10de2)) (q (w 0x101c23080830e2a 0x3704097850b0452 0x3674126404f8292 0x13c2d98c1d010a) (w 0xdec29780010292 0xcbc19883870726 0x1fdc17d82e50ee2 0xac012802f0e5a))) (q (q (w 0x1674204804d0bde 0x20e20482fa80e3 0x2de19783310b05 0xff406ac55f0ee5) (w 0x22d42e28afe81db 0x27c12a410d8926 0x3b421388dc827b 0x65e0258224829b)) (q (w 0x346c27e812f16e9 0x1be43a481970002 0x15140e4804d125a 0x53446785230b26) (w 0x1a3c2fe856d098e 0x17542f6882d1736 0x49415181cf11e6 0xb4c3fe808f05a2))))) (q (q (q (q (w 0xb3444280ed11ba 0x23ac0ad81ea829b 0x20b416882cd029a 0x2d7c65786b8829b) (w 0x187c4168b9b14ee 0x15b42fe814d0cca 0x148c184414d8d1e 0x53607688dd029a)) (q (w 0x56e33289ad14ed 0x65e288831d1315 0x1ae20cdc25f0d39 0x10e46058c451362) (w 0x6f6291882d0b96 0x2ae26089dd0155 0x70624a848f0d71 0x74608080fb0f89))) (q (q (w 0x1f6a07bc10301ed 0x1943ec410381fa 0x82e032888283d7 0x44414486ed1b69) (w 0x12c05b421f88a6 0x8962918c66816f 0x70c0278b2b0fed 0x1a0c33b8baf0e6e)) (q (w 0x1de4692866d044a 0x8a438a89b50852 0x29743b982430bde 0x1dac19a85e3192a) (w 0xe34199833100ca 0x14641c38393065e 0x25a2027c0010e5a 0x16045bf42258bc2)))) (q (q (q (w 0x180c56184ff13f2 0xc17286990222 0xcbc0908b7d066a 0xa2628e82e484eb) (w 0xd3213ac32f04ea 0xd14197800308b2 0x9d601282750862 0x9d43b5833d0875)) (q (w 0x12ec18184d4851f 0x1e4c24380630ae6 0xa3c197819d01ae 0xb9206bc30b0d32) (w 0x35c1ed83970f3e 0xb9206bc28f065e 0xcd417085811172 0xfac1a2832f0242))) (q (q (w 0xfac1a28289051e 0xcba164c28f065e 0x5943c942d38512 0x44425e84bb13f2) (w 0xcbc09082d305ca 0x1320b2c2c90d32 0x19b43b7878318ca 0x428c867100ba)) (q (w 0xd142b08369061e 0x1d9c2f981650e5a 0x674185873f01ae 0xa3c13a876b065e) (w 0x1cba06bc32f0006 0xb9416a81658852 0x67606b8773065e 0x35e0ce80d70e71)))))))) (q (q (q (q (q (q (q (w 0x21f20cec4290ee5 0x148c0b242758c0e 0xa3e185877305ca 0x27fc0fd8da7072d) (w 0x7ee09080d705ca 0x7ec22f8c2513fd 0x1cfc06b85e3051e 0x2dc0b241fb8006)) (q (w 0xc2c3b981fb009e 0x592027c04d0e7e 0x1dcc02780b7844a 0x1cfc06b83350616) (w 0x35c19a80b6809f 0x70c49a87f6816f 0x1c343418b611226 0x1cb42ef823b136a))) (q (q (w 0x2c1148285016e 0x35c64a877314ba 0x13c39b873f03f6 0x13c032876a809f) (w 0x2027c04d0e7e 0x120c22a40b78a5e 0x28e24a80a282cb 0x2f820e0c4850381)) (q (w 0x14ec36742258bea 0xb262f7892c851f 0x11fa169c5dd11ad 0x17fc1c742d5870a) (w 0x9362f7824c85b3 0x38a170c2d10ae1 0x18645a440e385a2 0xc0e2f58b7285f7)))) (q (q (q (w 0x392044c5ef0111 0x14d457c40e58c02 0xc462fc891c861f 0x190218ec5e90c99) (w 0x19d4014432f8bd2 0x56607981588053 0x2b2133c67504cd 0x142c0d140ad850e)) (q (w 0x36287800c8347 0x78a0fac60f03e9 0x17ec17e41e38d2a 0xce62fa892885fb) (w 0x7720dfc687037d 0x2cc00241dd8bf2 0xd063f5804e800b 0x210ac2150001))) (q (q (w 0x8640004217842e 0xd3629580008433 0x21aac5210001 0x149c000435f8a4a) (w 0x97612e800086c3 0x2110c2210001 0x834000420f841e 0x60e0c18000841b)) (q (w 0x2023c0470001 0xf4000404b8096 0x1160228000807b 0x2130c2610001) (w 0x584000415782ae 0x57e0af800082c3 0x209bc1370001 0x62c000415d82ba))))) (q (q (q (q (w 0x6260c480008317 0x5a2000c1910001 0x5c40b6416982e2 0x4e60b8813882db) (w 0xc520b8c17104c9 0xbe43b341918bf2 0x10845ab808502ca 0xe1c1998331009e)) (q (w 0x21406342658812 0x13ca063c2f906ea 0x1d9a17cc51d0a52 0x1fdc13280c70bfe) (w 0x13c2148773102a 0x1cbc284838d0662 0xbe43b781490a52 0x31e1a6851d0ee2))) (q (q (w 0x106a132c02b0e5d 0xbe620485ff02ca 0x137c26c81c90271 0x35c19a85e5062b) (w 0x6c40004383818e 0x2654377862a870b 0x15142228767024e 0x239420382f909be)) (q (w 0x10a43b98a5d0bca 0xe1c1998331009e 0x31c026838d0726 0xdea17cc33501ae) (w 0xbe439783338096 0xcc406b80c70706 0xbe605b8332818f 0xcce06b83310e5e)))) (q (q (q (w 0xba432f866116ad 0x2b7c0e6826d0b26 0x1a6408883210646 0x28c439b81b102a2) (w 0xe1c02786250016 0x31c39683330a2e 0x90c19888150fee 0xac44b41cd94ba)) (q (w 0x57439b42e9913a 0x179426f433390f6 0xa1c40e437b869a 0x6c439b867f009a) (w 0xe362f7804f03ee 0xe3e05780b10325 0xb940a8835f0315 0x47c09080c30246))) (q (q (w 0x1dcc0e6876a8187 0x94a090c429084e 0xa82091c60115c2 0xc8c19081cd84da) (w 0x482129c1110d32 0xd341bd872f023e 0x47e19a80d70056 0x30e00181b10185)) (q (w 0x17b4090ca5d0ed5 0x19fc07e881d071a 0x6c411087370f0a 0x1cb428b85d503ee) (w 0x1cbc0058293023e 0x35c061833105f2 0x17bc09042e5809e 0x28c43fb41218bda)))))) (q (q (q (q (q (w 0xcc40278a5d102a 0xdec213876a86f7 0x2c08f872d0a2e 0xbe439784290ee6) (w 0x47e06180d70662 0x36d40b285ff0d09 0x1dac52e88150486 0x1a641298321084e)) (q (w 0x47c39b81510222 0x1cbc214877305ca 0x30c198838705f2 0x30e027862501ae) (w 0x2d5a08fc1110339 0x2a8439e8165072e 0x1a3c3b585ff060e 0x19c4074419d833a))) (q (q (w 0x13c2ea819d0ece 0x8fc2f7811f0186 0xa2418a40e98ed6 0x3a439685e50706) (w 0x1dac061833501ae 0x182c6df878281d3 0x9439687730cfa 0x1754074872f0056)) (q (w 0x8a42f780c3009e 0x1cb2074c76b047e 0x47e28c851b04ca 0x182c396814f0ef1) (w 0x19fc14380c70242 0x1dac07487370006 0x30c08f804f0baa 0x13842a280ac8007)))) (q (q (q (w 0x1cb42f28237024e 0x1e0c3bc86b3029e 0x1cdc33f82870c16 0x13c2ea833501ae) (w 0xc2f680c3023e 0xc015843a818f 0x3a6213800281af 0x1dc404781490499)) (q (w 0xc5c4f683250fee 0x11141b986710ece 0x1741f589930ede 0x1a6400580e90e5e) (w 0x17b408f804f0222 0x1cb409780c70006 0x1ce448f80c301ae 0x7b40b4408f8006))) (q (q (w 0x2c1498a2e81d3 0x109c3b9805d0ede 0x4bc04786eb084a 0xc06380d70e5a) (w 0x13402785d50186 0xd0424187668007 0x15341b3853e8017 0x30e12e8384811f)) (q (w 0x31e130804b031d 0x35e3038261177d 0x47e10c820f0359 0x48602580b706f9) (w 0x48e130815d0245 0x67615585f50491 0xd0c20385cb147d 0x7b622c85090bca))))) (q (q (q (q (w 0x2d404dc09b0005 0x83c2a08002841f 0x9360208002847f 0x1040174253841e) (w 0x574053825084bb 0x307463583de814f 0x2d2132c60707fa 0x6f43d84289808e)) (q (w 0x180c1ab8b2712ee 0x2c9c60e41bd905a 0x644337863085cb 0x54401741918bb2) (w 0x6443ed81591136 0x23ac4c5837511e6 0x26ac23181bd11da 0xaf42e085b3164e))) (q (q (w 0x10c1728607110a 0x1c6c00880aa8323 0x1ddc37087510006 0x182c15a82bb0256) (w 0x1dc4428c2f0c1e 0x23bc2ff860711ea 0x17ac47985d711ba 0x7c001412b8982)) (q (w 0x1f6c05b812b183a 0x1ae41d3837906ee 0xff420384450866 0x233c01588eb11ba) (w 0x53444d412b88c6 0x25604a8002837b 0xa1c33f814f18ad 0x6f415dc5190bae)))) (q (q (q (w 0x158c1518d46837b 0x182c33783e10cce 0x17ac28981490622 0x21404f88ed110a) (w 0x123430f834706ae 0xbe62ff898d03ca 0x1072116c2a90459 0x20b44ce86b90926)) (q (w 0x103c5e1430783ca 0x17dc48f87510496 0x133c35c424b8292 0x1cec479866f0776) (w 0xc461fe85d91462 0x20b417d8b2700a1 0x14644d83fd0bca 0x34545e184bf0629))) (q (q (w 0x2c9c3758c6b0ea2 0xc4402888f30356 0xff449a82d90ffa 0x13943ed830911ba) (w 0xc2446e40518bca 0x71a18bc5ff05f7 0x14541b4831700a2 0xd1c17240518486)) (q (w 0xc5c18488dd00a2 0xa8c108405186d2 0x117c2e688f309f2 0x179468a8407062a) (w 0x23ca0e3c6b907fa 0x71c47582bb099e 0xe4435c86fb1136 0x221404f84f318d6))))))) (q (q (q (q (q (q (w 0x1ff41fe87db00a2 0xb642f58515126a 0x139418b830911ba 0xeec0c2405186d2) (w 0x226c2f1890b1296 0x9dc149828511e6 0x35447641c787fa 0xff40e3805105cb)) (q (w 0x1f6c1b4830911ba 0x17b40de88f280a3 0x23ac07688dd039e 0xd9c1bb43218056) (w 0x1ae419e83e300ea 0x366c12586ea864b 0x92e28784c10452 0x53c2b187530231))) (q (q (w 0x2c0437d86650282 0xc9430f87730086 0x18043478293105a 0x17dc15d889b059a) (w 0x23ac47988ed11ba 0x32bc58443258056 0x92c44282cd064a 0x23ac15d889b0d1e)) (q (w 0x23b446e85f70056 0xa4c02888cf0642 0xc860e787db11e6 0x1ae419e80750ee5) (w 0x177c1908a4f05f2 0x144467802b11d6 0x1bac3a880aa80a3 0x8a46cd8d9d028e)))) (q (q (q (w 0x97c1b8816a8157 0x1c4c0558885013e 0x226c1b4842b0e6a 0x142426382bb1962) (w 0x23b42f583fd0812 0xe62ec80388157 0x158c6498c5d1641 0x161437d8597110a)) (q (w 0xe4337867f1136 0x15442038445074e 0x31ac1a386b91a2a 0x1dcc5938391183a) (w 0x23ac01585e505b2 0x20b447685eb0156 0xff42ff80510a12 0x24d43fe87db038e))) (q (q (w 0x2ae1fe80d511e6 0x307468a83591961 0x101c3b98b2703ca 0x178c0768503030a) (w 0x1442ff83fd0156 0x1724566811880a3 0x180437d87070282 0x53c3a98b43059a)) (q (w 0x92c442802b11d6 0x6f444d88ed0d1e 0xac14988eb0576 0x73c18485ed11e6) (w 0x1463ed805111ba 0x132055c09f04c9 0x574063405180a2 0x192411b8885024e))))) (q (q (q (q (w 0x1e0c35980b70ee6 0x23742fb866d01ab 0x23cc01588eb051a 0xc240268935039e) (w 0x24d446e80510fb6 0x19fc47940ed8ffa 0x24d446e80ed00d2 0x13940cb40ed8ffa)) (q (w 0x58428040ed81da 0x5863b9811986b6 0x5820b5c02b05f5 0xc240b0c3610ada) (w 0x3b4476893511ba 0x2076c0510ffa 0x20743b981f702ba 0x17b447585d70096))) (q (q (w 0x73c479867f11ba 0x2dc130802b1316 0x5844c5873b110a 0x73c479828d0cfe) (w 0x23ac2eb87db01e6 0x267460e41618056 0x5842ff882d164e 0x1541f4807c82c3)) (q (w 0x2d455b8113042e 0x1dcc02080a7004e 0x12342498c1d0d72 0xbac1308a1d013e) (w 0x23b4288831080ab 0x2c9c2af81c703ca 0x22141fe8773009a 0xc5c18488dd00aa)))) (q (q (q (w 0x3340288161119e 0x28d202ac7db01da 0x158c4428ad11766 0xc6c2c982a3059a) (w 0x4fc0a081c50392 0x23b44c580010326 0x53434781b1016e 0x17b4015804b11d6)) (q (w 0x54402688dd0612 0x1f602a889b00a2 0x5bc36f809d060d 0x534166812505a2) (w 0xd640b740ed8d1e 0x9bc35c813d1362 0x2b7c3ca82a1091a 0x3b418d8b2f038a))) (q (q (w 0x2dc61f80010326 0x5342ff882d0096 0x3b60a8868f0362 0x5441fe802f0ee5) (w 0x15444d807d00a2 0x1045938c0e827b 0x53407683fd027a 0x17fc02a889b00a2)) (q (w 0x17ac15d405180fa 0x1f619e812a80ab 0x1f6c09d836b1109 0x3454203877308be) (w 0x14424784950382 0x226c08383fd009a 0x5444a940ed8bca 0x1844017412b8082)))))) (q (q (q (q (q (w 0x1dcc017c3fd04be 0xdc104413b9136 0x37041c581790376 0x524097800d05fe) (w 0x107405080ea801b 0x3447580ed006f 0x89460382a3056a 0x176402888f511de)) (q (w 0x274026813b110a 0x1dcc2af88ed0a22 0x25443fe88cf07fa 0x250c640400d9136) (w 0x1dc07680c10a9e 0x317c30588eb0cde 0x1be448f89b50eee 0x1ff4051812b001a))) (q (q (w 0x14447a85e90bb2 0x274026813b110a 0x1dcc2af88ed0a22 0x3644d88cf07fa) (w 0x320464180c11285 0x80424e40a387fa 0x28e2a789d90146 0x3061fe815104b9)) (q (w 0x19bc03b83f50145 0x1ddc62f860b11d6 0x301c37c891f136a 0x3406682bd0182) (w 0x1dcc2af88ed0a22 0x176441688cf07fa 0x221402888f50bd2 0x3644d804d0276)))) (q (q (q (w 0xcec0e08c9b00f9 0x262c47685b30ffa 0xac6208c1d0322 0x134204805111ea) (w 0x341ac841d06d2 0x64a006c003013a 0xc04603407d8362 0x33cc32c813881d7)) (q (w 0xc24021877281db 0x1f6a095c00d11ba 0x14400681cf06d6 0xc7c3b94139809a) (w 0x1ff409c851902a2 0x13402888f513a2 0xac47581cf11e6 0x226c00688dd0612))) (q (q (w 0x262c0af80c28273 0x4ee47585090a32 0x40c78215027d 0x1dca09ec36102be) (w 0x221405b80c302ba 0x2374184812b0272 0x1f6a061c89b001a 0x182c3bc814f0526)) (q (w 0x4e4442813b0186 0x23cc03b88eb0256 0x23740e783090056 0x1342ec85e9001a) (w 0x3602888f51136 0x175c33c80d50c15 0x23cc15d82870612 0x14447a85e900ca))))) (q (q (q (q (w 0x88407b4077801a 0x57c3fe80010052 0x1dc284898b01c2 0x23cc14382bb04c2) (w 0x23d42f4830900ca 0x1de00688eb00a2 0x233c134815f13bd 0x146428b898b04c2)) (q (w 0x47a061c09f11d6 0x98406b80010466 0x1de46c4814e81ab 0x19e42eb85e90c16) (w 0x38602888f5001a 0x33e43ed82270239 0x1acc60e80e104c2 0x27c061860b0f06))) (q (q (w 0x20b403b88dd0c0e 0x23d400686790bd2 0x13447585d700a2 0x30e0ac87da80ef) (w 0x13401588cf0a36 0x1dc006805111ea 0x69c3ed40e18ffa 0x14447a8a1d08c6)) (q (w 0x2d42ec80ef001a 0xac40708261009a 0x23d400686790ffa 0x33e420e40e180a2) (w 0x34cc5228463044e 0x3de2ec86070cf2 0x3dc15180a70ee5 0x2d407788f1050a)))) (q (q (q (w 0x23d44168261009a 0x4ae066800d00a2 0x89c38689b50239 0xa8c102825505ee) (w 0x2c408280f70f72 0x23d433c882d01de 0x34142860700a2 0x39c013877281ef)) (q (w 0xd242e7893f0842 0x59c04140278c0e 0x144c28d88ed119e 0x19e42f487790c16) (w 0x39e006805111ea 0x26d468580110ee5 0x176447788b101ce 0x9c4ed800d050a))) (q (q (w 0x14447a82a3055e 0x9e09580f7001a 0xfc2bd8bed11e5 0x146c476832b119e) (w 0x182c3dc85090a26 0x26d43868779164a 0x14447a86790bd2 0xfe00685d900ee)) (q (w 0xfc08e8a591485 0x14447a8679004e 0x1f6c00680e10256 0x2e8c1f186b8804f) (w 0x146c47688cf0296 0x9c026403f8a26 0x13401f84b0804f 0x17a41c480bf0256))))))))) (q (q (q (q (q (q (q (q (w 0x1dc02888f50cf2 0x1f6a01fc00d143a 0x1ff4158804d1126 0x19e450e803f0382) (w 0x1c2c02888f5001a 0x27c01389370eee 0xb92013c07702d6 0x233c0b583fd0a22)) (q (w 0x23d400680c30056 0xfe02687fd00a2 0x1e0c359811d0fb5 0x1764114860b00ef) (w 0x221433c85e9009a 0x3402888f5004e 0xd2416a81c08187 0x144447686030b42))) (q (q (w 0xac467803f0186 0x278201fc16b105a 0x30e41686b9133a 0xfe0b58b27007d) (w 0x30c2008b2712ed 0x262c4678ba307c6 0xfc47585090a2e 0x3860438c468187)) (q (w 0x17a406180770cd9 0x3433c803f11d6 0x2214114805111ea 0x132a03bc04d004e) (w 0x77c4e78547073e 0x9140da85af045e 0x1bfc3a48923033a 0x1e0c3bc840d0e22)))) (q (q (q (w 0x17a43368c2f086a 0x183c2eb82ab0cf2 0x134195825a8187 0x73c47980c30a16) (w 0xfc475807711ba 0x22c401388850556 0x3402888f511de 0xfe1fe8c0e804f)) (q (w 0x1ee410281030da5 0x10c020803b0516 0x232447680210062 0xee4442801f07fa) (w 0x23d43b980270046 0x23d433c800d00a2 0x23aa00fc00d00a2 0x73a010c01f02d6))) (q (q (w 0xaec0264031803e 0x7c46e85f3001a 0x23cc010805111ea 0x12c184400d8062) (w 0x3400f88dd004e 0x95c3728000801b 0x55c0d6401f84a2 0x2bbc4de823304a2)) (q (w 0x57c1af80008043 0xee28c87448063 0x35da007c00f1329 0xd541d8404184fe) (w 0x7c0c7404382be 0x1160ae8045003f 0x1de157856715c9 0x251c5e68533076d))))) (q (q (q (q (w 0x17c426089890ca2 0x4c426640c38c1e 0x152454185dd0a92 0x7ea073c5dd0522) (w 0x12345f340f7800e 0x140c2ff84cf0012 0x40e03482710006 0x41605b856d0231)) (q (w 0x5a08cc1c5027d 0x26745b7412b884a 0xff407b809d0842 0x19f4341812b0bfe) (w 0xca081c00d0206 0x1d6c15982b90dae 0xd1c1cc8bc301d6 0x17fc0f28421187a))) (q (q (w 0x2d946e081490982 0x24d44038a4f07fa 0x19942b6816c8067 0x27c38385c901c6) (w 0x38e2ff82cd0336 0x3ae52b802b1479 0xa095cadf05c1 0x41c6da41038206)) (q (w 0x4e614e83230636 0x3433b81030385 0x4ee00480028207 0x16442cb8cb1023d) (w 0x5040d2857c8283 0x10c4267863b0c3a 0x2c4468a8d9717b2 0x178c31280f7087e)))) (q (q (q (w 0x3254012845b07fa 0x1a4138866f1376 0x157c00141418206 0x9c41fe81410297) (w 0x1a6081830b00d2 0x17fc24180131035 0x4c0d484ae8027 0x40c33783fd004a)) (q (w 0x2d6a009c069006a 0x4c13880690cfe 0x50600982710c96 0x4bc3e0820512e9) (w 0x2dc02686ad112a 0x30f4031854d0546 0x24f425d845301de 0xfac01a866f140a))) (q (q (w 0xac33f88fd0206 0x9420a6c0690282 0x223c09782051a62 0xc41080b70c6e) (w 0x2c444a87c1143e 0x1340db80a9015e 0x116427a833d01de 0x121c23e8807187a)) (q (w 0x19fc47e814d0916 0x4c13880350cde 0xac587810307d6 0x1baa0a6c0690282) (w 0x8ac16980b90db2 0x7bc0d140b98526 0x1d6a08bc117128e 0x1b120abc12f0ebe)))))) (q (q (q (q (q (w 0x7406d8379109a 0x103c526805b00da 0x55c08b83470816 0x198c0d7860d0172) (w 0x21ec3008aaf05ba 0x20ec149812f0496 0x206445288a10d6a 0x3bc44e86a5113e)) (q (w 0x1f441da83eb0976 0x2dc2b980630546 0xac50284790a9a 0x2ddc3f9866f0d5a) (w 0xd40a0801304e2 0x1340a6810300d2 0xac03a808e803b 0x33e42dd897c80b7))) (q (q (w 0x18dc43d89df0c02 0xa4c1bc80030496 0x32a405480af0162 0x206445283eb04e2) (w 0x264c015889d113e 0x16c05b866f08f2 0x121c0a68b37067a 0xd4009801d08fa)) (q (w 0x13408180690282 0x30f422c8ba68027 0xd4009867f0f3e 0x76034866f0206) (w 0x37402dc42704e1 0x19fc46c801d00db 0x1a433780350026 0x16e241805a803b)))) (q (q (q (w 0x40c01a88d9003a 0x1f9200ec67f00d2 0x2c3c077804d0806 0x223c61e802b09ea) (w 0x198c07282a3090e 0x29240fb81e714f6 0x741f58523043a 0x1e7c337867f01ee)) (q (w 0x4c2fe856d0206 0x294a00ec069006a 0x2e9c59b40758a3a 0x4c3cf866f08f2) (w 0x740818069006a 0xeac52481e6811f 0x1b404740a98ada 0x1a400980350cde))) (q (q (w 0x225c02d801d112e 0x1a400e8103006a 0x13fc0b4818280b7 0x27dc50a82c706fe) (w 0x7a42438531166e 0x2a453d866301ca 0xfac291821d1492 0x17f400e881900b6)) (q (w 0xd4009879f0ada 0x4e03481030cde 0x760a881110645 0x32c201ac151198d) (w 0xf6c2b9859906ba 0x1b61d9813a80b7 0x2d4413682a1043e 0x6c4088801d006a))))) (q (q (q (q (w 0x40c0348013011f 0xa6c09d40af8cde 0x18c058c11116a2 0x40c00980b98cde) (w 0x86c02d80b081b7 0x40c33780db024a 0x12e202dc0af0026 0x4ea057c45308fa)) (q (w 0x6c45af8a7707b6 0x36e2b6879f06be 0x3761f385590b2d 0x11641f38d750b2d) (w 0x188409d85071732 0xb0424185b50b8e 0x1e7c323841f14f6 0x232a07bc5fd0ada))) (q (q (w 0x1e7c09d83db090e 0x4c337810300b6 0x3dc092821b01ba 0x40c337805b0ada) (w 0xb3405c405b8026 0x16e081801300b6 0x1a446d867111b1 0xaf4603405b80b6)) (q (w 0x241444788070173 0x2d4409d40f79222 0x496240847b022f 0x12dc1ed84530275) (w 0x50608888cb16a2 0x156c3768aa10275 0x19c4448410b8216 0x5020a6c069111e)))) (q (q (q (w 0x55e00981030cde 0x49202dc42700b5 0x19bc02d82710222 0x16e0ab80130206) (w 0x496088825f04a5 0x55e550873d022d 0x58637684890275 0x4940c589ef0069)) (q (w 0xd7c0d88151003a 0x4440a08b5102c2 0x4dc2a98b7e82cf 0x2c624380b082d3) (w 0x2bc25d84870275 0x19bc057c4f507d6 0x4ea0b5c05b0206 0x13d4618871f0792))) (q (q (w 0x19bc05b81b10b32 0x16c08183eb0026 0x3dc6ce88fc82db 0x241c149824a82f3) (w 0x5e4338821311fe 0xf2452585090a46 0x1c7c23181610276 0x13d4618802b04e2)) (q (w 0x1740a6816d004a 0x40c337816b07d6 0x16c1b4801300d2 0x13400981030222) (w 0x16e09b84da8027 0xf60ae803d0311 0x204a034c28f1211 0x3f4578410384c2))))))) (q (q (q (q (q (q (w 0x10418780ac829b 0x17ac2f788888083 0x4440dc8504815b 0x2020b5c0b70096) (w 0x74c17980890366 0x299407d82a9190a 0x34440df897e8103 0x5b62b685fd0d0e)) (q (w 0xb5c126811f0061 0x57c27182610fea 0x372018c56d06be 0x198c07281650432) (w 0x17f40af84ff0b8a 0x376346835f0ada 0x1a3c1f0810d0275 0x17f45d840e58ada))) (q (q (w 0xd7c53b80e4821b 0x3960d8868f0ada 0x257c086811f148d 0x15b42fe848b0f16) (w 0x436346879f06be 0xc120bcc0f30e09 0xaa40a182c901c2 0x1bfc0a3801314ca)) (q (w 0xe2070c5ef0452 0x176453840398bd6 0x26520a1c5ef0026 0x21c002812d825a) (w 0x51c3598c0702f6 0x1637f82290bde 0x3a20bcc01302f1 0x1692074cab11592)))) (q (q (q (w 0xa1c508417b8452 0x6162d385a30307 0x1a343cf80750275 0x2d145cb40758ada) (w 0x38e34782cd01c6 0xebc3e48277104d 0x62e2f1845f080e 0x3c2055c2610155)) (q (w 0x115c09d40f187fa 0x1e00380028323 0x236050808d06c9 0x201c3f288950e75) (w 0x1764009888f114a 0x17fc64080028143 0x10a444b419787fa 0x16e2a9805a8337))) (q (q (w 0x2d1c3ee80550fa1 0x6763cf813a80ab 0x65c241842900a1 0x1c01884f28347) (w 0x35942a888e4834b 0x124c246813b0e3a 0x29da0d3c509032e 0x198432d82d7023e)) (q (w 0x14240d385cd09f2 0x65c249848d0276 0x1f420d3c00702ba 0x227207dc0fb01ea) (w 0x113401c41a9829e 0x10841ac87d711a6 0x4c001855f013a 0xe60d183fd0bfe))))) (q (q (q (q (w 0x6b605b804b143d 0x2ac58a41af91b2 0x234c2f58af10546 0x68c0cb84970026) (w 0x2c542f78af08367 0xa1c0d98031065a 0x125c2418013112e 0x1c2ec81a3032e)) (q (w 0xc0d3832c8367 0x17642418013045a 0x6cc0d18897050e 0x124c246813b035a) (w 0x191c0d68bb7032e 0x65c249848d0276 0x4ec26781af0346 0x68c0cb8493091a))) (q (q (w 0x12c038888e834f 0x54426788d901e2 0x123409d83fd0bfe 0x1c0d181970926) (w 0x1424093835080e3 0x113412680010312 0x1f5c0b780ad0526 0x5440d6812b034a)) (q (w 0x123409d80130182 0x17640d181970926 0x1c407281b10c4a 0x133c46c4071834e) (w 0x1de43b188c081cb 0x207430582ad054a 0x24142f584c115e2 0x146409780a104d2)))) (q (q (q (w 0x22945b188fd112a 0x4c0728c9b0056 0xe6424b83fd0c8e 0x65c249848d0276) (w 0x2882072c5d90346 0x4bc15d85a70b46 0x5be14380388257 0x69655682d51155)) (q (w 0x123409d889702de 0x3940d181970926 0x1ffc154888682df 0x4c05682bb15e2) (w 0xa1c4a741a78bb2 0x1de41878272835f 0x182c15682a503fe 0x23dc2f58af1103a))) (q (q (w 0x4ac2ec80130ffe 0x27c2108055089a 0xff42ff8013034e 0xac0d18399092e) (w 0x123409d816f035e 0x15607281970926 0xdca095c3570da1 0x227c097844d0bd6)) (q (w 0x4ac02a82e90fa2 0xcf40d1801307c6 0x124c246813b02de 0x4aa02ac0e5032e) (w 0xac02a87b307c6 0x123409d816f067a 0x15603881970926 0x38c4828033111d)))))) (q (q (q (q (q (w 0x236401588fd0d3e 0x15426780710346 0x65c249848d0276 0xa4c01c4033800e) (w 0x1201cc1a30fae 0x23dc44380e582f6 0x1acc0a78b4b0ffe 0x182c3bc89230f06)) (q (w 0x4ae00985d9015a 0x1cc3ee81e10fbd 0x4ac148829304fe 0x2b430587770ea2) (w 0xe4015869f01c6 0x125c20480130066 0x15426780710bb2 0x65c249848d0276))) (q (q (w 0x1a7c3d94033800e 0x4ec01981a50056 0x1c40cb8493091a 0x1f5a019c00700aa) (w 0x68c3238bb701ea 0xd640014039832e 0x1241f2837900ab 0x125c01c833d01f2)) (q (w 0x65c249848d0276 0x120c028804d0066 0x93406a4033832e 0x4fa01cc35f02be) (w 0x2c642bb4049869a 0x290a028c53b0a6e 0x8f2038c22704ea 0x35ea056c23b0332)))) (q (q (q (w 0xe206ac7110d66 0x7cc16d4039800e 0x67a071c2850502 0x52451b40f5892a) (w 0x4ae49b8ae481f3 0x104c4dd8b110275 0x43c144416f8d26 0x1d4449b80c2832f)) (q (w 0x11ec240817c8187 0x6547800082fb 0x55a060c0c10005 0xf520abc1110d32) (w 0x11ac05d839d00a6 0x24dc15f80c90196 0x1e24127879b0d86 0x183c2f8846d0f22))) (q (q (w 0x14e14986730c12 0x4ea05dc3490275 0xb12064c423030e 0x1c58040cb800e) (w 0x67e0038bde8333 0x2aaa0d1c0070a19 0x1c60541a5800e 0x6ce00381e2834f)) (q (w 0x5b2018c0070061 0x1c08f416d800e 0x2a600380a8823f 0x372051c0070145) (w 0x1c01040dd800e 0x436003810c8043 0x5ba003c00701e1 0xb3a078c45b02fa))))) (q (q (q (q (w 0x1a0b7c099049a 0x14a407640078c0e 0x22c04386a281db 0x6de39387fe8117) (w 0x5f40dcc4590275 0x156c54d417d8902 0x6ee0848815153e 0x23aa0bec17d1439)) (q (w 0x4e409f41b7836e 0x68c0658d688273 0x404071413f895a 0x57c126801e81c7) (w 0x68e130860506be 0xa030c0610005 0x1a4405741bd808a 0x11c0308c58837f))) (q (q (w 0x42412940618442 0x1a640b541c584c2 0x71e079802882d7 0x72612f82cb047d) (w 0x6fa07ec0fd0625 0xac47e41cf8222 0x78601588f683a7 0x11e0878047041d)) (q (w 0x78e46d802b11fd 0x18c2b98a49156d 0x7960e988d880c7 0x301a0f3c4290019) (w 0x2b62ec8229015a 0x1f920f4cb311209 0xc2c44c41eb83d6 0xadc067826a83df)))) (q (q (q (w 0x4c13f822b100a 0x17a43bb89370f06 0x6427540cf8c1e 0x7bc473401989d2) (w 0x7ce032891083df 0x1764009805f0475 0x32540d2845c80bf 0xcc44841a58c0e)) (q (w 0xcc47041fb9106 0x14e417a4201920e 0x8d2102c5d90a6a 0x2022104c2910a92) (w 0x2262107c7fb0066 0x23d210ac8a70066 0x7c210bc8dd0066 0x82c44741f18546))) (q (q (w 0x86e4b588a48417 0x17e148816300bd 0xa0c2ec805918b5 0x365c59d818a80b3) (w 0x58e1fe82ab01e2 0x39e00984c101cd 0xec0ef81db0869 0x24dc3c186d716a6)) (q (w 0x17642f4860b0eee 0x64201dc60f0026 0x18c074419188be 0xd8c28e83db0582) (w 0x7bc46e40e98d1a 0x23fc01988de83b7 0x226402b888283bf 0x5b6291816c80af)))))))) (q (q (q (q (q (w 0xd3a0f7c06503b5 0x1c6c00c88c30aca 0x87635b86cb0dc2 0x193a10fc277087d) (w 0x5162b381450396 0x72e466803311b5 0x8863f380330fb1 0x17a113c44b088d)) (q (w 0x1de449187830d66 0x42e34c810a80bf 0x30a0dcc4530371 0x11242278777054e) (w 0x28b4305843d01ce 0xa1c2ec80130a16 0x6e2061c60f0bd2 0x2dc0158a050a9a))) (q (q (w 0x221c0528c4081cf 0x6e628c87b30ffe 0xec12c82d300dd 0x29a43ee8463025e) (w 0x1acc2f48013014a 0x6e43bb89370f06 0x2e1438040a58c0e 0x1bc370854708ca)) (q (w 0x4bc01d813305a6 0x4c05287ff0077 0x1acc3bc860f0bd2 0x6e43bb89370f06) (w 0x1bc01d888680df 0x1de430785e90026 0x1ddc49b87830d66 0x17c020403b8372)))) (q (q (q (w 0x1acc3bc85d90026 0x22c36e40418f06 0x12c573800280bf 0x22e2ec823a80df) (w 0x9840258295003d 0x237a052c15f0c0a 0xe4099c8cd0a2e 0x35920dcc509014a)) (q (w 0x8ae47688e1004a 0xa540d141b98372 0x8be0c3817c845b 0x23b4470809f0c0e) (w 0x320dcc1b9045a 0x134c041423580de 0xb40ed40838096 0x52a016c00d11ce))) (q (q (w 0x8d4099814b87fa 0xcac11d41338456 0x8a42ec82ab050e 0xd40e6801c8457) (w 0x2ad201ac1b10d32 0x5941ed81cd8152 0x23a41b1868d03da 0x5a401a88990456)) (q (w 0x54c441802d0a12 0x6e4099802b001a 0x55c44f41ed8296 0x241211ec22b046b) (w 0x2384444823d01e2 0x4cc0f688ed0402 0xf5c1be40f18372 0x5643fd41339416))))) (q (q (q (q (w 0x37464f87d911d2 0x5ac44c804b04c2 0x1e7c0d6813a8373 0x11a4305822311d2) (w 0x4cc44c81b91106 0x4c1b4804b02d6 0x23841af80b30bb2 0xe0415887fa8267)) (q (w 0x3740d188e9012e 0xa1c47088e30166 0x374324888281bb 0x59a06ec013050e) (w 0x6c434c801d0232 0x37400b8899003b 0x3c400688e1005a 0x8a4359811c81bb))) (q (q (w 0x4c2ec860b0f06 0x223c185887a8233 0x6e60a580dc82cf 0xac412a834b1001) (w 0x7b6303809f0546 0x7b43ef82850299 0x98404f81970f7a 0xcc59980130bb2)) (q (w 0x65e08c87de829b 0x804078814d1112 0x53611a80331666 0x37600680dd0372) (w 0x6e644c81690069 0x7361ed84870399 0x88c47483630d1a 0x220c234860b0372)))) (q (q (q (w 0xb41aa822d0266 0x176400988e102a6 0x37606e80f10166 0x3406e814b029a) (w 0x321c04d81a281bb 0x26e06e800d00de 0x2d6c078c87f0005 0x37400680650456)) (q (w 0xeb40b081408267 0x3720a6c1110d32 0x4cc00e80f10c96 0x26e04d8647001a) (w 0x1be018806f1605 0x15b41f581ad1495 0x1bc4488b070d1a 0x9340c7406f86be))) (q (q (w 0x9840af803100f2 0x3bc0ad403186be 0x4ec1f38b510152 0x1a342fe856d0a9a) (w 0x1c4401888910f3e 0xd7c037860b0f06 0x2c0a037c5d90026 0x45a054c10d01e2)) (q (w 0x1e7c346854d01de 0x2c6c5828b0305fa 0x19400980a901e2 0x96c0f940a986be) (w 0x182c3c186b3021a 0x17b42ec806f0152 0x374006809b00ca 0x1178026))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,70126110081699705663848488),(1,134),(2,8782545832802514736971937229381663),(3,14430052535),(4,119860593524871),(5,68010305569527359680733237),(6,1835104),(7,1387146622072692741),(9,129),(10,1139534415145648214),(11,140202094542912),(12,3991994022093203360272890240148300787284803624),(13,130868802688602808906743815),(14,9371986446317801447464),(15,609136623815170812868958421032),(16,9408668240540165390376),(18,15101255881),(19,15033499744),(20,38388006850631809420754975),(21,1876169),(22,117656066457686),(23,118210453495943),(24,127005874962472),(25,2089175),(26,1135030814108909608),(27,569519521387264314457717989526),(28,127008022913064),(29,18933136630759960642339805321048183197428914314300999713669148),(30,55617340003327623834951720),(31,9076834030390317596806),(32,113945870635098975645376558),(33,1040457421293019176),(34,609136624442364624320559374376),(35,1013411083510226984),(36,128104648712232),(37,13490004008),(38,52),(39,1097852),(40,14093889002892570574913),(41,1416267478904515311246736807489320085568610333),(42,14430052551),(43,76776124561847853716602934),(44,96725429335512629555666989),(45,9003056068993060544552),(46,123708011634760),(47,2150098843603716468584700600049668),(48,123705729622056),(49,77380661339772681620938935),(50,2072663),(51,123708950962311),(52,1711506409751838827),(53,123315119551120690450546719),(54,9445881507353959432352),(55,41875367668411958172935549527544733736),(56,7748412838126312057478134301966387),(57,1135007165749575733),(58,1148544913942257870),(59,945824880326294207710267711535),(60,17047003262),(61,14161658060),(62,8560158546095391178792),(63,4564086920332895758612042070876214),(64,3568541203169923185706413887569797811804635167),(65,127008023060520),(68,1396149973036736519),(69,169328817643570),(70,569519521055222926080761659551),(71,77380661429844673161510952),(72,9445872513900345131069),(73,963876435411075158),(74,1302679),(77,69823878370055680606773288),(80,76169411005187944396685365),(81,42540448223623514603908113101105643655),(82,8560329692228354752552),(83,7932955736791659372584),(84,38386083324790181126901177746903703592),(85,8486470657790193360936),(86,422001312775082679229028229020206871420956),(87,1153061707440529568),(88,1153061707440709825),(89,67),(91,15638011944),(92,93696436957029485011869727),(93,9076766471448373223574),(94,1753254225954763819422961832527388271059811970501207703556),(95,1144037465621373086),(96,14429986856),(97,2386352620456510137487235483531733751923212317),(98,38689463569300470649593885),(99,8560194574342788775976),(100,9076811512392449597590),(101,106115691282591),(103,113945944534655914513539103),(106,15975456864322460164128),(107,968374537145335848),(108,1157525168114368566),(109,9445881510652963987496),(110,459419944321720360),(112,71946818293835833217536451380376756228),(113,316951037030921839252917887005),(114,71950712563533546491390608281228877855),(115,9408974508407926628392),(116,77077544427642687789269033),(117,138553901154409),(118,9371981943266587779113),(120,15503990985),(122,1031446924644360351),(123,6288175926842787762340842975961129),(124,93696436957034982704324649),(125,105559626096671),(126,38388006751547119590678545),(127,115457138711701986201788447),(129,968374535937130536),(130,1148544912062472232),(133,123709488111775),(134,1148544913673281576),(138,140202095419478),(139,571997212788087756248903491624),(140,4353900011494520037405),(141,117656200593472),(142,1387144422915194909),(143,12483698728),(144,114362699792424),(145,77380661366775036253364264),(146,123708011634728),(149,124826313813719212006162494),(150,1387138925356982277),(154,421971238626495623837783361260723659489286),(155,125905692565544),(156,5192925808547755276928947307544741),(157,14631420108),(158,571997214338024134393027690536),(159,633901773675207332047424323743),(160,140752589668545),(161,57178296066084),(162,63477898218318878034898707482677731369),(163,93696104699460626541699079),(165,1892567),(166,15101075615),(167,1878056573977665577),(168,12953526312),(170,2596440602764017376740107142537238),(171,15101255873),(172,4685941404821157568541),(174,100616522227752),(177,520002637065038459161836412635491219202101),(178,1148541615004549206),(179,1013409980038512694),(180,127008962355240),(181,123708548587560),(182,9408979022453518442679),(183,968380035106070568),(184,105565532897321),(186,11363464594523072831497),(187,16980385951),(188,35667148894162008299266077),(189,11363757329598632009769),(190,1031448024357462199),(191,139103523487844),(192,1035941177416278183),(193,2596457951153752716572166793347108),(194,316950433379767865217431019556),(195,1108009218089869462),(196,6789194543930004275240),(197,93096623288843112806801461),(198,93697322508866050958221362),(200,16980353230),(201,8560118009300698333224),(202,38388006918185803495940137),(203,69517588527873013701861429),(204,1044945626750705800),(205,109964048474176),(206,1148544913673666764),(207,1630359),(208,316948317205951512382005288977),(209,127005875159080),(210,1139536614907371703),(211,14161617033),(212,126038929274849019872845865),(213,1387177408398270493),(214,13758963752),(215,105561505374261),(216,12953460776),(217,76473782561670215486791873),(218,7708107969703015867665382482886701),(219,8412683672143465807902),(221,77379738971039950930772127),(222,74357498100874587929755688),(223,1148541613528064160),(224,1004420928095117408),(225,17046683745),(226,123707340349480),(227,38388006850631809420746781),(228,106115154313375),(229,109959619199048),(230,9445881511203122716879),(231,140202833682625),(232,86867928686625),(233,138551954997348),(235,1026940575633997924),(236,933445177628094913627862581301),(237,963838496421363776),(238,8620969961438447919338016628686895),(239,125352782102614),(240,126457326911588),(241,139646433263688),(242,138546787418184),(243,1835081),(244,126458199507046),(245,14362312732),(247,1139528361791193152),(248,1153061707843395647),(249,139646433460311),(250,945882908765635709908103430191),(253,100064014549046),(256,126452293746774),(258,13135108660027093065769),(260,14020097521898190446637),(261,117659959001142),(262,97318524297256),(263,86869875015710),(264,37783285762968656699187229),(265,76773504872009250451996700),(266,105561572687936),(267,123153758814294),(268,11879686184),(269,117660630089792),(270,2194628657982175306186017801505702528933220920623924314118),(271,139103322169405),(272,8456421404),(274,11437553313092724973609),(275,123315045764145496264917058),(277,4686036000755102965813),(279,9076829532289255268502),(280,1144031963700273247),(283,169328817643556),(288,13873091080593507090533),(291,1013428127148810399),(294,1122344),(296,855785096552431766),(297,101167351988264),(301,1387177409069375541),(304,12416639016),(305,940901227731352217086297808925),(307,314474552784620701765276704800),(317,96718788498638895130607647),(331,1416267478904535608512830372912762623734562845),(332,96718788507646094452588591),(349,4612217498713117335593),(353,118211393142943),(365,316951037731767506915908034592),(367,115459795182465138507391031),(369,14094456456996113440862),(372,105559827742784),(374,109963377385526),(375,7646760605861822893731833157378080),(385,576520132844363844),(386,71947061712476749553207377256276992041),(388,15034024023),(389,16980385985),(390,945846642134754414652547465271),(391,4021840609816753848364),(394,9003056068993060732969),(396,1143983578947231797),(398,4686036008454570442844),(399,905329640322883719),(403,100062269603894),(404,13422567452),(405,93394205601230858849075253),(407,4686036008454570442812),(409,864782941971464232),(412,945879886487989155487029649430),(413,118211393167519),(418,125358017413317),(426,128108608659496),(431,15638257704),(432,128108608430120),(435,1035945575865442438),(438,1387164214124494853),(439,609138438975003871660595593416),(442,4686036001856560750623),(455,1044931881580372008),(458,11363649248705133223965),(473,1153061707440578720),(502,123709756670111),(504,9335056925524334592086),(506,140754468692168),(526,122060220711062),(535,115457138711697588155244575),(542,4340727844093414899406471864746016),(552,262472305979671133941301526556),(562,115457138711701986202050622),(563,17047142519),(564,14362787959),(565,115457138711704185628008527),(588,96718788507646093580116000),(591,139103322087612),(593,11437373174605322534943),(610,15436906723),(615,17114833101),(617,127008023060615),(631,8412728730136951906404),(632,11806492703663698731025),(633,1035946125218472070),(635,106115154305160),(637,139102583849032),(677,7708216908426472981120777512722476),(678,9408974512256620175567),(699,7181353014),(703,9335178535360335151292),(708,2576175540341175298608779342889020),(709,2596440602763943589763812707000349),(711,11364158188450589630517),(726,140752589652113),(732,17047404663),(772,14020097521897922011165),(779,4722929490001362591773),(804,576517930935050293),(805,109964048392256),(832,14352044306644888551455),(843,127008492937366),(850,1035953271506542656),(851,1751958533056086060),(854,140752589668497),(857,3547445),(858,15436791927),(859,1769972931565568044),(863,1026930679089012800),(867,3547423),(870,1715941834692132968),(877,1032478867289171909012273487901),(881,1842030525603495980),(886,1153045214363123871),(890,9445881522749001416894),(891,6247591280041382783878643505922101),(895,3547447),(904,3547457),(906,1387164214124494889),(912,1144040762612105321),(914,38387674885799676314124319),(915,123709488029855),(918,15301918820),(925,316947712743041708916648173597),(929,3514721),(932,3416421),(936,3383655),(946,96718788498638893922623505),(957,1013430326641557663),(963,14093884498192089227295),(979,4722888959257204826150),(985,126459138875433),(995,13134545706772720951337),(996,169328817659957),(1009,1387144422915153961),(1031,77078356151936474907369655),(1034,123709488152735),(1038,316948317648849017134846967840),(1040,35062058795060036347797535),(1043,1139548160517578940),(1051,14362935393),(1087,127008694149255),(1097,96718788228421267818274845),(1098,138542827675701),(1109,125357748199465),(1113,51177630859696522518938014279056826374),(1124,1040449725516660871),(1144,88517128732700),(1163,123159665098806),(1168,14093884498192760234015),(1169,3416445),(1175,11437373172956055117855),(1179,3383679),(1186,1013411081899655304),(1193,55616122338037385077784606),(1197,127008022913159),(1198,14093884496543291547710),(1207,101709120978984),(1211,1040449725517078678),(1216,999917328266420359),(1220,314470321470415540720478142508),(1225,1153045214430568608),(1226,169328482099236),(1232,3088693),(1237,138003139313814),(1240,1044947826982305928),(1245,1153060607929049303),(1249,963858837386477632),(1254,3088705),(1255,2576128491667288936085707345477676),(1256,4686035992508094652447),(1281,14429642782),(1283,1144029764140458103),(1289,122060220711095),(1294,14899929271),(1296,316950433490362739825284775965),(1302,4686036001856426614844),(1312,1035953269224841246),(1327,9445881522749001547966),(1329,140204712960220),(1335,8302025743298712887456),(1337,1148541615004549255),(1338,1153061709319733421),(1344,1144019871287582878),(1350,9076694401758298259591),(1352,1044958822098567304),(1353,11437553330685045284895),(1354,1035937877672665142),(1356,123709957939393),(1357,8486484173537817460935),(1363,1035953270835454006),(1366,126457259827241),(1371,140200551833772),(1372,9371954918371362455710),(1378,422001315452576172962174286968881255194646),(1389,9445881522749001294014),(1390,1040455222471213192),(1398,38689980181744264451383349),(1400,316948317648849017134981283872),(1402,126457259827228),(1409,1144039663100477545),(1430,11437553318590417379350),(1432,139103657705574),(1433,17047535735),(1434,139102315454665),(1437,115461677007078480159449150),(1439,1143983582973763637),(1446,9076766473647195152519),(1448,140752589529248),(1453,138551887888471),(1460,905324692453458055),(1487,9076870068535266394247),(1501,8228216242957416915008),(1516,130307430351045),(1518,114852675792889672121196597),(1524,1035950524204638342),(1539,11437445230550093045801),(1550,135254360244374),(1553,107598678076772488547999780),(1559,572025879132880958),(1568,127008023060630),(1586,1950114167680049193),(1589,1108003719927685270),(1592,519972726879294638992658886025393591558188),(1602,96718788372538105295929375),(1603,109963377303606),(1607,123709488226439),(1608,851250705296973877),(1610,139103322169540),(1613,139102650998985),(1620,123705863176220),(1626,96718788372538105765789725),(1631,119860593524764),(1638,1144040764491153513),(1643,11806488200064943783967),(1663,109963444936776),(1669,51177630859696522518938014278855401478),(1670,71946818293835833033059999595735785478),(1674,125908712800453),(1682,981897982156275784),(1708,1022421581367271574),(1714,126459139653737),(1720,139103053660188),(1729,1387144423049437213),(1732,1008859097451700277),(1747,16980336836),(1758,864791188107345973)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2506578 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x128c08b825b100d 0x182c3c186ff0d66 0x8a42ec80130152 0x3404d806500de) (w 0x1922037c0dd0bda 0x23a054c013112a 0x21ec448808f8d22 0x3404d80650062)) (q (w 0x672018c06f01ba 0x2b740d688a706a6 0x2c0a08bc04b02d6 0x229a099c6bf011e) (w 0x7c4497401d803a 0x4342a687f306de 0x1a3406d85fd0ada 0x182c3c186ff003a))) (q (q (w 0x4c1af81170266 0x1942f684090bb2 0x26c03780310486 0x68a00ec0dd001a) (w 0xc9a018c043033e 0x2d6a021c4c7084e 0x19401880430456 0xc600e802b01ba)) (q (w 0x1940b480350c95 0x374006801d0056 0x73403a40318062 0x109c0f140358d1a) (w 0x741aa84c7006a 0x7601880dd001a 0x1f42018c24d0169 0x29cc1b340358356)))) (q (q (q (w 0x1a34073837d00c6 0x12c1f580b7035a 0x1f7c0e389070087 0x3459881c51002) (w 0x102400e81e9050e 0x8ac0f4406381ba 0x2fa2037c8890812 0x1bc48380e714e6)) (q (w 0xfac05b81ad06fa 0x34204801d1662 0x18e031804b01ba 0x74031842711a5) (w 0x23c483406381ba 0x222404a880113a2 0x4440a881250062 0x2cc40f48063113e))) (q (q (w 0x374204800d003a 0xd840528882803b 0x52c41b40638106 0x1094272801d00c6) (w 0x72031c4e5003a 0x1d6272806f884a 0x17bc00e80130101 0x26e21481ca8103)) (q (w 0x296272801d00ea 0x55423180850d2d 0x20dc3eb810101c6 0x139400e80130852) (w 0x18c05282ab0bde 0x13242528588814b 0x41400140b584ce 0x1094052808311d2))))) (q (q (q (q (w 0xb6a06dc4e5003a 0x17640098101050a 0x8e405a860a81c7 0x7ac14381d90656) (w 0x176400988df01c6 0x8a4272801d0166 0x294041802b0bde 0x109403180db0556)) (q (w 0x72031c4e5003a 0x2960e584e50852 0x18c05280830235 0x1e40c940a580ea) (w 0x2d618f800280f3 0x7444c80830335 0x36e03a806309ca 0x41627283290039))) (q (q (w 0x20dc49b816f0619 0x41430487890852 0x54405284e5003a 0x49c03e410581b6) (w 0x12c1b087d91442 0x36c0a881050106 0x139400e80130c1e 0x1f61148075014a)) (q (w 0x304082c8370039 0x64a086c0db09ca 0x5440d886950272 0x20c025836111ce) (w 0x1f406d810d0056 0x1d405286470486 0x226401c887a80fb 0x12c09e88828073)))) (q (q (q (w 0xe4086802b0106 0x18c03a807d12de 0x26419d80ba8073 0x2d441d98d2480c7) (w 0x1d634681090dda 0xa1c03a88210ff1 0x109c44b88db11b2 0x1942ec8837001a)) (q (w 0x1bfc3598ac480eb 0xc404285d90f06 0x1c8203ec1510222 0x182a041c039011e) (w 0x3434c808300fa 0x4c0328075106e 0x90c01c86b50bb2 0x17642888aec80eb))) (q (q (w 0xb203ec2870026 0x1e0c35988370b1e 0x8040e585110c16 0xe435a85d900ea) (w 0xbac08d40758026 0x32a434680ae8107 0x182c3c186b30356 0x176400988a70d4a)) (q (w 0xe403280a90056 0x153423e81d6811f 0x333428580e7035a 0x1094006808f0a12) (w 0x1d401580390d6a 0x2292037c06500de 0x1bc075808f8152 0x32037c0650072)))))) (q (q (q (q (q (w 0x1bc03a80a582d6 0x1acc2c7406f884a 0x77c285860b0f06 0x1bc10080750056) (w 0x4c01c86b50bb2 0x2bc6c181ea815f 0x182c3c186b31132 0x1d401581df0a16)) (q (w 0x80400986b50bb2 0x1bc041803900de 0x1bb45a8806c80df 0xa036c68d0212) (w 0x13042a540758246 0x1d42b180190b52 0x80c340868d0eba 0xbcc17b80198546))) (q (q (w 0x1fe407784f104f6 0x11c0e282530f6a 0x109c44088db04c2 0x1c44491875100d2) (w 0x182c3c187790eee 0xa1c03285d90026 0x846ac805a80eb 0x8613085e519fe)) (q (w 0x2adc09b8219071d 0x1c8413082530042 0x14246b28a950a22 0x41441b800d00ea) (w 0x1bc01c86b50c96 0x32010c06516b6 0x229c43d84250086 0x84032806f0072)))) (q (q (q (w 0x29cc5f4837c80b7 0x109400680e707d6 0xe444880b7035a 0x84025806500de) (w 0x2dc021807880eb 0x20740fb82610096 0xa1c03285d90026 0x34130825301de)) (q (w 0x1ad4010805b084a 0x333202dc0750072 0x1094006805b0086 0xac032803900ea) (w 0x6640de40438042 0x16e05b82610096 0x10c10589110c02 0x86032806f0042))) (q (q (w 0xc22021c06f190d 0x10e0108043024a 0x1d644881cf122d 0x49403cc4250019) (w 0x1bc0218075015f 0x6440e40218042 0x3bc278827b087a 0x71412987b70ff6)) (q (w 0xa1c41b88dd008e 0x220c13088e311d2 0x248c3c1871100de 0x182c3bb87510ef2) (w 0x8410081cb0a22 0x4c01c86b50bb2 0xa7c262880e8033 0x15fc03d8a6314ea))))) (q (q (q (q (w 0x1bd452f8adb07e2 0x1f641428cb50546 0x180400984cf0d0e 0x10e30c85e31132) (w 0x1e0c388806f1106 0x8040e585110c16 0x4c01c86b50bb2 0x23a444c801911ce)) (q (w 0x226400c802d0042 0x23a4300805b0042 0x20c03780211106 0x31422840198042) (w 0x14d41d1847308de 0xcbc5168c2f15e2 0xa1c05985d90026 0x1843da40218556))) (q (q (w 0x1fe43eb805b81fa 0x192c4e880210a22 0x10940068c87003a 0x2d6c00c80390d6a) (w 0x109c3fc406180ca 0x25464389d100df 0x109400681110062 0x2d6c03081510032)) (q (w 0x1acc01a406180ca 0x182c01080758f06 0x8621285d90026 0x13bc08484050969) (w 0x142c54881ad07d6 0x274401085091482 0x1094006801d0096 0x1ad400c80610056)))) (q (q (q (w 0xfb403f40218072 0x24dc3c387f10212 0x6b41f58777088a 0x2a9c143860b145a) (w 0x1094006802110f6 0xe435a85d90026 0x86030802b0032 0x18401084250149)) (q (w 0x194047820a8043 0x1ec0a880b480f7 0x1e0c37f8a93100e 0x84075820b0c16) (w 0x1ad42ec801300c2 0x8603280190072 0x714325802900dd 0x98412981af01de))) (q (q (w 0x8400c8425001a 0xccc00080c680c3 0xac1308243016e 0x601080610096) (w 0x11244e7893718e1 0x80c15387770a8e 0x182c1978a2d03fa 0x1764009881d15e2)) (q (w 0x1ffc520860f0166 0xa440187c50f4a 0x11c0e281af0002 0x3bc212801d001a) (w 0x1ad4030802b04a6 0x8413080190072 0x201a000c021015e 0x340e287e502b2))))))) (q (q (q (q (q (q (w 0x8400c88a5084a 0x19401c800101d6 0x1922000c021015e 0x233401588df0a16) (w 0x76143801300fa 0x94c3fd80ef19ad 0x1c4441b88dd038a 0x2334288860b0f06)) (q (w 0x98414385d90026 0x64470801d1106 0x8600080390d6a 0x237c07780c30fb1) (w 0x984010802b04a6 0x1ad4059801d1106 0x447088e30032 0x634018401d8072))) (q (q (w 0x1e0c37f88371386 0x4c46685110c16 0x238400c86b50bb2 0x7444c81510072) (w 0x185a010c2290002 0xac46f87d90a16 0xe447080130042 0x20dc04940218002)) (q (w 0x7444c80211106 0x113402940298002 0x13dc3ec80ef0ff6 0xa41b4804b04a6) (w 0x54401088830126 0x64059801d1132 0xe400088e111c6 0x8608c81ea803b)))) (q (q (q (w 0x2334288801d1132 0xe435a800111c2 0xa418581e68053 0x400e88e7119a) (w 0x142c35a80208053 0xa401588df11c2 0x8601c8001003a 0x3fc19c813100bd)) (q (w 0x1fec118899506da 0x22640ed8151016a 0x1acc49b81dd0042 0x1e0c3bb877f0dfe) (w 0xa401588df0482 0x1ad405980130452 0x238447180190c8e 0x400e88e70072))) (q (q (w 0x7441b802c8043 0x57402740298002 0x1fec151809704a2 0x17641428159087a) (w 0x3bc3ec80190d6a 0x84105826104a6 0xac46f850b003a 0xe400088e10052)) (q (w 0x84014836900ae 0x191c000801d11ce 0x6d437140018032 0xac4392806b019e) (w 0x183c05985d90026 0x248c3c18711050e 0xcc0e140198ef2 0x85418c87c8803b))))) (q (q (q (q (w 0x1e0c359840903f6 0xcc59985d90c16 0x8600080130072 0xa65dd80550839) (w 0x872023c01301a9 0x1922027c0030022 0x14e03a88a5043e 0x1ddc49b86b302c5)) (q (w 0x1e0c37f8b2d010a 0x22c6c480a9004a 0x182c3c186b30452 0xe40198b330bb2) (w 0x21ea030c0010026 0x280c014406b80ea 0xa61fe8b350fe6 0x11b407f805f0671))) (q (q (w 0xdb44ca81310052 0x8a40ee806b114a 0x228443d889705d2 0x1bfc3bf80b3113e) (w 0x1ddc49b87830d66 0xcc59985d90c16 0x8400980390002 0x18243e740298852)) (q (w 0x248c3c186b304b6 0x176430580290ef2 0x8401c80331666 0x260202fc0130002) (w 0x32fc035c003091e 0x62c3e287d70676 0x10a41fe86b30152 0x2cb40428b3b0232)))) (q (q (q (w 0xa415587830dfe 0x182c3bb89370042 0xe40198b330bb2 0x1f72037c0010026) (w 0x7942f186430a9e 0x12a422283a30606 0x3c374820707a2 0x77405e89890d6e)) (q (w 0x3214236842f010e 0x9e403780fb0102 0x2140458b3b04ee 0x164596808908ca) (w 0x2cc11482ab0232 0x1b1c37f87110efe 0x1e043a187830d66 0x24dc01480510852))) (q (q (w 0x2ccc2ec860b0eee 0x102401080390066 0x3e02f80130002 0xbbc1538047009d) (w 0x1f3c6de8101196a 0x3c44483270982 0x1024214802900a2 0x24dc3a887830e22)) (q (w 0x2ccc2ec860b0eee 0x400980390066 0x5dc3f8400f8042 0x18444787cf02b2) (w 0xa6007800d0042 0xe8c1588019185d 0x2f742ec82870c5e 0x1de449180130c1e)))))) (q (q (q (q (q (w 0xa8c14b87ce8033 0x4242428a6f011a 0x111400c87f1102a 0x96c03b82870c5e) (w 0x2cc02880290c1e 0x1de449187830d66 0x17643058777126e 0x4c01c80331666)) (q (w 0x9420480dd0042 0x86000800f001a 0x34010805310f5 0x2ccc2ec860b001e) (w 0x4c01c80010066 0x864dd81ba801f 0x96285802b0fb9 0x38c012803915e9))) (q (q (w 0x3c01c80e30fbe 0x9e0258026804b 0x9c1f580550241 0x1f5c01280278002) (w 0x102401280dd0a22 0xb6a014c00f0002 0x4c014828501e6 0x1a4c01040298bb2)) (q (w 0x9c46c88cf0ff2 0x9406e85110052 0x3c00084090072 0x2a540158aa68043) (w 0x8401c800f0053 0x144428582e88043 0x8401c8047913e 0x9c57a4021801e)))) (q (q (q (w 0x139c095404f8072 0x13c449858b0e16 0xe40198b330026 0x102406e82ab050e) (w 0x16c57a404f8002 0x13c01388cf0ff2 0xe401280dd0a22 0x8400780010812)) (q (w 0x11c00780390052 0x1c82010c00f0072 0x3c0108ccd0056 0x3e00080330072) (w 0x3c010c0c10001 0x960008007001f 0x44c10684d70079 0x2fc20382e7068a))) (q (q (w 0x2ae400f85bb0466 0x9340ae8a8d01be 0x2ac50e8c1d18d6 0x12841fe803109e6) (w 0x181c13080330072 0x9e000800f013e 0x62400f8a810091 0x984019815d014e)) (q (w 0x4007809f0c0e 0x35c119811e803f 0x3c000815d003e 0x3c000803909e6) (w 0x7e012824d019a 0x40c07786f715e1 0xcc59985d90026 0x27c30382610072))))) (q (q (q (q (w 0x32014c001001e 0xa2018c025004e 0x23c4142860b1342 0x4c126810312a6) (w 0xe40198b330bb2 0x4007809f04c2 0x7e00f8025004e 0xfac1bf833f0e59)) (q (w 0x98402580c9008a 0x3c303809f0a12 0x102425080dd0a16 0x5f46b240258002) (w 0xe40188187004a 0x4007809f0c0e 0x1f7a000c021003e 0x43e787d101f2))) (q (q (w 0x36f463282e8801f 0x17643058783050a 0xc9a00fc0130002 0x7c3248237025e) (w 0x1e0c35986ff001e 0x4c00085d90c16 0x3e019846706d2 0x854114811d0441)) (q (w 0x1acc204800f03f6 0xcc233860b0f06 0x3e62080130bb2 0x3e007809d0005) (w 0x14424c82851a15 0x405985d90026 0x24dc3c186b30e22 0x3e40cb401f8eee)))) (q (q (q (w 0x176430587830dfe 0x119c17680130002 0x3c0a5819b0066 0x3400784090136) (w 0x74400f8328801f 0x101a00fc0110812 0x22542f280f51ae2 0x1c5411d811d0fba)) (q (w 0xfc0c08071003e 0x1acc00085d90026 0x31ac60e8777126e 0x118c303809f07fa) (w 0x7e3c18007143a 0x182c00f895b0005 0x3c00985d90bd2 0x66c003800e803f))) (q (q (w 0x7e414c4007803e 0x32007c0010026 0x7447a4007800e 0x3432003c0070066) (w 0x2bc440e878303aa 0xc50380110c16 0x2cc2ec801307fa 0x15dc04f80330002)) (q (w 0x7614284090486 0x2cc2ec800f1165 0x6a00fc0010fc6 0x34c0688a13068e) (w 0xbc44ae817308c6 0x1ddc49b82b10e4a 0x15dc388801f046e 0x8ec2d584090486)))))))) (q (q (q (q (q (q (q (w 0x17a430587830d66 0x6e00980010bb2 0x28412d80190fe1 0x1ddc49b80510d66) (w 0x1e0c3888895001e 0x4c2ec85e90c16 0x56400c87e4803f 0x1e0c3888895001e)) (q (w 0x4c2ec85e90c16 0x6dc04f822e801f 0x7c303800f029e 0x1de400384a1112a) (w 0x182c3bb893700a2 0x102400085d90bd2 0x4b4070400f8026 0x1acc05981590f9e))) (q (q (w 0x17642f4860b0f06 0x1fc200cc0130002 0x642f487c50232 0x182c3bb893700a2) (w 0x6600985d90bd2 0x209a00fc49f0191 0x2464a817d17b2 0x27c3038187191e)) (q (w 0x24dc59d801f0006 0xac404f86070eee 0x4c2ec85e90c16 0xbc40ba801a8013) (w 0x1c44158800904ee 0x17a430587830d66 0x3c00980010bb2 0x2620480070032)))) (q (q (q (w 0x6e00080130341 0x1f141ca81a50ffd 0x1acc00780190012 0x4c2f4860b0f06) (w 0x1c20480010bb2 0x2244079801c8013 0x83c11082850e76 0x10242ec80130012)) (q (w 0x8c00140098066 0x2054007c171128a 0x400380090132 0x2600380090e4e) (w 0x4d430a827d0db5 0x51c1248143010e 0x1de40598229057a 0x17a430587830dfe))) (q (q (w 0x6600980010bb2 0x1de40d7817d0351 0xcc45385e90c16 0x2400980010bb2) (w 0x1c04f8607030e 0x22743e3889e803b 0x32540be895b066e 0x17a430587790e92)) (q (w 0x61c00980010bb2 0x2294003809f0c0e 0x1fcc00c887b003a 0x228401988a70fa2) (w 0x2004c0030012 0x2404c8815001e 0x1c0048727000e 0x23240f08aac800f))))) (q (q (q (q (w 0x4289851907fa 0x1c004c003013a 0x144c28c81e0800f 0x221405c87fc801f) (w 0x76000821711da 0x449080190159 0x24dc3c186b30dfe 0x364048401f8eee)) (q (w 0x1824685854501ee 0x221c3e7812f1846 0xcc00080b30bb2 0x1ffa010c00705d6) (w 0x16cc0108c65003e 0x1acc00382eb183a 0x743bc89230e92 0x4420487830dfe))) (q (q (w 0x51401582e31356 0x182c3bb8751126e 0xcc23380010bb2 0xd6404e841d08c6) (w 0x31940fd40118026 0x1e0c204801103be 0x176401984670c16 0x4601580130002)) (q (w 0x222400cc0190fbd 0xb8c0088801120e 0xd6404e841d08c6 0x17643058777126e) (w 0x4601984670026 0x301c63282bd0ffd 0x7e3c186ff0002 0xa00cc9010031)))) (q (q (q (w 0x134c00140118022 0x84a008c0110043 0x1a64231899304c6 0x182c3bc89231532) (w 0x4c2ec803308ce 0x183c00380110222 0x1e0c37f80f70047 0x4c2ec84670c16)) (q (w 0x4418580010066 0x3940fd4025800e 0x94486820f120e 0x1acc37f840901ee) (w 0xcc233860b0f06 0xc2c00980010bb2 0x2a012c0070022 0x2e0038a9910fe))) (q (q (w 0x59a013c011004a 0x1c17580270046 0x2c0fd40238022 0x102400880250046) (w 0x1c01780028017 0x4007800b0023 0x62c0e9400b8042 0x16f4247813b0e2a)) (q (w 0xcec0008b4d1302 0x3e1fe82290016 0x1e0c0008c6511f9 0x1acc00780028043) (w 0x31943ee400f8f06 0x4015800f0c12 0x3e3bc89230f06 0x4076806b0275)))))) (q (q (q (q (q (w 0x8e005833b0066 0x4c2ec800f0c15 0x369c64d813a801f 0xea012c00b0676) (w 0x9444786090412 0x221c44487c7066e 0x1c17580b3001e 0x814491800b019a)) (q (w 0x182c3bc87490046 0x4c01984670bb2 0x3194475400f8002 0x1e0c011800f110a) (w 0x119c00085d90c16 0x77a007c0130066 0x3c0fd8c650046 0x176430587830812))) (q (q (w 0x4c01984670002 0x91c00580991882 0x1eca007c0070016 0x26c2011c0010046) (w 0xd5c4bb8063034e 0x26428480230c06 0x72400740238016 0x1c00581070046)) (q (w 0x7c05180028017 0x1a541fa830b0066 0x2002007c00b000e 0x1764305800f0032) (w 0x1e0c37f80f70026 0x176401984670c16 0x79a007c0130002 0x301c1518037090a)))) (q (q (q (w 0x2c00088d9120a 0x41c04c87830dfe 0x324409f4019800e 0x178c34a81070026) (w 0x32c2ab81b2803f 0x31ac54d80370b7a 0x117c0c882c3092a 0x1a542f183f5003e)) (q (w 0x26400583fd0032 0x182c00cc007020e 0x119c00780130bb2 0x4a44ca400f8066) (w 0x241c00c820f000a 0x1acc204800f121a 0xcc233860b0f06 0x1600980010bb2))) (q (q (w 0x1ddc49b800b05bd 0x3e00985d90c16 0x102400781570039 0x182c3c186ff000e) (w 0x4c2ec803308ce 0xe64187400f800a 0x123c113813b063a 0xad401b86e3092a)) (q (w 0x319423587a70546 0x17640098149180e 0x1ddc49b800b0166 0x411286b302f6) (w 0x26430787830dfe 0x234a00cc007020e 0x2c250801903ce 0xc3c222831c8033))))) (q (q (q (q (w 0x34541cc85e5080e 0x125424781c111d6 0xa8c15a8037090a 0x2c2ec8c0718ca) (w 0x411286b302f6 0x41c04c87830dfe 0x7600c83fd000e 0x6400e810b11d9)) (q (w 0x182c002800f000e 0x4c2ec803308ce 0xcc59f808a801f 0x1400787830d66) (w 0x176401984670c16 0xbb2002c2290026 0x2212005c0050016 0x14003800b02ae))) (q (q (w 0x1600480110296 0x143fd8065100d 0x84632817e800f 0x263c180050002) (w 0x7aa005c0050435 0x1e0c38882a91126 0x1400985d90c16 0x20dc0158008801f)) (q (w 0x14234860b0416 0x7aa004c0130bb2 0x4c1558305050a 0x4600280010bb2) (w 0x5200cc06d1221 0x44002801900ca 0x3c0038009001a 0x11a430587830016)))) (q (q (q (w 0x1410580130bb2 0x3e01588368017 0x34549814d000d 0x1bfc00282eb03b6) (w 0x4c2ec860b0f06 0x4440df8b5a800f 0x76c0f7800703e6 0x2c1758009001a)) (q (w 0x1e00284690416 0x182c3c186b304b5 0x1acc01a80130bb2 0x1764234860b0f06) (w 0x260028013000e 0xc9c00284271105 0x11a4004887b0576 0x260038001000a))) (q (q (w 0x1de449186090fb1 0x4c2ec860b000a 0x109417580050236 0x1fe401587fe8017) (w 0x118c1ba87fa8023 0x1434c8141029a 0xbac08d800b001a 0x31940084015800a)) (q (w 0x17643058783029a 0x3421380130002 0x1e0c37f8a930016 0x5400985d90c16) (w 0x50405881e28033 0x109c00a401d8d32 0x1423480070012 0x54632801c802b))))))) (q (q (q (q (q (w 0x42ec860b0f06 0x64005800d0026 0x1423480070012 0xc9c039814e8013) (w 0x11a43058779084e 0x189400980010bb2 0x240028883000e 0x26002802c800f)) (q (w 0x2e002800f0019 0x10a402b83950fb1 0x1447380070486 0x182c3c186b30c8e) (w 0x4c00085d90bd2 0x34473800b02fe 0x2734120400b800a 0xac0b6817f0086))) (q (q (w 0x1408a85e30026 0x1c00588e9106e 0x2e002800d11ce 0x22007c02b02fd) (w 0x1f62004c00b0942 0x61415d400b800a 0x20dc01588df025e 0x42ec8013089a)) (q (w 0x560058009000a 0x42dc80e90d69 0x113c0204019800a 0xa4c00eca2d03ea) (w 0x1e0c38884c70012 0x17643058777126e 0x2c01580190026 0x2d4200fc015001a)))) (q (q (q (w 0x1a343568165021e 0x6c3db801f11d2 0x34005802b0032 0x1eda00cc005002a) (w 0x1a343b284450b5a 0x168c2dc870d0306 0x4bc15d814f0b4e 0x1764009801911be)) (q (w 0x2400582930002 0x560028015001a 0x46c2dc86cd0c11 0x242ec8013002e) (w 0x1c44c80930016 0x1e4004c015000a 0x5600281ea8017 0x2401584270fad))) (q (q (w 0x242f682bb0fba 0xa00ac0150002 0x2200bc25f16d2 0x1f4400b87d7084e) (w 0x1c00a800b1952 0x22941ca81e4802b 0x17b430587830d66 0x19400980010bb2)) (q (w 0x1c02e80150012 0x1c4400e40178016 0x182c3bb89370f06 0x4c2ec80090bda) (w 0x16ac08e40198526 0x7fc353875d0a96 0x8440bc82a5055a 0x1e0c359806d0022))))) (q (q (q (q (w 0x78c032892300d2 0x53c02e82e90032 0x5400b82930016 0x242f6860b0ef2) (w 0x1c00980010bb2 0x13ea003c009084e 0x146428d8005001e 0x237a004c001000e)) (q (w 0x146c00288cd0056 0x2e00080070a32 0x534008400f884a 0x78c0ca89d105d2) (w 0x144c0158aad01d2 0x146428d800903ca 0x340058001000e 0x1eca009c005001e))) (q (q (w 0x4c00ac8ab01e2 0x3c0068001000e 0x2c0e387d68027 0xc9c02e82e9050e) (w 0x78c00481e50026 0x340158aad01d2 0x146c28c8005001e 0x1bb2002c001000e)) (q (w 0x2e7c68a877b0b0e 0x424001831500ce 0x130c30280050022 0x142401585e5155a) (w 0x4c193800f001a 0x400385190a36 0x1c007800d002a 0x4d0002)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h60 h74 h76 h106 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506578 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3974,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1194,(R u121 Z2102 121),(R u121 Z3038 121)⟩,⟨⟨Z404,Z4053,Z404,Z404⟩,Z1510,Z2413,Z3280⟩,⟨⟨Z793,Z4148,Z793,Z793⟩,Z1639,Z2643,Z3589⟩,⟨Z1020,(R u37 Z1878 37),(R u120 Z2888 120),Z3863⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3992,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1227 120),(R Z2220 u108 108),(R u121 Z3144 121)⟩,⟨⟨Z555,Z4073,Z555,Z555⟩,(R (R Z1551 u78 78) u90 90),Z2435,Z3319⟩,⟨(R u85 (R u65 Z868 65) 85),Z1657,Z2677,Z3663⟩,⟨(R u85 Z1064 85),(R u37 Z1911 37),(R u57 Z2918 57),Z3892⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4015,(R u76 Z175 76),(R u76 Z175 76)⟩,(R (R Z1314 u10 10) u28 28),(R u101 Z2322 101),Z3208⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u78 78),Z4093,(R (R (R Z666 u69 69) u73 73) u78 78),(R (R (R Z666 u69 69) u73 73) u78 78)⟩,Z1574,(R u57 Z2490 57),Z3456⟩,⟨Z936,(R u106 Z1752 106),(R u101 (R u85 Z2745 85) 101),Z3759⟩,⟨(R u85 Z1105 85),(R u101 Z1987 101),(R u121 Z2937 121),Z3916⟩⟩,⟨⟨⟨Z331,(R Z4034 u90 90),Z331,Z331⟩,(R u76 Z1428 76),(R Z2379 u78 78),Z3257⟩,⟨⟨Z764,Z4126,Z764,Z764⟩,Z1599,Z2592,Z3524⟩,⟨Z972,Z1811,Z2804,Z3816⟩,⟨(R u21 Z1143 21),Z2048,(R u121 Z2977 121),(R Z3955 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3980,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1206 u56 56),Z2170,(R u60 (R u44 Z3069 44) 60)⟩,⟨⟨Z528,Z4058,Z528,Z528⟩,Z1514,Z2417,Z3293⟩,⟨⟨(R u76 Z810 76),Z4158,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1643,Z2647,Z3608⟩,⟨Z1036,(R u101 Z1891 101),(R u120 Z2899 120),Z3873⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1239 57),(R u60 (R u44 Z2240 44) 60),Z3172⟩,⟨⟨(R u76 (R u74 Z592 74) 76),Z4079,(R u76 (R u74 Z592 74) 76),(R u76 (R u74 Z592 74) 76)⟩,Z1559,Z2459,Z3325⟩,⟨Z894,(R u37 (R u1 Z1672 1) 37),(R u120 Z2685 120),Z3689⟩,⟨(R u85 Z1069 85),(R u101 Z1934 101),(R u57 Z2923 57),Z3899⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4019,(R u76 Z185 76),(R u76 Z185 76)⟩,(R Z1364 u28 28),Z2339,Z3215⟩,⟨⟨(R Z694 u10 10),Z4101,(R Z694 u10 10),(R Z694 u10 10)⟩,Z1584,Z2554,Z3488⟩,⟨Z945,Z1773,Z2771,Z3776⟩,⟨(R u85 Z1109 85),(R u101 Z1998 101),(R u121 Z2941 121),(R Z3942 u78 78)⟩⟩,⟨⟨⟨Z345,(R Z4038 u90 90),Z345,Z345⟩,(R u21 Z1449 21),Z2389,Z3261⟩,⟨⟨Z772,Z4132,Z772,Z772⟩,Z1605,Z2615,Z3546⟩,⟨Z983,Z1818,(R Z2829 u56 56),Z3825⟩,⟨(R u85 Z1157 85),(R u120 Z2053 120),(R u60 (R u57 Z3000 57) 60),Z3961⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3984 u90 90),Z88,Z88⟩,(R u120 Z1217 120),Z2181,(R u57 Z3112 57)⟩,⟨⟨Z532,Z4064,Z532,Z532⟩,Z1518,Z2424,Z3300⟩,⟨⟨(R u76 Z822 76),Z4167,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1648,(R u60 Z2655 60),Z3619⟩,⟨Z1040,(R u101 Z1896 101),(R u120 Z2906 120),Z3879⟩⟩,⟨⟨⟨Z141,Z4002,Z141,Z141⟩,(R u57 Z1251 57),Z2299,Z3183⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4085,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,Z1563,Z2476,Z3337⟩,⟨Z901,(R u101 (R u65 Z1698 65) 101),(R Z2697 u124 124),Z3722⟩,⟨(R u21 Z1077 21),(R u101 Z1939 101),(R u57 Z2929 57),Z3904⟩⟩,⟨⟨⟨Z261,Z4024,Z261,Z261⟩,Z1388,(R Z2351 u42 42),Z3233⟩,⟨⟨Z731,Z4106,Z731,Z731⟩,Z1588,Z2566,Z3509⟩,⟨Z957,Z1796,(R u120 Z2791 120),Z3784⟩,⟨Z1129,Z2026,(R u121 Z2945 121),(R Z3946 u78 78)⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z4043 u90 90),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1481 85),Z2398,(R u60 Z3265 60)⟩,⟨⟨Z779,Z4136,Z779,Z779⟩,(R Z1628 u28 28),Z2620,Z3568⟩,⟨Z989,Z1854,(R u120 Z2839 120),Z3839⟩,⟨(R u85 Z1169 85),(R u120 Z2057 120),(R u57 Z3010 57),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3988,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1221 120),Z2214,(R u121 Z3132 121)⟩,⟨⟨(R u76 Z545 76),Z4069,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1525,Z2428,(R u120 Z3310 120)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1653,(R u60 Z2662 60),Z3641⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1905,(R u120 Z2910 120),Z3883⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4007,(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1310 u28 28),(R u101 Z2313 101),Z3204⟩,⟨⟨Z621,Z4089,Z621,Z621⟩,Z1570,Z2485,Z3351⟩,⟨(R (R Z930 u66 66) u90 90),Z1728,(R u37 (R u21 Z2719 21) 37),Z3742⟩,⟨(R u21 Z1083 21),(R u37 Z1970 37),(R u121 Z2933 121),Z3909⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z4028,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,Z1392,(R u106 Z2366 106),Z3237⟩,⟨⟨Z748,Z4112,Z748,Z748⟩,Z1595,Z2588,Z3517⟩,⟨Z968,Z1800,(R u120 Z2795 120),Z3791⟩,⟨(R u21 Z1133 21),(R u120 Z2043 120),(R u60 (R u57 Z2950 57) 60),(R Z3951 u78 78)⟩⟩,⟨⟨⟨Z400,(R Z4049 u90 90),Z400,Z400⟩,Z1501,Z2404,(R u60 Z3271 60)⟩,⟨⟨Z786,Z4142,Z786,Z786⟩,Z1633,Z2630,Z3574⟩,⟨(R Z1013 u28 28),(R Z1866 u108 108),Z2849,Z3859⟩,⟨Z1187,(R u57 Z2083 57),(R u57 Z3014 57),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3975,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1196,(R u106 (R u74 Z2152 74) 106),(R u121 Z3039 121)⟩,⟨⟨Z405,Z4055,Z405,Z405⟩,Z1511,Z2414,(R u60 Z3283 60)⟩,⟨⟨Z797,Z4149,Z797,Z797⟩,Z1640,Z2644,Z3591⟩,⟨Z1021,(R u37 (R Z1888 u5 5) 37),(R u120 Z2889 120),Z3864⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3993,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1228 120),(R Z2221 u108 108),Z3155⟩,⟨⟨Z556,Z4074,Z556,Z556⟩,Z1553,(R u44 Z2436 44),Z3321⟩,⟨(R u85 (R u65 Z873 65) 85),Z1658,(R u120 Z2679 120),Z3665⟩,⟨(R u85 Z1065 85),(R u37 Z1913 37),(R u57 Z2919 57),(R Z3896 u78 78)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4016,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1341,Z2325,Z3209⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u78 78),Z4094,(R (R (R Z669 u69 69) u73 73) u78 78),(R (R (R Z669 u69 69) u73 73) u78 78)⟩,Z1580,(R u121 Z2516 121),Z3458⟩,⟨Z941,(R u106 Z1755 106),(R u101 (R u85 Z2746 85) 101),Z3762⟩,⟨(R u85 Z1106 85),(R u101 Z1995 101),(R u121 Z2938 121),Z3917⟩⟩,⟨⟨⟨Z333,(R Z4035 u90 90),Z333,Z333⟩,(R u76 Z1437 76),Z2382,Z3258⟩,⟨⟨Z768,Z4127,Z768,Z768⟩,Z1600,Z2593,Z3525⟩,⟨Z979,Z1813,Z2806,Z3817⟩,⟨(R u21 Z1144 21),(R u120 Z2049 120),(R u121 (R u106 Z2978 106) 121),(R Z3956 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z3981,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,Z1213,(R u44 Z2175 44),(R u60 (R Z3074 u28 28) 60)⟩,⟨⟨Z529,Z4059,Z529,Z529⟩,Z1515,Z2418,Z3294⟩,⟨⟨Z813,Z4159,Z813,Z813⟩,Z1644,(R u60 Z2649 60),Z3614⟩,⟨Z1037,(R u101 Z1892 101),(R u120 Z2901 120),Z3874⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3999,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1242 57),(R u44 (R (R Z2245 u12 12) u42 42) 44),Z3179⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z4080,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,Z1560,Z2464,Z3327⟩,⟨Z896,(R u37 (R u1 Z1677 1) 37),(R u120 Z2686 120),Z3701⟩,⟨(R u85 Z1073 85),(R u101 Z1935 101),(R u57 Z2925 57),Z3900⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4020,(R u76 Z187 76),(R u76 Z187 76)⟩,(R Z1365 u28 28),Z2343,Z3220⟩,⟨⟨(R Z697 u10 10),Z4102,(R Z697 u10 10),(R Z697 u10 10)⟩,Z1585,Z2562,Z3500⟩,⟨Z946,Z1782,(R Z2776 u56 56),Z3778⟩,⟨(R u85 Z1110 85),(R u101 Z1999 101),(R u121 Z2942 121),(R Z3943 u78 78)⟩⟩,⟨⟨⟨Z346,(R Z4040 u90 90),Z346,Z346⟩,Z1470,Z2390,Z3262⟩,⟨⟨Z775,Z4133,Z775,Z775⟩,Z1606,Z2616,Z3563⟩,⟨Z984,(R u44 Z1820 44),(R Z2830 u56 56),Z3830⟩,⟨(R u85 Z1159 85),(R u120 Z2054 120),(R u60 (R u57 Z3001 57) 60),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3985,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u120 Z1218 120),Z2188,(R u57 Z3117 57)⟩,⟨⟨(R Z534 u12 12),Z4065,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1519,Z2425,(R u120 Z3304 120)⟩,⟨(R Z827 u78 78),Z1649,(R u60 Z2656 60),Z3620⟩,⟨Z1041,(R u101 Z1898 101),(R u120 Z2907 120),Z3880⟩⟩,⟨⟨⟨Z147,Z4003,Z147,Z147⟩,(R u121 Z1274 121),(R u101 Z2304 101),Z3184⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z4086,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,Z1565,(R Z2482 u108 108),Z3339⟩,⟨Z903,(R u101 (R u65 Z1703 65) 101),Z2700,Z3724⟩,⟨(R u21 Z1078 21),Z1957,(R u121 Z2930 121),Z3905⟩⟩,⟨⟨⟨Z262,Z4025,Z262,Z262⟩,Z1389,(R u106 Z2356 106),Z3234⟩,⟨⟨Z733,Z4107,Z733,Z733⟩,Z1589,Z2567,Z3510⟩,⟨Z959,Z1797,(R u120 Z2792 120),Z3786⟩,⟨(R u21 Z1130 21),Z2029,Z2946,(R Z3947 u78 78)⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z4044 u90 90),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1487 85),Z2399,Z3267⟩,⟨⟨Z780,Z4139,Z780,Z780⟩,(R Z1629 u28 28),Z2625,Z3569⟩,⟨Z990,Z1856,(R u120 Z2840 120),Z3841⟩,⟨(R u85 Z1170 85),Z2059,(R u57 Z3011 57),Z3966⟩⟩⟩,⟨⟨⟨⟨Z113,Z3989,Z113,Z113⟩,(R u120 Z1223 120),(R Z2217 u108 108),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z546 76),Z4070,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1530,Z2430,(R Z3313 u124 124)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1654,(R u60 Z2667 60),Z3642⟩,⟨(R u85 Z1060 85),(R u37 Z1906 37),(R u120 Z2911 120),Z3885⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4008,(R u76 Z172 76),(R u76 Z172 76)⟩,(R (R Z1311 u10 10) u28 28),(R u101 Z2316 101),Z3205⟩,⟨⟨Z622,Z4090,Z622,Z622⟩,Z1571,(R Z2486 u108 108),Z3399⟩,⟨(R Z932 u66 66),(R Z1734 u42 42),(R u37 (R u21 Z2720 21) 37),Z3745⟩,⟨(R u21 Z1085 21),(R u37 Z1972 37),(R u121 Z2934 121),Z3910⟩⟩,⟨⟨⟨Z300,Z4029,Z300,Z300⟩,Z1393,(R u106 Z2367 106),Z3247⟩,⟨⟨Z749,Z4113,Z749,Z749⟩,Z1596,Z2589,Z3519⟩,⟨Z969,Z1801,Z2796,Z3792⟩,⟨(R u21 Z1140 21),(R u120 Z2045 120),(R u57 Z2951 57),(R Z3952 u78 78)⟩⟩,⟨⟨⟨Z401,Z4050,Z401,Z401⟩,Z1504,Z2409,Z3274⟩,⟨⟨Z787,Z4143,Z787,Z787⟩,Z1634,Z2639,Z3575⟩,⟨(R Z1014 u28 28),(R Z1868 u108 108),Z2850,Z3860⟩,⟨Z1188,(R Z2086 u42 42),(R u57 Z3015 57),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3976,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1199,(R u106 (R u74 Z2161 74) 106),(R u121 Z3040 121)⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,Z1512,Z2415,(R Z3288 u56 56)⟩,⟨⟨(R u76 Z808 76),Z4152,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1641,Z2645,Z3596⟩,⟨Z1022,(R u101 Z1889 101),(R u120 Z2892 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3994,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1229,(R u60 (R u44 Z2229 44) 60),Z3158⟩,⟨⟨Z557,Z4077,Z557,Z557⟩,Z1556,(R u44 Z2442 44),Z3322⟩,⟨(R u85 (R u65 Z875 65) 85),Z1659,(R u120 Z2680 120),Z3668⟩,⟨(R u85 Z1066 85),(R u101 Z1932 101),(R u57 Z2921 57),Z3897⟩⟩,⟨⟨⟨Z177,(R Z4017 u90 90),Z177,Z177⟩,(R Z1362 u28 28),Z2329,Z3210⟩,⟨⟨Z687,Z4099,Z687,Z687⟩,Z1582,Z2537,Z3462⟩,⟨Z943,(R Z1761 u66 66),Z2753,Z3763⟩,⟨(R u85 Z1107 85),(R u101 Z1996 101),(R u121 Z2939 121),(R Z3940 u78 78)⟩⟩,⟨⟨⟨Z335,(R Z4036 u90 90),Z335,Z335⟩,(R (R Z1442 u90 90) u124 124),Z2385,Z3259⟩,⟨⟨Z770,Z4128,Z770,Z770⟩,Z1601,Z2594,Z3540⟩,⟨Z980,Z1814,Z2823,Z3820⟩,⟨Z1154,Z2050,(R u121 (R u106 Z2980 106) 121),(R Z3959 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3982,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1214,(R u44 Z2177 44),Z3105⟩,⟨⟨Z530,Z4060,Z530,Z530⟩,Z1516,Z2420,(R u120 Z3298 120)⟩,⟨⟨(R u76 Z820 76),Z4160,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1646,Z2650,Z3615⟩,⟨Z1038,(R u101 Z1894 101),(R u120 Z2903 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1245 57),(R u37 Z2278 37),Z3180⟩,⟨⟨(R u76 Z596 76),Z4083,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1561,Z2465,Z3328⟩,⟨Z897,(R u37 (R u1 Z1678 1) 37),Z2689,Z3703⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1936 101),(R u57 Z2926 57),(R Z3901 u90 90)⟩⟩,⟨⟨⟨Z247,Z4021,Z247,Z247⟩,(R Z1366 u28 28),Z2345,Z3231⟩,⟨⟨Z724,Z4104,Z724,Z724⟩,Z1586,Z2563,Z3501⟩,⟨Z954,Z1785,(R Z2777 u56 56),Z3780⟩,⟨(R u85 Z1111 85),Z2009,(R u121 Z2943 121),(R (R Z3944 u78 78) u90 90)⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z4041 u90 90),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1475 85),Z2392,Z3263⟩,⟨⟨Z776,Z4134,Z776,Z776⟩,Z1615,Z2618,Z3564⟩,⟨Z985,Z1822,(R u120 Z2837 120),Z3833⟩,⟨(R u85 Z1166 85),Z2055,(R u60 (R u57 Z3002 57) 60),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1219,Z2196,(R u57 Z3118 57)⟩,⟨⟨(R u76 Z543 76),Z4066,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1520,Z2426,(R u120 Z3305 120)⟩,⟨Z830,Z1650,Z2657,Z3635⟩,⟨(R u21 Z1044 21),(R u101 Z1901 101),(R u120 Z2908 120),Z3881⟩⟩,⟨⟨⟨Z153,Z4004,Z153,Z153⟩,(R (R Z1282 u73 73) u90 90),(R u101 Z2310 101),Z3193⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4087,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,Z1566,(R Z2483 u108 108),Z3341⟩,⟨Z906,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z3725⟩,⟨(R u21 Z1080 21),Z1958,(R u121 Z2931 121),Z3906⟩⟩,⟨⟨⟨Z289,Z4026,Z289,Z289⟩,Z1390,Z2358,Z3235⟩,⟨⟨Z736,Z4108,Z736,Z736⟩,Z1591,Z2579,Z3512⟩,⟨Z962,Z1798,(R u120 Z2793 120),Z3787⟩,⟨(R u21 Z1131 21),(R Z2034 u56 56),(R u60 (R u57 Z2947 57) 60),(R Z3948 u78 78)⟩⟩,⟨⟨⟨Z378,(R Z4045 u90 90),Z378,Z378⟩,Z1496,Z2401,Z3268⟩,⟨⟨Z781,Z4140,Z781,Z781⟩,(R Z1631 u28 28),Z2626,Z3570⟩,⟨Z1001,Z1857,(R u120 Z2841 120),Z3854⟩,⟨Z1180,Z2064,(R u57 Z3012 57),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3990,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u120 Z1224 120),(R Z2218 u108 108),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z547 76),Z4071,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1541,Z2432,Z3317⟩,⟨(R u21 (R u1 Z849 1) 21),Z1655,(R u120 Z2674 120),Z3649⟩,⟨(R u85 Z1061 85),(R u37 Z1909 37),(R u57 Z2914 57),Z3886⟩⟩,⟨⟨⟨Z173,Z4013,Z173,Z173⟩,(R (R Z1312 u10 10) u28 28),(R u101 Z2317 101),Z3206⟩,⟨⟨(R Z643 u5 5),Z4091,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1572,(R Z2487 u108 108),Z3427⟩,⟨(R (R Z933 u66 66) u90 90),(R u106 Z1749 106),(R u101 (R u85 Z2736 85) 101),Z3752⟩,⟨(R u85 Z1103 85),(R u101 Z1985 101),(R u121 Z2935 121),Z3911⟩⟩,⟨⟨⟨Z308,Z4032,Z308,Z308⟩,Z1425,Z2369,Z3251⟩,⟨⟨Z755,Z4124,Z755,Z755⟩,Z1597,Z2590,Z3521⟩,⟨Z970,Z1808,Z2797,Z3810⟩,⟨(R u21 Z1141 21),Z2046,(R u57 Z2953 57),(R Z3953 u78 78)⟩⟩,⟨⟨⟨Z402,Z4051,Z402,Z402⟩,Z1506,Z2411,(R u60 Z3276 60)⟩,⟨⟨Z791,Z4146,Z791,Z791⟩,Z1635,Z2641,Z3577⟩,⟨(R Z1015 u28 28),(R Z1869 u108 108),Z2858,Z3861⟩,⟨Z1190,(R u121 (R u106 Z2093 106) 121),(R u121 Z3036 121),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3979,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1205 u56 56),(R (R u106 Z2164 106) u108 108),(R u121 Z3041 121)⟩,⟨⟨Z524,Z4057,Z524,Z524⟩,Z1513,Z2416,(R u120 Z3292 120)⟩,⟨⟨(R u76 Z809 76),Z4153,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1642,Z2646,Z3602⟩,⟨Z1026,(R u101 Z1890 101),(R u120 Z2893 120),Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3997,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1235,(R u60 (R u44 Z2231 44) 60),Z3160⟩,⟨⟨Z558,Z4078,Z558,Z558⟩,Z1557,(R u44 Z2448 44),Z3323⟩,⟨Z883,(R u37 (R u1 Z1666 1) 37),Z2683,Z3670⟩,⟨(R u85 Z1068 85),(R u101 Z1933 101),(R u57 Z2922 57),Z3898⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4018,(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1363 u28 28),Z2332,Z3211⟩,⟨⟨(R Z692 u10 10),Z4100,(R Z692 u10 10),(R Z692 u10 10)⟩,Z1583,Z2541,Z3467⟩,⟨Z944,Z1765,Z2770,Z3775⟩,⟨(R u85 Z1108 85),(R u101 Z1997 101),(R u121 Z2940 121),(R Z3941 u78 78)⟩⟩,⟨⟨⟨Z344,(R Z4037 u90 90),Z344,Z344⟩,Z1447,Z2388,Z3260⟩,⟨⟨Z771,Z4131,Z771,Z771⟩,Z1603,Z2601,Z3545⟩,⟨Z982,Z1817,Z2824,Z3823⟩,⟨(R u85 Z1156 85),(R u120 Z2051 120),Z2999,(R Z3960 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3983 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u120 Z1215 120),(R u44 Z2179 44),(R u57 Z3106 57)⟩,⟨⟨Z531,Z4063,Z531,Z531⟩,Z1517,Z2421,(R u120 Z3299 120)⟩,⟨⟨(R u76 Z821 76),Z4161,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1647,Z2651,Z3616⟩,⟨Z1039,(R u101 Z1895 101),(R u120 Z2904 120),Z3876⟩⟩,⟨⟨⟨Z139,Z4001,Z139,Z139⟩,(R u57 Z1248 57),(R u37 Z2281 37),Z3181⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4084,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,Z1562,Z2470,Z3331⟩,⟨Z898,(R u101 (R u65 Z1692 65) 101),(R u120 Z2692 120),Z3706⟩,⟨Z1076,(R u101 Z1937 101),(R u57 Z2927 57),Z3902⟩⟩,⟨⟨⟨Z258,Z4022,Z258,Z258⟩,Z1379,Z2349,Z3232⟩,⟨⟨Z728,Z4105,Z728,Z728⟩,Z1587,Z2565,Z3508⟩,⟨Z956,Z1787,(R u120 Z2790 120),Z3783⟩,⟨Z1128,Z2011,(R u121 Z2944 121),(R Z3945 u78 78)⟩⟩,⟨⟨⟨(R Z348 u69 69),(R Z4042 u90 90),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1478 85),Z2394,Z3264⟩,⟨⟨Z777,Z4135,Z777,Z777⟩,(R Z1627 u28 28),Z2619,Z3566⟩,⟨Z988,(R u44 Z1827 44),(R u120 Z2838 120),Z3835⟩,⟨(R u85 Z1168 85),(R u120 Z2056 120),(R u60 (R u57 Z3003 57) 60),(R Z3964 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3987,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1220,Z2213,(R u57 Z3124 57)⟩,⟨⟨(R u76 Z544 76),Z4067,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1524,Z2427,Z3306⟩,⟨(R u21 (R u1 Z836 1) 21),Z1652,(R u60 Z2661 60),Z3639⟩,⟨(R u21 Z1045 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2909 120),Z3882⟩⟩,⟨⟨⟨Z160,Z4006,Z160,Z160⟩,(R (R Z1309 u10 10) u28 28),(R u101 Z2311 101),Z3201⟩,⟨⟨Z619,Z4088,Z619,Z619⟩,Z1569,(R Z2484 u108 108),Z3349⟩,⟨Z922,Z1712,(R u37 (R u21 Z2716 21) 37),Z3737⟩,⟨(R u21 Z1081 21),(R u37 Z1969 37),(R u121 Z2932 121),Z3908⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z4027,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,Z1391,(R u106 Z2361 106),Z3236⟩,⟨⟨Z747,Z4109,Z747,Z747⟩,Z1592,Z2583,Z3515⟩,⟨Z967,Z1799,(R u120 Z2794 120),Z3789⟩,⟨(R u21 Z1132 21),Z2042,(R u60 (R u57 Z2948 57) 60),(R Z3949 u78 78)⟩⟩,⟨⟨⟨Z399,(R Z4048 u90 90),Z399,Z399⟩,Z1500,Z2402,(R u60 Z3270 60)⟩,⟨⟨Z785,Z4141,Z785,Z785⟩,(R Z1632 u28 28),Z2627,Z3572⟩,⟨(R Z1011 u28 28),(R Z1865 u108 108),(R u120 Z2842 120),Z3858⟩,⟨Z1182,(R u57 Z2076 57),(R u57 Z3013 57),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3991,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1226 120),(R Z2219 u108 108),(R u121 Z3143 121)⟩,⟨⟨(R u76 Z548 76),Z4072,(R u76 Z548 76),(R u76 Z548 76)⟩,(R (R Z1547 u78 78) u90 90),Z2434,Z3318⟩,⟨(R u85 (R u65 Z862 65) 85),Z1656,Z2676,Z3661⟩,⟨(R u85 Z1062 85),(R u37 Z1910 37),(R u57 Z2915 57),Z3888⟩⟩,⟨⟨⟨Z174,Z4014,Z174,Z174⟩,(R Z1313 u10 10),(R u101 Z2320 101),Z3207⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u78 78),Z4092,(R (R (R Z665 u69 69) u73 73) u78 78),(R (R (R Z665 u69 69) u73 73) u78 78)⟩,Z1573,Z2488,Z3445⟩,⟨(R (R Z934 u66 66) u90 90),Z1750,(R u101 (R u85 Z2742 85) 101),Z3756⟩,⟨(R u85 Z1104 85),(R u101 Z1986 101),(R u121 Z2936 121),Z3913⟩⟩,⟨⟨⟨Z309,Z4033,Z309,Z309⟩,(R u76 Z1426 76),(R u106 Z2372 106),Z3255⟩,⟨⟨Z760,Z4125,Z760,Z760⟩,Z1598,Z2591,Z3522⟩,⟨Z971,Z1809,Z2799,Z3814⟩,⟨(R u21 Z1142 21),(R u120 Z2047 120),(R u57 Z2955 57),(R Z3954 u78 78)⟩⟩,⟨⟨⟨Z403,Z4052,Z403,Z403⟩,Z1507,Z2412,(R u60 Z3277 60)⟩,⟨⟨Z792,Z4147,Z792,Z792⟩,Z1637,Z2642,Z3579⟩,⟨Z1017,(R Z1870 u108 108),(R u120 Z2887 120),Z3862⟩,⟨Z1193,(R u121 (R u106 Z2096 106) 121),(R u121 Z3037 121),Z3973⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
