import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2693879 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15771877406) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 1712209) (lf 8389566517)) (node (node (lf 918828892453732493) (lf 136352327729216) (lf 918828892453732493) (lf 918828892453732493)) (lf 1466419) (lf 12839492372788972978204) (lf 1157563658807279808)) (node (lf 2214797335) (lf 68723570745373) (lf 9076870068535266394278) (lf 3359063)) (node (lf 123708011454623) (lf 56630687948871) (lf 9298226494919463764140) (lf 3408255))) (node (node (node (lf 78582687194285503361908741) (lf 15033720928) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12684992677) (lf 1728595) (lf 2039929)) (node (node (lf 1204243) (lf 16644595832) (lf 1204243) (lf 1204243)) (lf 9002857884217955877012) (lf 6510338127) (lf 3383707)) (node (lf 102814874558611) (lf 9298023808194401632412) (lf 7584161893) (lf 3539297)) (node (lf 1466531) (lf 1477224662940811272) (lf 62129856946281) (lf 15771762704))) (node (node (node (lf 10134610055) (lf 11274838056) (lf 10134610055) (lf 10134610055)) (lf 16040468655) (lf 1540282755446358038) (lf 14020088513050675347548)) (node (node (lf 86321931657349) (lf 136354475212896) (lf 86321931657349) (lf 86321931657349)) (lf 991297) (lf 1585320401323032608) (lf 3162411)) (node (lf 8117414155484147122316) (lf 106115557105825) (lf 136904835899561) (lf 3244399)) (node (lf 6641602578041397330052) (lf 5436448837) (lf 9445818464106941382832) (lf 126454038577176))) (node (node (node (lf 79790579942186610048679940) (lf 125356405981236) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 106114751783081) (lf 6376104027) (lf 210014909087838)) (node (node (lf 1677910023) (lf 16913358972) (lf 1677910023) (lf 1677910023)) (lf 12685107355) (lf 130307497435301) (lf 3350935)) (node (lf 53328528793617) (lf 1630403) (lf 62129722662989) (lf 3408249)) (node (lf 97318121824421) (lf 6376005711) (lf 2056439) (lf 126454307012636)))) (node (node (node (node (lf 1597573) (lf 11274616867) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 6510223437) (lf 2040053)) (node (node (lf 113809185431687) (lf 15033172035) (lf 113809185431687) (lf 113809185431687)) (lf 12148170899) (lf 15101304989) (lf 3195139)) (node (lf 2214797321) (lf 139101174472891) (lf 9076870067985174806694) (lf 3490135)) (node (lf 123708011454621) (lf 127007486173319) (lf 7584211023) (lf 3539327))) (node (node (node (lf 13221568645) (lf 15436374118) (lf 13221568645) (lf 13221568645)) (lf 15906349229) (lf 1794259) (lf 2056315)) (node (node (lf 7748434236364146507923) (lf 125358687682646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 516135) (lf 6376054863) (lf 3391763)) (node (lf 981886983818403986) (lf 516155) (lf 8121098345) (lf 3424613)) (node (lf 29140078338053) (lf 647245) (lf 13577312605488510992432) (lf 85772107743256))) (node (node (node (lf 13355901063) (lf 125355600674856) (lf 13355901063) (lf 13355901063)) (lf 12819226767) (lf 14967038151) (lf 14020088509751603462204)) (node (node (lf 10268876933) (lf 131956697071716) (lf 10268876933) (lf 10268876933)) (lf 4362510361) (lf 106993846205060452603936802) (lf 3309867)) (node (lf 86441664369572614550765582) (lf 869299194305052832) (lf 1117024664621449384) (lf 3408241)) (node (lf 6912548903) (lf 7315497029) (lf 958547) (lf 136349643374616))) (node (node (node (lf 92918464454789) (lf 131953475846196) (lf 92918464454789) (lf 92918464454789)) (lf 132504104607919) (lf 14967087323) (lf 1720442135247568958)) (node (lf 5838725143) (lf 16845856923) (lf 9003074083391570215076) (lf 3227973)) (node (lf 53328528777241) (lf 6778626117) (lf 68726792429645) (lf 3506553)) (node (lf 128104447385737) (lf 5302181903) (lf 2056419) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 12885426211) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 6510223377) (lf 16980549813)) (node (node (lf 927837190414786694) (lf 15435874371) (lf 927837190414786694) (lf 927837190414786694)) (lf 7852171285) (lf 16980353181) (lf 3326211)) (node (lf 10805780617) (lf 106115557138589) (lf 7047274597) (lf 3277149)) (node (lf 8264866511433774596240) (lf 1035941177349128326) (lf 110620845065368920025317422) (lf 10939924496))) (node (node (node (lf 13221798021) (lf 16107044899) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 1810629) (lf 1007707)) (node (node (lf 29139004465157) (lf 131955757547606) (lf 29139004465157) (lf 29139004465157)) (lf 4228177943) (lf 1008928926708973774) (lf 3473689)) (node (lf 51131384569883) (lf 106115691307167) (lf 132506789404901) (lf 3359079)) (node (lf 99517413531813) (lf 1794253) (lf 141303419363565) (lf 92369177608216))) (node (node (node (lf 1140924423) (lf 131952670539816) (lf 1140924423) (lf 1140924423)) (lf 1450033) (lf 1761433) (lf 139104127525053)) (node (node (lf 12147990677) (lf 15772467302) (lf 12147990677) (lf 12147990677)) (lf 8120606745) (lf 59930162274341) (lf 3211569)) (node (lf 8191210140627843104918) (lf 1153027620231053472) (lf 876643) (lf 3506545)) (node (lf 96218610196615) (lf 15906513101) (lf 811091) (lf 10940022812))) (node (node (node (lf 756688309476966532) (lf 13087801408) (lf 756688309476966532) (lf 756688309476966532)) (lf 106114751766673) (lf 1810525) (lf 141304224686305)) (node (lf 118208171548823) (lf 33539064504349) (lf 13208364209916567371814) (lf 3490121)) (node (lf 53330676293657) (lf 13758931077) (lf 139104396091621) (lf 3391869)) (node (lf 1044931881915957384) (lf 14966989007) (lf 1859763) (lf 92369580261406)))) (node (node (node (node (lf 1409359877) (lf 1597603) (lf 1409359877) (lf 1409359877)) (lf 90673421238059478307602444) (lf 132505178595473) (lf 16712130791)) (node (node (lf 7674638247921714299016) (lf 1925315) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 846776247694688404) (lf 6510338139) (lf 3416479)) (node (lf 10404369013426501156891) (lf 139101174472861) (lf 8121032807) (lf 3440993)) (node (lf 417827) (lf 7047094343) (lf 131407143362735) (lf 9664225296))) (node (node (node (lf 4764917767) (lf 16912449571) (lf 4764917767) (lf 4764917767)) (lf 7449600047) (lf 1761367) (lf 16846119099)) (node (node (lf 10268876947) (lf 126458870415456) (lf 10268876947) (lf 10268876947)) (lf 434201) (lf 12986944728738600452128) (lf 3326241)) (node (lf 6936696433977169445004) (lf 11806208975238779502624) (lf 132506789404841) (lf 3506535)) (node (lf 125905424130181) (lf 1925327) (lf 9445818464107210014928) (lf 13087473688))) (node (node (node (lf 2751537157) (lf 12080144436) (lf 2751537157) (lf 2751537157)) (lf 62126769446957) (lf 1843353) (lf 9445872513899808129212)) (node (node (lf 1677910035) (lf 16107044971) (lf 1677910035) (lf 1677910035)) (lf 1531963) (lf 107598678076773038304034852) (lf 3473719)) (node (lf 1318945) (lf 581699) (lf 1925347) (lf 3424627)) (node (lf 783718705347707014) (lf 15906611405) (lf 2023669) (lf 13087506460))) (node (node (node (lf 86321394720901) (lf 126456722931776) (lf 86321394720901) (lf 86321394720901)) (lf 132504104607913) (lf 68725987057741) (lf 141303956250817)) (node (lf 963853893275631750) (lf 68723839311901) (lf 131407277777095) (lf 3260747)) (node (lf 106113677910173) (lf 5839118407) (lf 139104127590605) (lf 3506557)) (node (lf 1417379) (lf 16040714439) (lf 8389599349) (lf 117658348077086))))) (node (node (node (node (node (lf 1106053) (lf 131951999451166) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 6510223439) (lf 7852564533)) (node (node (lf 918828892453707908) (lf 138551351017536) (lf 918828892453707908) (lf 918828892453707908)) (lf 434227) (lf 16980353243) (lf 1157561459784024256)) (node (lf 1677910025) (lf 95507501207548606221221916) (lf 8781695141208057757862) (lf 3408215)) (node (lf 88521223381137) (lf 56630687883271) (lf 1957999) (lf 3441023))) (node (node (node (lf 9463472261) (lf 15301640227) (lf 9463472261) (lf 9463472261)) (lf 11611185293) (lf 6107619411) (lf 206716307144808)) (node (node (lf 82814444134824463330082835) (lf 16912449603) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1098981675319459988) (lf 6510338079) (lf 3211529)) (node (lf 102815008776339) (lf 1564735) (lf 8121032805) (lf 3309923)) (node (lf 1859747) (lf 1477237857080344584) (lf 62129856946257) (lf 131951059927056))) (node (node (node (lf 11208351879) (lf 13087604776) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 1540278906820018198) (lf 14020088513050675347516)) (node (node (lf 99516339658901) (lf 138553498501216) (lf 99516339658901) (lf 99516339658901)) (lf 335897) (lf 15101304993) (lf 3195179)) (node (lf 8117414157133615890572) (lf 141300197728433) (lf 136905372803241) (lf 3285391)) (node (lf 8412490009117514285188) (lf 6241787981) (lf 9445818463007429755056) (lf 10201423896))) (node (node (node (lf 84122371432583) (lf 126455917625396) (lf 84122371432583) (lf 84122371432583)) (lf 97318524493969) (lf 6241869907) (lf 210014909087806)) (node (node (lf 47830433718279) (lf 136355548954736) (lf 47830433718279) (lf 47830433718279)) (lf 16845873339) (lf 9003074085041039229124) (lf 3506497)) (node (lf 53330676293663) (lf 1728707) (lf 62129722662957) (lf 3424633)) (node (lf 92919941079177) (lf 7449747535) (lf 2023651) (lf 10469859356)))) (node (node (node (node (lf 1204359) (lf 11275624488) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 7583965261) (lf 16712114357)) (node (node (lf 96217938927759) (lf 15033983072) (lf 96217938927759) (lf 96217938927759)) (lf 12550824083) (lf 139103322218701) (lf 3227907)) (node (lf 10330320810210796666888) (lf 103916399665309) (lf 1908841) (lf 3539287)) (node (lf 106113677861009) (lf 127008023044231) (lf 7584210991) (lf 83572547584016))) (node (node (node (lf 11074117765) (lf 1925155) (lf 11074117765) (lf 11074117765)) (lf 15906218125) (lf 1728659) (lf 1024123)) (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 516119) (lf 6376054815) (lf 3178773)) (node (lf 981886983952621714) (lf 516143) (lf 66528037642281) (lf 3457381)) (node (lf 55528894341157) (lf 12175328519692063703106) (lf 13577312605488510795824) (lf 86871619387416))) (node (node (node (lf 13356032135) (lf 126455112319016) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 9076798001593970114710) (lf 139105067180221)) (node (node (lf 12147957909) (lf 136354743648356) (lf 12147957909) (lf 12147957909)) (lf 8120705077) (lf 15504023779) (lf 3326251)) (node (lf 105014032031895) (lf 1153027620231151792) (lf 1925227) (lf 3441009)) (node (lf 6912598055) (lf 7315628109) (lf 1007715) (lf 138548666662936))) (node (node (node (lf 92919001325701) (lf 136351522422836) (lf 92919001325701) (lf 92919001325701)) (lf 132503030849681) (lf 16846135515) (lf 141304224751857)) (node (lf 5838659591) (lf 9224227824150620029082) (lf 1892455) (lf 3375433)) (node (lf 53328528777233) (lf 6778560517) (lf 68726792429613) (lf 3187075)) (node (lf 792726454291169416) (lf 7449731087) (lf 2056403) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 12886237248) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 7583965201) (lf 2007269)) (node (node (lf 26940249612297) (lf 15436636262) (lf 26940249612297) (lf 26940249612297)) (lf 93091568025196665124454420) (lf 9298167940976811278492) (lf 3350935)) (node (lf 720660063086346376) (lf 139101174472885) (lf 57731273498665) (lf 3318163)) (node (lf 1335331) (lf 5436399685) (lf 132507192058063) (lf 92368640737296))) (node (node (node (lf 7231862348606289805445) (lf 16107462768) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449485359) (lf 1810581) (lf 1007675)) (node (node (lf 10182728842672787832836) (lf 136353804124246) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1396149972701069334) (lf 1843297) (lf 3522841)) (node (lf 51129505521685) (lf 105015844126878) (lf 136904835916005) (lf 3408231)) (node (lf 125905692598437) (lf 1925325) (lf 141303419363561) (lf 98966247473176))) (node (node (node (lf 1677795335) (lf 136350717116456) (lf 1677795335) (lf 1677795335)) (lf 62126769446959) (lf 16711950551) (lf 9445872513900345131228)) (node (node (lf 12147925125) (lf 131956831289446) (lf 12147925125) (lf 12147925125)) (lf 4362412057) (lf 107598678076773038304280644) (lf 3326257)) (node (lf 8191210140627843104910) (lf 1153027620096835744) (lf 1007723) (lf 3539313)) (node (lf 127005338443943) (lf 14027432077) (lf 811059) (lf 92369446043676))) (node (node (node (lf 15944059559941) (lf 117660629778496) (lf 15944059559941) (lf 15944059559941)) (lf 132504104607917) (lf 68725987057755) (lf 141304224686273)) (node (lf 118207768879239) (lf 68723570860085) (lf 13208337187768711561254) (lf 3162443)) (node (lf 53330676293649) (lf 15369543813) (lf 132507057823917) (lf 3416479)) (node (lf 1044931881915941000) (lf 16040730831) (lf 1728691) (lf 98966650126366)))) (node (node (node (node (lf 2483101701) (lf 14362001443) (lf 2483101701) (lf 2483101701)) (lf 11879686309) (lf 132505178579089) (lf 16712130775)) (node (node (lf 7674638256168252850316) (lf 16107044931) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1098981675319574692) (lf 53332690001999) (lf 3449251)) (node (lf 87421711769747) (lf 103915996946589) (lf 66527500754985) (lf 3473761)) (node (lf 811043) (lf 7047012361) (lf 1080995317913600174) (lf 13087408144))) (node (node (node (lf 10134560903) (lf 16912769148) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 52232641470535) (lf 1135045110511911098)) (node (node (lf 99516339626131) (lf 15033262176) (lf 99516339626131) (lf 99516339626131)) (lf 991285) (lf 1585320401457348640) (lf 3178789)) (node (lf 8117288054694580748428) (lf 106115691421873) (lf 136904835915945) (lf 3178861)) (node (lf 99517413499013) (lf 1794243) (lf 9445818464107210014896) (lf 117657945423896))) (node (node (node (lf 1677860873) (lf 13087703092) (lf 1677860873) (lf 1677860873)) (lf 62125695672337) (lf 2039961) (lf 9335178535360133824700)) (node (node (lf 47830433718291) (lf 16108052592) (lf 47830433718291) (lf 47830433718291)) (lf 4228358203) (lf 125909316706469) (lf 3522871)) (node (lf 18144022470673) (lf 680003) (lf 2056427) (lf 3506547)) (node (lf 1035923583015338118) (lf 14832738445) (lf 2056437) (lf 117658213859356))) (node (node (node (lf 95118293082253) (lf 12885778496) (lf 95118293082253) (lf 95118293082253)) (lf 132503030800529) (lf 53332555702301) (lf 141303956119745)) (node (lf 963857191810515078) (lf 33538661785629) (lf 128108608413863) (lf 3293515)) (node (lf 88521357598865) (lf 6912860231) (lf 139104127590573) (lf 3539325)) (node (lf 1532077) (lf 13893165199) (lf 8121131109) (lf 123155906297886))))) (node (node (node (node (node (lf 1204357) (lf 136350046027806) (lf 1204357) (lf 1204357)) (lf 1925307) (lf 7583965263) (lf 16980582645)) (node (node (lf 9961593105863934074886) (lf 14362001475) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3557187603) (lf 14832853149) (lf 3162371)) (node (lf 2214797333) (lf 106115557187765) (lf 9076843046387410583718) (lf 3424599)) (node (lf 106113677893785) (lf 127008023109831) (lf 7584211047) (lf 3473791))) (node (node (node (lf 10000343173) (lf 15302156388) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 5839151123) (lf 17249018089)) (node (node (lf 10403111059) (lf 16913031292) (lf 10403111059) (lf 10403111059)) (lf 417831) (lf 6376087639) (lf 3178765)) (node (lf 120407194820755) (lf 532543) (lf 66527500738601) (lf 3375461)) (node (lf 1351717) (lf 1477237857751449608) (lf 62129856946225) (lf 136349106503696))) (node (node (node (lf 13355835527) (lf 117659019165736) (lf 13355835527) (lf 13355835527)) (lf 11745419407) (lf 1540282755446259734) (lf 14020088513050675216444)) (node (node (lf 10537345173) (lf 126459138850916) (lf 10537345173) (lf 10537345173)) (lf 991273) (lf 1859683) (lf 3244331)) (node (lf 1302559) (lf 141300197728417) (lf 1117024664621465828) (lf 3342703)) (node (lf 8412526040113556504708) (lf 7315529805) (lf 1007733) (lf 15771828248))) (node (node (node (lf 92918464454791) (lf 12080472116) (lf 92918464454791) (lf 92918464454791)) (lf 132503030849705) (lf 6241869851) (lf 210014908956734)) (node (node (lf 5838675991) (lf 138554572243056) (lf 5838675991) (lf 5838675991)) (lf 12819325083) (lf 9003074085041039229092) (lf 3547567)) (node (lf 18143888220177) (lf 1859779) (lf 68727060930637) (lf 3449251)) (node (lf 128104984289447) (lf 6375989319) (lf 2023635) (lf 15771861020)))) (node (node (node (node (lf 1335431) (lf 12080021539) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 62128917192781) (lf 16980549861)) (node (node (lf 113810124972175) (lf 15301640259) (lf 113810124972175) (lf 113810124972175)) (lf 1482805) (lf 16980353229) (lf 3252619)) (node (lf 10805780631) (lf 139100906021045) (lf 62129454243941) (lf 3391835)) (node (lf 123708011454617) (lf 1035945575865442498) (lf 7449927759) (lf 85771570872336))) (node (node (node (lf 13221601413) (lf 1335403) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 14698602707) (lf 8389615707)) (node (node (lf 15944596496403) (lf 14362173526) (lf 15944596496403) (lf 15944596496403)) (lf 319511) (lf 123710025097375) (lf 3326229)) (node (lf 33537319477275) (lf 516127) (lf 7584161833) (lf 3506533)) (node (lf 55528894275589) (lf 1695949) (lf 13577312605488242360368) (lf 10200834072))) (node (node (node (lf 7305658333200028598407) (lf 11275165736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452239) (lf 1843415) (lf 141304224653501)) (node (node (lf 99516339626117) (lf 138553766936676) (lf 99516339626117) (lf 99516339626117)) (lf 3557105689) (lf 8634112179769926238370) (lf 3457325)) (node (lf 7010483411371519295630) (lf 1153027620231151776) (lf 893035) (lf 3457393)) (node (lf 6912532487) (lf 14027432133) (lf 1007699) (lf 86871887822876))) (node (node (node (lf 92919001391241) (lf 138550545711156) (lf 92919001391241) (lf 92919001391241)) (lf 106114751766697) (lf 14832853147) (lf 141304224751841)) (node (lf 87421443301523) (lf 1548349) (lf 61029942616163) (lf 3424585)) (node (lf 53330676293661) (lf 11953940561512599404548) (lf 68726792233005) (lf 3219847)) (node (lf 1044931881915957412) (lf 100949364644900102929432590) (lf 2056371) (lf 10603487262)))) (node (node (node (node (lf 873787397950718084) (lf 1597475) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365933) (lf 62128917192721) (lf 16443547829)) (node (node (lf 97316511015049) (lf 1925187) (lf 97316511015049) (lf 97316511015049)) (lf 103915996995749) (lf 1826911) (lf 3375365)) (node (lf 1269787) (lf 106115557073053) (lf 66528037642343) (lf 3375457)) (node (lf 303139) (lf 7047012421) (lf 132507192058031) (lf 98965710602256))) (node (node (node (lf 1105927) (lf 16643981347) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 1613973) (lf 16980599003)) (node (node (lf 10182836931263069331474) (lf 138552827412566) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 532533) (lf 53332690051105) (lf 3277083)) (node (lf 51131384602653) (lf 1581121) (lf 128108608659625) (lf 3424615)) (node (lf 99517145063557) (lf 1695939) (lf 132507057856721) (lf 105563317338136))) (node (node (node (lf 1140924421) (lf 138549740404776) (lf 1140924421) (lf 1140924421)) (lf 62125695688721) (lf 16711868569) (lf 9445872513900345131196)) (node (node (lf 6641530511650192507012) (lf 136354877866086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8120705049) (lf 107598678076773038304280612) (lf 3375413)) (node (lf 8191210140627843072142) (lf 1597507) (lf 1941739) (lf 3359091)) (node (lf 127004935774343) (lf 15906480325) (lf 679987) (lf 98966515908636))) (node (node (node (lf 24740152582149) (lf 123158187999296) (lf 24740152582149) (lf 24740152582149)) (lf 132503030833297) (lf 53332555816989) (lf 141304224555201)) (node (lf 118208171532435) (lf 68723570860061) (lf 13208364209916567142438) (lf 3195211)) (node (lf 87045020344130017658339344) (lf 1026932878448541828) (lf 139104396091597) (lf 3441021)) (node (lf 10994736881380318609442) (lf 14027448463) (lf 9224480056518695862450) (lf 105563719991326)))) (node (node (node (node (lf 4630585349) (lf 14362632278) (lf 4630585349) (lf 4630585349)) (lf 12685025453) (lf 1080987069898670284) (lf 16577781975)) (node (node (lf 7674638256168252850312) (lf 16107724912) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1098981675319574676) (lf 6510338135) (lf 3514795)) (node (lf 102815008792731) (lf 139100905971885) (lf 7047274537) (lf 3490145)) (node (lf 1351843) (lf 5436383241) (lf 1076488969238724782) (lf 117657408552976))) (node (node (node (lf 11208302727) (lf 98967321215016) (lf 11208302727) (lf 11208302727)) (lf 12819243183) (lf 47834326425623) (lf 2072701)) (node (node (lf 10537312403) (lf 15772418144) (lf 10537312403) (lf 10537312403)) (lf 532521) (lf 12986944728738600452128) (lf 3227941)) (node (lf 8117414157133615939732) (lf 106115691421857) (lf 136905372803301) (lf 3342701)) (node (lf 125906229502117) (lf 1925339) (lf 8892402629997261095088) (lf 123155503644696))) (node (node (node (lf 2751602697) (lf 117659824472116) (lf 2751602697) (lf 2751602697)) (lf 62125695639569) (lf 16711950489) (lf 9445872510601273245884)) (node (node (lf 2080579607) (lf 16643981419) (lf 2080579607) (lf 2080579607)) (lf 12819341499) (lf 130307766132901) (lf 3178813)) (node (lf 53328528793629) (lf 811075) (lf 1941613) (lf 3252619)) (node (lf 1384489) (lf 15906480269) (lf 2007267) (lf 123155772080156))) (node (node (node (lf 112710479126669) (lf 15772155968) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607889) (lf 68725987057693) (lf 141303419248833)) (node (lf 1253401) (lf 68723570810925) (lf 127008828350631) (lf 3342667)) (node (lf 106113677910169) (lf 6912925767) (lf 8855504637150434525356) (lf 3359103)) (node (lf 1433763) (lf 16040845519) (lf 8121131061) (lf 125354929586206))))) (node (node (node (node (node (lf 1335429) (lf 138549069316126) (lf 1335429) (lf 1335429)) (lf 1053944579064430754) (lf 62128917192783) (lf 16712114405)) (node (node (lf 87420906365063) (lf 14362894422) (lf 87420906365063) (lf 87420906365063)) (lf 12550840499) (lf 16980386013) (lf 3187075)) (node (lf 1677893641) (lf 106115557187741) (lf 9076870068535266164902) (lf 3473751)) (node (lf 106113677893777) (lf 118211393151111) (lf 62129856897103) (lf 3506559))) (node (node (node (lf 11074084997) (lf 15435874339) (lf 11074084997) (lf 11074084997)) (lf 12684992653) (lf 1761491) (lf 1153058410315284712)) (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (lf 417815) (lf 52232909938719) (lf 3326223)) (node (lf 981886983952629915) (lf 4362592287) (lf 7047258153) (lf 3391845)) (node (lf 55528088969221) (lf 1477237857751433224) (lf 13577312605488510992464) (lf 138548129792016))) (node (node (node (lf 11208417415) (lf 123156577386536) (lf 11208417415) (lf 11208417415)) (lf 16040452263) (lf 12617996332616565440534) (lf 14020088513050138345532)) (node (node (lf 99516071190661) (lf 15772450916) (lf 99516071190661) (lf 99516071190661)) (lf 991257) (lf 6913040483) (lf 3260715)) (node (lf 86441664369572614550798358) (lf 141300197630113) (lf 1080992019110461608) (lf 3375473)) (node (lf 1368103) (lf 6241755205) (lf 958563) (lf 131951596797976))) (node (node (node (lf 92919001325703) (lf 15772057652) (lf 92919001325703) (lf 92919001325703)) (lf 106114751783057) (lf 104576584825608357357961242) (lf 210014103650366)) (node (node (lf 5838659603) (lf 138555109113976) (lf 5838659603) (lf 5838659603)) (lf 16845889723) (lf 9003056068993060733092) (lf 3178821)) (node (lf 35736342732825) (lf 1613893) (lf 68727060930605) (lf 3473785)) (node (lf 128104984289445) (lf 7449731143) (lf 2023603) (lf 131951865233436)))) (node (node (node (node (lf 1597575) (lf 12080930868) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 7584096337) (lf 2072821)) (node (node (lf 113810124955783) (lf 15302418532) (lf 113810124955783) (lf 113810124955783)) (lf 3557072917) (lf 14832738461) (lf 3293443)) (node (lf 10268893321) (lf 106115557138605) (lf 66527500755045) (lf 3440987)) (node (lf 123708011454609) (lf 963883583311200390) (lf 7449927727) (lf 9663963152))) (node (node (node (lf 11074183301) (lf 1925283) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 1728709) (lf 8389615675)) (node (node (lf 15944596496389) (lf 15772336214) (lf 15944596496389) (lf 15944596496389)) (lf 4228276263) (lf 122609976598687) (lf 3375385)) (node (lf 51129505521691) (lf 106115691405471) (lf 8121032745) (lf 3539301)) (node (lf 88253503491431971867082756) (lf 1679555) (lf 13577312604388730732592) (lf 10939990040))) (node (node (node (lf 1122313) (lf 15771959336) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 2040023) (lf 141304224522429)) (node (node (lf 10537312389) (lf 15435915366) (lf 10537312389) (lf 10537312389)) (lf 8120606761) (lf 1876069) (lf 3178801)) (node (lf 8191075032088930599054) (lf 9445602264933595480224) (lf 909419) (lf 3482023)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 1007667) (lf 10469269532))) (node (node (node (lf 756683911430455428) (lf 12885450816) (lf 756683911430455428) (lf 756683911430455428)) (lf 132503030833321) (lf 14967070875) (lf 141304224751809)) (node (lf 87421443301511) (lf 35738222026781) (lf 13208364209916567371846) (lf 3457353)) (node (lf 53328528744465) (lf 15369609413) (lf 110016382146554406048989228) (lf 3375485)) (node (lf 1044928033423917192) (lf 14027448519) (lf 1859795) (lf 10940039198)))) (node (node (node (node (lf 1089541) (lf 1335363) (lf 1089541) (lf 1089541)) (lf 7315234829) (lf 132506252353743) (lf 2007221)) (node (node (lf 6493974569610265067656) (lf 1597547) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103915996881045) (lf 53332690034775) (lf 3391749)) (node (lf 50029859676187) (lf 139101174472877) (lf 7584161895) (lf 3408225)) (node (lf 319523) (lf 4765294601) (lf 132507191861423) (lf 105562780467216))) (node (node (node (lf 2617434119) (lf 16644333688) (lf 2617434119) (lf 2617434119)) (lf 7449468967) (lf 1098999269451923604) (lf 16980598971)) (node (node (lf 99516071190675) (lf 125359358771296) (lf 99516071190675) (lf 99516071190675)) (lf 434217) (lf 1585320401457348688) (lf 3522847)) (node (lf 121508719730829) (lf 35738356260913) (lf 136905372803303) (lf 3457383)) (node (lf 125906229469349) (lf 1794255) (lf 141303419314385) (lf 10201096216))) (node (node (node (lf 1677795333) (lf 105565196386356) (lf 1677795333) (lf 1677795333)) (lf 35737416605713) (lf 2040033) (lf 9445872513900345000124)) (node (node (lf 1237015) (lf 138553901154406) (lf 1237015) (lf 1237015)) (lf 8120508441) (lf 107598678058756990325784612) (lf 3522869)) (node (lf 8191210140077751713934) (lf 565315) (lf 1958123) (lf 3391859)) (node (lf 127005338427527) (lf 13758931085) (lf 13651140117477859147826) (lf 105563585773596))) (node (node (node (lf 9887797121271134814221) (lf 125357211287616) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 106114751733905) (lf 68725718605853) (lf 141303956250849)) (node (lf 118208171532423) (lf 68723839311925) (lf 131407277777123) (lf 3244363)) (node (lf 88521357631633) (lf 1630279) (lf 139104396091565) (lf 3473789)) (node (lf 1433773) (lf 14966972615) (lf 2007157) (lf 13087522846)))) (node (node (node (node (lf 4630814725) (lf 15033172003) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 1008921229322190992) (lf 136356019618006)) (node (node (lf 7674638256168252833928) (lf 16643981379) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1098977826827436180) (lf 53332690001951) (lf 3547567)) (node (lf 120407194837147) (lf 139100905971869) (lf 66528037642341) (lf 3514795)) (node (lf 1368227) (lf 1477237857751449668) (lf 1974385) (lf 123154966773776))) (node (node (node (lf 13355786375) (lf 105564391079976) (lf 13355786375) (lf 13355786375)) (lf 11879702671) (lf 1540282755446358086) (lf 68726792364093)) (node (node (lf 12147925139) (lf 131956428636256) (lf 12147925139) (lf 12147925139)) (lf 532505) (lf 1585320401457250336) (lf 3309863)) (node (lf 8117414157133615939724) (lf 141300197744817) (lf 132506789388457) (lf 3211631)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 9445818464107209818288) (lf 125354526933016))) (node (node (node (lf 2751668233) (lf 123157382692916) (lf 2751668233) (lf 2751668233)) (lf 91880723694654925561987088) (lf 136354475983000) (lf 7449862207)) (node (node (lf 47830836387863) (lf 16644923512) (lf 47830836387863) (lf 47830836387863)) (lf 12685107379) (lf 128108474179749) (lf 3326269)) (node (lf 53328528793625) (lf 1614019) (lf 68727060930661) (lf 3375481)) (node (lf 3288670217) (lf 1695823) (lf 2007219) (lf 125354795368476))) (node (node (node (lf 918828891648401540) (lf 131954281152576) (lf 918828891648401540) (lf 918828891648401540)) (lf 8855234388183685070992) (lf 68725718491165) (lf 1157563659344281824)) (node (lf 1677910037) (lf 68723570810909) (lf 9076870068535266394310) (lf 3359055)) (node (lf 106113677910161) (lf 5839052807) (lf 9298240007368015970476) (lf 3383707)) (node (lf 1532079) (lf 16040714383) (lf 8389566565) (lf 126454441230366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2474c37d087d 0xa8a475c0e701d6 0x6d414cc2990bbe 0x18ac33240cd819a) (w 0x1992477c32d11db 0x1dcc39348f18b9a 0x1fa479c7490e4f 0x176c32c48f587ae)) (q (w 0xc4414e46598cba 0x23de3bf87008cbb 0x1dc247cc4a311dd 0x23f638b88fb8ee6) (w 0x240625d88ff8c82 0x242481c56908f2 0x17c42804905849a 0x161433149078bce))) (q (q (w 0x20c04480989213 0x23dc3574089877e 0x24362ea84409217 0x1dbc487c77f0ef9) (w 0x12ac32286651223 0x176414e49138c56 0x190447d8748922b 0x19b443a49178b4e)) (q (w 0x19ec441466d8cde 0x194a48cc66d1186 0xcc4103491b8bc2 0x131c277491d865e) (w 0x1df43bf875e923f 0x20140c088809243 0x1db437a49239182 0x6340be87fa924b)))) (q (q (q (w 0x24a622c8846924f 0x1df4495c77f0e29 0x175a497c4bf125b 0x19923aac6a10eaa) (w 0x16b2498c6a10efa 0x1d3c38349338a2a 0x174426b49358e6e 0x1a843be8660926f)) (q (w 0x24ae49587009273 0x1c7c38e493b887e 0xce425f86e30e3b 0x1b8e31586608673) (w 0x10fc49ec5cd0cc1 0x1a7634e8786927f 0x198a4a0c2ab0cc9 0x231c10349438c56))) (q (q (w 0x25160ce81b1036e 0x1dba4a3c3250cc9 0x6c410349498efe 0x253606587d49297) (w 0xd4a4a7c26d040d 0xf7432d495184f2 0x2556065883c92a7 0x21aa4abc77f0e8d)) (q (w 0x15c432c49598196 0x25762e2866492b7 0xeac36487130df5 0xa2414e495f83ea) (w 0x524b1c0bf12c3 0xfac49f4965817e 0x9e41a543e987d2 0x24fe0d8829887d7))))) (q (q (q (q (w 0x18444b3c3130cad 0x7d434986ca92d3 0xc7c30886568d97 0x25b631b820692d7) (w 0x23ba4b7c49d097d 0x25324b8c4bd125a 0x86c103494d818a 0x20dc450801492e7)) (q (w 0x1f1c28f87be9143 0x217c0c6885692eb 0x6740cf81ee92ef 0x25ee3b2876292f3) (w 0x1c944bec77f0e61 0x2606318866492ff 0x1df2364c6c903e9 0x199c499895792ae))) (q (q (w 0x255c33149838b0a 0x261e0ea81f0930b 0x1614350873109dd 0x6c40f94989898e) (w 0x23c4220498b84da 0x1a84380877d131b 0x1fbc3fb8014931f 0x61418c83528fdf)) (q (w 0x26463b287748fef 0x19124b2c0d312c9 0x18ac322499388fa 0x12f60b584bc932b) (w 0x190a4cbc62b0c85 0x8ec1a449999222 0x11bc258499b8486 0x5540a683f7133b)))) (q (q (q (w 0x18e631c85f4933f 0x1cfa4d0c49d087d 0x24962c883ab124a 0x268e0ac809d0f15) (w 0x1e0c4d2c7650e09 0x1bb24d4c43f134f 0x26b638c89ab8eca 0x26c625f89af874a)) (q (w 0x12fc027805d1345 0x268e3758715074a 0x17434d86ed0749 0x5fc25f878b0e32) (w 0x1eaa4d9c15502b2 0x26cc3d549b581d2 0x1df422288f901ae 0x14b44d186a10e02))) (q (q (w 0x90c11d81d30f62 0x7624d1c40f093a 0x26ce025819f03ba 0x157c1b384e30f7d) (w 0x1bb4320839f0aba 0x11f434c869b0ee2 0x12fc3d487170e32 0x1eac0aa815902f2)) (q (w 0x23e42e480d70646 0x1df421f84450cca 0x18ac207849d0e02 0x162c106825e8ddb) (w 0x16bc2d386430126 0x1b9c1b6855f0bfe 0xeac37986870d9e 0x12dc00e847908e6)))))) (q (q (q (q (q (w 0x1dbc1d2839f097e 0x1a8437587150e8e 0x12743db87c30dda 0x1b9e31587b5081e) (w 0x138c27382250afd 0x87c11281f28ddb 0x4840a049b78afe 0x27410388f5060e)) (q (w 0x26dc27281e10366 0x11f43d483a1009e 0x12fc25b815908e2 0x103c0cf86eb0e2a) (w 0x167c37683670f96 0x18ec2fa41e18f8a 0x1eac0ab80a70246 0x199447c80d70646))) (q (q (w 0x1a84380877d088a 0x10bc1b9801503c2 0x14843df86ed086a 0x268c4d987b10dce) (w 0x1ed433787cb0c56 0xedc1d687c5033e 0xfbc1fb862707be 0x13f41b0838f07f6)) (q (w 0x13ec30c83770096 0x113c3dd849d0c12 0x10d415140a78b3e 0x6dc27284e70c9a) (w 0x78618e820682af 0x6d414f8299050e 0x10da373c43506ea 0xa7c14c85f30c9e)))) (q (q (q (w 0x18dc21585f48c9f 0x6d41038015050e 0x259432749a38362 0x1ecc0ab86e71346) (w 0x67c1b081d3056a 0x1f1427e84fb0096 0x78618681e082af 0x55c327c2bd0f61)) (q (w 0x167c05383350d02 0xe3c31383ad0966 0x13ec30c804b06c2 0x18ea053c44f0c12) (w 0xa242fa80a905d2 0x1bdc23c83aa82af 0x1a2c176868d0c8a 0x5c0da88eb0532))) (q (q (w 0x108c06b8157002a 0x10fc22284210b92 0x1a8434d876f0e0a 0x1ecc3be878312ca) (w 0x18ac32782b5128e 0x19e433587b50f96 0x67c24e80a70f8e 0x1edc3e187ad0f8a)) (q (w 0xe3c31383df076e 0x13f422787bb06c2 0x13ec30c83770096 0x23fc25b40a78c12) (w 0x1a643b8864482af 0x193e47e864485d3 0x252c14f46998982 0x1dc63ae86f68dcf))))) (q (q (q (q (w 0x23ae35087011341 0x81a4a5c06903e5 0x24b433249a3850e 0xc9c25184bf1367) (w 0x1a463498690864f 0x1ed2349c2890151 0x26ee33c89b9856a 0x12c4dec19f03b1)) (q (w 0x270615e87b4937f 0x1e1c4e1c71d096d 0x1f1a4e2c8f90946 0x1c7c38449bb9376) (w 0x2ee05d8960938f 0x19024b0c6290cc9 0x186431349c98c56 0x189a4e6c4fb1397))) (q (q (w 0x23f426049cf8c16 0x24ee49d84ba93a3 0x12ea4e9c40f0981 0x24ac25d49d58c9e) (w 0x1bc638f86f093af 0x2472359c69f0d65 0x5e41a98351062a 0x276620a84be8e3f)) (q (w 0x18644edc6090c4d 0x1a2c00049dd89f6 0x181c271468b8d1a 0x90c11d834a8d1b) (w 0x2786303862693bf 0x16024f1c4011389 0x27962dd85c107a2 0x1fe24f3c4010b81)))) (q (q (q (w 0x18e24f4c49d0946 0xf24320442d885a 0x27ae34f86da8c73 0x3344f6c2890029) (w 0x74c10349ef853a 0x19e42af885093e3 0xe924f9c83f1092 0x4fa4fac40f0a5a)) (q (w 0x1a7c36b413f823a 0x1b5e2ae86408d3f 0xe7a4fbc9ad0981 0x1b140fa49f9881e) (w 0x27ee2e584d28d8b 0xeaa4fec5271191 0xc1410346f78dee 0x28060d2829893ff))) (q (q (w 0xc6e18d830b040d 0x6d44f649ef93de 0x1b9a4f6c2a3053a 0xb8e2ad85ed05c6) (w 0x1c6c373c74f0e99 0x273630289cc8e9b 0xa72038c02700e1 0xafc41f4a038442)) (q (w 0x29c503c2c3140b 0x21fa504c9cd0cde 0xae442b4a0b857e 0x283e0538a0d857e) (w 0x189a508c66b0c4d 0x1bba509c6050cde 0x1ac635886ef8e9e 0x139250ac0790285))))))) (q (q (q (q (q (q (w 0x5a43eb4a178af6 0x1a140004a1982e2 0x1a7433046858d0e 0x5a425d46878e12) (w 0x1c2647587148d3b 0x7660cf89ef03b1 0x283a475c2c31089 0x27b24f7c9cd0cde)) (q (w 0x18140cf81d303c2 0x28260ee8a08941f 0x281450782bf10f9 0x19bc4f789651412) (w 0x12c0cf8361139a 0xa400a49cd814e 0x7cc2f98289086e 0x27b40d8821d053e))) (q (q (w 0x10ac00a49ef92ca 0x259414f85f5036a 0x76424989ef1346 0xe3c1d683b70772) (w 0x74c4f682e3089e 0x182c27e84fb0c32 0xd840cf804b12ca 0x190c4a389f283b3)) (q (w 0x21243b787830bfe 0x1c140df86a10d36 0x54315849d0e02 0x17d4210842b1342) (w 0x18ec305837706c2 0xd844b2860b053e 0xb8e176884f10aa 0x1fc441f834502a9)))) (q (q (q (w 0x1a6c3c188f9128e 0x18ac24e84450e0a 0xddc171828901f2 0xfdc1fd83b710aa) (w 0x21140728361071e 0x1a8438a84ba81f3 0x11c43c9870102de 0x127421b8099088a)) (q (w 0x1c400a80310056 0xa7414c85f30512 0x90c11d80e501f2 0xfec1f789bf03fe) (w 0xddc2278845071e 0x182c05384fd0c32 0xd840cf804b12ca 0x273425981d913ba))) (q (q (w 0x3e61b984e680e3 0x244a0ecc47d1389 0x90e23e85ff065a 0x1c605382c300e1) (w 0x272171c11b0279 0x24ac25f43f7809e 0x1a8624e869b888a 0x2a2382c49d1089)) (q (w 0x1bb443049658236 0xe841d283670a42 0x1c04084877f0dd6 0xeb41dc84450d42) (w 0x394434840f093a 0x217415f88570cf2 0x29c27e84fb06ee 0xe143048071139a))))) (q (q (q (q (w 0x186431380a70572 0xe3a038c60909f6 0x12c0388361089e 0x29e315864680e3) (w 0x25c04e807d0839 0x116c03844fb8306 0x13f6207869a80e3 0x27404b83d30839)) (q (w 0x1a86036809c8c8f 0x4f2376c66b0b81 0x157c320411f823e 0x159c17e86428e03) (w 0x273620484b6937f 0x277606b804f0225 0x1a824f6c30f13fd 0x255c2d446a184f6))) (q (q (w 0xf5427249ef8cc2 0x1dfc39249ff89ce 0x26164c285a8940b 0x28261be84ab0889) (w 0x110c507c5d109dd 0xd3413389ec9437 0x86c14d4a1d86a2 0x287e10f86550bda)) (q (w 0x242e504890b0215 0x42a510c4130749 0x22c04e4a238156 0x289e2c28660944b) (w 0x16b23beca050ef9 0x28a63308a0592ae 0x1412515c7650f05 0x28b630c85330996)))) (q (q (q (w 0x1902517c9910e51 0x23844f64a318b96 0xc541034a338626 0x25243984a35860e) (w 0x131c2af84f10c86 0x13d449a84428e63 0x1cc62ff87309293 0x7ec14381c30535)) (q (w 0x28e60c48352946f 0x1ac61d286b10215 0x257a51dc3f90b35 0xd2251ec58d0b1e) (w 0x17442794a3f8622 0x290e3b2874a9483 0x157c27887350b52 0x18ac2c28730948b))) (q (q (w 0x131c2c28a448e63 0x291e25588ee948b 0x1c1c15985d5088d 0x173c15944478db2) (w 0x1d3c3c186d90cd2 0x173e39a87370eca 0x16a22eac97f09a9 0x161427746d991e6)) (q (w 0x3a4255844692ff 0x1b6c1594447865a 0x1e2427886e50ba6 0x3a42558a470b9e) (w 0x1d9439445cf865a 0x1ca651587348db7 0x2472514c62b1451 0x28ae1a6835304e6)))))) (q (q (q (q (q (w 0x13ca39bc74f0e6d 0x157c3214a498392 0x1cae3a7872a9497 0x1422526c0c30531) (w 0x8ec1a84a4f8092 0x294618789ed123a 0xd341a982711239 0x99c045824e94a7)) (q (w 0xc3c4f68a51123a 0x17b414e4a5194a6 0x15f410f835294ab 0x195432b83d90986) (w 0x295e1bb85048987 0x188c32289910ec5 0x110a4c8c5f90c56 0x23dc3af4a599482))) (q (q (w 0xdf4311844514b7 0x2486490862294bb 0x297e3118a5b0881 0xa62530c92111d9) (w 0x1f22012c025004e 0x298e22b82c3058a 0x1952532c2c511bd 0xdf44584a678ae2)) (q (w 0x29ae2c284f094d3 0x25ca536c2c51165 0xfc2824973847a 0xa8c143897294df) (w 0x2892151c353053a 0x17c414d4a718686 0x29d62728a738bba 0xa7a53bc413074d)))) (q (q (q (w 0x20a53cc5dd0be2 0x1a440004a7b87ba 0x173e2c285ce8d23 0x13d253ec0e91005) (w 0x21c04e4a7f86fa 0x2a0e15e88809503 0xa7a542c4c709e1 0x290c3b14a039406)) (q (w 0x290e31185ad0ec7 0x2a1e002800301f5 0x2202500c2ed1401 0x50a544c2bd058a) (w 0x131c2794a8b8056 0x1f1a547c37d151b 0x2522548c78b04ba 0x1ed24a4c58506fa))) (q (q (w 0xb0c3e44a93940e 0x60448e8350952b 0x298e22c8a62952f 0x13d454cc7290ccd) (w 0x1cd254dc37d0b0a 0xc2410347358eca 0x17e45304a9d862e 0x2a7e26584fe94c3)) (q (w 0x23b235bc6e50d6d 0xb1443546e59332 0x1dc43744999856e 0x3a440347718756) (w 0xc3c13983529543 0x17b42aa86549547 0xc4c1a6829d0546 0x2a9607487fe8547))))) (q (q (q (q (w 0x70a553c28901f5 0x2412554c02b0446 0xb447a490587fe 0x2aa60ce8aa891eb) (w 0x167231dc55b0c75 0xd841c6459d8aae 0xe461b08390871b 0xe3a266c3650999)) (q (w 0xd7c1ba438f86c2 0x76e0cf81da86eb 0x15f22cdc5570b35 0x15542bf457d8aaa) (w 0x16062aa85808aff 0x7020e1c19d0385 0x6740e241c1833a 0x25ce0ce8972838b))) (q (q (w 0x197251dc5571475 0x15342b74aab8186 0x24562f389148adf 0xdb20e7c197039d) (w 0x6540d7436d86ae 0x16462a78590835f 0x285a264c5510991 0x184c07c4a178c1a)) (q (w 0x2a3e2888a8e81f3 0x287a504c0df1411 0x15544db4a1f863a 0x80e1018a36936f) (w 0x291251bc17f14a5 0x14343984a458a1a 0x240e2ff89028e63 0x2a6a1f4c4a907d1)))) (q (q (q (w 0x145c4a44a538a2e 0x28f62a78a3c9293 0x222528c17f14a1 0x19d42614089801e) (w 0x1a3e34780008987 0x82000c6890001 0x1a5401046898d2e 0x28e35480a28043)) (q (w 0x7d234ac6c103e9 0x1b1c0fa46978d86 0x866366821883eb 0xeaa354c6f30755) (w 0x1be41d546c18dea 0x1b1e37d83aa8d87 0xfb21d5c6fd0755 0x1c3423343ed8dfe))) (q (q (w 0x119e38784668d9b 0x175a264c7230991 0x1d642eb46f38eae 0x175e3ad85d68deb) (w 0x1a221f6c77f07d9 0x1dcc05146898ee6 0x1b363b986cc8147 0x862379c7730de5)) (q (w 0x1d9437a42198e9e 0x1a563b586948deb 0x2354c76b0d51 0x1db434b40018eda) (w 0x1b063b686c08d2f 0x1ba235ec75d0d79 0x1d0c0fa46e98eba 0x1b0e3a186c283eb)))))))) (q (q (q (q (q (q (q (w 0x1b1a347c7130d1d 0x1b8435346c78e26 0x1ab637086ac8d4f 0x1ae236fc6e10dbd) (w 0x1b8436946b98dc2 0x1b8644c80148da7 0x521dac3b50029 0xd7c00a436386c6)) (q (w 0x1be640a801486bf 0x5237dc8970029 0xd8400a435586aa 0xd961b2801486c3) (w 0x521d7c3af0029 0x210c00a43bb8776 0x1bfe44780148dfb 0x52386c8710029))) (q (q (w 0x227400a470f914a 0x1c8e44380148e27 0x523a1c8930029 0x222c00a474f8f72) (w 0x1d6642d80148eaf 0x523adc79b0029 0x4c1df40158fb2 0x1d7640c83be8027)) (q (w 0xefa004c009077d 0x20bc3ae400f801e 0x1b8641786e0877f 0x1be2266c1a30999) (w 0x20b437d46f98326 0xd5640b83548df7 0x13221b2c1a306c9 0x202c37e44c98336)))) (q (q (q (w 0x1bfe41286fe8dfb 0x1c3a386c8130e19 0x20cc389470f9076 0x1c8e40e87228e27) (w 0x1d3a3a1c8290e85 0x20843ab474f8f5e 0x1d6640787588eaf 0x523adc7910eb5)) (q (w 0x184450f40158fa2 0xc9e0b183268ebb 0x2223b2c51914b9 0x9c0e140898006) (w 0x22823b5c29f1406 0x237c004800f0026 0x1dce2ff8a4a8edb 0x51c3b981310c81))) (q (q (w 0x1e243c086b711f6 0x18ac255832d148e 0xa2414f41318abe 0xdf4431477f836e) (w 0x10941bf868a8f23 0xa7a3cdc441088a 0x148c3fe47b9836a 0x143c28f88d28fb3)) (q (w 0x17e42fd88cc902b 0x17ec2fe88609033 0x210e2918860905f 0x4c242dc5231199) (w 0x1d8c2d741318bfe 0x1d8e29484130c46 0xa6a438c367086d 0x80c1438887805e))))) (q (q (q (q (w 0x1d7411e82070407 0x222e1518353069a 0x223e14c8aa90285 0x1c9c47d8a3109a9) (w 0x103c1d348938bfe 0x22664fb83a6912f 0xf6444ec2250af9 0x179c32a86570536)) (q (w 0x87c4b648a58bc2 0x222a10fc6590cae 0x70a445c3130c22 0xa6c14e802f044a) (w 0xbe32c86570bda 0xa724b6c3350d05 0x81a101c2870406 0x1a2a138c27104ce))) (q (q (w 0xc8c1a440d981b2 0x260624c898093ef 0x101e203840d0755 0x199423886290cad) (w 0x1acc3a94a1f896e 0x237c13887a49463 0x80c1384a4b906e 0x2a6e49684ba94bb)) (q (w 0x15f2556c4990975 0x18dc32b4aaf87b2 0x2ab623a8aac9563 0x199a559c21b0385) (w 0x1a3a55ac32d0946 0x131c4bf4ab7815a 0x66c26a88229573 0x38406c4abb832a)))) (q (q (q (w 0x199448786ae81b3 0x228c2af84d281c3 0x2af61ab835d111a 0xc0a55fc62b0ee5) (w 0xb41ba46dd8dba 0x2b0e21b8ac187ae 0x2b1630b80d10286 0x2b1e17a862f0c89)) (q (w 0x2b262ff855f1391 0x3d607a80f71141 0x2b2e11882330cc5 0x8c611882330ccd) (w 0x782566c55109a9 0x2b3e0cf8557048e 0x13ca568c6d30755 0x134a01cc0370072))) (q (q (w 0xf2c26c4ad3898e 0x2b424044d9878e 0x1bdc361868b0e22 0x154c2a786608903) (w 0x1b0e31986648aa7 0x10da01cc4c70071 0x15345664711884e 0x15ac1068642959b)) (q (w 0x2b5e20183a495ab 0x70a56cc03106bd 0x128c25d4adb8aee 0x4c00786fe95bb) (w 0x34c3874adf8012 0xc4c41d8a3295c3 0x2a060bf8a809467 0x2b8e21380d1086d)))))) (q (q (q (q (q (w 0x2b62572c3230cc9 0x1d042c84ad9833a 0x2b9e31986628e83 0x26a574c7370ecd) (w 0x1642575c08d0832 0x3c3914aed8e8a 0x2bbe45780130012 0x12fc4d6c9ad074d)) (q (w 0x26be4d784c095e3 0x134a579c36b0745 0x15a41e08641145e 0x1a9c04243c18bfe) (w 0x18dc32a40858292 0x1a9e54d88ec8293 0x195254dc5950a0d 0x2bd610381e10aee))) (q (q (w 0x128c57bc62b13a9 0x128424c86c695f3 0x128424c86f695f7 0x27f629689fc95fb) (w 0x27b257fc3ef0839 0x28dc5288a1d0496 0x9a41034a5182fe 0x67414d427384e6)) (q (w 0x9cc1a54b018342 0x2c160c383529607 0x524d6c9ad096d 0xa62583c0d101a6) (w 0x18ac0ab4b098622 0x2c3613e83529617 0x1f463e883111601 0x2c1a587c62d0c81)))) (q (q (q (w 0x91c4de4b07817e 0x13324dec50509fe 0x221c14e44cd8ab2 0x12ec4968660910f) (w 0x2c4e03e81429623 0x2c56135808b0135 0x2c5e068831b0539 0x2c6655485f30541)) (q (w 0xa6a58dc0dd0ff1 0x179c32a888715b6 0x15a426948878bc2 0xdd256dc5ff06d2) (w 0x1a43864b1d87aa 0xd5c1cf4b1f80ca 0x8c04d4b2186b2 0x25ec3114b23813a))) (q (q (w 0x2c9e25d8b258e32 0x1da2594c0a50255 0x32c14e4b2b8e3a 0x5a423e8900965b) (w 0x2554189829c965f 0x1f4c146847d10aa 0x2cc62ec85e71556 0x12fa599c37d0889)) (q (w 0x2cde0b78b358822 0x26c04e80230105 0x161431589168047 0x161431589ee922f) (w 0x1e0447d877293df 0x4c607481309673 0x26162af862b1309 0x81c2b882e70ca9))))) (q (q (q (q (w 0xd4c11e875d04fe 0x1834405884f0626 0xa8e30882a29677 0x194a59ec5190c45) (w 0x1d843114b3f8ae2 0x2d0e16088529683 0x29ba5a0c7271681 0x12cc4944a6f807a)) (q (w 0x174415684f29253 0x23dc4be843f088a 0x2d1e2088792968b 0x12ec5a4c92b0881) (w 0x2d361bc869a9697 0x19525a7c55d09a5 0x2cac25f4b51953a 0xba43c04b538c46))) (q (q (w 0x11f417f88ed0c56 0x2d56294862285d3 0x2d4e294840f16a5 0x23dc48789410881) (w 0x2d660748b4a96af 0xdee2c3837b09dd 0x2d6e2d6874d0981 0xbb4189899510a9)) (q (w 0x221e44388a496bb 0x137e01884df0385 0x141424f87651095 0x12402388450fe2) (w 0x3ce06b80f301de 0x2d7e4ea85cd1695 0x196a4e8c9d10c91 0x18cc4af4b618af6)))) (q (q (q (w 0x199c33283e70b16 0x18ce47b890f087e 0x24c24aec95d0c45 0x1bda498c7150b8a) (w 0x185c14e4b638f36 0x290652088e896cb 0x2d9e2b981bd09c9 0x24a442384510e09)) (q (w 0x2dae2e48b5696d3 0x5ac25b89d50e2a 0x2db6315847d0822 0xfc400280830135) (w 0x11bc2588129075a 0x24740458155029a 0x17244ea4b6f84ce 0x1fc4074815d1696))) (q (q (w 0x21145b6879316de 0x202c427862b08a2 0x211c3e9847d16d2 0x14a44284b6d9252) (w 0x22c200809c96df 0x1c743f88793096e 0x1de40ae816b04d2 0x14a45ae89d510a2)) (q (w 0x43c22d88530bf2 0xbb45b48b6d0c56 0x202c42789ed061e 0xc4c42a847d060a) (w 0x24a442383110fa6 0x116c4c8885296bb 0xc4c42a847d05da 0x24a442383110fa6))))))) (q (q (q (q (q (q (w 0x116c4294b5d96ba 0x2dc641e8b6d8576 0x76442a4b5d96ba 0x1f4c5b6883d0626) (w 0x10440be87f1030a 0x211c5ae818b0f26 0x15c442441d99252 0x2d4c31188510a46)) (q (w 0x21440c58b0c96bb 0x2c36208840f0f26 0x195259dcb3b0699 0x18a42e2861116ba) (w 0xcb44e2866510aa 0x243c0ac817d0fe2 0x12dc38c897b0e2a 0x9f45b7862296bb))) (q (q (w 0x21542e2888b1676 0xd4c19188ed0cca 0x243c4bd8b5d069a 0x214c25b87150e32) (w 0x202c4278b0d08b6 0x7645b48929108e 0x2d5c2288844961b 0x25ec31185c50b92)) (q (w 0x14a425b87150e32 0x19bc4288853081e 0x2da449488470ce6 0x15bc1d485909677) (w 0x1464365873d0e8a 0x854194832b0a46 0x191447686610c46 0x1c6447d890f12f6)))) (q (q (q (w 0x12dc0ab87170e2a 0xc0a3a2c5f90c56 0x1b7c16c87f102ba 0x165439e8207123a) (w 0x13942de856f037a 0x1854265855d042a 0x212c32086450976 0x146447d871d1092)) (q (w 0x1e043c3850b0a46 0xd2419188ed14c2 0x1044204879304fa 0x17e42cf87450802) (w 0x202442788530cfe 0xcd4423880b109a 0xc0e42a862b051a 0x167c0c58b470e89))) (q (q (w 0x116c429867f0606 0x20245868b3b10aa 0x2da44948847109a 0x3cc089430383b2) (w 0x1bf426f88f500c6 0x17c42f98289086e 0xa64111802b053a 0x6140a185f90c2e)) (q (w 0x116c3e9885312aa 0x2cc4238828d08fa 0xc42708b1c81e7 0x17b42f9865b086e) (w 0x255414c84df853a 0x3cc42a8611051a 0x24a4423830308e2 0x1c5425b40f383b2))))) (q (q (q (q (w 0x3ce0798b7083b3 0x1c627f80710a01 0x3cc41f845b1685 0xc0e26584e481e7) (w 0x189a270c8f70881 0x132c34646df8a7a 0x1d162ae873d8a66 0x138236fc66b0dbd)) (q (w 0x12fc19387150b9a 0x138619a8a06864f 0x2112494c0f30f62 0x61c3c94955889e) (w 0x1a6c0688411111e 0x1ec415c80e5107a 0x223e494883f01e6 0x2c362ff851f1649))) (q (q (w 0x2c962e488e912a9 0x2cc618382710e3d 0x214a4d9c9b30975 0x3cc3d88b3b858e) (w 0x164459988449687 0x15bc31383a90c36 0x23dc2cf86790a7a 0xea642484bb0e2a)) (q (w 0x186429984cb00e1 0x16462c2884b0adf 0x160c42483a910a2 0x27cc58188508753) (w 0xea4267855f0406 0x1a5439f873b0556 0x23b419182390d2e 0x2134404884f1622)))) (q (q (q (w 0x243c494883f1016 0x85417684bb0e2a 0x182c31589d51202 0x23b416d8b43107a) (w 0x275425d8715121e 0x3cc3d882b90c56 0x15bc592884a8753 0x17fc58888490b06)) (q (w 0x23dc5a1862b0752 0x2d421d4c4bb0e2a 0x1b7c2dd85e104d2 0x161442885710a7a) (w 0x19bc405884f0b06 0x39422046978c0a 0x13c239dc61b108a 0x1cec313850b0552))) (q (q (w 0x199c33085cb0b9a 0x19bc07987b10d2e 0x14cc31346978c0a 0x19bc34b884b0c32) (w 0x39459946978c0a 0x1864422884b0e77 0x23dc07987b10c36 0x3cc39d87b08e7f)) (q (w 0x2d8a39dcb4312aa 0xdac1b483790846 0x3fc1d389af1696 0x26ac38a88f7020e) (w 0x42a07fc4bb0e32 0x12ec39086b301ca 0x40c1cb8444820f 0x12ec38a88f7020e)))))) (q (q (q (q (q (w 0x158437b40ff81fe 0x17242e8842309a6 0x15c1bc8b4b0f36 0x3fc4d6839f0206) (w 0x2144207844f108a 0x142c39d884b0a6e 0x1a5c424873f0c4e 0xea442a866f0c0a)) (q (w 0x23dc4be890f1356 0x1c5c38a87190e4e 0x213442088090976 0x24a441f80f30f62) (w 0xf2c37b40ff9686 0x17242e8846309a6 0x41e220879b06f2 0x19821d4c44f1685))) (q (q (w 0xea442246978b12 0x23dc4d5839f020e 0x1c6408180570e4e 0x12fc57887170e2a) (w 0x21344208809081e 0x41e07f80f30f62 0xea607982b90f61 0xea441e8313005d)) (q (w 0x24a441f867908e2 0x142c08388510c12 0xea65a180ff099e 0xae444783111079) (w 0xea442a847d0fa6 0x212c227884506fa 0x1ec408388510a6e 0x2d0c494883f01e6)))) (q (q (q (w 0x142c26780ff08e2 0x23b44c084808753 0x42c54782a9039a 0xe7420187370f0e) (w 0x1a6c3578707138e 0xf1c0728b45088a 0x2104404837d06d6 0x142c07987b1109a)) (q (w 0x2d0c227884501fe 0x38c348439d8752 0x1bdc1d5879b01b6 0xde41f483ec81c7) (w 0xfa648788f70b12 0x38c318846316ad 0x12fc38a88f707d2 0x212c29b8851081e))) (q (q (w 0x20242278845073a 0x3cc3d8884d1082 0xdac07f83c71686 0x11e4071439d8752) (w 0x41c239836b07d2 0x2154428840f0a42 0x1cfc4ed866f0cf2 0x2134420880911ee)) (q (w 0x24a441f80f30f62 0x41e1ce80ff1686 0x11141d4c93509dd 0x1444263837d07db) (w 0x160c30c884b01ca 0x9f433c85c113b6 0x1004207879310a2 0x41c38a84bf166e))))) (q (q (q (q (w 0x24a441f80f30f62 0x2d0c4aa839d1686 0xe762c18590820f 0x12fc38a890f0cc2) (w 0x2154428862b081e 0x212a240c66f0cf2 0x276c2c285918a66 0x1c54487873f0cc2)) (q (w 0x2124240840f097e 0x24a441f8b43020e 0x20f4068865c8e77 0x14f431385e70572) (w 0x11f43e9873b10a2 0x181c07987b10c56 0x41c42480ff0902 0x1976494883f1686))) (q (q (w 0x181c2b8891b0dbd 0x23a42c889da911f 0x173438a88f70e7e 0x2144207873b097e) (w 0x120432e8855111e 0x41c424844f108a 0x11c45a18929107e 0x40c22240ff81fe)) (q (w 0x40e37889c7074a 0x9240e180250131 0x12064ab85a6820f 0x97a2c8c585144e) (w 0x8342c4858b15a2 0x1b9c3b985a70b5e 0x18ac3c0878511f6 0xc44149883c8cbb)))) (q (q (q (w 0x13541a4869f0ba6 0x834105891d0ef6 0x94412f820915aa 0x213c39586e70b5e) (w 0x174e2ff883f1016 0x247441e8a5d0691 0x202c427820905fa 0xb6c476473b85da)) (q (w 0x1ddc3b9873b12be 0x162c36086d10ba6 0x1e4c41f88090b12 0x2134424865d0c56) (w 0x182432e86611082 0x14840ab847308f2 0x21244f985ff081e 0x5bc0ac884d1082))) (q (q (w 0x1f4c0af87f1020a 0x3cc3d880ff02d2 0x2154315867910a2 0x2d0c494883f0cde) (w 0x169c49c87468ba7 0xd2419182b28cbb 0x28b432181c705da 0x16ac1bb85c904a2)) (q (w 0x1b9c222890d0882 0x1e0c3c289eb134a 0x145c42586610f12 0x18ac32e844f108a) (w 0x21141be83a48cbb 0x1e0c4d58517089e 0x1dc34446c1944e 0x118c35480e30d4a))))))))) (q (q (q (q (q (q (q (q (w 0x111422084b706f2 0x1e0c3c389a50e3a 0xd9c0d286610f02 0x113c27184e5108a) (w 0x1b0442585330996 0x19742ae85670aca 0x56442688411012 0x424082816902de)) (q (w 0x3cc3d880ff0202 0x181c33788550c56 0x19e442885d3073a 0x103c5a18929107e) (w 0x20fc5a1867910a2 0x103c25b40779252 0x1dc49c876e8203 0x214431585d3073a))) (q (q (w 0x20fc337867910aa 0x28da03bcb431252 0x5a43e980771662 0x57c3f8816f0f26) (w 0x202c07987b101fe 0x1de494883f109e 0x2cec03b844f0e09 0x286a03bc0f30f62)) (q (w 0xd4a07fc8f712fa 0x115c42341058302 0x1ec4163885300ee 0x1bac1d2407781e6) (w 0x426243865881e7 0x13521cec7290cc5 0x2d32231c4c70a1a 0x108c5a545d38936)))) (q (q (q (w 0x1a9623984970cbb 0x226a360c0e50885 0xb944b946d18a3e 0x17d239dc353069a) (w 0xcb40a3473f8996 0x23e425187890d6e 0xb0c22a87b68f27 0x1fc60b484c08fa7)) (q (w 0x2162426c2bf10dd 0xa2456c491b8572 0x24a621b8299053a 0x21324aac0d10622) (w 0x292442049578cde 0x226c29b85431122 0xd64285839f081e 0x1cdc377835d06ae))) (q (q (w 0x26be2c1856e935b 0x1b024f9c45b0f6d 0x259a360c35b06b2 0x9340aa4a1b8cde) (w 0x2b464d0888494bb 0x216256ac16113b1 0x148c4c84b038576 0xb1c44f4b2588fa)) (q (w 0x2cee16387b69663 0xa625a1c2c110dd 0x18543bf4b45836e 0x2d361628840968f) (w 0x11642288ad11111 0x1d7c47b835b06b2 0x1cee39d829896a3 0xa6414481b506a9))))) (q (q (q (q (w 0x124432d4b5d853a 0x1a7c3974b638c1e 0x2da622788848e5f 0x44a5b6c2b90f6d) (w 0xa725b8c17b00da 0x18ac4a34b738c16 0x22342ff8abc96eb 0x2dde1618840957b)) (q (w 0x27e25bcc2c30f6d 0x112a5bdc35706b2 0x15c42724b7d81ee 0x134c47985a696ff) (w 0x25fe28b897e91e7 0x1e6444d827b0b81 0x1004208840f0b06 0xd5c1ac839f09de))) (q (q (w 0x12745ba435786ba 0x269c33c886f0f33 0xd6433588a31342 0x19bc43749a786b6) (w 0x199c31583251146 0x2e0624e8585144e 0x112a5c1c06703e1 0x24741a44387870e)) (q (w 0x2244287888c970b 0x7c40f981d5036e 0x210442c806704f2 0x188c16282bb0a16) (w 0x22341898b44970f 0x2e262fc85fb1146 0x2cea59fc60d167d 0x9e42e14b3b88b2)))) (q (q (q (w 0x5262b881489717 0x139a5c6c22b0afd 0x19d44b34b8f8996 0x299e3068a6692cf) (w 0x15fa55cc50d1571 0x26243754b918452 0x2af655e88a29313 0xd6430c897f1121)) (q (w 0x115c44f497f86ba 0x2dec4444b3b9676 0x2dee377850b1676 0xd6c1ac87d315a1) (w 0x2cec4448b7b0e0e 0xd644c48b208fa7 0x2cec444840f0a16 0x14ec4488541111a))) (q (q (w 0x189a3e9c7d31082 0x25fe3e9897d12fe 0x2c8428b89cb1121 0x2224207897f0dd6) (w 0x1f4e30487d31676 0x15bc44685211579 0x2e0433088910b06 0x1c0c4e387270f0e)) (q (w 0x12741ad8359087e 0x228c3158b3b1112 0x27ca4bfc7d30cde 0x167c59d868112ae) (w 0x1f4e5b4897f0fa6 0x199a4abc63d0d01 0x10d414f497f925e 0x6dc4f9c4e71313)))))) (q (q (q (q (q (w 0xd5c288888d157b 0x178c2f386191122 0x26b448d8609139e 0x1b0438386ef0e6e) (w 0x22243e9889b134e 0xd5e22d87b71676 0x1b0620d807d013d 0x116c3db835716ed)) (q (w 0x224622d8b7886af 0x213248dc45b16d9 0x246c42c89cf0cf2 0x186c44888410a86) (w 0x116c3db8357110a 0x16ea1abc7d31136 0x2cc23e9c5c307e6 0x1ac1aa484d86ae))) (q (q (w 0x1144442489180ce 0x246e291888c9137 0x30c09e49a7968a 0x269c44f49ad830a) (w 0x32c3db49a786ae 0x269e4d38ad1909a 0x18540f9877f1121 0x984568891b036e)) (q (w 0x225440b89a713da 0x1edc2858357113e 0xd5c44f8b43109a 0x22461ab889f169a) (w 0x188c4268b510f6d 0x22441ab889f0bf2 0xd5c44f8b031146 0xaec56888589123)))) (q (q (q (w 0x1b42451c357113e 0x2d744468623170e 0x1d7c4518b451712 0xc4c30889a111ee) (w 0xaec420886f10b2 0xd6c1ac82c50582 0x2224448884d0f6e 0x226c1ab889f1676)) (q (w 0x1b7a1abc84d0f6e 0x2dc3bf46d18c0e 0x19c44ad46df8c2a 0x21063028a108f6f) (w 0x2a34426cae90c45 0x32c30b829e911b 0x226e238865a9123 0x139a091c12305d5))) (q (q (w 0x9042cd42eb886a 0x6dc143829a8483 0x246e130894e9147 0x253e0e9826503e1) (w 0x1404281861d071d 0xca4195895e9343 0xc601881c0934f 0x6dc1d2851110ed)) (q (w 0x2ac383829f0dde 0x42c2228a0d1526 0x3f402d841106fa 0x1f5a0e0c16f01ca) (w 0x2d042694a11863e 0xdea546c5fb0abe 0x4c3a7437b8a2e 0x2b463e28009001e))))) (q (q (q (q (w 0x2c0e21580bf0d25 0x234a590c2e50251 0x53a598c5190a52 0xbfc4c9414f9642) (w 0x58425f49938c56 0xa2437c4b218822 0x1ac3bf86f89677 0x24d4222477f80ce)) (q (w 0x275249ac37d151e 0x209a5a0c47d05f2 0x2d0e0cb853b126a 0x13ca5a6c4a31269) (w 0x2d460cd819706fa 0x157c55d8a2f0c81 0x11c44c84a2f9046 0x32c14e82ed086e))) (q (q (w 0x34c3dc4b5d8c2e 0x2ba427847b98c2e 0x2dc06386f895d3 0x157c449876096d3) (w 0x2ba43114b6d8c46 0x24f42204ae98b0a 0x2aec2b88838927b 0x2dde2ae85c50c56)) (q (w 0x209c0db85710605 0x184429185191046 0xb144044b798a16 0x2e06160881096f7) (w 0x122e245857d0ca9 0x20c25c3c6751701 0x130a5bcc52916f2 0xd344a882e71146)))) (q (q (q (w 0xc4c0c683531236 0xb1440482c11022 0x20d4308882b0326 0x117441a8b8708ba) (w 0x2de429788088987 0x2e1e16387ac96f3 0x115c41a44c38986 0x127449a44c38986)) (q (w 0x65c30c88271713 0x189c24e8b429727 0x179c4f94b439726 0x15040db89db0bc6) (w 0x18440728b431046 0x206a4f9c4c3103e 0x1eb24f9c9f3089e 0x27ce4f98b4388b6))) (q (q (w 0x271c22280e51685 0x14741be8b510e72 0x186440d8827093a 0x20225cac6270c36) (w 0xd324f9c9f30586 0x1d7448e4b9782fa 0x64c0be8353069a 0x2d0a5ccc3131056)) (q (w 0x24c431149f393e6 0xc8c2518b791642 0x62c1a587ed0f1e 0xc4c4a882791732) (w 0xb1440887ad1012 0x27cc41a82c1058e 0x1952498c4c3103e 0xcb4332862916ee))))))) (q (q (q (q (q (q (w 0xc4c5cc87ed0946 0x1c9c261881f0c22 0x2e1c3af890f0ec2 0x20d4160881116f2) (w 0x2d12498c93113e6 0x1eb42fd88230196 0x2dde1628809058e 0x2de64f98b791069)) (q (w 0xcb4251840f143d 0x243c5cc87ed0c22 0x188c3b4871d0ebe 0x130c40f89311062) (w 0x2ddc16387ad16f2 0x20d416088110626 0x6c44d1493193e6 0x20ac0c98299053a))) (q (q (w 0x20c457488349347 0x66c0cb86730cde 0x127422a881a93e7 0x13c439b87850cce) (w 0x1eb433588310b0a 0xc9416082bf106a 0x66c0cb89f31022 0x287e15f8b4293e7)) (q (w 0x24c43378ae99022 0x7545b489a296f3 0x241c5964b9983a6 0x11c425b4b9b8c22) (w 0x206c2f6849d0cb6 0x15740658451053a 0x184429a8abb081e 0x2e6c5cec4c3103e)))) (q (q (q (w 0xb143d688091732 0x27625cdc611058e 0x160c5cd4b9f82d6 0x1da438e87610e4e) (w 0x204433988310626 0x2de441a86230582 0x130c40f89f3104e 0x10543c74b9b9262)) (q (w 0x2e8612882770b5a 0x5640bf89d90f1d 0x2e865d08b7a9747 0x2e645ce81b103d9) (w 0xb1c16287ad1012 0x1c9c4158193123a 0xc4c3b4871d0ec2 0x1d7c4878ab50fda))) (q (q (w 0x19cc4188b9b1742 0x1d9c37382c11022 0x209c5bc88350c46 0x207c498861113e6) (w 0x5f45c349f38986 0x1fb45d089f30692 0x19cc4188b9b156a 0x1b9c16088110626)) (q (w 0x188c3af8767121e 0x130c40f8b79106a 0x2ddc41a49f39262 0x27cc49883130cde) (w 0x130c50f868293e7 0x27cc408859f1262 0x27ce5ab87148987 0x19ac3398b811069))))) (q (q (q (q (w 0x130e49884c31062 0x209a50fc0c70531 0x2d0c41a4ab58a2e 0x20d25bbc2c1057e) (w 0x19cc33788310a52 0x2ddc40849319262 0x13c2261c4c31262 0x157453a49319532)) (q (w 0x29d6322864105da 0x28be41185ff145d 0x2d4254cc2c31685 0x209c2af85ff0baa) (w 0x150429d88311046 0x142c54c88090a86 0x130c41c819b032a 0x1f3a2eac44f1036))) (q (q (w 0x11f41768159158a 0x28bc32184bf08e2 0x1c42f7862b093a 0x169c41385830c32) (w 0x113c40d840f16a2 0x133c22b881f0baa 0x1cb438e872512fa 0x1cac3bb87270e92)) (q (w 0x6540cd855f09aa 0x28be26188390bfe 0x198451389af104d 0x1f3c0ea895496ef) (w 0x209c0b48471145a 0x12fc25b83770842 0x1c74081844116a2 0x1e0c3c389a50e6a)))) (q (q (q (w 0x103c315849d16ee 0x207c26188390c16 0x113c40d80e508ae 0x116c3d682bf1022) (w 0x29aa081ca2f1046 0x20224aac19b032e 0x1982081c1031532 0x1f3a517c62b093a)) (q (w 0x1e3c23e8277147e 0x6dc5d18b3714ea 0xcb42e488090fda 0xacc22082c30646) (w 0x27ac47d89a50e3a 0x1e243c087830f0e 0x394290882316ee 0x6640cb845b0f5a))) (q (q (w 0x18ac08185d50c16 0x206c24e84c31072 0x66622b881f089e 0x182c0cc86810c4d) (w 0x115c261859f0baa 0x66430c8ab48333 0x2af441141038206 0x113c40d80e51726)) (q (w 0x202431385e70bc6 0x40c4188679172a 0x182c2ea8457103e 0x20d2081cae91686) (w 0x1dfa0ccc1030582 0x228c10345d596d2 0x74c2b9878f93da 0x132c0db81ed09ca)))))) (q (q (q (q (q (w 0x208c40482790c2a 0x14a4291852f1062 0x20d441581930a16 0x1f3e0cc88110206) (w 0x15cc0f681d30f1d 0x2044415819304f2 0x18540db84e50332 0x2cea3c7c5350996)) (q (w 0x74c4f6829b004a 0x64c0f681f303aa 0x1fb60cc88111056 0x2e1a40fc1d31535) (w 0x28fe081883508a2 0x26da535c42b16b9 0x1394273877f07aa 0x18542658535036e))) (q (q (w 0x202416387ad0986 0x1dfe0818835058a 0x1dfc411855f1575 0x188c3b087270196) (w 0x130c41c85f91062 0x40c41a82c70f5a 0x27b44d1477f8f9e 0x664408882b0326)) (q (w 0x40c41a82c51012 0x140c1f789a09347 0x241c53586f89343 0x268c0e985951706) (w 0xd9c30b87ed036a 0x17e40cd819509ae 0xb1c3d684c31072 0x66440882790f9e)))) (q (q (q (w 0x1dfc3c788230a72 0x40c41a82c51012 0x188c3b087270196 0x130c41c85f90f9e) (w 0x40c41a82c70f5a 0x1be60be8b84832b 0x1dfe30a83051145 0x14543af897d12a9)) (q (w 0x6544138103106a 0x130c41c85f90c46 0x209c08188350a2a 0x19c2ea478f832a) (w 0x14fc0f98b870c2a 0x1dfc48d878f1062 0x20d44158193036e 0x2dec0cc88110206))) (q (q (w 0x188a0c9c103106a 0x143c26188390bf2 0x65441381931046 0x206a0ccc103106a) (w 0x25f42798a3f06fa 0x208c28781990ebe 0x20d40ca88270326 0x40e0cd81970206)) (q (w 0xe3a0c9c2bb1069 0x7c20cac50107f2 0x169a0cbc2790a72 0xae440641998b06) (w 0x15f20cdcb430206 0x12da261c3dd0456 0x17ac21b44f3893a 0x20340cd81928bab))))) (q (q (q (q (w 0xfcc2ce41038206 0xdd20c9c5bb0b86 0x1ca4513419b87ae 0xfce1ae84c887af) (w 0x2b8a1eec3dd1719 0x186403844c98c2e 0x526306814880e3 0x286a3c7c66b111d)) (q (w 0x18444b347ad8c16 0x1fb629c894e8f9f 0x228a404c3111359 0x14e440f480d8c2a) (w 0x206e30089929023 0xf0240fc5d91149 0x185c58b43c18786 0x209e2ec88869047))) (q (q (w 0x24a2017c611005d 0x147c546482b8c2e 0x20d63088af49063 0x2c9a1f4c4a907d1) (w 0x127419348398bf2 0x140c2f18506864f 0xba630082e88a07 0x2ada1f4c40507d1)) (q (w 0x25aa283c103015e 0x1244068831f14aa 0x130c0a148878c1e 0x223e2f086268987) (w 0x17d2451c5431081 0x150c54948a5899a 0x2a3c43b492988b6 0x7c40f981c7036e)))) (q (q (q (w 0x25562c189e6929f 0x131c28883ed074a 0x2c7c05f8b4710ee 0x1e5c13d894f009e) (w 0x1acc37787370382 0xdf4222870b0e0e 0x273c2f3861910f2 0x21cc24e80e51526)) (q (w 0x181422b844f10ea 0x116c3da866b1252 0x109406d84428383 0x15040f640db86fa) (w 0x103c2af89d09253 0x1dac0338362929f 0x1dae0ce85f3004e 0x131c4b3c37d09dd))) (q (q (w 0xe7c210887092d7 0x1bc43af88f7087e 0x127422048718ed2 0x268e4638ade9327) (w 0xc762bb831d0cb1 0x157c4e988930e2d 0x188c59584c0935b 0x286e1be844293cf)) (q (w 0x17241b4856109a5 0x188c4604a3f8ba2 0x1d7c39888bf0a86 0x11444538a8f12fa) (w 0x71c0e9850b1172 0x246c2ff81eb03e6 0x22f445b88c313da 0xbb4143806b000e)))))))) (q (q (q (q (q (q (q (w 0x32c0da82990626 0xf6c0404a6b8f72 0x2be2040c4310066 0x1fe440c8a7588fa) (w 0x2a3645987db116a 0x1ce454784470ff9 0xdf41cf86f10dde 0x29d62ff8a74888f)) (q (w 0x1f8446b88c50ffe 0x16fc2008a8d088e 0x71c0e982470a8a 0x10444f344478a16) (w 0x1e842ff8a9988fa 0x28cc46387e511be 0xdc42c0844713da 0x20421b836706e6))) (q (q (w 0xd140f581f30a16 0x5640c5817d0682 0xbb403580070c2e 0xa641888313061e) (w 0x1ee42f980cb036a 0x2762040c45b08a2 0x236c24e816b161a 0x1f9446f88af0f42)) (q (w 0x246c13c8a33118e 0xc441a8826104ee 0x275424e88b286e3 0x1f82223c62b1322) (w 0x111a54dc7db1712 0x1d92223c5ff08fa 0x235c55ac819093a 0x2a6a55bc8e7116a)))) (q (q (q (w 0x2ad44624447888e 0x1e9255ac8a91196 0x111c23e816b1322 0x2c5455b8ab51536) (w 0x19fc29c85b703b6 0x7ac0f9850b038e 0xc00383710686 0xc4418982ed036a)) (q (w 0x2642223ca8701ae 0x237c2858a9b88fa 0x24740f988e10fca 0x7aa55ac2ed0676) (w 0x155c4f6891b048e 0x2ad414384469577 0xc4c18887b9150e 0x1c0da8299061e))) (q (q (w 0x27b41228152888f 0x124c1de846908da 0x111c016843707b6 0x185c1b8834303d6) (w 0x2a1c55a82870be6 0xc3c18983110f72 0x91600381b50532 0x13a4019853f07b9)) (q (w 0x44a019c37301f2 0xcc5358081048a 0x29e4189845108b6 0x185c03581b50532) (w 0x124c21b40338196 0xebc1dd835f0103 0x7bc13c8544848b 0x11c024850903d6))))) (q (q (q (q (w 0x17cc1448abb048a 0xa7c53c85e70342 0xc4418283130c2e 0xf761ba843686e3) (w 0x185c31d83b108d6 0x17d2223c3050626 0x185c29c84470c3e 0x201c0ae8b5288d3)) (q (w 0x206453088e50fd6 0x22cc0ae813088d7 0x238c47387e91196 0xc8c4f4846b100a) (w 0x79c234867f06a2 0xa5418883130a16 0x17d624f8b5288d3 0x200446d85ff02b6))) (q (q (w 0x1e843f288df115e 0x246c13c8a33128a 0xc44182826104ee 0x90c459415b833a) (w 0x201447387e91196 0x93c19189e908d6 0x13344f687ed09ee 0x2e0c28584690ab2)) (q (w 0x3bc023804102b6 0xc4418982ed08a2 0x43c1b8819d021a 0x90e065803308b6) (w 0x57423e85ff13a1 0x1fa4465840f0abe 0x11a640288e311ce 0x127c454894f1161)))) (q (q (q (w 0x13360ae847d1072 0x23dc26a85d10881 0x188c3b0875f0e4e 0x1f6c3f3849f0abe) (w 0x2db2266c4cd0fbe 0x1ff43e6880308fa 0x5742fa44cd899a 0x23943f58807116a)) (q (w 0x14a429188c889ef 0x206427b84cd0c77 0x74c46244cd88d2 0x7c42918519128a) (w 0x1f8227bc3050a16 0x1f6c4f687650fda 0x20e23dcc3110fca 0x1ee40ae894f88fa))) (q (q (w 0x2a6c3e649d18946 0x274618882ed13a2 0x28cc3f6861f1149 0x206427b89d08c3f) (w 0x29d227bc19d0626 0x22963f488cb02ba 0x111c30f84f7100a 0x914076815b099a)) (q (w 0xbb422886170486 0x67406b83110626 0x43c1b88295034a 0x90e065803308b6) (w 0xbb440288a511cd 0x1d9214ac3110626 0x201c45a88d70946 0x14e414a881909ee)))))) (q (q (q (q (q (w 0x11c266815b1706 0x90c215836301de 0x32c1b8819d034a 0xbb422d84510066) (w 0x43c06b83110626 0x27a42fc876482b7 0x28cc46f88af11a2 0x7ac28482611236)) (q (w 0x91407780470092 0x179c0d085f31576 0x1b7c0db829f14f2 0x185c06b810f02b6) (w 0x116c22880330196 0x56e18883050626 0x28cc3f2894f11bd 0x27a40e8850b13da))) (q (q (w 0x5f41a081eb03e6 0x914033811302b2 0x6dc14f81a10be6 0xcc06586170dbe) (w 0xc44189845b08a2 0x107c2df424382b6 0x27b41d983b90aaa 0x7cc0ea81d10a8a)) (q (w 0x62c1a0834503d6 0x91403381131576 0xa7c0d085f30512 0x116c01980cb0c2e) (w 0xa5618883050626 0x23843f28b2511bd 0xc4c176845b118e 0x3a43dc43418622)))) (q (q (q (w 0xc4441c847d0f9a 0x2a843b288d686e3 0x27a4189881906e2 0x107e20889c486e3) (w 0x239c3f487a508fa 0xdc61b88447900a 0x2a3402285090a8a 0xc4418982ed049e)) (q (w 0xe3227bc50b03a2 0x93402684f907f2 0xd8c0e88b8309ee 0x2a3227bc5e50bde) (w 0xc4c176854506e2 0x29f21b8c50b0622 0x20644f48a8d16a6 0xdc43f68469099a))) (q (q (w 0x13dc12281d11706 0xbb422d84510c2e 0x27b40d283110626 0xc1401983411236) (w 0x5641218295033a 0x44c19e817d0316 0xf7219ec0cb02b6 0x2c0c09383b108da)) (q (w 0x5f419e81278856 0xcc06586170226 0x90c0ad8311060a 0x49e30b8126867b) (w 0x32c30b876b0489 0xdd40404371833a 0x103c20887a28103 0x19fa234cb3113ce))))) (q (q (q (q (w 0x12c452e446d8626 0xf3c23684cd8b7a 0xf3e1d6835107b2 0x11b63c6847d0f4d) (w 0xf541e684cd0cfd 0x2041d683cf086e 0x49c092891d06a2 0x19c1b8842b1606)) (q (w 0x246c19e811103d2 0xa540ce834113da 0xc14188815b0486 0x32c30b830f0626) (w 0x56e22d84510066 0x11a448e81610fdd 0x14142fd83490eb6 0x2284088806d08e2))) (q (q (w 0x7c441583610dfe 0x2c045a2845b1706 0xa242f985f10bce 0xa640d88617053a) (w 0x90e13082010196 0x228423885fb08d1 0x5640c5882b0dfe 0x116c4cd81d103a6)) (q (w 0xa7414485f3168a 0x1ff214ac6170196 0x17242fd88a916b2 0x12ec38c897b0c46) (w 0x135c1b58690867b 0x108c2128a3f0756 0x11042e985c90ba2 0x22cc074840f006a)))) (q (q (q (w 0x201447188a11196 0x1c9c1ab833d11ba 0x12ec38a88f70e2e 0xdc64f483418206) (w 0xd2407d824b149d 0x196c33f43cf8226 0x11c421b837507aa 0x1be41e7815906e2)) (q (w 0x90c28581e90a8a 0xcc1008261052a 0x2c045a2845b08a2 0x17cc2f885ed0bce) (w 0x69430b829d0512 0x32c0ad82990362 0x44c0778800852b 0x279c25b8159093e))) (q (q (w 0x10dc3b484710e3a 0xdd4033840f0c46 0x1b8446d85230bf6 0x25141d988df115e) (w 0x2d140198295040e 0xa1c14485f31602 0x56c14c81b1053a 0x114422d86170196)) (q (w 0x17fc2af8762852b 0x25143d088df11b6 0x98413b891b11c2 0xa641a982a304a2) (w 0x155432a808086e3 0x239a1e7c3b3077a 0x25a423587e908fa 0x27a4285834108e2))))))) (q (q (q (q (q (w 0xd2c4ef83230486 0x5f41e7891b040e 0xcc1b88159030a 0x17cc2f68b01168a) (w 0x69414e82870512 0x32c0ad82990362 0xa54228845b0c2e 0x25440c283ce8487)) (q (w 0x17cc2f68b450066 0xa5630b80cb053a 0x18ac24e8ae50691 0x19cc4708493030a) (w 0x188c3af890f052a 0xdd429185fb086e 0xef446388df115e 0x17cc5a280330766))) (q (q (w 0x185c065815b053a 0x90c13c845108b6 0x1a842db81f0852b 0x298455b434180da) (w 0x239a1b8c3490646 0xf3e40287a5083e 0x142c3ec89e30b79 0x58419e441f94c2)) (q (w 0x107c403885b0f4e 0x160421b8471079e 0xa742f98b4506ea 0x185c06582990362) (w 0x11444f4867308b6 0xf3e13c83490646 0xdf420881610d35 0x201445988d50f4a)))) (q (q (q (w 0x44c28580d706e2 0xebc0338b830fda 0x92c1248341079e 0x2c045a283491336) (w 0x185c065829d0512 0x27a4339827908b6 0x1c7459a434188a2 0xcf4311846d0ed2)) (q (w 0x2e0c28584471032 0x6140c5824503a2 0x19cc4f4834102b2 0xa242f98b450066) (w 0xa1c103845108b6 0x9e414a86f9053a 0x32c14c81b10486 0xd060ad86171602))) (q (q (w 0xe341d683b70101 0xcf2122c245009a 0x24ac222433d93d2 0x1044074837d0972) (w 0x201445988d50f4a 0x9144b48471067a 0x7c43f689e90a16 0x62c08681110492)) (q (w 0xd2c4ef8159030a 0x81c37c834112a2 0x6c41218279052a 0x17b42f98289050e) (w 0x2d1414e8b010532 0xcc065861702b6 0x2632086c45b08a2 0x44607484ab065a))))) (q (q (q (w 0x1d7c47b815b921e 0x17ec29186230487 0x1be43fd88c1116e 0xa6414381b11236) (w 0x32c30b8b45053a 0x11444538821117a 0x2982122c45b021a 0x142c14ac4ab065a)) (q (w 0x1b7c093433d83e2 0x32c08780670eae 0xdf444688b6824f 0x1d5c45c86df0a32) (w 0xcf40e381d103a6 0x229c01987fb024e 0x246c4f6831108a2 0x17e441088bd060a))) (w 0x230412283131186 0x93c45b021a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(16,124521868339641412000743429),(17,515044718053547161499015979150),(18,103366240837765),(23,77380587534779238151790760),(24,887308094182588581),(25,8265010639267106594949),(28,13208337187768912502791),(56,9187550532977523703905),(59,1376296),(64,41875631339736506807811474335697371268),(66,556749474090244277097970156648469169831942),(68,38884340957047103400135936313234882695),(81,126033542186047456325828627),(83,1711436585126035516),(93,1098981675319402643),(102,846776247090651269),(108,14647012050794166018052),(109,1540287703248216083),(112,154489571754046),(113,465523892125557326400555437714272176775172),(121,1855540226450571272),(122,9150553421901131186296),(124,1044961022799282309),(127,124825649627337670324174870),(128,1585329197751713884),(129,35),(130,9445746381770938777759),(131,2542568099300901199494519804879232591740412044),(132,1153060608667295932),(134,8265010639267106594913),(136,210029672849439),(143,66499000599473590939918484),(145,75564874335441879278280851),(147,8265010639267106635929),(152,37783101282029213336199197),(159,66497856896837421320347788),(164,9445872508951535780027),(167,4503234731599910820776388678795406),(171,309521886338974382107604516944),(173,227072103079967),(201,77380144848956866029813934),(202,609136625549358436973200851078),(203,8892371081156141301896),(204,13577880060690827116624),(205,125357547167876),(215,10773132750418941878276),(224,9335174030108285902912),(225,1026915284316102788),(226,1026919682631049348),(231,10847144907794660253702),(236,1855536379099578448),(237,126455515504774),(240,9335106447525834768546),(250,14794766160564486242338),(257,9003038032051945513128),(268,128452353101016640017170444),(271,5192923329947815094563755007525026),(280,210013029539887),(288,131957436039345),(289,25300754463),(290,8265010643116202729625),(312,8633945523490613641361),(313,8892384591956164354210),(330,563016480854827039),(332,103366241058964),(337,77380587377131808972079252),(369,66497856775239681491239059),(372,4612122919272450531357),(373,9003056068993060470933),(385,9003074085041173471396),(397,8633927506343123763357),(398,9445872508950931742893),(403,29319661219447289413885974),(412,240188780329896536974230421536),(426,80273342496835),(427,67),(431,887298196832829572),(432,896305396087570564),(433,950348591616016516),(434,124804368744580),(438,1459221259950268420),(442,125358017388676),(445,1612350795918622799),(451,74357129229057803783684231),(455,117661570228358),(456,126457663250566),(462,197370525368382),(468,12654961887705280823366),(469,15053020595190753755202),(471,923326993851793540),(474,932334193106534532),(477,986377388634980484),(479,119860593524899),(480,37783433336941040001228877),(491,1616859344019447902),(494,73752887702697371646460036),(500,227056735150159),(501,9445818439365111021737),(502,272378244514564324466885181462),(505,222108194734179),(507,7674638256168252850185),(515,123314603042287727034376258),(534,74357940935341591244529842),(561,107598678099293235598630948),(563,126941712488478997090025498),(576,14130714927699797540944),(581,42540427933790804778689814218281549996),(606,106389051217826614903808017),(609,594282856124500891624589729940),(612,990910128676315293),(614,180359169769876775957149864350678689894686179359711382),(620,107598678058756989990314020),(623,76473561092628549823930516),(624,11274821657),(633,1585320401323090000),(637,4868332964280174423327107244474504),(638,34155733495849772264980502),(641,1071984270166769830),(643,14942159953224739758086),(681,25636462686),(695,1121527164602982497),(702,1080994217999302828),(703,1135039063399170220),(704,1135037413527748780),(712,36876406948852789460844624),(717,131957436039342),(718,131407076245678),(743,37783101295548812002377759),(746,1130537661654139028),(747,15790962430028167135282),(762,36574286196927723196383263),(793,4605257708740599656420994075173146015035654178),(796,114852565098911131373248581),(797,131956697145449),(803,594278926303732231058777817224),(807,13023964333070359429180),(812,1153060608667254972),(814,29319919527921814218211350),(822,1157564209166024768),(834,14351864145614343290884),(835,188574432346206),(836,126033025614159698469126149),(837,14647012050793696116740),(838,9187541525778134745284),(839,14942159955973048942596),(840,15089733908562725355524),(841,7748447747163028619411),(842,14352044302795457003554),(843,1720442135448895567),(844,309521886338924839761984585760),(845,29319919505397767626555414),(846,12986944728738600034329),(847,3547445),(848,72845455238512379174199438),(850,4612122917624860639254),(851,4612122919274463871008),(852,14352044320389790793794),(854,3350805),(856,257515709270439689015296950280),(857,3547417),(859,3547423),(860,3350817),(862,3252517),(864,72845344589573134576918664),(865,210013029646395),(866,14610298719827390726178),(867,14942340130748496445506),(868,14905446625006743552034),(869,15089914065743839068194),(870,126035018123768025208995866),(872,1139547611433148645),(873,3350833),(875,14020592917858611003484),(876,13171484235866900856880),(877,3449189),(878,117268165960611931365933084),(879,1031423831812808851),(881,210015110414430),(882,37783433390988083551780924),(883,3481969),(884,3252549),(886,76473745654672370307825840),(887,3481929),(888,3514697),(889,15385134060406556999730),(890,15532708012996233412658),(891,14610298737421724516418),(892,579414275993122874328551252121),(893,80273342496875),(894,756685010740740136),(895,1026900988382969956),(896,114852565098911132782731356),(898,963862685744357416),(900,1589824000614875206),(902,864771401797632064),(903,1134987379439861884),(904,1098999269787467924),(905,1080944183911415920),(910,3514721),(911,77379886400854259230040221),(913,963850593599782998),(915,3416421),(916,3137895),(917,3481957),(919,2924853),(920,4612194981816908087334),(922,3449191),(923,3481959),(925,633896029395852145253445492884),(926,1121526065091354820),(927,75566940623003906559590578),(928,14610325770565971460142),(929,1035908187637710950),(930,1121523316177797229),(934,3023201),(935,684627416702812184),(938,15237560107816880586802),(939,1008886589873487968),(940,810728206269186100),(941,657604719426961424),(942,1153060604975915181),(945,4464634545524141588497),(946,4464634540025644245014),(950,1117012568181407864),(952,11990861078954968186946),(953,14020088513050473963580),(958,3137893),(959,1031430430090764457),(967,1139547611097506012),(968,1035926876180766772),(969,4612122885185509474326),(972,1720443783642538049),(973,983027757818548724375484547076),(982,9335178538107838931125),(987,9335137994716412084412),(999,9335178524913699397813),(1000,1098984424098521116),(1001,9445818463007429746864),(1014,1085494515534733448),(1016,12986944727638283100185),(1019,9445872482559699689625),(1028,8117436686676624883865),(1030,1031427681311695017),(1032,9076883578782177681577),(1034,1080990362527146085),(1037,1711436584387518493),(1039,77380587620358628872519861),(1041,8633891475896837357725),(1043,77380587620352029118341288),(1045,8117513251720191443078),(1047,125356406153333),(1048,4612231016111485501508),(1050,5192923331761462141452026243301538),(1056,1139547611433148648),(1057,1026919679208005684),(1062,197370458308712),(1080,7647072601812231798878731275731014),(1091,140754468380829),(1093,5192923326925279062997258722361504),(1095,1153059510028239080),(1096,99517749035161),(1097,126035128867289459990429732),(1099,12101573076292473487368),(1100,31435650392705808942235656),(1101,9335178535360133562461),(1102,1080994217999302821),(1104,1116972980930379896),(1105,1139547611433148585),(1140,1540287703718486098),(1141,117659019165721),(1142,210015110283326),(1143,210015110283295),(1144,210013029818430),(1145,2353039321721917269672125079879748),(1146,108313439240333),(1147,3383639),(1148,210015110307871),(1149,3416445),(1150,3121505),(1151,13023964333070359560284),(1152,309521886338974382107604516896),(1153,37783433323428041827393568),(1154,131401304367238),(1155,1071984270166614182),(1156,1720442135448969278),(1157,255041943410096200865001144328),(1158,1540282755446104086),(1159,3383679),(1160,3137917),(1161,37783211921961260960677919),(1162,135802303979668),(1163,309520072839564499570479824976),(1164,1157562001754161216),(1165,8633945523490613698722),(1166,8633945526239057166495),(1167,13208364209916567396422),(1168,210564597842024),(1169,9150310206077084893214),(1170,2271904730338006202848682145497134),(1171,869283249036984350),(1172,9187509969790390550692),(1174,3137889),(1175,1724931989905735712),(1176,33249297426094277888819238),(1177,111225640025578959729721392),(1178,3800484194429417340950),(1179,107598678058756989319151652),(1180,227057339318366),(1181,29319919527919614859722784),(1182,14094852763866106617878),(1183,846776247359185044),(1184,210014908956695),(1185,210015110414398),(1186,6863004042621361627236),(1187,210014908956737),(1188,4169428079254236872726),(1189,8560081976655388745861),(1190,84122639171612),(1192,9445818439364976648352),(1193,76473782561661419192287373),(1194,9445818460804647608401),(1195,1157557060663509117),(1196,1116976830227611700),(1197,9445872508951536042172),(1198,14095005892301422313534),(1199,2150158270771006118241827568320546),(1200,210023566000190),(1201,134153036538003),(1202,63475173286816934754680979),(1203,13208364209916567371863),(1204,9445872513898734166197),(1205,13208364209916567396439),(1206,1157561459784024129),(1207,1585320400987488288),(1208,37782510954696409239257119),(1209,1053947328648847525),(1210,8855464059666629992472),(1211,6641553030194527731764),(1212,127554691555464),(1213,3449209),(1214,3383655),(1215,4058720597062372016160),(1216,210013231210558),(1217,36574175471425634928410672),(1218,37783101322570960462135344),(1219,8560329678483520290951),(1220,1098986623121899684),(1221,8560158544446727987336),(1222,14094852755069543628822),(1223,1860038328989499414),(1224,563016480854868028),(1225,1540284404713799702),(1226,1711436585662906428),(1227,1711436585663037500),(1228,16644472873),(1229,869298093920936096),(1230,1008928926440472731),(1231,554661822473859659052858130574),(1232,71939646596776409890603142),(1233,1026940575633997924),(1234,3449175),(1235,262470492037476332793527369762),(1236,1724930340168548422),(1237,3449161),(1238,309519165813126866225405919264),(1239,1121523316177100897),(1240,31435650401713008331194376),(1241,4501442454832206561312),(1242,711652309846917143),(1243,76171182140357687318487176),(1244,105563317248024),(1245,9482747933764325122072),(1246,74357498236005667501834374),(1247,114852565098911132782338093),(1248,105563317149720),(1249,1932097572764876880),(1250,563003285909930015),(1251,3514711),(1252,1711436585663037532),(1253,1153058410180968679),(1254,1585320401457348685),(1255,1153058410315186357),(1257,1585329197751697440),(1258,309521886338924840862301519904),(1259,1544788004811014176),(1260,12987016787982039646225),(1261,140754200477928),(1262,720660062951104521),(1264,1153058410315186405),(1266,5192920853161189796119410466226348),(1267,36574286156395326885986336),(1268,117658348167263),(1269,3547447),(1270,8633945525140149616802),(1271,37783101313563761341874224),(1272,70730683680981960566825122),(1273,1589837744980025426),(1274,12101573072442370629640),(1275,869298093987987519),(1276,12101573076292473503812),(1277,107598936367221066481573956),(1278,131956697014313),(1279,9003056068993060806820),(1280,99515734925349),(1281,1098977826827509908),(1282,14130714927699528908848),(1283,12886278169),(1284,1540287703248265241),(1285,131954281152537),(1286,12886376473),(1287,13208364209916567248966),(1288,9334917296341484306460),(1289,1139547611433074881),(1290,66497856775238581375606917),(1291,9335097462319832473764),(1292,864776896871931929),(1293,1540287703248683030),(1294,633896029395861152452834492561),(1295,846776246755074181),(1296,12101573076290661130248),(1297,10330847735215691055112),(1298,62870636662092569238446216),(1299,1720442135448969310),(1300,37783101322570959992520752),(1301,633898146528692006745246269599),(1302,1121523316177813670),(1303,1720443784515035223),(1304,3023129),(1305,869298644079460476),(1306,8633945525139679756445),(1307,77379886400860856299806865),(1308,9445746381770938777757),(1309,131957435981998),(1310,274853821881965740856030101538),(1311,13134590744420476936269),(1312,886468435123296017398301769766),(1313,36574286196934871163207728),(1314,4612194981816907989030),(1315,210015110225951),(1316,13208337187768711561257),(1317,9150454357554480742416),(1318,846776246755106969),(1320,77379886400857008009109649),(1321,4169428083102863310886),(1322,1130537659506532500),(1323,9076843046387410321479),(1324,886468435123296013548869959702),(1325,3088727),(1327,36574286156393677283016726),(1328,563016480854884414),(1329,1843241),(1330,16644923433),(1331,9445872513900143747260),(1332,1080981565830127687),(1334,136353803845673),(1335,9076843046387410083975),(1336,5213094309532466471032427897823368),(1337,124807187701924),(1339,12101573076290526912520),(1340,124806717800596),(1341,1067447680156934276),(1343,13208364209916567281702),(1344,62871263855894124295159943),(1345,136352327729193),(1346,13208364209916567396390),(1347,117658348609669),(1348,16644571177),(1349,66497856797758229383905413),(1351,1612345298226176038),(1352,8855121781692070961176),(1353,105564391800896),(1354,136349643374633),(1355,633896030576466281221019943071),(1356,309521584107501464047640092689),(1358,9335106449725394895010),(1359,9076870068535266418886),(1361,9445818439364506919072),(1362,1035914782559625239),(1363,7896021713497137275014),(1364,125355601207437),(1365,9002880402216092672153),(1366,1585320401255530525),(1367,1080994217999442092),(1368,9445872510600199241915),(1369,1026918033095172228),(1372,1612350795918647366),(1375,1711436585461653564),(1376,15302434957),(1377,9003038049645674791053),(1378,68916889231285583149793437),(1379,14020088509750529450013),(1380,1711436585461653596),(1381,210014908588079),(1382,13134604256868827963428),(1383,1139542110049312935),(1384,981897982155882520),(1385,107598678076773038438522948),(1386,12987016787982039638033),(1387,12101532540046328512520),(1388,108312969494662),(1389,13134644787616005505101),(1390,1585320401322639391),(1392,9297974246605583335548),(1395,210014103388219),(1397,72845418376549429549342860),(1398,15053047628335000698926),(1399,981902380337037398),(1400,31435650401713008196976648),(1401,12101532542244747280389),(1403,37783211944483109401493536),(1405,14942340134597927993410),(1406,14610298741271156064322),(1407,1080987069898653895),(1408,134153036538019),(1409,99516138307731),(1410,9445602263833278390417),(1411,99515802632220),(1412,869294244891959444),(1413,37783211994024354704490576),(1415,14020088509751603462235),(1416,4501501003276764282912),(1417,66498484090639526938181777),(1420,604183655728356383366185123981),(1421,963857187447447575),(1422,130307430326404),(1424,1585320401456848913),(1425,7674638256168252850309),(1428,981886983952621719),(1430,1098981675319574681),(1431,309521886338974382107604000793),(1432,131956831363177),(1433,1540287703718486038),(1434,1585320401456857105),(1435,1585320401456799761),(1436,14130768977492731273276),(1438,206716307144807),(1439,9445872513900143747292),(1440,309521886338924840860489351197),(1442,1031427680908943508),(1444,1589822351347433494),(1445,29319919527919614859411478),(1446,31133566534276585739247638),(1447,107603142224867673034735684),(1449,4464634545523403767840),(1450,206716307144817),(1451,1860053722622255186),(1453,279807698175895011507852148768),(1455,2535588431865492539136796390588438),(1456,76473782561666368001245357),(1457,1139548160517439645),(1458,103366241173652),(1459,73753367372096930460377261),(1461,1860053724165816407),(1463,1080956277666684968),(1464,6235715653377287422097),(1465,1121499673456427156),(1466,210015110283329),(1470,74357129229057803179778183),(1471,76473561187228334476247204),(1473,8560081976655523029127),(1477,77380144848956864553558185),(1479,9003056070092773687460),(1480,1135039063399170237),(1483,9445602264933595340953),(1487,12987016787982039621649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693879,get4 s2693879 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693879 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b444881e30225 0x32c0e887570512 0x157426688be867b 0xe9426a84010826) (w 0xd06453837d098e 0x22e428185950cfd 0xe3c39386f10682 0x188c1d687610ed2)) (q (w 0x6940f485230102 0x2c0c44888b7024a 0x1d5c144842b0dbe 0x43c03680670f3e) (w 0x11440658617009e 0xc4c46185f90622 0x24741a8845b1182 0xcf4182891b061e))) (q (q (w 0x9144f6812702fa 0xcc08688bd1042 0x3bc07687568103 0x49c0be80810226) (w 0xce01980cb021a 0x3c00480130eb5 0x8dc2d640818f42 0x173434b410d845e)) (q (w 0x7a64978a26824f 0x257a122ca050ccd 0x135c26a83c90ac6 0x1294330433d8206) (w 0x12a44af43418c62 0x10da1b8c103094a 0x28f21c6c5dd0bde 0x40c34243cf8206)))) (q (q (q (w 0x60818000883f 0x1a2a223c1030d21 0x40c34744698206 0x11b608186c888d7) (w 0x1b12266c1030d95 0x40c34a44f78206 0x7d608181f489f3 0x257a2dfc1030f35)) (q (w 0x40c06c45d38206 0x17be081863281b3 0x269a071c10301c5 0x114445941038206) (w 0x116c3dd461f8f92 0x187e30f8633889e 0x1f1a342c36909a5 0x10443d3468b88b6))) (q (q (w 0x1a462ce85bc8d1f 0x1d5a34ac4a90ccd 0x22f40098009001e 0x1b1622383aa8d2f) (w 0x1b262018379073d 0xa6c01282890e9d 0x1b2e51a8a38804b 0x1b860f8802703d9)) (q (w 0x140c3b5c19f13e1 0x19841f085a68f1b 0x1b9c3af890f0b12 0xe2c282479b8ece) (w 0x1e9e30e81d50f43 0x1ee630b80d3086d 0x213c22d82c315a1 0x1f661dc83b3077a))))) (q (q (q (q (w 0xcfc4e787ef8a76 0xae456847fd8c32 0x14ec166884e9033 0x182422d89cb15a2) (w 0xcfc1de83b90766 0x237a3fec7fd10ce 0x216e3fe88398576 0x223646d8279109d)) (q (w 0xe3a452c51f0a4a 0x2994427492b807e 0x253e1638ad0925f 0xef41dc83b308b2) (w 0x213c01987c492bf 0x237c4af82c5058e 0x1ff642d88670ffa 0x155c280804b09fd))) (q (q (w 0xe2c5be485b8ab2 0x269e019892e92bf 0x219a4e8c45b08b2 0xadc42749df8576) (w 0xb3e16788de93c7 0x219a4f8c6050ca9 0x161452149e393c6 0x116c46f85fd0826)) (q (w 0x9dc13c808111b6 0xee41d9825113c6 0x219c3fe88d1077a 0x146c44649d193a2) (w 0x237c4e8851b8a2a 0x27463fe88d108b6 0x24224f1c45b11bd 0x27444a74a058c56)))) (q (q (q (w 0x253e1d983b9077a 0x261251cc2d110cd 0x234419182510b0a 0x156c4f84a3d8ffa) (w 0xb0c42749f18aaa 0x28f446d82791487 0xee41de89d115a2 0x237c4f888e10766)) (q (w 0xcee19f833b129e 0xcec28685131119 0x219a19dc7fd11a2 0x13944a287fd8572) (w 0x155410282010a82 0xef44e88ad10ab2 0x231c30383b30772 0x290c4a788df0676))) (q (q (w 0xee41d989d115a2 0xc4c32a433b877a 0x17e42fe88e110ce 0x40a446c5550ab6) (w 0x159c2e9494f8aca 0x28f622d87c493a3 0x28cc4f84a4f8586 0x24ba52ec20111c2)) (q (w 0x28cc51c4a6b8fb2 0x1554100855b0caa 0x184451c4a7591c2 0x13042fb889a9473) (w 0x1d444bd871d0c46 0x10540b789330e96 0x9441a186750d2e 0x9dc04085550ab6)))))) (q (q (q (q (q (w 0x16141d983bd0772 0x29ac13c88db0a36 0x1d462fb888c8a37 0x238428d8a3914e9) (w 0x223630889de8a37 0x223432a8a3313bd 0x23842aa82010ab6 0xaec0198866911b)) (q (w 0x146c3e2888d0cea 0x278c28dc8e114d6 0x19bc52e88671032 0xee4470851b11be) (w 0x174a28dc3b3077a 0x135410882db08c2 0x1dcc1bd82350c82 0x131c522855f15b6))) (q (q (w 0x145c31588950a96 0x11861be839e86f7 0x1a342278367115e 0x152e2ac85550a82) (w 0x152c4d185ff06f5 0x25f448789ab0cc6 0x1d1c3a5872711f6 0x104c51485ad0e92)) (q (w 0xef41dc83b30a2e 0x2d521bdc62b0b0a 0x104c499874b12f6 0x9441bd88df0bf2) (w 0xef41dc82770102 0x236c28d85850766 0x290a040ca6b04f2 0xdee04088d10a76)))) (q (q (q (w 0x1c41c784531179 0x155c1bd84ff10b6 0x234430c85590772 0x394222437b8102) (w 0x146e16388de88a7 0xee41d98ad106f6 0x1c434b437b877a 0x2294311445d88ba)) (q (w 0x116c1bd454b8bf6 0x219c33a89a68e97 0x17e42fe875111c2 0x17f6310837b0c46) (w 0x814100894513bd 0x139430a89de8ea3 0x231c2ac85550ea2 0x152c2fe850b125e))) (q (q (w 0x152e1bd89e30c42 0xc6272803109c5 0xef42ac845d1071 0xdec2ab83b30772) (w 0x1bca1d9c08111a2 0x1d2c167445d884a 0x39c22042cf909e 0xb3c29d88388bfb)) (q (w 0xb3e04088d10766 0x4a21d9ca6300ed 0x25408980c3016e 0x8040a881550122) (w 0xcec1de83b9040a 0x3c4224837b02fa 0x2461dc838f06f6 0x24604882cf10cd))))) (q (q (q (q (w 0x200445782430a95 0x11441bd40918122 0x5f440040918122 0x23dc48781130222) (w 0x152c433875f0196 0x12401f837b059e 0x2344048838b115e 0x1d2c53240918102)) (q (w 0x142427f81e5109e 0x20446885590aae 0x116445e40918122 0x18ac2fc864508fa) (w 0x237c1768a330fca 0x179c30c829d1556 0x185c06588fb0122 0xb3c2a588670ec2))) (q (q (w 0x204468837b0402 0x204160887c8103 0x84410a84d48123 0x3c611c85d2812b) (w 0x21f422d82bf0f89 0x24446f808102a3 0x1ac0da81ee8103 0x7961be8a408123)) (q (w 0x8061c180eb14b1 0x8160d786bd09ed 0x8462ec85e70535 0x79647b897d03c9) (w 0x2cca025c04b0721 0x3945178783134a 0x22bc121c585093a 0x29743fe42cf8c36)))) (q (q (q (w 0xb3c22b88bc8677 0x219c4e7861911a2 0x2042dd88db0572 0x1f1419d85550aae) (w 0x22ba167c15108b6 0x28f4121833b889e 0x236c470807111a2 0x19ec33c866f117a)) (q (w 0x90e16785590aae 0x1c542e5897d12cd 0x103c28b84bf03d2 0x542167c49d0b0a) (w 0x11cc1e741518486 0x127420789c28487 0xbb4082880086f7 0x20604087310b9e))) (q (q (w 0x1cd447485d112cd 0x12745178783134a 0xe0e16187c4820b 0x1f621dcc7ef02a1) (w 0xef60a888db0a86 0x5a422782cf115d 0x23844f883190fca 0x11261de83b911a2)) (q (w 0x11242c281050675 0x2344285845b0f8a 0x11260a883bd0772 0x238430284870ca5) (w 0x112445e85550ab6 0x18ac59c86628a97 0xaa450245578b0a 0x1cdc04087850ab3))))))) (q (q (q (q (q (q (w 0x142c22788af12d6 0x22f40a88541118e 0xee446885850892 0x22ba040c54b077a) (w 0x142c2c28455020a 0xef41dc88d102a2 0x152c04083b3117a 0x206040884f0706)) (q (w 0x206040862502a1 0x22f21c1c40f09e5 0x1ce438e8383090e 0xcec2c2847112d6) (w 0x15542ad86050ca6 0x231c29d88d10a16 0x5442a188db0a82 0x16a419b89088773))) (q (q (w 0x23ec3a387850ee6 0x157c399897d0e6e 0xcea19bc62b0b0a 0x23842c2833712d6) (w 0x20443e850b0772 0x1504463854311b6 0x18940a8853b11a2 0x2065278151109e)) (q (w 0x5462b185610ba5 0x259a19bc9a9144d 0xcdc3c185d10e6a 0xcde1be8585144e) (w 0xcee3e280810a35 0x19821dcc49d08a5 0x11a21dec4a10b1a 0xbcc3214449884a)))) (q (q (q (w 0x162c27b44538c5e 0x152e3158a268a37 0x15562d6820f0b4d 0xe7a2adc47d0d39) (w 0x116419d45cf86d2 0x20441c4625917a 0x194e2e584f08c5f 0x21f234ec585144e)) (q (w 0x2994160884f0066 0x12cc19d862f10ce 0x206312808111be 0x11a219dc4710279) (w 0x734100462581d6 0x8d411c84f08403 0x13c60d281ea846b 0x112a317c2150b5d))) (q (q (w 0x3ac22346bd807e 0x1d2e1f386e28e67 0x1da3a8c3131421 0x6243fd47c585ae) (w 0x8342d747d982f2 0xc4c33a83528fcb 0x1b0e19486c28fdf 0xfca3fec0870099)) (q (w 0xfce1bc837d0d8e 0x1946306865109d1 0x138a400c0e70885 0x81a40cc4cb0a62) (w 0x20404442078102 0x20e6040891c8113 0x279238fc0810e3d 0x20418d484f8102))))) (q (q (q (q (w 0x216e04089ec8637 0x28aa433c0811469 0x2044b9487d8102 0x22560408a36911b) (w 0x2a7244dc081152d 0x2040f048a58102 0x22be0408a1c83c3 0x222a004c0810011)) (q (w 0x20410f488b8102 0x9c60408270843f 0x4a007c081001d 0x20441a40138102) (w 0x208e0408822906b 0x9ca45ec08114a1 0x20439d42738102 0x231e040891a8e77))) (q (q (w 0x1b2a37cc0810df1 0x2043c646cb8102 0x206040876a8f1b 0x1eaa3aac2af0ea9) (w 0x1dae49387bd0302 0x1922468c6151555 0x1b72324c8931402 0x3c3a146dd89f2)) (q (w 0x192246dc0090026 0x157c311876111f6 0x9e4551889a8c93 0x6043e648df8cfa) (w 0x13923e6c7d90fba 0x15ce29f81b30ae6 0xd22028c0510749 0xd423ecc839118e)))) (q (q (q (w 0xf242d348e1918e 0x1be40d981f28793 0x1dfc31b848a9213 0x9843ae88c7043e) (w 0x184418987ef12a2 0x23c0a781548917 0x14d45c7408f81de 0x6840ce829e829f)) (q (w 0x1ec03e857c8ebb 0x53a2bec1430cb6 0x4f20a7c615036e 0x22c04b47ef814a) (w 0x17b40db857c9237 0x184418f829d0532 0x4c00780148afb 0x18b4366491d8012))) (q (q (w 0x249e16280768d9b 0x6c403f85ed12a5 0xa640a1829d0afa 0x1ed22bec0cd0c22) (w 0x4743ec492f858e 0x1eca3ecc13d023b 0x9dc03f4933858e 0x1f6409c834907b6)) (q (w 0x122a08ec11d1072 0x29544b4448b8cea 0xaca3ecc6110626 0x3bc0894945838e) (w 0x9b441c495180ce 0x122a4a9cb9706a6 0x7124b9c6111602 0x268e0f581f10a7e)))))) (q (q (q (q (q (w 0x16a24d3c58b0cc5 0x48405449a98b16 0x270e339834a8243 0x14124efc401097d) (w 0x278e29d8195832a 0x16b24f2ca3b0a01 0x1e1c33249ed8e9a 0x85436e49f1938e)) (q (w 0x13d236ec239042b 0x1ca62c28a050e52 0x272a3e8c7d11025 0x161449849cb8a76) (w 0x19844d788629263 0x6cc50b49af944e 0x3b407788a09403 0x33449f811c9423))) (q (q (w 0x1654280493f8622 0x28ae03388a0943b 0x3ca519c03d1141 0x220251ac3e906f2) (w 0x14fc2724a37857e 0xc7c5264a398ae2 0x290650b8206947b 0x2902245c18d0915)) (q (w 0x8ec0f0880d14e6 0xd22406c1ef03e6 0x27ec3804a41830e 0x30c18d829893f7) (w 0xb3e0b682ce9487 0x2032384c7090705 0x7b2406c1b712f2 0x26a2131c1d304c6)))) (q (q (q (w 0x82c2d449a99596 0x29363928462948b 0xa6414381b1040d 0x294618d8a4f853a) (w 0x182c337888f0f59 0x27462b289d0911f 0x278a52ac2bf10e9 0xc6442b4a5994de)) (q (w 0x19c1b24a5d8faa 0x14fc4068a3900d6 0x2872532c1b70dbe 0x18dc535c2070102) (w 0x19c3894a758bd2 0x12a41c083ec94fb 0x2a5e1bf86c4951b 0x17662ec85e309cd))) (q (q (w 0x118a1cec39d1509 0x52c09e4a9b834a 0x2a7615c87c88297 0x1d124fbc2ed13ed) (w 0xea23a2c5a706ce 0xcdc1be88e90b96 0x5bc20a84c08753 0x265448887989543)) (q (w 0x2aae1248350932b 0xd4a55ac54113c1 0x7b255bc18510ce 0x278a55dc19d033e) (w 0x6c1d149e38c32 0x19d424e88c08037 0x3a44024abd9102 0xc2441c88e095bf))))) (q (q (q (q (w 0x23860be8953062e 0x1fdc18c8261043d 0x27660b989d895c7 0x2b9607680ef0e19) (w 0x169a51dca3b0add 0x16141d44ae98e8e 0x169c3a684be8753 0x2bd615b80768e9b)) (q (w 0xe3a57cc23d043d 0xb3403b4b03808a 0x2c361618076859b 0x209e3378313104d) (w 0x71258ac51710f1 0x15dc41c4b17862e 0xb3258fc6550696 0x70442b4b2583ba))) (q (q (w 0x2cae2c585d2964f 0x238a59cc99910a5 0x141259dc8cb0a42 0x18345bf4b43808e) (w 0x25e446381f0968f 0x231c04081ec96a3 0x132c3bf81b71402 0x1efc5c1838e8eff)) (q (w 0x16ec3c6857107de 0x2aec45285950b82 0xc2418b808104f2 0x2d7615d886896b3) (w 0x1eca5b4c2bb10c5 0x243c34e4b6d8576 0x2794282469d92fa 0x2dde13c8aba93cb)))) (q (q (q (w 0x2de646485151189 0x215a0a4c14904e5 0x15d42e14b7b8576 0x2df6294887e8aeb) (w 0x81a5bfc5831621 0x9ac5124b818aee 0xc411084e4944b 0x18342f085e314ce)) (q (w 0xc629e866b0ae2 0x24e20b3c1670fb9 0x14c418142218b06 0x1b6636c84628607) (w 0x154e2a9877d1599 0x28fa060c0c11429 0x17e44e4477d8a42 0x27263068a389273))) (q (q (w 0x26fa50ac5f916a9 0x17fc38049bf8c02 0x28e63ae8a508e03 0x293a51fc4a315a9) (w 0x58c1934a4f9602 0xc9e1ae83f282c7 0x254a005c00b011d 0x15344e8408f82fa)) (q (w 0x5462a6815086bb 0xcda1f9c5350efd 0xc7c2be43378a2e 0xea628b83a88afb) (w 0x1b62202c4051469 0x14844d646d98a1a 0x4760bc811c8eff 0xcf2324c5fb0c91)))))))) (q (q (q (q (q (q (q (w 0x124426f433d959a 0xc7c06882990c22 0x137e288896a863f 0x29924a9c31312e5) (w 0x1544193496b8c1a 0x2e1db800a864f 0x24fa2a8c18111bd 0x147c32448df82f2)) (q (w 0x14b428e88d28c93 0x196431b8b80927f 0x6dc4e449738cae 0x27465448852935b) (w 0x5c43d44a35866a 0xaf403b4a5182da 0x1844186820294cb 0x96412984cc861b))) (q (q (w 0x2b360f08a4e84a7 0x212629785231091 0x2b32297c52f16dd 0x143c3e04acd8c22) (w 0x2ac41034ad58f7e 0x1e32558c61103c2 0x7fc2ca87ed1256 0x1fb640a8b788f1b)) (q (w 0x2056434851510c5 0x12fa495c42b12c9 0x16542e0496593da 0xd3c133821e93db) (w 0x3c61f380f0843f 0x2d5603c80cf0285 0x2340aa83f10139 0x15e41b784e896df)))) (q (q (q (w 0x82c2d74b798c1e 0x2be41a9420b8426 0x8940e24af9869a 0x1db25c0c1ed0dc2) (w 0x81a5c1c483091a 0x160c49e423d847a 0x1c5428188f7121e 0x127434d84bf06ee)) (q (w 0x2e1e20585a6970b 0x3e25c4c66f1395 0x119a5c6c4cb0372 0x119e25284230c62) (w 0xd041d58561170d 0xbc417d846c8683 0x108c3be86f6970f 0xfa43bec4410b7e))) (q (q (w 0xb8a5c7c8f7093a 0x2e2450642e3817a 0xb1c30782b910d6 0xae4161883c941b) (w 0xaec3e44a0d941a 0x1eca5c9ca0d0f66 0x1ec24dcca0d1372 0x1ecc4dc8b89056e)) (q (w 0x26e65068b930c1e 0x14041fc800f071d 0x10dc040836f0a0a 0x17842f586370c6a) (w 0xfe629a84cb0c1e 0xefc007801306bd 0x2a5a280c37306de 0x28361d383a506d2))))) (q (q (q (q (w 0x24f42df83e70e81 0x1c544ef4741888a 0x110411c88f093bf 0x23dc4878741127a) (w 0x14620980508e83 0x129454bc4230881 0x107c35580b29727 0x10942fe441f86ae)) (q (w 0x28ae0358a2a8bfb 0x2e5622c82bb1181 0x2e545cbc45910bd 0x13345764b959372) (w 0x26e422d8b94899b 0x2e56074844495db 0x173a5ccc1c903c9 0x26740aa45cf8812))) (q (q (w 0x26760458b6f029a 0x17b45b7c1b10535 0x9e41f58b1f1072 0x16c3d24b9b8626) (w 0x17f408b8a0c973b 0x1adc47b89ab028e 0x1c8438a8719002e 0x15dc25c85270386)) (q (w 0xf7c208805d1196 0x3a43d28a670caa 0x17b42388b83065a 0xa743ec82990316) (w 0x227c30780cb0546 0x57424f883711ba 0x214c18988870fd2 0x12e61618852828f)))) (q (q (q (w 0x51c54a4ba18f92 0xcca0a3c80510a6 0xa8a5d1c1f703f6 0x1eaa151c17d0196) (w 0x19525d2c0e901ca 0x2e040f686e1162e 0x1e3c218868c8dc3 0x227432a44318ae2)) (q (w 0x16d408381908f1f 0x195458f88350aee 0x2dcc14c85ed1552 0x273c13984330696) (w 0x222c413830d005e 0xc4c580845b110e 0x178c21841078c1e 0x14f42dac6d1061b))) (q (q (w 0x41e0e08107104f 0x70614c85ed0f1d 0xbc246843316e6 0x2a3a3c7c60f0626) (w 0xdac26b48358392 0x217a0d3c527034e 0x22944b9488b8576 0x25ce26f87c0913b)) (q (w 0x4a2504c8f71411 0x4a60aa8153014a 0xa6a58bc4230d89 0xc4c4b481b70bda) (w 0xefe1df8362963f 0x24fc42885171095 0x2c5658a887e927f 0x1b82558c31d1561)))))) (q (q (q (q (q (w 0x181413c88a30bc2 0x9a445246e18a86 0x2e9e15888f09703 0x2ea63f081690f81) (w 0x2eae204847b0981 0x21d25d6c2c5108d 0x89c0114baf8582 0x9ac10340238136)) (q (w 0x1ea40b5878a8137 0xd641ad843e844f 0xd663a88a5c84d7 0xcde19b85cd0751) (w 0x10da1adcb01101d 0x70459643a98196 0x2b0a0e0c60f0196 0x130c0a18b630bd6))) (q (q (w 0x124430780c5030a 0x2c640a145eb8632 0x18c0894751958a 0x1641b5889694bb) (w 0x12442618b6280b3 0x9ac2fe87329587 0x103423d84b68e67 0x2c0647888e8881b)) (q (w 0x2c662e085951139 0x7944748ba70ec9 0x2c625d3c90f11ee 0x12fc25d840108e2) (w 0x5641a84b198ce6 0x2ece13b81ea9763 0x1e5c57280cb16e1 0x244572c7f510ae)))) (q (q (q (w 0x21e40b580810a72 0x2e9c3eb81f703fe 0x17ec065831f159a 0x249c409887710ae) (w 0x1df61bc877c8123 0x19cc5c54ba781ae 0x7c40e988a49717 0x12442be4bb59212)) (q (w 0x3ea2bec7e710d2 0x1d7a07dc1d5014a 0x11042e4862302b6 0x19cc470415b81d2) (w 0xcc3f9880f10d2 0x5ec04586a0976f 0x21fc3cb80cb159a 0x2edc42b87f51026))) (q (q (w 0x2ee601988768d43 0x1a825ddc82f0bf6 0x56c25f84010822 0x1d7c3b488f70e3a) (w 0xb045dd862316a6 0x2ef649384b30576 0x167c0ad8bb70121 0x1d7c47b82bb177a)) (q (w 0x249c1608bbb0c46 0x23dc0ad40918966 0xb045dd86230ebe 0x1d625dfc4b3124e) (w 0xdfc0768447002e 0xd5c438895116e2 0x1341e98afe9783 0x3bc0ea809d012e))))) (q (q (q (q (w 0x32405c8759010e 0xfa443183ab1782 0x1e540368277066e 0x215c3f9886510d2) (w 0x1363af83570c1e 0x21c45b88017174d 0x1fd443f879715ca 0xcc065887710f6)) (q (w 0x5ac23d8475009a 0x5641ab84b30c1e 0x1d7c47b87610e4e 0x1da438e84b708e2) (w 0xcc2f587d4809b 0x215c18f87d68bd7 0x103c35045eb8bd6 0x17ac0b5804d0802))) (q (q (w 0x23dc2fe8091177e 0xb045dd86230ebe 0x2ef449384b30576 0x23dc4ef8b8a809b) (w 0x15c44b5815b10ae 0xb0415d89270a7e 0x17245a484be8123 0x21a22f5cb53081e)) (q (w 0x2442f5887f0066 0x13449384b301d2 0x215a048c2c10576 0x17ae2cf896b176e) (w 0x17142e489f3097d 0x2edc350cb53081e 0x1e5e15d89270966 0x17ac3cb86a110fd)))) (q (q (q (w 0x12cc15d82c10122 0x2c02048c04d124e 0x13ea350c8f7121e 0x1d640958041076e) (w 0x44c1a480a505ca 0x2d5403682770ce6 0x1e542488ae3027a 0x2d141ad88570faa)) (q (w 0x5740b0894d06b2 0x564259860f028a 0x13ee5db887e8257 0x14d403682771769) (w 0xd6408e87d48f2f 0x1e5c3ca816b129a 0x132c29a8b8d1402 0x215c407833710c6))) (q (q (w 0x4ac2f584fb0fe6 0x19443dc411d8966 0x25442f9870d06e6 0x2d143fa829f14f2) (w 0xcc0db80cb0dbe 0xaec160812b023a 0x56449384b30c1e 0x1892026c04d0122)) (q (w 0x137c467409181ce 0x741b6411d8a9e 0x2002095c3a5073e 0x1843518001084a) (w 0x8041cf83a5003a 0x132000c35706fa 0x19cc5cd401d893a 0x1d7c3c3895c809b))))))) (q (q (q (q (q (q (w 0xc8c0ad88f7138e 0x19cc02683eb0f56 0x12fa026c3130f5e 0x1da438e8061881e) (w 0x1f02100c7c7093a 0xaac15683f31262 0x17242fd84410f7e 0x1ebc10086230b8e)) (q (w 0x1f1c15d87b3093a 0x23dc38a80608403 0x1ecc02687c70402 0x183c3da849d0576) (w 0x186163801d124e 0x196c34e847103b1 0x754200822b0f82 0x7ac04e8097038e))) (q (q (w 0x17b43a78065010e 0x6c45b780d3017e 0xd241988839159a 0x89c0ae82770f56) (w 0x13418f87c70f52 0x127415d87b30626 0x249c30787b50f5e 0x760308159003a)) (q (w 0x72026c0d111bd 0x188a00ec2c1058e 0x10ec27740618bf6 0x171431141d98ba2) (w 0xab628c801c8403 0x2eda1acc9b90f81 0x249c25981110576 0x2c6438a88f7121e)))) (q (q (q (w 0x2aec47089e916d2 0x10e42cf82790ce6 0xd6400e850b0c1e 0xd661568b5d124e) (w 0x2dec1ac85290039 0xf342714359858e 0xb041ac436d87a2 0xdce5dc87be86b3)) (q (w 0x26b43da831314e5 0xdce1b9896b036e 0x143c49384b30582 0x21e21cfc2c7003a) (w 0xdca1e8c7c10066 0x249c1b9c4b30a46 0xb041638359003a 0x13be2758b3087d7))) (q (q (w 0x25d227dc03316f9 0x13ec3d787b507e6 0x7416384ef07a2 0xfca277c4b3124e) (w 0x2cc4294887f1066 0xfac277835887e7 0x1f0428a87c686b3 0x1b7c53e880c87d7)) (q (w 0x13be28585290f8e 0x21da1acc2c106b1 0x2da227dc8790a1e 0xb1c1e842ad855a) (w 0x249c25982ad073e 0xe7e2918876855b 0xf4600e82bb1085 0x9e43398b5906a5))))) (q (q (q (q (w 0x10e41e884cf16f6 0xd641b981590a16 0xb1c1568927003a 0x2cc400e42ad8582) (w 0xab431d4373855a 0x1e5c40143d1803a 0x5ac29488330f46 0x14a43f3450f82ba)) (q (w 0x242407d81f08b8f 0x1b413b89790226 0x4f45b1857900fe 0x31418c83f90286) (w 0x2df428785c70922 0x132c5c689b91402 0x10e41b983d107e6 0x56400e850b124e))) (q (q (w 0x15f207dc2ad06b2 0x171c06282cb0a52 0xd6407d816d02b2 0xdce493801d055a) (w 0x26e44ba8b8d09dd 0x3ec0b88b3106e6 0x142c4938359055a 0x9944f6401d803a)) (q (w 0x146443140fb9562 0x1f0441a87be82e3 0x745d642ad8f62 0xcc44543598766) (w 0x743de801d10ea 0x4443d5437386b2 0x23dc4878b6d0aa2 0x1ed43d786230ebe)))) (q (q (q (w 0x2b5422c87bf0bf6 0xf461b9835908b2 0x25ca1f9c45906e5 0x1f1c2c285fb109a) (w 0xf443f683f30f7e 0x1d3a1e8c2c1058e 0x15c57943f381a6 0x3fc15884f487f3)) (q (w 0xcc5d744ef92fa 0xd6415d87bd10be 0x27c40ad44f5803a 0x116427a415b8956) (w 0x154633a8b1e8a1f 0x15442bec2c10f69 0x13d4243850f0f66 0xf441ac860f0576))) (q (q (w 0x122c5b443d1858e 0x7445c835910f2 0xb041e887c11052 0x17c44de43d1858e) (w 0xb1c1b944f58bce 0x143e3be844486e7 0x2bb21b9c2c106e5 0xdca2e3c3d1003a)) (q (w 0xcb40ad45eb88b2 0x254c3e7876b0c52 0x121c00e85eb0f6a 0xb1c1ac85c706e6) (w 0x56e20986b0803b 0x2ac407d84170f19 0x14e422c87af01f7 0x105e3388487063a)))))) (q (q (q (q (q (w 0x19c418e853901f5 0x76160801c81f7 0xf4421c84170b8d 0x74424863b06e6) (w 0x3ec2918824863b 0x212418e80fd1372 0x121c1e884390c76 0x24ba00ec01d06e6)) (q (w 0x116430784870aa2 0x741b983590b8e 0x19cc440401d8582 0xcdc43f40fb8cd6) (w 0x238c55e8336863b 0x21e21acc0fb11aa 0x19bc18ec49d063a 0xd6607d83590cda))) (q (q (w 0xdce03b845b1331 0x212c382833710a1 0xcda1e8c439108e 0x12744d84417893a) (w 0xb0c57a87b28aa3 0xdce1b985c780ee 0x1f1a2f5c4f90d9d 0x1f243358625882e)) (q (w 0x214c22d87b08c77 0x20dc15181468ca3 0x1f245418147803a 0x741b986511182) (w 0xa8c15e81068547 0xa8e1b9801d0ca2 0x12e2328c2d31101 0x41a25cc2a3003a)))) (q (q (q (w 0xdcc15184b909c2 0x704246802e8547 0xb3c44041c18626 0x743f488e30382) (w 0x5a42a842cf910e 0x103c16787c900be 0x230442988e30fd2 0xb3e443837d003a)) (q (w 0x5b439c871d12dd 0x1ea43da82ad081e 0x116c44387c70f7a 0x1e3c50383730f1e) (w 0xdcc151893f059e 0xd643358a348547 0xd62156c01d0546 0xab400e82a312da))) (q (q (w 0xb4c31d87bc859f 0xab416783d108b6 0xa8e00e82a306b2 0x116c3e082d3020d) (w 0xab6425801d11aa 0x1f04156878f140d 0x7446a837308b6 0xb4c3e042ad8546)) (q (w 0x212c156835908b6 0xecc00e82a311aa 0xab600e8b388547 0x2a52167c01d13a1) (w 0x214c15682cf028e 0x745d04147803a 0xab40e08998855b 0x74460814710a6))))) (q (q (q (q (w 0x51e00e88531512 0x1c9c4878941171d 0x1c2438b87150b9a 0x13d423883770706) (w 0x127400180171056 0x111c1a041c18be6 0x1b9c2c185fd00b2 0x13fc47b890f1356)) (q (w 0xe2438a87190e36 0x11c45c1838307be 0x70c01a82250cb6 0x237444f860f1142) (w 0x7442988cb0a4e 0x17c414481c1093a 0x2cb448a82990bda 0x237444f860f12b2))) (q (q (w 0xc4c146801d1196 0x1c9c0728b8e8383 0x12fc1b587170e2a 0x17c0b482ad95e2) (w 0xc7c3f481c10f92 0x237444f849d0d06 0x103c42988cb0a4e 0x266400e88c111c6)) (q (w 0x7442982a30a92 0x19cc54441c1828e 0x7442981470382 0xab20e0c45b028f) (w 0x1ed418f8a1900be 0x27f420781c11372 0x21dc43d887f093a 0xa8c337883f10de)))) (q (q (q (w 0x2a4a0e0ca65028e 0x70453289b90f1e 0x51c22d82a3028e 0xab622d89b88383) (w 0xab2083c66b020e 0x70433688750f1e 0xa8c0a38a65020e 0x41a0a3c457020f)) (q (w 0x15434441078766 0x6b41b580b100e6 0x1ce2c98a9e80ab 0x12fa058c2ff13a9) (w 0x72c1ce417382e6 0xc1413941c18656 0x72e551887d1136 0x21ca151c2bb1265))) (q (q (w 0xc5c32c42cf857e 0x1c9c56943418aee 0xdce163874e86b3 0xe2625085890ccd) (w 0x20e21cec51708c1 0xc2409143d1862e 0x7fc13f44618c6e 0x14e453a44b983f6)) (q (w 0x6fc53c80f889c3 0xbe44a6829c89eb 0x139a2a4c28d05da 0x1bc08945518a66) (w 0x108c25288e880df 0x164e0e389348aef 0x1a4231dc029136d 0x293a336c3ad079a))))))))) (q (q (q (q (q (q (q (q (w 0x16042de467190b6 0x1a2600e885c8d07 0x28b2348c53d13c1 0x1a760fe819f1476) (w 0x68430580cb053d 0xad438646a3833a 0x3441b86a30eb2 0x13f2351c011000e)) (q (w 0x1a8c3d744fd86fa 0x67c00681948d47 0xb0438641958346 0x4400680070d63) (w 0x1c1615887648d9f 0x1c260ce81a11121 0x174a351c6cf0d45 0x5ac59a476b87ca))) (q (q (w 0x1e3e15d88a08efb 0x1ebc15d845b106d 0x1e8e16286fc8f2f 0x1ebc384c709101d) (w 0x18441ad47978f2e 0x1b8a3dcc80f0626 0x6744ff47cf9242 0xafc35147ed8346)) (q (w 0x1fb42bf4801866a 0x2c1c14f47ed89ca 0x20360ce800d0342 0x67c30c81990a11) (w 0x666290840f0346 0x15840cc86231141 0x1d243b086f71052 0x108c1bb837d06f2)))) (q (q (q (w 0x11142df87270b92 0x1c008850f0882 0x14844168817001a 0x27d41fd83f68ac3) (w 0x1d6c1bb838f07de 0x16bc128825d0332 0x1bf40a3883b0abe 0x34003801113c6)) (q (w 0x10e420781a3033e 0x1c1c37386ef099e 0x23dc3af8061106e 0x13c5d941478a42) (w 0x5bc1d2880b0eb6 0x1d0c3cb837d106a 0x4425f8159028e 0x67c0ce800d000e))) (q (q (w 0x1bbc4008813081e 0x23dc38a87070e6e 0x278c41b41478a42 0x67c006801d020e) (w 0x6621fbc4390346 0x134c41b87270e92 0xfdc41d855f1062 0xddc1be836b1052)) (q (w 0x11142b085c90ba2 0x133c29081470882 0x202c13b8928828f 0x13f40b782c30eb6) (w 0x167c34e87430f2e 0x67400680070022 0x20944008813033e 0x7e43f64199828e))))) (q (q (q (q (w 0x1e8a0fcc1a3033a 0x1d9441481f90a6a 0x184c2cf863d0bf2 0x4400381991142) (w 0x51e0a38825001a 0x22840a3801d1075 0x3400380110332 0x51c0728796828f)) (q (w 0x51c2288722828f 0xdcc0068011000e 0x6660068011000e 0x1e5a1b9c5eb04bd) (w 0xd9c37e889700be 0x7e4274850b0a82 0x29c2ae855f104a 0x1c5c38c88fb1356))) (q (q (w 0x20ec176847d096e 0x182c3dc87d106b6 0x1c008859f101e 0x103c0d1819d001a) (w 0x66441b88011026 0x11543d7405f8572 0x1c8c0cc883700be 0x340088007028e)) (q (w 0x51e369825e80bf 0x6664078b070541 0x113c0d1c2c71141 0x3400380110f2e) (w 0x1c008849d0e46 0x2b9a02fc05f001a 0x113c41b41f98652 0xd6e163879684bf)))) (q (q (q (w 0x204a1fbc2c30df9 0xb5416884e98f72 0x17ae2398b0e8ac3 0x208234ec28d0f71) (w 0x66202fc05f08ae 0x68417682f705f2 0x22820ccc19d001a 0xd6c45041a18ac2)) (q (w 0x34008800700be 0xd6e30b880c80bf 0x166a1c9c39309a5 0x91e28284ff048e) (w 0x1d3a168c2d11141 0x113c3b644ff8572 0xed4228874f058e 0x158602f83bb075e))) (q (q (w 0x1b4e1a6888d06a5 0x11e4239849b0ba5 0x16bc4f384bf0466 0x2c1c21b46fd8b4e) (w 0x1cde30b847108fa 0x167c30c853b048d 0x17c1da836106ca 0x105c22b8696848f)) (q (w 0x158457782470e86 0x17c1dd83af076a 0x91e22d874f07ee 0x68a1b0c58512cd) (w 0x26a42e941a3848e 0x11fc23b82f50602 0x68e0d1874e87ef 0x11cc3b2c4590d2d)))))) (q (q (q (q (q (w 0x103c24b84b68f47 0x1c743d184590d2e 0x743878a150ed2 0xebc1da856115de) (w 0x91c450805f0776 0xdec3b446978346 0x2bbc00e870f142a 0xeec1d783b50ac2)) (q (w 0x1e8e12388a100be 0x1b24222836b0121 0x13dc2e984b506f2 0x16bc22982330dfa) (w 0x184c37f855f0b4e 0x24744df80c5086e 0x11e439b847d0eb2 0x1bec20787a308e2))) (q (q (w 0x17e41b1835f06aa 0x23dc3b088fb0a52 0x1da438e86f10ebe 0x1c3c50a87670dce) (w 0xed42b08aef003a 0x228402f83bb075e 0x1d9434b81a3048e 0x17c1dd83af076a)) (q (w 0x185c1d441a38346 0x1c3c31581a28467 0x2bbc12388a1003a 0xeec1da83af0ac2) (w 0x173422141a380be 0xea629688e286ab 0x24e43cd83f70ee5 0x1d8447d855f0c56)))) (q (q (q (w 0x1d9c373875f121e 0x110e0658b6487ef 0x174a229c5250c45 0xbd4180847708fe) (w 0x158623e877e896b 0x130234bc065130d 0x1ca364c40908f2 0x8940c94073870a)) (q (w 0x25a0c9c1f70436 0x86e0c3809f07ea 0x1a6a1c2c49f09f9 0x26f21fac49b0806) (w 0x17e454c44fd9686 0x9cc33f46fb82d6 0x181c26585508dfb 0x1cde13c81ec8aa3))) (q (q (w 0x2e423b2c425162d 0x210c4c8477f8626 0x127457b47a388fa 0x23bc48887008fa3) (w 0xaf442b47ed8c56 0x202e12582069003 0x203615f845b0f65 0x21a420b82ad10c5)) (q (w 0x218a368c86d0da2 0x1b8240bc869082e 0x39421888610b26 0x228c2a187b30bc6) (w 0x218c20b886908b6 0x215c337849d055a 0x205a218c86d101a 0x41c36882ad0062))))) (q (q (q (q (w 0x2172018c86d0862 0xc601882ad889e 0x15d2218c4550f65 0xafc42b44558836) (w 0xc422b885e8aeb 0x1704114880a8063 0x712114c2dd0b86 0xe4c48f459384da)) (q (w 0x1dbc3ba897d0db6 0x18244e54393898e 0x5a44eb45c18cf2 0x1e4422d87b30772) (w 0x189c30d885d093a 0x217c23e85c10c12 0x19e42a1803108ae 0x26943c88b948b83))) (q (q (w 0x23e430d878310ba 0x128c01889cb0c4e 0x1f5438f87f30c12 0x19e42a182790b82) (w 0x170622b885f101e 0x18ea368c2771295 0x6e427284e707aa 0x217c24e82ac8c77)) (q (w 0x7ca370c86b08ae 0xa456c81430686 0x1e460018005005a 0x10842c18b5715d1) (w 0x14ec1c6843700e2 0x1644431844f10ba 0x7ca1c6c0310c56 0xa456c8791068e)))) (q (q (q (w 0x272c29d80cf071a 0x11c423e88630faa 0x17fc2af81570b22 0x103c018862b0a42) (w 0x217c2e088690c12 0x16001800508ae 0x7a442e816f0861 0x132c3ca8863082e)) (q (w 0x15040dc863b0da2 0x18ac31e800510c2 0x21a4304840f0062 0x1622b885f0b82) (w 0x2182014c4170559 0x23ec4878701135e 0x18ac1c187170e2a 0x14841d340cf8062))) (q (q (w 0x38c430836b00ae 0x243c1f489ab135e 0x216438a871911ee 0x11e4207862b10ca) (w 0x38e01880cf08e6 0x98c1ba84db13c5 0xc1c433807d0102 0xb8c21b813b062a)) (q (w 0x91c21580bd0236 0x1e543f982770d2e 0x12fc59b815902be 0x11c423e87d501c6) (w 0x116c42e87b3019e 0x203c0148863089e 0x1642014c40f0062 0x150443188610abe))))))) (q (q (q (q (q (q (w 0x14014850b0a76 0x103c018862b0dc2 0x217c2e088690c12 0x171a002c86b08ae) (w 0x16435800508b6 0x219a014c64f096d 0x522018c87d04d2 0x44a03ec269114a)) (q (w 0x187403940bd929a 0x15c029846880e7 0x33e294886880a7 0x15d2071c4a312e1) (w 0x105425e4149800a 0x1f6339807c82df 0x99c0bf808b0045 0x128c0af84be8047))) (q (q (w 0x98e499886a848f 0x1b8a039c53100e5 0x23ec48786410dba 0x26443b0875f05b6) (w 0xab6315862314c2 0x1e5425184151305 0x9dc3f9832310d2 0x23c1a6825104f2)) (q (w 0x144078867156e 0x1bc42008000811f 0x9dc04e88f712fa 0x188c3ca875f0ed2) (w 0x5c443685f90df6 0x774228885d0d12 0x754431804301fa 0x60338b97000a)))) (q (q (q (w 0x19c3ea81850179 0x11443444043808e 0x5c437d804790da 0x40c58795000a) (w 0x65cb81d50086 0x1fcc43684a314c1 0x1c7c3fb850b0646 0x7fc1308b5106a2)) (q (w 0x19c002880f011e 0x19fa021c1850002 0x1425986210c7a 0x9844d18005008e) (w 0x4033800303ee 0x11e3ea88630086 0x1f540c2894d12a1 0x35c1c2885c811f))) (q (q (w 0x5844a6811308a2 0x21a43ca808f0fe6 0x19c1a4827904ee 0x11c4338863030a) (w 0x19fa047c7d5101e 0x6cc10382e716c6 0x7c40f5853f09ba 0x19c310808f067e)) (q (w 0x218c02184b30002 0x1f54407804710ce 0x164c0f7408f800a 0x25443f942e783e2) (w 0xc8c53084a3129a 0x9e4339834910da 0x5c404782e70a8a 0x403380030c42))))) (q (q (q (q (w 0x218c0218005030a 0x1f54407804710ce 0x132c29a87a68087 0x17e40b085f4808f) (w 0x1e5442e868910da 0x7c41738277008e 0x65c4348003000a 0x143a047c0670002)) (q (w 0x1c9c47b883106d6 0x297c3b0875f0ba2 0x20bc24f886d00c2 0x14d442e868910c2) (w 0x35c294808f08a2 0x25344a881130fe6 0x2164021819710d2 0x4033800510ca))) (q (q (w 0x10e5cb87d5030a 0x142c0f88279019d 0x23e0008067000a 0xc1e34486fb10d9) (w 0xb9c13b80470f2a 0x19c001800503e2 0x224a19fc0430002 0x11f413b876109e2)) (q (w 0x21b43ca80610abe 0x21842288689060e 0x65c434833f0a6a 0x10c0008067000a) (w 0x16dc04f433f811e 0x714176822306a6 0x21b431085450f46 0x21a204fc0050d12)))) (q (q (q (w 0x7ac04f853f0706 0xc1c3ca827703e2 0x11f400080670006 0x188c3b4871d0086) (w 0x21b419f808f0bf2 0x23e002885d0d12 0x2e5a04fc4ab0fd9 0xc1a047c451011e)) (q (w 0x21a2111c0050872 0x9e44808b110b42 0x7c42fc847d0c56 0x88c344850b10da) (w 0x2172183c0050872 0x2172111c22308a2 0x128c40a8307008e 0x142c0f882e704f2))) (q (q (w 0x5f43ca87f30446 0x23c0ac89770316 0xcd403380010086 0x1bda000c003000a) (w 0x163447480438892 0xb1c0a44047893a 0xd643a4408f8f66 0x113c22882628447)) (q (w 0xb9e2fc899684c7 0x99c1388867027d 0x14e02986f6827f 0x18ac23e86010161) (w 0x99e172823c8163 0x16a2125c24b0b35 0x88e2c2850d0446 0x87616e821d0479)))))) (q (q (q (q (q (w 0x2d0211ec2f50ba5 0xfbc34142dd82da 0x994408878d075a 0x113c03885f11046) (w 0x11a183c6190a86 0x11141b584230072 0x1cd456d84d711d2 0x1e043c18727134a)) (q (w 0xdf426385ff093a 0x6a01cc511020a 0xdc211804706d6 0x23a426f844515b6) (w 0xdf401c8511151e 0x26943c08727093a 0x131c3c187351356 0x1cd41ab84eb023a))) (q (q (w 0x17fc2f5401b8f06 0xe630a8b66806f 0x11e27380f906bd 0x6fc08ec1a30e25) (w 0x20ca023c615008e 0xb5c328405f80be 0xd1e28084e2867f 0xd6629783a910a5)) (q (w 0xfca1a3c613068d 0x3244504385817e 0xb6c10a40c98172 0x9fc11f8128842b) (w 0xec425841298972 0x3bc52e423f875a 0xa7414481a281df 0x68e14c8615037e)))) (q (q (q (w 0x66417b8617101d 0x9fe309873e8333 0xe3647682390dc5 0x2e321d3c6051711) (w 0x2ddc02f43a98a6a 0xfbe30b89628763 0x122a1c2c0cb0709 0x60c06043f38d3a)) (q (w 0x10860be89508183 0x1182218c0d309e9 0x19cc44e432f865e 0x18628f80608893) (w 0xd82230c5e109c1 0x87411443618a2e 0x8a62fd8452843b 0x133210ac54d0429))) (q (q (w 0x163454644538a9e 0x166293805888d3 0x19b20e5c67d0395 0xde41fa448b87aa) (w 0x4fe0c3813e87eb 0x1e32258c26b0b7d 0x14441c944b983ee 0x12f606887508727)) (q (w 0x143a1fbc51f07ed 0x148c3df426b84d6 0x135e004811c899b 0x150c26dc679139d) (w 0x128c196897e89bb 0x168c1f1845289bf 0x1b8c25b83cf0472 0xf943a544e194c2))))) (q (q (q (q (w 0xf8c1f086e287cb 0xf8e15f888287c3 0x54e0aa80a502a5 0x2060f8898b0101) (w 0x2152271c2c111cd 0x19e443e44f1858a 0x143e34089ca89eb 0x75c2818045049d)) (q (w 0x116446140458a62 0x138e22d84e28a5f 0x138c441803309e1 0x116c473852f0966) (w 0x12c625884f689c7 0x264a278c17b01dd 0x254173452f8b92 0x25647d87270ad6))) (q (q (w 0x12ec4c8812d0559 0x1c744bd847308ce 0x2002096c49d0ed2 0x164cc8621000a) (w 0xde2af8037080d 0x522156c37915ad 0x26a0a4c7b30c42 0x1441e409b84ea)) (q (w 0x52622d8148800b 0x17e449c82150c89 0x184c18142158c56 0xc0e3068b6084eb) (w 0x12fa203c47d0fe1 0x177c32d44678806 0x2cf452d8a1a8a9b 0x12dc1e286408aeb)))) (q (q (q (w 0x37c22243c588f2 0x1e542518b2081bf 0x164e0be818b0fe6 0xd7408187e505cd) (w 0xfa438e86e7078a 0x4b4194832b11f6 0x1d843af87690ece 0x33c2078a1514c2)) (q (w 0x127442c886510d2 0x21ac160862b0bf2 0x1c140f240cf8292 0x56423e80bc85cf) (w 0xab402784bf09e6 0x111406b808f0de2 0x167c173892506f2 0xf14160812d019e))) (q (q (w 0x1da438e876111f6 0xcac4878a2f0c56 0x23dc432885914c2 0x21b42fc86230ebe) (w 0x98c42e849d0d12 0x100c0a4886b10be 0xf1451782e7124a 0xcac47d890f0e3a)) (q (w 0x1d843af8769025a 0x2164432862314c2 0xb0431585f9093a 0x1a2443680cf0b3e) (w 0x98c42e814910d6 0xaac222408f90be 0x11cc36b40bd934a 0x28bc2c189250b7a)))))))) (q (q (q (q (q (q (q (w 0xcac05e87750f06 0x167c31585f9093a 0x44c38e8592855b 0x11143ac80d70172) (w 0xa8c4d2869700da 0xab447687830f0e 0x102420183990f2a 0x216443284010822)) (q (w 0x215c0678279093a 0xea428c850b0582 0x2174344886d1086 0x5c4002885f04c6) (w 0xab60a4886b011e 0xb9e1d089dd0889 0xa9e153843d0de5 0x43c2f38121040d))) (q (q (w 0x73c0cb8505045a 0xa9c48682b3038e 0xdfc19386c70d7e 0xd9c173837706f2) (w 0x2e421584370faa 0x1d64238847308fa 0x164c00083c509e6 0x23ec4d289ab0e3a)) (q (w 0x1e0c3c382a313d6 0x203c47687890f02 0x12740ee885910ca 0xb0442b862b0bf2) (w 0xea428c85230a16 0x140b884cb0ae6 0x33c04788430c26 0x524435868910da)))) (q (q (q (w 0xab442f826310ba 0x111c05a80208243 0x11f410982170d56 0x190c08186a90756) (w 0x23ec38e83c50c8a 0x21943c08787121e 0x52443585f910b2 0x15b40ab40218c56)) (q (w 0x28bc492845308f2 0x127442c88650042 0x18ac0a4886b0bf2 0x12da010c32b0652) (w 0x84239842313e6 0x417687590142 0x203c16382a30df2 0x9e42cf862b093a))) (q (q (w 0xea428c82c110ae 0x140b884cb0ae6 0x21b406788430c26 0x217c0a4886b0d12) (w 0x48419687f3055a 0x98c42e837f06f2 0x6047839b072a 0x9e437c84b910cd)) (q (w 0x24943ea83df0546 0xf14517847308fa 0x1dd438c878309e6 0xcac3f98001017a) (w 0x15cc1568121065a 0x5c428c86130996 0x167c047850b1086 0x18ac1608857019e))))) (q (q (q (q (w 0x1a2424e886d0bf2 0x2194407826310ba 0x524435885f10b2 0x8ac53d4001800a) (w 0x622c8000800b 0x269a010c03d03b5 0xa8a047c5d30206 0x60a4886b0002)) (q (w 0x169c2d6820f06e5 0x2d6538885a8143 0xf4c20e83f10015 0x21c031809d012e) (w 0x1f410182728017 0x18e13c83130c22 0xca017c95b005d 0xcb44d9407d88b2))) (q (q (w 0x216c000408782ba 0x2f61898000812f 0x1f2a067c3c70c71 0xfbc5704121858e) (w 0x20ec30b885b0ce2 0x4820a4c1d503a6 0x2b820b8c01d09c6 0x6f414c4197817e)) (q (w 0x73e198883910b6 0x83e26585310071 0x185c53982eb0531 0x219c09f891a842f) (w 0x8ae30483dc827f 0x40a08fc485023d 0x23e2093c8f1024e 0x1c7a131c9c70f0e)))) (q (q (q (w 0x18c1a940318062 0x18ac37242a38626 0x26ca173c601055b 0xbae24e8b4b0b9a) (w 0x1172189c2c70f8d 0xf642c04285850a 0x5c60b888b4872b 0x13821ccc4e30f95)) (q (w 0x243c38e8939078a 0x1d7c3b4812d11f6 0x188c18082f50ec2 0x11f431585f91322) (w 0x6ee0dd8a1e825b 0xe6e53089f71321 0x90a1d4c01d1151 0x19bc4e7424388f2))) (q (q (w 0x14b43a2889687a7 0x132c0388583081e 0x1e144d586e70a66 0x115c46143d98f06) (w 0xfc64eb844487bb 0x1ea2204c481145d 0x127c23e87ab02f2 0x10760ac84bf0982)) (q (w 0x10f63c189a50889 0xc1a22ec9cf0001 0x28e40fb83078b2a 0x14dc26d44b981a2) (w 0x2fc15044e18c32 0x125c54b45198512 0x74c13081ec8a47 0x1c9c47d89fa8a6f)))))) (q (q (q (q (q (w 0x13922b6c55f0bfe 0x34458445738b62 0x2e4410b45818002 0x132c272855106de) (w 0x11122a8c1b70c16 0xa22c9c0eb06fe 0x143a2cdc4730c5a 0x143e31e859f0966)) (q (w 0x28b408182a71289 0xe841bb8379064e 0x164c2fe841f0032 0x26944d582931036) (w 0x1e0c4f5869f11f6 0x69433087890f02 0x1cf4272858306ce 0x15943df84cb0ade))) (q (q (w 0xd5c2ae85670abe 0xa0c31586090f86 0x1804207849d0b36 0x1d412d82188033) (w 0x1ae422381750352 0x17f41d58103097e 0x23dc1f4871d0b26 0x1ddc3bc847d08f2)) (q (w 0x190c0ab832d0ede 0xd5c2cd801905ce 0x103c315849d0f86 0x9442d540198c02) (w 0x5e43a380758692 0x40c3d583e90b12 0x1f0c1ab8323065a 0xd24125856e8353)))) (q (q (q (w 0x16ac29082510f7e 0x167c1ef85890b4e 0x3a41594219881e 0x16ac12a822f02ea) (w 0xeac2e986b90b16 0x1c7420e84bf0432 0x1e143c389eb0dce 0x11e40d488ed0f12)) (q (w 0x1f0c1ab815708e6 0xcd4207862b093a 0x88438a41758f52 0x18fc3df84b70ade) (w 0xbcc17f81750abe 0x180400c82ed05fa 0x103c315849d0506 0xdec3c34019866a))) (q (q (w 0x1efc2b785830cc2 0x18ac24e855f0c7e 0x6a60db821682eb 0x1d3c2f88a6f16a1) (w 0x33414e81ff03a6 0x11f43d480d11472 0x6a43df85ff02ae 0x143c00c800107de)) (q (w 0xbb40ba840f0c12 0x18ac24e853b0c32 0x1ea402687aa819b 0x55c156847d065a) (w 0x18ac2ff840f0abe 0x19e41cc87c7093a 0x1eec4e587af074e 0x182422b87bd089e))))) (q (q (q (q (w 0x115c28787bc82eb 0x1a142f742198c12 0x260447884c50b8a 0x1c9c4878071128e) (w 0x1c5412c85830b4a 0x12fc19c897f0e2e 0xc7c528849d064a 0x103c29082190732)) (q (w 0x113c3dd87c306ae 0x1ed422b87bd0a76 0x12e43d4422182ea 0x127431585ff05ba) (w 0x8843e388410732 0x186426781750f6a 0x14ec22787bb0f5e 0x5d630484570f7a))) (q (q (w 0x13942d8864d1721 0x53c0db81a906de 0x5d43df84cb0ade 0x115c3de89cb0a76) (w 0x6410c41758c12 0x1ef429d844f0f76 0x26e43e589bb08ae 0x18244e581750002)) (q (w 0x74c2f88a1c8033 0x1ea40688a39053a 0x86417682f90f8e 0x4305845b0032) (w 0xcd429d8619056a 0x5442e284d482eb 0x26044a38219834a 0x1c9c48784c514e6)))) (q (q (q (w 0x162438b871500e2 0x25fc25f85830b16 0x14843d48a5105de 0xc9424e87bf081e) (w 0x1ef40d487c7063e 0x115c176866b1372 0x272c00c87cb0f76 0xd5c304845b089e)) (q (w 0x1f2a0bac1750a76 0xe9c3de87c7019a 0x1ed43dd867b0cf2 0x116c22789cb0032) (w 0x265200cc1750c12 0x115c3de40cd85f2 0x128c043417588b6 0x88624e8b0a810f))) (q (q (w 0x28bc51481df07b1 0x103c2b78583093a 0x6422d87b10a5a 0x273c4dc41df82ea) (w 0x171a125c6190cde 0x1f2c0ef87c709b6 0x6430c85330496 0x171a0efc45b0f6a)) (q (w 0x9aa12ac45b0032 0x5fc3d5849f01d2 0x1b9c02c85af1522 0x1c6c39388f71356) (w 0x107438b87150e32 0x157c20785270f86 0xc4425e40598f8e 0x884238847d0f52))))))) (q (q (q (q (w 0x1f1c207855f00b2 0x1f2c2ff825509c2 0x18240ef87bf020e 0x116c3da80190f62) (w 0x202cc63302ea 0x299402c41df96e6 0x39458d40198032 0x88600483be80b3)) (q (w 0x135a12ac2c3108d 0x25fa12cc013001e 0x2c3400c42a78b12 0x29ac16f898885cf) (w 0x83c0d4814f036e 0x115c52a414f8996 0x13412a41a98032 0x74c52b404d80be))) (q (q (w 0x211c4d28a39088a 0x12ac52382c30f06 0x138430c804d0ff6 0xc7c1ee801901ca) (w 0x344188829d0be2 0x13600081a90c16 0x13412ac53b04a9 0x95400c404d8032)) (q (w 0x4270855084ab 0x2fc0ea811c85bf 0x17c33889e501a6 0x14dc42d8a7305df) (w 0x11dc04742f380be 0x1dcc564830108fe 0x1cac48783e90eee 0x131416c84d50e4a)))) (q (q (q (w 0x17c1ab82ef040e 0x157c29085ff0c56 0xbbe23b85d2811f 0x18ac3b984b51591) (w 0x13542628a5885f3 0x101417c87750db6 0x74c1308081009e 0x6c404781ff045a)) (q (w 0x14842af82f3034a 0x211c16f88b70bfe 0x273c12589190586 0x186402687dd04aa) (w 0x182c00c80fd06ae 0x138445f88bb066a 0x13621c80010352 0x136026844f114d))) (q (w 0x19ec30589cb0765 0x13602680010352 0x9842f88a6f0101 0x19c45b9811d03fe) (w 0x17c18880d10176 0x138429d82f3036a 0x40c6190c16 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(2,130302598029444),(4,119860593524869),(5,4868332955212640489415878787604615),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,16711999512),(13,14130768967046565470295),(14,16979533911),(16,126455515504777),(17,515044718680813029445344657553),(18,604171565363247490315808981016),(20,309521886338924840862301683772),(23,77380587593326033307607208),(24,77380144655263594448150685),(25,1008912431551160473),(27,8276163990502839726534314276036674),(28,8892375604550803300525),(33,2150158273491347520844867620093956),(34,596759038545247553771170816135),(35,594281345004146879235148103814),(37,126457663250599),(38,136904700592180),(40,12101573076290661130247),(41,262470492037476332790977019913),(42,15385039450175134900229),(44,117658347577367),(47,1966243),(48,206716307120229),(49,9335137974922249642146),(55,415996215878051665405847584900),(56,9187550532977523703905),(57,1085494519158989007),(58,7464404636429892000903370294263888),(59,1376296),(62,106115020169369),(64,9187518986336299458717),(66,556749474090244277097970156648469169831942),(67,549492487027417117),(68,4422080338314117699579800034803847),(72,1787976885251268612),(74,1032479776160504647003449081901),(75,869298643609600052),(77,1085469776657268881),(79,4612194980716792700959),(80,500914421684389411279827512961182669799440),(81,126033542186047456325828627),(83,1711436585126035516),(88,4612122919271846379549),(90,42705668583689965552067585973433802888),(94,139101174472756),(96,8117414155484079988869),(100,1116976830227726456),(102,37783211944482009554362397),(103,14020088513050675093573),(108,1787965337627713540),(109,1540287703248216083),(111,12617996332615759814681),(112,154489571754046),(113,4612122918174146691103),(119,5903674260050381250695),(120,2251609936497299083896645445173292),(121,1855540226450571272),(122,9150553421901131186296),(124,1044961022799282309),(125,1157564208629350464),(127,124825649627337670324174870),(128,1585329197751713884),(129,32039854985043497655459884),(130,4612181471567916310615),(131,139103523110999),(132,1153060608667295932),(134,13577312602188096593959),(136,210029672849439),(142,131951194325124),(143,8080520668986331078804),(144,138548666663033),(145,75564874335441879278280851),(147,7748160275083819210933109015461932),(148,326707962743019720652619255306788776673424),(149,99143871166988698312605766),(150,170161290184098417419432903223329142767645),(152,37783101282029213336199197),(159,36557684857128993526488914619855372424),(163,123615026459538941398024208),(164,76170849900777937046921340),(165,544751350430150354575589302420),(167,4990076950083823151354203749032098),(168,279807395833728110513388732462),(169,8191210140627843047566),(171,309521886338974382107604516944),(173,2292169797898192664482033036304392),(177,3579060207452061687830),(179,8264843959344669401113),(183,106389641527148872808505361),(184,1135024765989257337),(185,12986944728737795022865),(186,16710893592),(201,9445818460808271995045),(202,1108013067185864867),(203,1135006621899997308),(204,89618586804285),(205,125357547167876),(208,76473708409852867841654809),(209,8449455562004655816817),(211,13134604253569889935365),(215,10773132750418941878276),(221,846776247359053957),(224,4501501007125659033647),(225,1026915284316102788),(226,1026919682631049348),(229,72846082535908821832040607),(231,69218124476437017641869460),(236,108202919607636519708975187),(237,126455515504774),(239,1121499673254854708),(240,1139514621721690274),(242,15237479035876493942822),(244,36876406926330942429200416),(250,1806001728584532012),(252,25636487227),(256,206716441403496),(257,9003038032051945513128),(258,262460819671553603842240454660),(259,102266259734690),(261,13577312602188096577573),(263,1085494519158710445),(264,135802303979684),(266,7707625170970856638685789620125724),(267,1044961020249284772),(268,3969757252139791343579595028697824770887467054),(269,62569032400989367489888392),(270,77380144830929270763659426),(271,42540427918928269018182463084981125265),(272,8043730788922128744582),(273,35063018219430295808540720),(275,5756068777312087449624),(276,206716307021865),(277,75264044977215658114842756),(280,210013029539887),(281,990907379897245849),(282,13208337187768711503919),(286,20771337592410081520240228793716146205),(287,123160269340877),(288,131957436039345),(289,309518561313305554164122075180),(290,34156213156235533949059120),(291,1585320400517324825),(297,15089945617330784911409),(300,131956026753228),(303,14429741176),(305,188574633566239),(307,860284847150874779),(309,7221384604042931439805398318759940),(312,869296994543485073),(313,1085473625552068770),(314,1085497268072390820),(319,9224480049372071608498),(322,126035018222850515277357075),(330,563016480854827039),(332,103366241058964),(337,77380587593311189430714528),(339,34155733495845924578508832),(342,4612208495364099522620),(358,11274723353),(359,117660629778457),(360,9150242659781671559193),(366,37783433390982036237852701),(367,623997043992432376837473378356),(369,8117414157133750182035),(371,16711999656),(372,4612122919272450531357),(373,3579082729298287919126),(375,20771337599837721755952508793843449885),(377,4990076949781591696430755246055588),(385,9335178527112722612397),(387,2810232856299990944737512495163920274896953441),(390,9335174033410109538533),(393,131951596871792),(397,851279847053607069),(398,8855473088854506528832),(399,16980025501),(407,9334921798841399500947),(411,62129319952471),(412,240188780329896536974230421536),(413,6936696433977169444957),(414,3969690555134157295794631275832246199942234148),(415,136352327082009),(416,9445872508950931841197),(419,8707908163813708087502),(426,1540298698364862486),(427,67),(428,136355549347945),(429,12148039708),(430,309519165997544756919495245870),(431,887298196832829572),(432,1612350795918622807),(433,950348591616016516),(434,124804368744580),(438,9003056068993060839629),(440,262472003526792244406432153644),(441,262462633281657466569179332624),(442,125358017388676),(449,1585329197751697495),(450,99515802632216),(451,74357129229057803783684231),(452,1720437186572705854),(454,210015110283311),(455,117661570228358),(456,126457663250566),(457,115154464458373869058433105),(458,1135037413527888044),(460,138550612819992),(461,477898053803740949862660423772),(462,12101573075742046683204),(463,1026926276277772352),(467,1139547610426122409),(468,1139536064412590180),(469,15053020595190753755202),(471,923326993851793540),(472,127556302217379),(473,1843368),(474,932334193106534532),(476,1540284404713701401),(477,986377388634980484),(478,1720442134777831503),(480,37783433336941040001228877),(482,940940819941250617650820399181),(484,111225344864159681416372293),(487,33551491928950896100589612),(488,9334921801041160978591),(489,9335174032859749425333),(491,1616859344019447902),(494,138555176222816),(496,210015110176847),(497,138551351017497),(498,210015110160455),(500,227056735150159),(501,8855473066865884733464),(502,272378244514564324466885181462),(503,12617949331),(504,29319919527919614054105110),(505,9335065917328211648665),(506,436896997912608790),(507,933444573017660715312148398109),(508,12101532542244747419653),(515,12987070831176628543513),(516,309519166034519324155938791504),(518,12987016787982040014877),(523,62129319977047),(528,7121204408210355814535),(534,74357940935341591244529842),(536,127558718234757),(542,1724930340168450070),(545,103366241173657),(547,1842008532686258180),(548,76473561187221734990135458),(553,33854018585804027250196524),(554,77380587593332631518183569),(558,1153058410315186228),(560,76473819441644812828483746),(561,107598678099293235598630948),(563,1585320401457242144),(564,3837386691975114776598),(565,1823994134176776196),(566,1819512527466643500),(576,14130714927699797540944),(581,72846340956972236466946222),(600,6936846556150166541254919729627140),(609,594282856124500891624589729940),(612,990910128676315293),(614,1026904286045216792),(620,107598678058756989990314020),(621,9187586566722411831477),(622,9187586566719794487465),(623,495449290693672991),(624,1121528813870129333),(625,138550613057660),(628,139099160182836),(631,124825649627337670324174911),(632,716156463324733575),(633,1585320401323090000),(634,75264524470952287177801887),(635,1783483730447679532),(636,1751958533056086060),(637,8486529200182671515712),(638,74357498236005667501834391),(639,684627416702812213),(640,125908712800453),(641,1071984270166769830),(643,14942159953224739758086),(652,1098981675319459987),(653,14610330274165867102252),(657,1540284404982276118),(663,1540295400501207062),(676,73751153519571917215375421),(677,1720443784716410974),(678,9335178530961013309619),(681,4280126567442128027684),(682,13577312605488242360365),(683,4612194981816908103740),(684,1720443784716410919),(685,12987070831177568067609),(688,37783101282034711162781725),(694,126035128889807458127282244),(695,1121527164602982497),(697,636374933560089085075470958756),(698,4464634540025174442006),(699,188023401308247),(702,105563317805080),(703,1135039063399170220),(704,106113879220276),(712,36876406948852789460844624),(713,188022797295623),(717,37783211944483109334548540),(718,131407076245678),(730,1139547611097530597),(743,12101532542246559785030),(745,262470492037476332793191841836),(746,1130537661654139028),(747,15790962430028167135282),(748,1112516666678870180),(766,188022797295635),(783,8053768216),(786,8855121759155304194072),(791,111225344837124888237309997),(793,16710811672),(803,594278926303732231058777817224),(804,54709354136824269641654364),(809,13208422760010325221414),(812,1153060608667254972),(814,29319919527921814218211350),(835,188574432346206),(837,136905304703000),(838,9187541525778134745284),(839,1134986279256858705),(840,1153058410315260133),(841,7748447747163028619411),(842,1720435536634175550),(844,309521886338924839761984585760),(845,29319919505397767626555414),(847,3547445),(848,1860043277261791294),(849,12886237208),(850,4612122917624860639254),(851,4612122919274463871008),(854,3350805),(856,864771401797632121),(857,3547417),(859,3547423),(862,74357129229057799958372487),(864,72845344589573134576918664),(865,25636356155),(866,262470492037476332790507159556),(867,14942340130748496445506),(868,1585335794821341216),(869,77379554359460933263442077),(870,126035128804232467466305562),(871,12886237305),(873,9445602263833949544608),(876,287236245327382478658266857508),(877,3449189),(879,1031423831812808851),(881,210015110414430),(883,3481969),(884,3252549),(886,76473745654672370307825840),(887,3481929),(888,3514697),(889,15385134060406556999730),(890,15532708012996233412658),(891,14610298737421724516418),(892,58337607564905675761115289),(893,4612231011163414175761),(894,636377351669915155927980712098),(895,1026900988382969956),(896,14020088513050473963612),(900,10939998260),(902,864771401797632064),(903,1134987379439861884),(904,1098999269787467924),(910,3514721),(911,9445602257235269116061),(913,963850593599782998),(915,3416421),(916,37783101295548810861723686),(917,3481957),(919,2924853),(920,4612194981816908087334),(921,15090976935049859096580),(922,3449191),(923,8892375584755768672420),(925,77378373745324965554774164),(928,1022572326136232493918474911748),(929,1035908187637710950),(934,279807698323500492044639010848),(935,684627416702812184),(938,124826092403235885767188519),(939,1008886589873487968),(941,657604719426961424),(942,134152566628500),(945,4464634545524141588497),(946,262469585527588075255755751428),(949,2150170653798176453410861072367660),(950,1117012568181407864),(952,11990861078954968186946),(958,1585320401456832529),(959,8855504620655411175605),(967,1116972980930379829),(969,4612122885185509474326),(971,1335320),(972,1720443783642538049),(973,13909394532861196697679),(976,74357498236005668642668679),(982,9335178538107838931125),(987,9335137994716412084412),(988,139101174259764),(994,11275280409),(998,869283245211238428),(999,4612231017761356972126),(1000,37783211944482009554321440),(1001,9445818463007429746864),(1004,9445872497404247711892),(1015,66497856775238581576958099),(1019,9445872482559699689625),(1022,59847953106111429574983815),(1028,8117436686676624883865),(1036,9003096605238333579460),(1037,1711436584387518493),(1039,77380587620358628872519861),(1041,815249400767201437),(1043,139104932995301),(1050,1612345298226176041),(1052,869299742987010207),(1063,633901471333153050184327233708),(1075,869298643609600157),(1080,7647072601812231798878731275731014),(1086,77380144655277888233537695),(1091,140754468380829),(1094,105015844151461),(1095,9335174025162362724533),(1097,126035128867289459990429732),(1098,9445602263832338882705),(1099,12101573076292473487368),(1100,31435650392705808942235656),(1101,77379554359460933129224351),(1104,1116972980930379896),(1105,1139547611433148585),(1106,1139516821281816738),(1111,77378373754332164943773841),(1118,9445602259984048185489),(1123,869296994543542434),(1128,8449478080004806123673),(1133,1035947774888738918),(1140,1540287703718486098),(1141,117659019165721),(1142,210015110283326),(1143,210015110283295),(1144,210013029818430),(1145,2353039321721917269672125079879748),(1146,108313439240333),(1147,3383639),(1148,210015110307871),(1149,3416445),(1150,3121505),(1151,13023964333070359560284),(1152,309521886338974382107604516896),(1153,37783433323428041827393568),(1154,131401304367238),(1155,1071984270166614182),(1157,255041943410096200865001144328),(1158,1540282755446104086),(1159,3383679),(1160,3137917),(1161,37783211921961260960677919),(1162,135802303979668),(1163,309520072839564499570479824976),(1164,1157562001754161216),(1167,13208364209916567396422),(1169,9150310206077084893214),(1170,2271904730338006202848682145497134),(1171,1376377),(1172,9187509969790390550692),(1173,6567757048903082606739),(1174,3137889),(1178,3800484194429417340950),(1179,107598678058756989319151652),(1181,29319919527919614859722784),(1182,14094852763866106617878),(1185,210015110414398),(1187,210014908956737),(1188,4169428079254236872726),(1191,2535581007852476998544656895041580),(1193,9335065917328211648672),(1194,9445818460804647608401),(1195,1157557060663509117),(1196,1116976830227611700),(1199,74357461301979076927676551),(1200,210023566000190),(1202,279807698175895012607363776544),(1204,9445872513898734166197),(1210,8855464059666629992472),(1214,3383655),(1215,4058720597062372016160),(1216,210013231210558),(1218,37783101322570960462135344),(1222,14094852755069543628822),(1223,1860038328989499414),(1224,563016480854868028),(1229,869298093920936096),(1230,37222724788103240020365959704943403144),(1231,554661822473859659052858130574),(1232,71939646596776409890603142),(1234,3449175),(1237,3449161),(1240,31435650401713008331194376),(1242,711652309846917143),(1247,14020088513050473570349),(1248,105563317149720),(1249,9335137974922853712048),(1250,563003285909930015),(1251,3514711),(1252,9335137994716478775460),(1254,1585320401457348685),(1255,1153058410315186357),(1257,1585329197751697440),(1258,309521886338924840862301519904),(1260,12987016787982039916561),(1261,140754200477928),(1267,36574286156395326885986336),(1268,117658348167263),(1269,3547447),(1271,37783101313563761341874224),(1276,12101573076292473503812),(1281,1098977826827509908),(1282,1720443784716410942),(1283,12886278169),(1284,1860043276791570457),(1285,131954281152537),(1286,3657466509564609364549745593785629328673931268),(1287,13208364209916567248966),(1288,9150301217023463555192),(1289,1139547611433074881),(1290,206716575621233),(1291,9335097462319832473764),(1292,864776896871931929),(1293,1540287703248683030),(1294,74357830281905344559308966),(1295,846776246755074181),(1296,12101573076290661130248),(1297,10330847735215691055112),(1298,72845455265533977341075592),(1299,1720442135448969310),(1301,9150346253019401756792),(1304,3023129),(1305,9150337241971252297848),(1307,136352327729177),(1308,9002826355171669549204),(1310,1139510222534189209),(1311,1585329197751197713),(1312,7121298999746992775313),(1313,6678505071188846551193),(1314,111225344864161882049978405),(1315,210015110225951),(1316,13208337187768711561257),(1317,9150454357554480742416),(1318,124523639573898044044517412),(1319,9002857884217687482516),(1320,702645111263600673),(1321,4169428083102863310886),(1328,563016480854884414),(1329,1843241),(1331,9445872513900143747260),(1332,1080981565830127687),(1334,136353803845673),(1335,9076843046387410083975),(1337,124807187701924),(1339,12101573076290526912520),(1340,124806717800596),(1343,13208364209916567281702),(1344,62871263855894124295159943),(1345,136352327729193),(1346,13208364209916567396390),(1347,117658348609669),(1348,16644571177),(1349,66497856797758229383905413),(1351,1612345298226176038),(1354,136349643374633),(1357,107600485893726007131431013),(1358,136349643374645),(1360,12987016787981905371153),(1361,9445818439364506919072),(1362,1035914782559625239),(1363,7896021713497137275014),(1364,125355601207437),(1365,9445602257236141539471),(1366,1585320401255530525),(1367,1080994217999442092),(1369,1026918033095172228),(1370,1153058410315161769),(1372,1612350795918647366),(1375,1711436585461653564),(1376,15302434957),(1377,626473226597592412882832957588),(1378,68916889231285583149793437),(1379,14020088509750529450013),(1380,1711436585461653596),(1381,210014908588079),(1383,1139542110049312935),(1384,981897982155882520),(1386,8486529178192438960152),(1388,108312969494662),(1389,13134644787616005505101),(1390,1585320401322639391),(1391,1116979577060253719),(1395,210014103388219),(1397,72845418376549429549342860),(1404,633901773675207332047424340128),(1405,14942340134597927993410),(1406,14610298741271156064322),(1409,117661570228367),(1410,9445602263833278390417),(1414,1376281),(1416,4501501003276764282912),(1417,66498484090639526938181777),(1418,1080990367291875392),(1422,130307430326404),(1424,1585320401456848913),(1425,7674638256168252850309),(1426,3557105689),(1427,9335174030108284944436),(1428,981886983952621719),(1429,2292187139941215097370564656316460),(1431,309521886338974382107604000793),(1432,131956831363177),(1433,1540287703718486038),(1435,1585320401456799761),(1437,1117024664285020265),(1439,9445872513900143747292),(1443,9335137996365948010660),(1445,29319919527919614859411478),(1446,31133566534276585739247638),(1447,107603142224867673034735684),(1449,4464634545523403767840),(1450,8117414157133615865989),(1451,1860053722622255186),(1453,279807698175895011507852148768),(1455,2535588431865492539136796390588438),(1457,1139548160517439645),(1461,1860053724165816407),(1466,210015110283329),(1468,1139536614974398628),(1471,8818093159720327807008),(1472,9335137974922786513058),(1473,1139547059999326328),(1474,574473999819255121857583775766),(1475,14905446626656480772125),(1480,1135039063399170237),(1481,188022595969046),(1484,15237479035876493942825),(1486,1116971880478351369),(1487,12987016787982039621649),(1489,12819210398),(1490,86871619854359),(1492,8486204919017993150497),(1493,1585320400316006429),(1496,1153027620231053345)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693879 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2043ed81690ac1 0x22c445a88a9034a 0xe9c22782df05e6 0x6430c82e70a76) (w 0x4270804d0c16 0x16bc1068abe811f 0x2d5c3a48777024e 0x1c94393872b121e)) (q (w 0x11cc03884c509aa 0x10240ab858308f2 0x103c290855f0aa6 0x18ac026849d06ae) (w 0xcac49240718bfe 0xfd448182eb1622 0x1f9c0b4847d0d4a 0x13ac315807111b2))) (q (q (w 0x127404080e506ae 0x23c29d82f3034a 0x182c270804d0032 0x2e12038c6190002) (w 0x5243f5840f02d2 0xd740ab40bb91ca 0xbac2e4832b0652 0x11f45a586a507ea)) (q (w 0x23243ef840f02d2 0x127405d862b00e2 0x14ec1d382df0102 0x39400084e106ae) (w 0x2c340268019011e 0x53c18340718032 0x28e40ca81f70d02 0x182c30c853b139e)))) (q (q (q (w 0x10e418f80d100e2 0x281c000804d0966 0x21ca040c0710032 0x2060408071089e) (w 0x132c0db85730add 0x44e7804d0c16 0x202047c53b0c32 0x882040c019057e)) (q (w 0x11d432e40bb801e 0x12cc4ab4127892e 0x186400089cf009a 0x1c400c8a070a76) (w 0x34c08e41498b3e 0x74c0f08a4f07de 0x21cc0728b8503aa 0x20450c860b089e))) (q (q (w 0x134207859f1026 0x415f81491106 0x1c400c8a070a76 0x240c18081028293) (w 0x12743e8812705d6 0x113c43980e507ea 0x220c2ff862b08fa 0x21fc04788a310ee)) (q (w 0x281c43d87d70292 0x1c40408a19057e 0x13400c83570c32 0x96200cc0190572) (w 0x40a026c483091a 0x19e401840718b12 0x9dc582403182f2 0x152c4888abe8103))))) (q (q (q (q (w 0x52615c87ba811f 0x204dc09b1645 0x1594095414f8622 0x161426f41578abe) (w 0x6a62ed85d4832b 0x7fe1a88b810699 0x8862b18a4509a9 0x92e2c582310b59)) (q (w 0x14a068c0d10001 0x30c000405381b6 0x95614480008187 0xa262c58acb0b59) (w 0x216fc6730681 0xa6c00041b18362 0xa7e14f80008537 0x214ec29d0001))) (q (q (w 0xc3c00042e7860a 0x32e065800085e7 0x2150c2a10001 0xa3406a42998532) (w 0x2de05b800081ab 0x205fc0bf0001 0x34c00040c7818e 0xbe6305800081a7)) (q (w 0x217ec6110001 0x185400043058c2e 0x6d60da8000860f 0x2143c2870001) (w 0x6dc000430b8616 0x6f60de8000836f 0x7120dfc1bf0001 0xa5c00041c5851a)))) (q (q (q (w 0xa5e18d8000851b 0x2187caa30001 0x78400043119406 0xc6e457800083c3) (w 0x2193ca730001 0x80c000434194f2 0xd7640f80008407 0x21bdcaa70001)) (q (w 0x2b1400043a18992 0xefe5678000874f 0x21ecc8230001 0x1cec0004405917a) (w 0x10764b480008813 0x220fc7ad0001 0x1a4c000447f9012 0x12d636f8000892f))) (q (q (w 0x225bc9150001 0x221c00040338066 0x9601280008973 0x2108c2110001) (w 0x234400044bd8c92 0x133e4a980008993 0x226bc7d90001 0xfcc00044e18eba)) (q (w 0x143e447800087e7 0x2293ca430001 0xc7c0004533947a 0x110e2218000863f) (w 0x229bc5490001 0x72c00044318862 0xd6e1ad80008397 0x2119c2330001)))))) (q (q (q (q (q (w 0xfbc000453b8efe 0x137626e800087df 0x2023c0470001 0xe1400040398072) (w 0x68e0d18000870b 0x2271c4e30001 0xe640004549943e 0xa8e15180008733)) (q (w 0x226dc4db0001 0x5c4000407d80fa 0x2d605a800082e3 0x20e7c1cf0001) (w 0x14640004217842e 0x6ee0dd80008a33 0x20cbc1970001 0xbc000406380c6))) (q (q (w 0x83e1078000805f 0x1eea000c3d30001 0xaec03e43d3858e 0x1a322a5c84507a6) (w 0x14f453385710bd2 0xa1c18582a08aa3 0x8e01180968543 0x1ba2a9c34109cd)) (q (w 0x1db4134817d15d6 0x49410380830642 0x284424b82e10236 0x10bc037c8a1106e) (w 0x206402281bf06de 0x157446a858304ea 0x243c05388e90cc2 0x1c5c38a88fb11ee)))) (q (q (q (w 0x25c134849d09e6 0x20dc01981cf05e6 0x18f42e485c50bee 0x187c25985ff1196) (w 0xbb43e4860112b2 0x1c544878798808b 0x114440816d0982 0x11630f87e908fa)) (q (w 0x20e2e485cd05b9 0x15f2092c2c110ed 0x7c1024275858e 0x23ec449856d158e) (w 0x3a45a642058abe 0x10be163888085c3 0x187a24bc15d15b9 0x1f442282c501fa))) (q (q (w 0xf4443e407d90e6 0x18ca0ffc67303fe 0x24aa1e8c8b301fa 0xb0403e456184aa) (w 0x6040e5407d87a2 0x10ac21480ba8397 0x16602c89b48177 0x24f205fc0bf053d)) (q (w 0x10fa214c8f7121e 0xe0447b897d141e 0x24f224dc49b0b0e 0x23dc487849d0b0a) (w 0x23dc24e893c8acb 0x12740964567921e 0x5ce20881728adb 0x15be23586c308d9))))) (q (q (q (q (w 0x194a2b9c40f12fd 0x25f42c28289021a 0x1d9c373875f121e 0x2b2c1178652821b) (w 0x172c5a7865a845f 0x2e8c1a542898c52 0x168615c80bc8b0f 0x1eea2d1cb331165)) (q (w 0x115c3e4801d089a 0x236a2d2c4590572 0x1eea2d5c76d0032 0xfcc1d945ad91d6) (w 0x41c53643f38b4a 0x133c03b81090af6 0x2f40c08457089a 0x1d8a2d8c6750b4a))) (q (q (w 0x22cc458879d0bf6 0x9642bc81071152 0x87c1288129095a 0x115c2d88839069e) (w 0x12e417e805f089a 0x18d405e81090aba 0x133c33a8487083a 0x133c01785a50302)) (q (w 0x169405e86750302 0x41c2d6402f890e 0x4a62a588b28213 0x20145ce890b11a9) (w 0x4a400e80590f92 0x5640c784d70156 0x77427484cf08c2 0xb7c3db84570212)))) (q (q (q (w 0x2f41f98335089a 0x19d42d28487083a 0x12ac0704109805e 0x1f244028b9d0216) (w 0x22ca02cc01d00b2 0x2ac191805907a6 0x63c22b84d70696 0xfcc26788c702b2)) (q (w 0x107431b8629017a 0xbc33a85a5090e 0x11341d9810900be 0xbf405e829c805f) (w 0x3860da829880b3 0x2a084c2bf0f75 0xf5c55c400b82f6 0x87e03681068303))) (q (q (w 0x96632a8aaf0cad 0x1dc03480651141 0x18841e8810885bf 0xd3e21986568213) (w 0xf5e2f08605096e 0x195c2f088a311d5 0x18841e887bb0cd6 0x42443985a10c0a)) (q (w 0xfce31083d10f76 0x10cc15c80bd03bd 0xf443dd88a30bce 0xfcc08488730c42) (w 0x18841e885ac87e7 0xd421f9c3f308c3 0x24a2138c27102fe 0x5440e388a9036e))))))) (q (q (q (q (q (q (w 0x2b9c11785a70ca6 0x25f448786e70cc6 0x126438a871b04a2 0x145c4bf89d316b6) (w 0x1f6c1ef840f02d2 0x115c18f804d114e 0x18841e887bb110a 0x22ac1f988b10b0a)) (q (w 0x13623884610032 0x424439422f8646 0x8be117841d090f 0x1964167c0bd059d) (w 0x1e1437385a70aba 0x134453840f0cc6 0x18841e887bb08ae 0x22ac1f988b10b0a))) (q (q (w 0x142c31483230032 0x8be11785e108ba 0x11761ae81b70421 0x18841e882cf0f75) (w 0x12062408662859f 0x195c32c86290aba 0x103c2c28605009a 0x22ac28b8457114e)) (q (w 0xb3c1f988b10032 0x231c31b8258809b 0xc94439834b04da 0xb3c22e8ab5009a) (w 0xfcc302881d045e 0x19bc243404d88c2 0xf440a4422f809a 0x23020a4c22f0c42)))) (q (q (q (w 0x114403e422f858a 0xb3e49388c084b3 0xa621f9c1f300ed 0x17c414e445d829e) (w 0x6dc03b44618bba 0x19f41348352890f 0x1176061845c895b 0x2dc267c255053d)) (q (w 0x6ee17981ba816f 0x200a151c6730545 0x152226bc7e7010e 0x1ee415141bf837e) (w 0x1526019892689d3 0x6dc29f8a2b03e5 0xa1c44641b7896a 0x13240f9c353069a))) (q (q (w 0x142222ec18508ba 0x28440aa41d783ae 0x10e4011809b047e 0x22c173814f04b2) (w 0x20dc18d867f012e 0x1ba011c0bd02fa 0x106c2db80bb0862 0x256407780230832)) (q (w 0x292c18d867f036e 0x20e40be84b30f4a 0x1be05e883705ce 0x3f420880450fa1) (w 0x1fa40b5847d05da 0x2f4473814f04b2 0x23ec5b58644808b 0x238c0b787170e2a))))) (q (q (q (q (w 0xbb412c849d008a 0x53c3f4847d0c56 0xa2022c0bd11ce 0x8c46584010bfe) (w 0x11f402287a500de 0x239c3f488390c56 0xbb405e814f05e6 0x96424e84b3106e)) (q (w 0x3bc1f788a08047 0x9f437c81bb12b2 0x41a022c83702fa 0x256401980ef0346) (w 0x101402288e30cfe 0x9640be84b3106e 0x8ec28440458046 0x160c1bb86f9040e))) (q (q (w 0x25944d888d5037a 0x97402e8417020e 0x105403b816b0a5a 0x238c01987e9050e) (w 0x20dc0ff831f00b2 0x118425b829902fa 0x1e9412c849d0966 0x16cc2824045808a)) (q (w 0xfc01e88d50a12 0x232c33281130036 0x6f41918a111142 0x9cc37c83490376) (w 0x110c14386d30cfe 0xa640be883707de 0x12742598461096e 0x114473862b04b2)))) (q (q (q (w 0x1dc16280459182 0xa640ce86f90362 0x19fa037c2991566 0xd341438273003a) (w 0x6f40e7829d0df2 0x9640be806f060e 0x1be0198299033a 0xc1400e82030df9)) (q (w 0x6fc41c86f9069a 0x9640be806f0376 0x11414c819d0066 0x176c2f6829c808b) (w 0x2ee00e825880df 0x160c1bb81d7040d 0x137c34d81bd0346 0x105c207810711aa))) (q (q (w 0x12740ce8461096e 0x20143f4815d01d2 0xa1c019845b1182 0x96414c80bb00b2) (w 0x116c47140ef89c6 0x2ee27180bb01de 0x1f9c315847d09ad 0x23bc40240ef917e)) (q (w 0x6452387fe82df 0x116c3f4416f82de 0x1e1c38e838308fa 0x96424e841702de) (w 0x12ac19b88b882df 0x5bc46087fb0032 0x152405d80ef04b2 0xf6c040807e8177)))))) (q (q (q (q (q (w 0x11fc09c802b1552 0x1174369840903f6 0x19fa015c1850532 0x2ec015807f88b6) (w 0xae22c80bb063e 0x47446382550245 0x38421088390df2 0xa640ce806f0362)) (q (w 0x112040c3b30056 0xae015808108b6 0xa640ce84f50089 0xb1446a40458056) (w 0x2922040c44506fa 0xdf4474851d0ba2 0x269439a8081154a 0x10e44f488ed0f06))) (q (q (w 0x2042988a1c8103 0xccc0e1899b045e 0x9cc1a483231746 0xcc2218077050e) (w 0xa8c2718461096e 0x9c022802b033a 0x7ca05dc2590532 0x13f2070c1df0cf2)) (q (w 0x2e8c04081c30a62 0x9cc02483490646 0xa1c1bd8a87045e 0x44c019844300ee) (w 0x138c02280e10176 0x12dc12c84390546 0xac14c819d08c2 0x1fa423e8086808b)))) (q (q (q (w 0xb14024c62b100a 0x2060198077045e 0x2ee022817d030a 0x230440280e905d5) (w 0xd2c2388323003a 0x2ec27186730cae 0x1bc2ef828704e6 0x5640158299033a)) (q (w 0x110c12c804502fa 0x1be0e482e0808b 0x1da022c45b0089 0x110a05dc22f0066) (w 0x63433e86d3050e 0xae14c802b008a 0x1162fc852b13cd 0x11401180e31009))) (q (q (w 0x138c23e841502d6 0xb143d24045817a 0xb143f44045808a 0xcc22d8077008a) (w 0x116c1674045829e 0x116402280e18066 0x298402440458056 0x138c0a7845b06b2)) (q (w 0x62c18d8323017a 0x167c02f840513d2 0x38401982590872 0x11622c802b008a) (w 0x4b4011c0231181 0x1f9c24e845b06b2 0x231c13488bf11b2 0x1c2404b883906a2))))) (q (q (q (q (w 0x9641ab833502fa 0x138c17382f3029e 0x11422c802b017a 0x38622c8548808b) (w 0x2f4271814f0101 0x116c02284590056 0x1dc0e48a52808b 0x19e445c80ef0066)) (q (w 0x2f4271814f0032 0x9643fd84ab065a 0x1164022802b0176 0x11642cf807e8067) (w 0x1fe01580bd008a 0x1fc07786790091 0xac05e84e3029e 0x1524019804508b2))) (q (q (w 0x116c011403388b2 0xac22c803301c2 0x12a41f088708047 0x15d2015c75f121e) (w 0x289c50281d90556 0x18ac2fc897d121e 0x188a019c5850a2a 0x8a019c0330ebe)) (q (w 0x19c03b40238196 0x19e15d8022808b 0x238a03fc1ef00ed 0x5a434c40818ae6) (w 0x6445540bb88fa 0x145c29488d481c3 0x29440b387bc81c7 0x48e1d8870c81df)))) (q (q (q (w 0x2284096c7c505aa 0xecc2a185b88273 0x47400c86770b3a 0x1eba0b3c35f03fa) (w 0x59c45082c708b2 0xd7c1ea83cd075a 0x1dc16b879682cf 0x14f429f88a102df)) (q (w 0xeca0c6c35f023a 0xdd40c6835f0762 0x1b3c1af416782ce 0x63422b8836831b) (w 0x97a0b3c35f02ce 0x636391835f058e 0x1c240d1c45b0f1d 0xd7c0c681b78f5e))) (q (q (w 0x6de0db835e831b 0xb1c0db41bb8586 0x6fe15f8812837b 0x67c56c804f03dd) (w 0x6ec03b811d0a86 0x13e1af81bd106e 0x1bbc3ad871b166d 0xdf424583a304f6)) (q (w 0x6dc0fe836706ea 0x6ec03b811d0a86 0x6f441b80190e86 0x1d5c24e804f06be) (w 0x1d0a027c18d02ce 0x13c37f80190a22 0x6dc027850b0272 0x4b43cb404f86be)))))))) (q (q (q (q (q (q (q (w 0x6fa096c50b06be 0x1d0c28e80770762 0x4b441b80190f2e 0x48a096c50b06be) (w 0x13c29e82cd0592 0x48e1af8797023a 0xd7c303843509c1 0x5ba091c123009e)) (q (w 0xb4209cc83b1392 0x11f41ad416f8246 0x15740cc80a6831b 0x14fc39b84e51026) (w 0x6343e28613033e 0x2b641b2811d02de 0x59c3ab804f06be 0x1e5c47d81231142))) (q (q (w 0xd7c09686230ec2 0x47409c81231142 0x13c1af8ad906ca 0x4e2053c1231142) (w 0x48c45080a70bf2 0x47456c835f009e 0x6fc351404f86ca 0x6842a183b0814f)) (q (w 0x4b607e87968247 0x1da09ccb250f71 0x4b43a781390246 0x29e38780a7023a) (w 0x47433982b90971 0x3941f841238e1e 0x1c8c238849d06fa 0xd8c027844f086e)))) (q (q (q (w 0xb1c3b685ab0c1e 0x29c1d783b50776 0x1d5c091801502d2 0x137200ac70f005e) (w 0x113c391810707ae 0x5406a80bd0aa2 0x3f4163876d0246 0xebc1dd83b5009e)) (q (w 0x4743878673014e 0x2b440d18022802b 0xebc1dd83b5002a 0x744504015814e) (w 0x1c3c228845b0e46 0x35615f870c814f 0x56053874f002a 0xcba053c8a300ed))) (q (q (w 0xc1428c41078516 0x18e3dc80628247 0x1f3a04dc0070135 0xc1c2a9412d8bf2) (w 0x59e17b85368273 0x11a0b7c58f0381 0x14745cc404780be 0x2562fd809480bf)) (q (w 0x2d20c6c54f1249 0x5fc09f40b5868a 0x6662e28288827f 0x1da0cfc54300ed) (w 0x9bc03b41a184da 0x6c60d880768347 0x1da0dbc26100ed 0x9e403b41bb84ee))))) (q (q (q (q (w 0x6fe2a08076837b 0x1da0e0c53f00ed 0x14e403b41c38a6a 0x75e13d8076839f) (w 0x1da0efc26500ed 0x1b403b41e783ce 0x1ae035807680db 0x1da034c06900ed)) (q (w 0x6d403b406580ca 0x7460e88076836b 0x1da0e9c1d300ed 0x6cc03b41d583aa) (w 0x6e60dc80768367 0x1da0f1c1e300ed 0x7ac03b41ed83da 0x1de0f8807683d7))) (q (q (w 0x8120eec1dd0a8d 0x8c35841ef8bfe 0xc1c24384e683e3 0x7ee15d81f083e7) (w 0x76e27581f703b5 0x76e0ed81c503e1 0x8cc14383d90925 0x5431e84590596)) (q (w 0xeec1d78363009e 0x1c320cec19d040e 0x6c2033c19d00ce 0x74c033419d8576) (w 0x121c0ed4067833a 0x19e03387430576 0x19c0cec45b1141 0x76e0e081f280cf)))) (q (q (q (w 0x13fc0cec1fb0339 0x213c11281ec83e3 0x7ee2c181c70b76 0x19e42888105126a) (w 0xafc24e870d037a 0x4740cf81db0dfe 0x5431e8365009e 0x39400c874303e2)) (q (w 0x1d3c161819d0e9e 0x115c3ab4015833a 0x35200ac8a1002a 0x1d3c08e819f09b6) (w 0x1c8c30d81f1033a 0x1d3c16188a1002a 0x6743a782c7033a 0x13e22d87c0802b))) (q (q (w 0xdf406f40d58032 0x2e7451040df9166 0x104c3d2419d8f4a 0x80e00e87ca83fb) (w 0x70c26581b901f1 0x31c0da829881f3 0x68e0d183f2818f 0x21d20dcc5170e51)) (q (w 0x230416082bb0046 0x73c03b420588b6 0x81415f87bc844b 0x1b8c11a876a845f) (w 0x131c1e78663123e 0x6f43fb42358c56 0x81c0d883f28477 0xd3a11fc1d1007a)))))) (q (q (q (q (q (w 0x2f414c829b0bda 0x74c50e42598c1e 0x4c00a425d839e 0x7b2004c009001e) (w 0x132c427400f847e 0xd4c04b859504ba 0x4e0de81cf061e 0x2684281803f00ed)) (q (w 0x8742f1859503a6 0xd441a98013012e 0x1392009c1bd039e 0x6ce306857b0366) (w 0x7c6022806b03e1 0x18ba10ec2530755 0x121c2a2423f841a 0x52129c1eb00ee))) (q (q (w 0x77c00783f300d6 0x70406185270542 0x2de2438307016e 0x14a046c08d0011) (w 0x126c1ce83a5019e 0x14e47b837d081e 0x52061c1b10345 0x1e0088007001a)) (q (w 0x36403815f0f95 0x1ef2008c1bb1481 0x14a43e341a3840a 0x77c0e9807684bf) (w 0x3dc3fe4261839e 0x9961c581d500ca 0x2e42028c37f00a1 0x60c589426987aa)))) (q (q (q (w 0x9b6143842c8307 0x9be43b80230f7d 0x22139c0f7070d 0xfc12942778906) (w 0x191a025c3910096 0xec3234187830e 0x7543d040418082 0x60e062818284a7)) (q (w 0x27211dc6730475 0x75c0bb86c1011a 0x5f40ff408d80da 0xc641a44177800e) (w 0x1d7c487824a84f3 0x7fa125c7670dce 0x6141a441ff800e 0x9f625082a684f7))) (q (q (w 0x25fa144c97f1656 0xa2e25084030b1a 0x1e92150c5ed0a99 0x2362008411011a) (w 0x17a42cb836d0011 0x1392151c5c30b76 0x6fc31342a78386 0x15c415142c98c0e)) (q (w 0x161424042a3967e 0xb3651885a68597 0x2cfc0e086350545 0x1c07d8449037a) (w 0xb3e2278a9c8547 0x26fc371807111d9 0x1c5c38a88fb121e 0x1a409f40718c56))))) (q (q (q (q (w 0x1c0bc8b5500f2 0x1e630e895e80d3 0xb3c07e84390c3d 0x15c43e98b82827f) (w 0x3ec0de82a30382 0x22151c60f066a 0x81a167c48f090a 0x1c41c4207800e)) (q (w 0xb56003871e85a3 0x25a14bc007052d 0x1c4334097800e 0xbde003889485af) (w 0x2292187c0071135 0x1c0f0431b800e 0xcbe00383d883c3 0x1122199c0070d95))) (q (q (w 0x1c57c4345800e 0x99e0038266869f 0xc205ac0070169 0x1c2024031800e) (w 0x72e00381ca86b3 0x2da138c00704e1 0x1c00940b7800e 0x1e003800e8027)) (q (w 0xd42007c2d10699 0xc5c18d82d1036e 0x684007434f869e 0x245a007c2d502f2) (w 0x157c56485850726 0xd7e15c80d486b7 0x860f6802107e5 0x1e945ce81650215)))) (q (q (q (w 0xf1c1e188f286c7 0xe04254818086cb 0xf2c1b241818c56 0x1d1c1e4839c86cb) (w 0x102c39c897d0de2 0x23dc36d826a86db 0x1da1bdc76f0eea 0x184c15343818376)) (q (w 0x41c08e42a78996 0x285c0e981d5040e 0x70c07c84cb0a06 0x232c0d6826a820f) (w 0x22cc46e81a5020e 0x44a08ec8e3027e 0x41c2818a1103c6 0x78e0be81c301f2))) (q (q (w 0xe1e4658b3b0679 0x47414980ab03c6 0x17441948111100a 0x11044c685830b16) (w 0x10a44868b930a5e 0x1a7c39388f7121e 0xddc39087170e2a 0x127446a869b097e)) (q (w 0x103c54e889f082e 0x4fc45983f511c6 0xe4644082b711ce 0x140c05c81d500cd) (w 0x3e40e1810703c6 0x1574326807480cf 0x1714343852e80eb 0x1d427281a50526))))))) (q (q (q (q (q (q (w 0x1d1c1c18471069e 0x160c2b386d50e2a 0x132c0d982d100ce 0x1274207860f0386) (w 0x105c46a8a9d11ce 0x1d6471813f1166 0x2e60d581ad0961 0x2e4149872f0679)) (q (w 0x1104361858b0ba2 0x23dc48784291726 0x46205cc6030506 0x1094051812f08ca) (w 0x7d423686b508d6 0xcac11882448147 0x1e1c36180a30b16 0x6b41358703138e))) (q (q (w 0x1c9414983830356 0x180c05c86d50e2a 0x227c03a88cb1676 0x564471840f11ba) (w 0xddc1418145093a 0x4fc459837f06f2 0x5ac08d87e88147 0x1b448287a5029a)) (q (w 0x44c16881f1008a 0x132c0338a110366 0x56454e81c301f2 0x94413c87e88173) (w 0x1d241c185af0266 0xcf439687270e3a 0x162c0a885d10646 0x2e4c220898d0d86)))) (q (q (q (w 0x227c47b890f0852 0x6a2083c159081e 0x130c0a18b631582 0x11c409987e90632) (w 0x2cec08387150706 0xa3c14880b91196 0xddc1bc80a30156 0x105c46a849d02b2)) (q (w 0x238c09f88b311ce 0x267c1fd8b028147 0x1d405580b8820f 0x28440d982d1020e) (w 0x12cc0e180f90996 0x239c20b88d502b2 0x238c09f88b3153a 0x162c049837280eb))) (q (q (w 0x6ac26885a70b5e 0x1fa418c8ac28127 0xa4c05581330352 0xe944fc83670126) (w 0x1d44658b3b0c06 0x1e1c1c186c308e2 0x1a7c37786e70e2a 0x1c2c38388f7138e)) (q (w 0x237414180a3088a 0x12740ac88e3081e 0x239c09f83911166 0xedc02040759102) (w 0xb940528b291142 0x3040dd80110226 0xc64248813d00da 0x5843f487a5018a))))) (q (q (q (q (w 0x2a7403a880502ba 0x56447388810966 0x272020c2b70722 0x1004036818b1556) (w 0x2c8425f83450f4a 0x263c175871508e2 0x1fa40ae849d037a 0xcb40bb88050476)) (q (w 0x22040bb880501f6 0x1d609f8a9d1166 0x239c3078041056e 0x5f40c280488083) (w 0x232c1bd8abe8127 0x27646e801701f2 0x11f440d88fd0201 0x71c0e183808147))) (q (q (w 0x28fc15988cb0f4a 0xab403889eb0abe 0x23bc19684790f12 0x44c5088805138a) (w 0x18042cd88dd113e 0x31420b88d5013a 0x127420780a30fd2 0x4fc45980930506)) (q (w 0x6dc16b4071953a 0x2c8204ec2d5001e 0x1b43d288ef125a 0x22cc24e8a9d00e2) (w 0x1fa404e8805027e 0x18f424e867f0146 0x238c259813f1166 0x2960d0820680e3)))) (q (q (q (w 0x1c644080710081 0x632034c0691421 0x2e4c1c683e7139a 0x159c38e85a3088a) (w 0x1dbc3bc88f7121e 0x127444f847d1036 0xa1205cc13f1166 0xa4c059812b09da)) (q (w 0x15ac10986ad0dd2 0xef408183ab0dee 0x1e1c32188ed0dc6 0x271c34f88fb0dde) (w 0x168c38587030e0e 0x3f446e889f06fa 0x22cc24e8601153a 0x2ce141862b027e))) (q (q (w 0x9841f982d71515 0x104405988d5039e 0x11cc23c80690f4a 0x44c508801708e2) (w 0x6f405c87e9018a 0x1a654e817d0b3e 0x1dbc47b85a30e81 0x284400b80690c8a)) (q (w 0x5f4300889f0226 0x18ac09f88b3093a 0x167c05c87e9018a 0xc5447a4017953a) (w 0x10ac17184370276 0x11c401440698236 0x2a420885df00d2 0x10ac076811b0f4a)))))) (q (q (q (q (q (w 0x31400b81f100da 0x22cc24e817d0c02 0x2e43f4862b027e 0x2e200bc59f153a) (w 0x1fbc45040298b3e 0x1dc54382d703aa 0x168c46a81cf04c2 0x201424f81bd04c6)) (q (w 0x22cc0c280c50226 0x9ec09b821a8167 0x244c0b083230f4a 0x2cc23882cf0fa2) (w 0x2ce40288b3037a 0x243c2b3838d0319 0x1a6c38a847906fa 0x2c842cd869907ea))) (q (q (w 0x18ac24f841102c2 0x1e9403680b28173 0x201401487e90172 0x4fc459889f002e) (w 0x1c42cf8601153a 0x5e15b80411102 0xd341a881b70635 0x53423783468053)) (q (w 0x1934126859902aa 0x552020c4cb0636 0xd2412083ff07fa 0x41c03380290082) (w 0x132c0e181b305a2 0x1b44ce404182fa 0x28341cb84d280e3 0x1b0c21f85cb02a2)))) (q (q (q (w 0x26ac47886651302 0x15447b890f07d2 0x1c5438c82ab0e4e 0x1c43d28b9f0e2e) (w 0x227c1a4831b045a 0x127425980d711ba 0x5f4073840f11ce 0x4fc45980e9100a)) (q (w 0x11b2038c603153a 0x162c23585af0ac6 0x1c6c4b280550dce 0x2e7c0b582d90e2e) (w 0x6dc0d087a5040e 0x237444f82510376 0x32408940b3881e 0x15ba005c06d0016))) (q (q (w 0x25fc02a890f0b16 0x2e7c0b587170e2a 0xb44104800b0f4a 0x1fa405980710646) (w 0x103c24e88dd113e 0x232c0be80eb01ce 0x3a440280411676 0x22cc471841711aa)) (q (w 0x2a7425980d711ce 0x7c40894071827e 0x124406282e30173 0x20140be80710632) (w 0x35c54e88b301d2 0x2b7a038c13f11ce 0x2204473807102ee 0x4fc4598a9d002e))))) (q (q (q (q (w 0x28c04e87e880e3 0x18f4259867f093a 0x28e09f88b311c6 0x46c05485df00d1) (w 0x44c0f8806d0856 0x11c423e87e9018a 0x23b2034ca9d02fa 0x19143b7890f0556)) (q (w 0x4fc459849d0c56 0x35c03880690c02 0x22cc56f8881002e 0x3ca00bc017027e) (w 0x1741be851d00be 0xadc00b405d8822 0x1b1c1f48714802f 0x2e1c23d8475097e))) (q (q (w 0x1c6207849d026a 0x11ec23a832b0511 0xbc417d8071026a 0x2b0a038c40f093a) (w 0x50c07c802d0352 0xb8c50880b8805b 0x61a054ca9d018a 0x81c5948249076e)) (q (w 0x4403d811305ca 0x460c2806d0376 0x263c3d28715147d 0x2014196801101d2) (w 0x50c09e802d0152 0x1c43f48185018a 0x2a7446e889f08e2 0x12cc00b82ed1102)))) (q (q (q (w 0x238c20b88d5093a 0xe1a008c13f1166 0x17441bb811d00ce 0x1104222832b0b06) (w 0x263c2b3852f0a46 0x105c46a8a9d113e 0x127436188e307d2 0x22cc4878111100a)) (q (w 0x146a033c8f7027e 0xc8c02a86670122 0x2cc00583490f4a 0xbb446e889f0fd2) (w 0x127436185930bfa 0x2cec11f88cb02fa 0x1c9c03380d70082 0x243c08888050e2e))) (q (q (w 0x105c46a871511ee 0x103c54e84b31102 0xe0c38d86e7002e 0x4fc45988e30022) (w 0x31401680a88017 0x20140be800b0922 0x1c5447b890f0222 0x220454e80110706)) (q (w 0x105c46a801705da 0x2e09f88b311c6 0x99c062833b1389 0xd4c3f488051746) (w 0xbfc04980a3069a 0x103c00588e70cfe 0xbb44408a9d11c6 0x1d2005c4b3002e))))))))) (q (q (q (q (q (q (q (q (w 0x22cc307817715be 0x464408a9d027e 0x13cc238814b00d1 0x1fa4062811f011a) (w 0x23b43c3871d05fe 0x2a7404983490646 0x5c1768881037a 0x2c00888e7093a)) (q (w 0x892016c13f1166 0x1e940e388d500da 0x3a459082b30b46 0x269438e802d100a) (w 0x1e243c1878713d6 0x24c1a4832311da 0x2c0de801111ce 0xbb44408a9d0506))) (q (q (w 0x4fc459849d002e 0x24ea005c2b5056e 0x460b6847d0106 0x235200bc4591181) (w 0x7ac0e181c71292 0x2c00b402d87e6 0x45c366400b953a 0xbc4404041894e)) (q (w 0x6842bf405591ce 0x21d2033c3f309ca 0xc5c1684069845e 0x1f0a014c02905ee) (w 0x116c3e5407188b6 0x1ee22d87be80eb 0x2812041c3d10f75 0x2362c2890f09de)))) (q (q (q (w 0x25f4487855914fd 0x52445a40918b0a 0x28e18e88748127 0x169c0ab80cf0ee1) (w 0xdf42c2862b073a 0xcdc25484a50a2e 0x2a63a386eb0ede 0x2c059c41701a9)) (q (w 0x4fc15c81a30106 0x2e4345800a8173 0x2e600584570572 0xa2060c45b0f55) (w 0xc8c5d8402982fe 0x2620d8008818b 0x1a42064c35f0015 0x31417440cf861a))) (q (q (w 0x33c03a80b18162 0x1ed40de80310f52 0x2c05c819f08b6 0x4fc15c8083093a) (w 0x35e22d87b4818b 0xae405c800b0cf2 0x1a8415881e481cf 0x10443be869b0e2a)) (q (w 0x7fc01481590f16 0xc43d4849d06fa 0xc43d480b100ea 0x1ec3da8511037a) (w 0x127407380c508b6 0x20c064800b0172 0x712014c13f0572 0x1dc0678193004e))))) (q (q (q (q (w 0x23e40e3807503da 0x271c4f587870566 0x2e9419684450e16 0x1ed433c81bd0506) (w 0x30405c819f0032 0xae4041800b093a 0xa41be845b027e 0x4fc15c808301aa)) (q (w 0x9e15b82b50016 0x9c00582b902e9 0x7c44b400b8576 0xb44138402780ae) (w 0xa617b8309062e 0x21ca018c4af04e5 0x29202bc8b5005e 0xbc3e54075836e))) (q (q (w 0x1ee00e88c280ef 0x2ab457d84670d8d 0x123413b40a59756 0x15e02b88a68163) (w 0x15a05cc5d10679 0x4a44394057803a 0x2960b580a4818b 0x121c0e08341168d)) (q (w 0x7403e40c98016 0x33e005845109c6 0x160c0e181d3120d 0x105c192897f11aa) (w 0x7840b6840f093a 0x2c24385330fd2 0xa6422d88e3002e 0xc1c24380c9053e)))) (q (q (q (w 0xf4415e800b0196 0x5c22d8880802f 0x8c2718451019e 0x2c13640178016) (w 0x9740ed8501040e 0x1874265820f00e6 0x52039c00b060e 0xf40cb80c9899e)) (q (w 0x6f421881ed07e6 0x2c24383070382 0xfbc5378014819f 0x7cc1ea8b9100ce) (w 0x132c0e182a701f2 0x2c24383070c3a 0x3ae00b812081cf 0x282076c67304b1))) (q (q (w 0x7e42aa846d014a 0x1d7c4878585021a 0x1d9c37387690e3a 0x70c12940a1881e) (w 0x48c325827e814b 0x11a079c00b04aa 0x132c15380f304a6 0x121c2858b310c3a)) (q (w 0x81a079c00b084e 0x29bc03f40fb836e 0x2c076407f83aa 0xc0c07d804a81db) (w 0x10cc07b844b04e6 0x6540f487ab092a 0xa641c28211084e 0xc1c14d82870bda)))))) (q (q (q (q (q (w 0x3b43e3840f017a 0x3ee00587c1090e 0xd24219830305a1 0x89c0ae81bb0f56) (w 0xa6418f87a902b2 0xc1c243829b0bda 0x80207ec00b017a 0x18843e080fb0142)) (q (w 0xc7c3d487c306ae 0x3b407987c7066a 0x29400580fd090e 0xa641938211070a) (w 0xb1400580bd090e 0x5c2be80770f7a 0xec35e407781d6 0x7443a681eb092a))) (q (q (w 0xa84103855d036e 0xa1c2f682110606 0x121c18380bd0536 0xb1c03b403b8016) (w 0x5c075801d07a6 0x29621c861f00ef 0x38c2c284330075 0x238c207842711aa)) (q (w 0xa6406988a101da 0x121c05e8123089e 0x6fc2da403b8016 0x115c0d1862501d7) (w 0x2202079c0190f82 0x5a415f82c30076 0x1f24473831f0fd2 0xee0058077002e)))) (q (q (q (w 0xec440802f1181 0x239c00b87c9057e 0xa8c440403b80ee 0x5c3e482bf0586) (w 0x238c07dc07711ce 0x13ac01d88b3082e 0xbc51b403b80ee 0x5c3e4803b1182)) (q (w 0x228201dc07711ce 0x14ec1f7821100fe 0xafc07d8b791102 0x121c0e182a701f2) (w 0x5c3e484cb152a 0x1fe005807711ce 0x1dc03f803b11a9 0x239406788828077))) (q (q (w 0x113c0498417057e 0x235c1ee80170f96 0x1f2c161803b0032 0x3cc0494077802e) (w 0x1dc01d8017014a 0x209c19b868a80ff 0x19bc227804d093a 0x5c3de80190f82)) (q (w 0x2c01d807708ae 0x5e03f80171382 0x2c05e82110001 0x13615f80a28003) (w 0x3ac04980010032 0x115c243844f037e 0x2c00b803b00ee 0x416180168003))))) (q (q (q (q (w 0x2c03e87ba8003 0x2dc01c8320802f 0x1f2201cc00b0382 0x29bc012403b8afa) (w 0xf5429d80670422 0x132c0e182a703e6 0x1de0058560804b 0x1d7c48783e50055)) (q (w 0x9a4273402b831a 0x18f418381c3054e 0x1fe00584870002 0xb04471841711a9) (w 0xa1c01c807f0146 0xa6414f807d040a 0x121c22884590682 0xc1c06580231512))) (q (q (w 0xe600580010c7a 0x74403ec3850191 0x6f4010843103da 0x121c18380730382) (w 0x28450a40738016 0x11343de40a386ae 0x39c12f87c10146 0x431e80730f8e)) (q (w 0x121c2c087a90f86 0xf403e40738016 0x6f421881ed07e6 0x2c24383070382) (w 0x18f4183802480fb 0x2c03e84870002 0x1f041f58032804b 0x1eec03e87c7004a)))) (q (q (q (w 0xb14160827500e6 0x401c87c90bf2 0x108c23b8040804b 0xe612a80be8067) (w 0x1b12020c00b0b01 0x12644a74073815a 0x7a41de8a050b4e 0x1f61ab862b0b0a)) (q (w 0x7b201cc00b0071 0x6f421883f31466 0xc1c24380390382 0x29bc03340a38016) (w 0x7cc02383d50422 0x132c0e182a700fe 0x121c01c80010c7a 0x274a023c00b060e))) (q (q (w 0x1b9c03e406788fa 0x1c6c3d2825b121e 0x19c1ac8b5b0e2a 0x5a423e8049081e) (w 0x237431e88c10cfe 0x2c47185850fd2 0x121c0208001089a 0x11c46a88e301c6)) (q (w 0xb0c15f88810146 0x1f60058025058e 0x100419180b50691 0x17240e380a90372) (w 0xb7c1ac802d03d6 0x67440289230376 0x105c19b86eb0956 0x22cc072809106fa))))))) (q (q (q (q (q (q (w 0x23741ab800100fa 0x38c18384870072 0x28c02388d511c6 0xb1c16182bf1102) (w 0x14a012c00b004a 0x26ac50d83550b92 0x1c5438c88fb11ee 0xdf409380670e2e)) (q (w 0x10c401e8014805b 0x7040de83f303da 0x2c18384870072 0xdbc5c884e4807b) (w 0x18f418381390682 0x1a023c00b0002 0x1a029c34305ce 0x19e1738097036e))) (q (q (w 0x21cc2188015042e 0x121c22781bf0072 0x1f60058025060e 0xa5c18581df000d) (w 0xf43da40078016 0x9203fc02508b6 0x105c34540918166 0x5403388748147)) (q (w 0xe410b843108ae 0x941838487037e 0xafc00b40678016 0x1ea2052c025089e) (w 0x12743e38011000e 0x43e0837d082e 0x5422d80a50032 0x85c21883070072)))) (q (q (q (w 0x2c01281bf090e 0x92008c2bd057e 0x4403e82c30c66 0x1fc048868a80fb) (w 0x1fe03e8011004a 0x3045d2843d11f1 0x1ed43c5867906b2 0xdf424e805d08b6)) (q (w 0x2c01280d50002 0x4406a807f0146 0xfc202ec02500fa 0x39424e807f88fa) (w 0x21e450c87d706fa 0x64000803d000e 0x85c03e805d0022 0xc1c2438039002a))) (q (q (w 0x2c01281bf0862 0xf60b4807e800f 0x29a43f380e5093a 0x10e400c800111a6) (w 0x11c068807d00ba 0x121c0df8217000e 0x14a03fc00b004a 0x39401640538016)) (q (w 0x2c5443c8a190fae 0xb2403f805310f6 0x11c06884350bb2 0x85c2188015000e) (w 0xc1c24381bf0072 0x6400883570002 0x2c03e805d004a 0x8ba000c05d0586))))) (q (q (q (q (w 0x1e000802508ae 0x21d416180230f79 0x4003806714c6 0x82c2e940018016) (w 0x460af8194800f 0xa7a012c00b0535 0x2c14e402d8016 0x11e00582e68073)) (q (w 0xa62029c00b05e5 0x2c068405d8016 0x1f600580d280cf 0xbe203fc00b035d) (w 0x2c17e40918016 0x29600583048147 0xa32054c00b050d 0x2c05e40ad8016))) (q (q (w 0x25e0058096816f 0x78205ec00b0621 0x2c19340bf8016 0x326005835c8183) (w 0xe9a067c00b0741 0x2c1df40d18016 0x38e005832e81a7 0x107a073c00b0839)) (q (w 0x2c25b40eb8016 0x3e600584b881e7 0x84207dc00b164d 0x2c25e40fd8016) (w 0x41e005850e8203 0x110a086c00b063d 0x2c11941118016 0x45e00583ee8227)))) (q (q (q (w 0x85208cc00b0709 0x2c1cc411b8016 0x47e00584e8823b 0x5c2090c00b09b5) (w 0x2c05a41238016 0x18e0058062816b 0xd62094c00b0ad9 0x2c065412b8016)) (q (w 0x4be005814e8197 0x7ba099c00b0395 0x2c01141378016 0x16600580588047) (w 0x6d209cc00b08c1 0x2c0d8413b8016 0x31e00580c6827b 0x4a061c00b0185))) (q (q (w 0x2c13740138016 0x2e005804a827f 0x21fa025c2c111c5 0xe20a1c8e30582) (w 0xb1c0d14145825e 0x52e05482068293 0x22ca0a6c3dd11cd 0x106400440e181c2)) (q (w 0x114401d40098132 0x21cc16080828133 0xafc21740838132 0xb2041c0830133) (w 0xb6052807d0276 0x53e25f892d0d85 0x4bc0bc82d10691 0x25d450e8ad482af)))))) (q (q (q (q (q (w 0x128c1968a610a16 0x6dc0e881570f56 0x47400a80a9040e 0x45c01c80f30272) (w 0x4bc086813d0276 0x29401180670082 0x4f40f541618002 0x11c4073416b8342)) (q (w 0x19cc33284970c52 0x1da43e3890f0e3a 0x13343118b530ebe 0x1eac251832d02ba) (w 0x5843d4813f0bf6 0x57600083350046 0x2604104824b0ba5 0xb44207840d0712))) (q (q (w 0x47c1a487c70646 0x1df43c5817f0376 0x8c3e183570d86 0x1c743af890f016e) (w 0x4fc2fd86230ed2 0x270a0b8c001066a 0xb420bac0b7037a 0x3b60768175027a)) (q (w 0x540bbc13b00b9 0x1f0208cc1170232 0x5c4050849500f2 0x3b426687c70c46) (w 0x47405b811902ba 0x17ec21387c306ae 0x5843d48335027e 0x8d2050c0010046)))) (q (q (q (w 0xe6c3e085690932 0x5fc0dd82650c82 0x23ec4be890f0232 0xbb418082f50f16) (w 0x264437d87610ebe 0x21c3d584cd0c46 0x1ea4050862b08fa 0x4fc3e185fb02c2)) (q (w 0x4011833506ae 0x19fc0de81568143 0x82007c00f027a 0x1f40bb4021827a) (w 0xb1c050407d802a 0x4bc00740a18106 0x19c0a2400f8082 0x45c03e4145814a))) (q (q (w 0x28416387bc80fb 0x28616280830046 0x28605082c7002d 0x33c0a0813b0335) (w 0x45423880670082 0x37419687930d4e 0x8c3e4815f0946 0x2012033c001025e)) (q (w 0x239c4608067001e 0x15a447f86c8801f 0xaac1b140cf8bfe 0xd24236817f0a0e) (w 0xca4195856b0d66 0x1a9c48087210646 0x18ac46e889f0ab6 0x1f240b488cb0bfe))))) (q (q (q (q (w 0x401a847d0046 0x1e9416f8a8081bb 0x235208ac4010822 0x125424c8079046a) (w 0x33c46e889f01ba 0x8c3e4816908fa 0x33e00088cb0c56 0x75424a8b7f0a05)) (q (w 0x144446a838b00f2 0x25f448780cf0a16 0x2ec38a830105ea 0x45c03e8115080e) (w 0x5a446585ff0c56 0x109c23e80230f92 0x3d40aa40cf8002 0x1e940bf808b0136))) (q (q (w 0xcc42008411092a 0x25c02380bb13aa 0x17fc31580cf05da 0x5a402481bd1196) (w 0x1fa423e80230f92 0x447388c1001e 0x274402400f91c6 0x1c74550404780ce)) (q (w 0x4ac38087a50ef2 0x11c3f4804908fa 0x232c007859f0cfe 0x239c31580230f92) (w 0x22cc16180011182 0x20c01180a10f92 0x222023c10d001f 0x2c424684830832)))) (q (q (q (w 0x18d400280088093 0xd1407386590492 0x2e8c00180650092 0x6f405b80a300fa) (w 0x64407681750ce6 0x1601180ed023e 0x30433289810431 0x1424393890f098a)) (q (w 0x1c5430e838b03aa 0x160c2c588d50e2e 0x44123827d029e 0xcb459d840f0102) (w 0x2dc465889f00fa 0x8c3e487e902d2 0x2014251800511c6 0xc2004c0011182))) (q (q (w 0x109c21980b101e6 0x162c2c480068023 0xda42ae874d09aa 0x172c31881990cb6) (w 0x1c9c05186290b8a 0x12fc38d86e70e2e 0x2ac1b14007881e 0x142409c82ab0093)) (q (w 0x18741c5826503aa 0x7a433088d50b06 0x1acc48780070cca 0x12fc0a787210e2a) (w 0x5a446588dd113e 0x403e8011081e 0x2ae41cb810a800f 0x2bf4359897d01b2)))))))) (q (q (q (q (q (q (w 0xdac3a987470156 0x23cc2d3871106d2 0x171432d855d163a 0x131c20780a30c52) (w 0x112a032c0010b0a 0x178403a80310016 0x15740a8865b05b2 0x1e407b80b70146)) (q (w 0x25f41548a848017 0x2c2d382cb0e8e 0x23542c2806502de 0x125424c84a100f2) (w 0x2cec2078011000e 0x227c213807d0006 0x5a405b88cb11ba 0x447180230f92))) (q (q (w 0x22cc46080050012 0x11c3f48083001e 0x2843e482c30142 0x113c001c0830046) (w 0x21cc0848002800b 0x67c0904007800a 0x13dc06c8a228013 0xbd41b586b301e6)) (q (w 0x226439082ed0602 0x104402d84c10176 0x21c3fc812b0f3a 0x5bc3ed847d02d2) (w 0x19e400485e7028a 0x1c00b88b10a22 0x22b431080e1110a 0x24c2ff88a70c56)))) (q (q (q (w 0x400288a90006 0x1c9c54d80408017 0x169c23e87490fb6 0x16142af840f06b6) (w 0x229c2ff800b0a1a 0x1404980e11152 0x40018621000e 0xf4416187ba800f)) (q (w 0xc3108007000a 0x409288ca8007 0xeac35b8084800b 0x1c2c1f68237039a) (w 0x1444170828b0822 0x11ec0b185a306fa 0xd5c24e843908ea 0x1fa40b688dd098e))) (q (q (w 0x20140748881064a 0x201407482eb0006 0x4343f4816d000a 0xc00e8881064a) (w 0x289405f8118800f 0x1e9410f817b09e2 0x1c5425f81730802 0x5b419280070d42)) (q (w 0x43400e87e91102 0x4001849d0196 0xc08e801d0f92 0x1fa423e80cc800f) (w 0xc00d87988017 0x254121811a801f 0x5bc3b0832911f6 0x188c5308129025a))))) (q (q (q (q (w 0x127443d888109f6 0x131c27583570006 0x4600085ff0c56 0x50c0028007001e) (w 0x2a408840078132 0x98406180bf040e 0xf7c1c7400f839e 0x165412b850308a6)) (q (w 0x25fc19c822d03a6 0x104417680bf029e 0x87c02287a50232 0x5b419281cf001e) (w 0x743f4888111aa 0x1c24e8439021a 0x743e480010006 0x238a007c003023a))) (q (q (w 0xc08e800f003a 0x30c0a580e2801f 0x1fd200bc1cf04c2 0xe7c087829500ee) (w 0x5c0358045002a 0x4a200ac0010196 0x21e400a87d7073e 0x41ab82c110f6)) (q (w 0x1b40b987a4802b 0x1e1c38e800b002e 0x5444088d516ea 0xec0a18003093a) (w 0x1c002800f0bfe 0x2b40f640078132 0x1154376822b01a6 0x10043c5865703ae)))) (q (q (q (w 0x12ec25f817308e2 0x1f0407786a10e2a 0x179c22d8325005a 0x19ac07d85e10bca) (w 0x6424e819f014e 0x408680030122 0x2e003811d0d16 0xf8c50582bf01f5)) (q (w 0x1f02005c0070016 0x2dd422d87bf0036 0x400c8003093a 0x3e005800701ae) (w 0x23b415787650bad 0x1bbc3c38adb07f2 0x1c0c38389c70e4e 0x24d423483b9039a))) (q (q (w 0x17fc263851106fa 0xafc43b887b10f2 0xc24e800f01ca 0x2c31580070032) (w 0x2a0a003c00106ae 0xc003811d003a 0x220400e88828017 0xc00582d3001f)) (q (w 0x44015400b800e 0xf143da80cb014a 0x17ec31587690e3a 0x23ec08d847308e2) (w 0x298411c82290ec2 0x1494094849d025a 0xaf4440887b10ee 0x2c0018357000e)))))) (q (q (q (q (w 0x2e003833f0002 0x220a008c2bd000d 0x2c008887f01f6 0x15dc39983aa802b) (w 0x24d44e385cf034e 0x72439c86eb0e4a 0x131c24e883500be 0x163400bc37d0a26)) (q (w 0x17fc43d886f020a 0x21dc00c88790a26 0xc00a80110002 0x1f22003c00b000e) (w 0x48c473400b8406 0x5633980f88023 0x6e011843908bd 0x3c2015c003000e))) (q (q (w 0x2c441f882db0602 0x49c5af89030d4e 0x18ac24e816908fa 0x1bc0cf402d8bfe) (w 0x11c401481070f56 0x1c543be84bb0f16 0x5641a583230d42 0x5408f80630f52)) (q (w 0x354011849d016e 0x419a8679027e 0x213c0fb8020802b 0x163400b81bd033e) (w 0x4742ff81050b06 0x1c41ab8019002a 0xcd409f80d50a22 0x5634580010cf2)))) (q (q (w 0x2dc083843301e5 0x233400bc009033e 0xfb2010c0011192 0x131c288869b12aa) (w 0x3646b800d06fa 0xa6083843300b1 0x5a4095868f0d35 0x235c3f5800d06fa)) (w 0x67c2f381450052 0x8c33c8009037a 0xd8032 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,1835094),(2,16644571236),(3,123158188130401),(4,1121531563320287272),(5,1116976278793805848),(6,338961284361439823363663539325609292537878),(7,1116998269026361408),(8,138555109851260),(9,77380550699843933537828904),(10,9187347805014600638488),(11,1139547611097210920),(12,2040039),(13,136354475810903),(14,16979533911),(16,9187347811612677144616),(17,1581209),(18,134153036513444),(19,99136086640987940728283141),(21,136354475147361),(22,2535563674273743309080824750743574),(23,16980385985),(25,15385147557460805148701),(27,8276163990502839726534314276036674),(28,134153036513428),(29,136352327991320),(30,309514329740850460992097951766),(32,12953354397),(33,2150158273491347520844867620093956),(36,693321380898407379236773109782),(37,136355548889153),(38,8855473106453067915289),(39,136904633532440),(40,12101573076291801980935),(41,12953559213),(42,1117016410968490048),(43,9335016339795132284992),(46,12617810068),(48,206716307120229),(52,15033958496),(57,17614096554156082120506435504072343556),(58,106115355779112),(61,1008874494372872279),(62,12617564200),(63,1315075283132653572),(64,614090799462439521082373816352),(70,124826203070192829086752838),(71,4612194981816908365884),(75,12953559214),(76,16644571161),(79,4612194980716792700959),(82,245),(84,1532083),(89,1121458436132495384),(90,77681158625073230251171976),(91,16980123837),(92,3969690555134157295792213165938599909659099172),(94,134152365383828),(96,15235252388),(98,1117010361103941672),(99,103364361756712),(100,9445872512250809188540),(101,1253525),(104,8412706204990915739805),(109,1540287703248216083),(111,846825948167763167173962620953),(117,1139548161390117057),(126,16577429668),(127,124825649627337670324174870),(128,5460799262299486199900),(129,32039854985043497655459884),(134,2072733),(137,120960373522585),(139,1540243),(142,16912449560),(147,3579078225696647258134),(149,140750441668753),(151,12953559197),(152,37783101282029213336199197),(153,132506252222623),(155,567611759503734256304188192345529577177117),(158,11611185192),(159,125351036977176),(162,12953469085),(163,123615026459538941398024208),(164,15033376864),(166,138546787582048),(167,436900846270636064),(168,279807395833728110513388732462),(169,8191210140627843047566),(171,869291496649777309),(173,2292169797898192664482033036304392),(179,9002812832824961802301),(181,869289846979493928),(183,549496336056885295),(192,4612194981816908308559),(193,8117490733720444018833),(207,136905372803112),(209,15033171992),(221,106114751537192),(222,132504104607784),(231,132506789404712),(233,127005338427432),(234,127004801294376),(236,108202919607636519708975187),(238,1080992019110461481),(243,128104984256552),(253,5192920853160968408138134008954919),(254,1116971880479072337),(259,12483674284),(270,2292174755704676234238833057022001),(272,7464808182514804135206361469042733),(273,35063018219430295808540720),(279,15033172033),(286,20771337592410081520240228793716146205),(287,13577312602188096708653),(291,1585320400517324825),(309,7221384604042931439805398318759940),(314,12886147193),(318,4169401053807980822560),(330,563016480854827039),(342,4612208495364099522620),(357,36876406948852789460729918),(358,10367579136663049011280),(360,106115691282591),(366,37783433390982036237852701),(367,9150242665829321605160),(375,20771337599837721755952508793843449885),(391,9445746381770133438623),(393,131951596871792),(409,9445746381770133455005),(411,62129319952471),(427,67),(432,1612350795918622807),(433,693321380713831802080573177876),(434,287236245327364463160044789837),(438,108505261770026767316869197),(440,262472003526792244406432153644),(442,125358017388676),(458,1135037413527888044),(468,1139536064412590180),(469,15053020595190753755202),(476,1540284404713701401),(480,37783433336941040001228877),(502,272378244514564324466885181462),(504,29319919527919614054105110),(506,436896997912608790),(507,933444573017660715312148398109),(508,12101532542244747419653),(523,62129319977047),(532,1860047125552488470),(547,1842008532686258180),(561,107598678099293235598630948),(564,3837386691975114776598),(598,8892344059559652221088),(614,1026904286045216792),(620,107598678058756989990314020),(636,1751958533056086060),(641,1071984270166769830),(663,1540295400501207062),(683,4612194981816908103740),(690,15237519568273341603862),(707,9445602263833278521502),(712,36876406948852789460844624),(842,1720435536634175550),(857,3547417),(876,287236245327382478658266857508),(877,3449189),(883,3481969),(887,3481929),(888,3514697),(889,15385134060406556999730),(890,15532708012996233412658),(910,3514721),(915,3416421),(920,4612194981816908087334),(938,124826092403235885767188519),(946,262469585527588075255755751428),(973,13909394532861196697679),(998,869283245211238428),(1063,633901471333153050184327233708),(1142,210015110283326),(1147,3383639),(1148,210015110307871),(1149,3416445),(1159,3383679),(1164,1157562001754161216),(1169,9150310206077084893214),(1174,3137889),(1178,3800484194429417340950),(1179,107598678058756989319151652),(1185,210015110414398),(1187,210014908956737),(1200,210023566000190),(1214,3383655),(1216,210013231210558),(1218,37783101322570960462135344),(1223,1860038328989499414),(1237,3449161),(1251,3514711),(1260,12987016787982039916561),(1261,140754200477928),(1271,37783101313563761341874224),(1282,1720443784716410942),(1284,1860043276791570457),(1289,1139547611433074881),(1315,210015110225951),(1318,124523639573898044044517412),(1328,563016480854884414),(1329,1843241),(1332,1080981565830127687),(1339,12101573076290526912520),(1346,13208364209916567396390),(1348,16644571177),(1351,1612345298226176038),(1375,1711436585461653564),(1380,1711436585461653596),(1389,13134644787616005505101),(1431,309521886338974382107604000793),(1437,1117024664285020265),(1466,210015110283329),(1486,1116971880478351369),(1492,8486204919017993150497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693879 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x11c43c3896101d5 0xee415483f1138e 0x1f9c534893502d2 0x34472810d11a6) (w 0x6424e84390042 0x54161801501ca 0x860fd83ec801b 0x1c015800d0005)) (q (w 0x1f7c1be803c801b 0x24d2014c001118a 0xdf426385110042 0xb43f040218002) (w 0x5140148021119e 0x240de819f0bce 0x18f400c849d0cf2 0x2b6c1fc87648053))) (q (q (w 0xa0439386ef0de6 0x7340a287030e0e 0x24d43f383b908d2 0x17fc53484c70a22) (w 0x236446488d3005a 0xd5c072849d0872 0xa2016c0010c56 0x39400c802d0586)) (q (w 0xac0068357002a 0x872003c003000e 0x5442d784d306d2 0x251c4c085c50b96) (w 0x1c6c393890f0dce 0x53c2c587170e2a 0x1484040827d097e 0x23743f4816d081e)))) (q (q (q (w 0x474002801d021a 0xd5c003859f093a 0xafc001800f064a 0x2332006c003001e) (w 0x5600088cb0752 0x40c55f840f047d 0x11cc23c88fb0dce 0x21ec3b087670f36)) (q (w 0x18428f8a610202 0xd5c315849d0582 0xdd2014c55f0196 0x11c43d281130306) (w 0x2b244ec80c70be6 0x23ec38e82ed02ce 0x1e043c382ad0fd2 0x22045ba832505ba))) (q (q (w 0x142ff855f0052 0x294315849d0076 0x1c00180990002 0xa002ca89001a) (w 0x640278007082e 0x167c001804d000a 0x160028019000e 0x14bc013836b126d)) (q (w 0x23dc4d5826b0882 0x1c5c38a87190e4e 0x3942078b3b097e 0x5a446e859f093a) (w 0x400e810d0fd2 0x10e400580150022 0x1401180070006 0xcac01380b88017))))) (q (q (q (q (w 0x26ac13584410a5e 0x1c6439388f7131e 0x12fc0a787170e2a 0x49c285840f07ea) (w 0x3243f08ba91426 0x233c05b866f021a 0x39420b88d7118a 0x8c2cf849d06ae)) (q (w 0x2c00080b30032 0x2e00280070006 0x36001801b0009 0x400c84171189) (w 0xdc1068146802b 0x16444f7876f082a 0x23c286816f0aca 0x18ac24e87e30fc2))) (q (q (w 0x293200dc55f06ae 0x24b4123401d8aca 0x743ff840f11f2 0x4f4054807502ae) (w 0x6c0208145034a 0x542ff855f165e 0x39400c862b093a 0x2cc16183350166)) (q (w 0x1c001800b001a 0x1e1178005800a 0x1c43a82c3002d 0x230446181a3117e) (w 0x2e002800300f6 0xeac1fc80db088d 0xdb401a86f1138e 0x1f425484a50e72)))) (q (q (q (w 0x77419b836106fa 0x246405b80c913b6 0x1614286800710ea 0x22e4263800b0b3e) (w 0x1ec46188c10032 0x222400181a3116e 0x2e00080051176 0x2302006c00500d1)) (q (w 0x2a3a00ac0050292 0xdf44be80ff03f6 0x10da00bc0010a22 0xd9c05e85c3072a) (w 0xe941d180ab0802 0x5c35786eb0216 0x4ac3cf816500b6 0x51425587dd0ff6))) (q (q (w 0x67c2f285e70042 0x3941618009037a 0x2c31e80a50346 0xc1be88bf0cf2) (w 0x22dc00c88b90a22 0x40068015000a 0x3600281488013 0x2a14502843b0ea9)) (q (w 0x25f4487808d0852 0x131c00585ff0c56 0x6445c850d0b0a 0x2445b800d1182) (w 0xc00281a301ca 0x11dc11e40158002 0xd940d280410fba 0x2b2455f84630442)))))) (q (q (q (q (q (w 0x543b787250e8e 0x22240b7800710ea 0x157c2ff862b1176 0x131c00580030302) (w 0x6445c850d0b0a 0x1445b800d1182 0x4fa001c0010012 0x1616380010582)) (q (w 0xc00284571195 0x14c2c340058002 0x4bc2568332800f 0x260de867d0312) (w 0x312005c44d0005 0x298c00588b30582 0x2e00184570006 0x1332006c4590005))) (q (q (w 0x15c00840158002 0x342008c4390966 0x8c3fa40178be6 0x8c43d40198f56) (w 0x3401d401b8f86 0xc22b8335057e 0x4cc14a8018803b 0xc0068275002a)) (q (w 0x220401187c8802b 0x6400a80108033 0xbc0a640158006 0x3e2598011001e) (w 0xfe456d80430de5 0x1c9415281cd0066 0x24d423487030dd6 0x14441be80df1412)))) (q (q (q (w 0x17fc3158439098e 0x12ac07288dd000a 0x12401c40058016 0x81c3c480a90d66) (w 0x160c2ca8669012e 0x73c009884f031e 0x12ac196800511aa 0x6f43f48805000e)) (q (w 0x39433e80090266 0x18f431582c71102 0xc53180a5001e 0x2c00e801506ae) (w 0x1600184570002 0x5c0a240078096 0x26000812f0912 0x1c43f80230625))) (q (q (w 0xa002c00511c6 0x16002800788ae 0x7c27c86bb00fd 0x4163813e801f) (w 0xc16080108027 0x1a52008c6210016 0x5600580050b12 0x1ed43d487cd0011)) (q (w 0x6c00683f7148e 0x4400580030966 0x1d7c487800506ae 0x4c409a809e801b) (w 0x188a00bc00b000a 0x624004400d801a 0x17e4163800c8013 0xb04009851f0022))))) (q (q (q (q (w 0x115c02a400d800a 0x1b62008c00d0006 0x142c28223001e 0xf041778136801f) (w 0xc8c50282cb0f02 0x248c00782510692 0xbb400b82f50602 0x23741ab80030966)) (q (w 0x6042af85ff1102 0x14340b784c70016 0x4431580051196 0x3e000800d003a) (w 0xabc4be81d90de9 0x23c398876f0eea 0x131c0078abf0aae 0x2c00285850a1a))) (q (q (w 0x3446585ff0c56 0x3e000801d0022 0x104c1b185830599 0xb7c05585090f4a) (w 0x17406080fd007e 0x34002813d02d6 0x2e740ad401383aa 0x754002850306ee)) (q (w 0x198200dc00d0f4a 0x4dc48784d906e2 0xcac3a487470e4e 0x6c2c189850b52) (w 0x9405581a503ce 0x1e9405481650072 0xd2412881bb00ea 0x2374315801305a2)))) (q (q (q (w 0x157c2ff800b01ca 0x4002800d1196 0x45c49188050a42 0x5c17a830100fa) (w 0xd5c00284b305da 0x29446580190022 0x243f4800f11aa 0x34001801d1102)) (q (w 0x4c16840178002 0x1fa403e81170692 0x4e00680030012 0x1441b4836b00e5) (w 0x1e945ce8a7706c6 0x160c252824f0116 0x2c4a188ed002a 0x3446588dd000a))) (q (q (w 0xd8a00ac00103a6 0x93c135808b015e 0x237400285830cbe 0x4005800d1196) (w 0x22c0a982de8037 0x100420987a5016a 0x6c33085a7092a 0x74c198830f002a)) (q (w 0x18ac009809700a6 0x1fa400288cb0abe 0x400680030012 0x6ec0fe85ae8027) (w 0x232c2af801304a2 0x14840008005001a 0x1b9c5238923100a 0x23dc48789ab0db6))))))) (q (q (w 0x1dbc3ba87770d66 0x235400b8abf0ef6 0x12cc00487e9001e 0x441ab80050006) (w 0x2c00c80e51196 0x400e800d1102 0x18a63000e 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h36 h63 h64 h91 h106 h108
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693879 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3976,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),Z2011,(R u57 Z2953 57)⟩,⟨⟨(R Z297 u69 69),Z4076,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1235,(R Z2354 u42 42),(R Z3314 u127 127)⟩,⟨(R u28 Z571 28),Z1520,Z2642,Z3716⟩,⟨Z813,Z1782,Z2804,Z3882⟩⟩,⟨⟨⟨Z61,Z4000,Z61,Z61⟩,(R u85 Z1107 85),Z2064,Z3052⟩,⟨⟨Z406,Z4098,Z406,Z406⟩,Z1339,(R u63 Z2390 63),Z3341⟩,⟨Z650,Z1550,(R u36 Z2659 36),Z3764⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u36 Z1840 36) u44 44),Z2860,Z3913⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4020,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1159 85),(R (R Z2193 u44 44) u59 59),(R Z3179 u64 64)⟩,⟨⟨Z496,Z4138,Z496,Z496⟩,(R u28 (R u27 Z1401 27) 28),(R (R Z2461 u44 44) u64 64),Z3517⟩,⟨Z722,Z1646,Z2688,Z3821⟩,⟨Z930,(R u37 Z1906 37),Z2910,Z3933⟩⟩,⟨⟨⟨Z162,Z4042,Z162,Z162⟩,Z1213,(R u37 Z2278 37),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u27 Z520 27),Z4159,(R u27 Z520 27),(R u27 Z520 27)⟩,(R u85 Z1481 85),Z2586,Z3613⟩,⟨Z786,(R u101 (R u65 Z1698 65) 101),Z2765,Z3859⟩,⟨Z1016,(R u37 Z1960 37),(R u121 Z2935 121),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3981,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R u36 Z2022 36),(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨Z333,Z4085,Z333,Z333⟩,(R u121 Z1271 121),(R u106 Z2368 106),Z3319⟩,⟨(R u28 Z582 28),Z1530,Z2646,Z3722⟩,⟨Z819,Z1810,(R u63 Z2814 63),Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4004,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1111 85),(R u121 (R u106 Z2096 106) 121),Z3105⟩,⟨⟨Z455,Z4125,Z455,Z455⟩,(R u28 (R u27 Z1346 27) 28),(R u63 Z2399 63),Z3403⟩,⟨(R Z669 u69 69),(R u63 (R u27 Z1566 27) 63),(R u36 Z2664 36),Z3778⟩,⟨Z900,(R u37 Z1873 37),(R Z2881 u64 64),Z3918⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4026,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1169 85),(R u108 Z2201 108),(R Z3184 u64 64)⟩,⟨⟨(R u106 Z500 106),Z4144,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u28 Z1406 28),Z2511,Z3524⟩,⟨Z749,(R Z1653 u92 92),(R Z2699 u100 100),Z3827⟩,⟨(R u27 Z945 27),(R u37 Z1911 37),(R u57 Z2917 57),Z3937⟩⟩,⟨⟨⟨Z179,Z4046,Z179,Z179⟩,Z1217,(R u101 Z2304 101),(R u63 (R Z3237 u59 59) 63)⟩,⟨(R u27 Z531 27),(R u85 Z1493 85),Z2592,Z3635⟩,⟨Z790,(R u36 Z1724 36),Z2770,Z3863⟩,⟨Z1031,(R u37 Z1971 37),(R u121 Z2939 121),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3987,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1081 21),(R u36 Z2029 36),(R u121 Z2979 121)⟩,⟨⟨(R Z349 u69 69),Z4089,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u28 Z1304 28),(R u106 Z2374 106),Z3327⟩,⟨(R u108 Z609 108),Z1538,(R u36 Z2650 36),Z3746⟩,⟨Z825,(R Z1814 u100 100),Z2829,Z3899⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4009,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),(R u108 (R u106 Z2154 106) 108),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z476,Z4129,Z476,Z476⟩,(R u27 Z1358 27),(R Z2429 u127 127),Z3436⟩,⟨Z681,Z1587,Z2674,Z3784⟩,⟨Z920,(R u101 Z1891 101),Z2887,Z3922⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4030,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1182,(R u108 (R u106 Z2253 106) 108),Z3204⟩,⟨⟨(R u106 Z504 106),Z4149,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u28 Z1410 28),Z2560,Z3546⟩,⟨Z773,(R Z1657 u92 92),(R u37 (R u21 Z2719 21) 37),Z3831⟩,⟨Z968,(R u101 Z1934 101),(R u57 Z2926 57),Z3942⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4066,(R Z191 u100 100),(R Z191 u100 100)⟩,Z1222,Z2329,Z3304⟩,⟨Z545,Z1506,(R Z2616 u59 59),Z3658⟩,⟨Z796,(R u106 Z1756 106),Z2790,Z3874⟩,⟨(R Z1040 u92 92),(R u101 Z1986 101),(R u121 Z2943 121),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3992,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1102,Z2047,(R u121 Z3027 121)⟩,⟨⟨Z402,Z4094,Z402,Z402⟩,(R Z1335 u92 92),(R u63 Z2385 63),Z3331⟩,⟨(R Z642 u5 5),Z1542,(R u36 Z2655 36),Z3760⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1824 36),Z2851,Z3904⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4013,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1144 21),Z2170,(R u121 Z3150 121)⟩,⟨⟨(R u106 Z489 106),Z4134,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u28 (R u27 Z1397 27) 28),(R Z2457 u44 44),Z3475⟩,⟨Z718,(R Z1630 u64 64),Z2680,Z3791⟩,⟨Z925,(R u101 Z1896 101),Z2906,Z3927⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4036,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1197,(R u108 (R u106 Z2262 106) 108),Z3208⟩,⟨⟨(R u27 Z515 27),Z4154,(R u27 Z515 27),(R u27 Z515 27)⟩,Z1447,Z2567,Z3577⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2745 85) 101),Z3837⟩,⟨(R Z983 u91 91),(R u101 Z1939 101),(R u121 Z2930 121),Z3948⟩⟩,⟨⟨⟨Z284,Z4072,Z284,Z284⟩,Z1226,Z2343,Z3308⟩,⟨(R Z562 u91 91),Z1516,Z2626,Z3666⟩,⟨Z806,(R u36 Z1770 36),Z2796,Z3878⟩,⟨(R u85 Z1061 85),(R u101 Z1996 101),(R u57 Z2947 57),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3977,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),(R u36 Z2016 36),(R u57 Z2955 57)⟩,⟨⟨(R Z298 u69 69),Z4077,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 (R u27 Z1239 27) 57),(R u106 Z2361 106),(R Z3315 u127 127)⟩,⟨(R u28 Z573 28),Z1521,Z2643,Z3718⟩,⟨Z814,Z1785,Z2806,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4001,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1108 85),(R u57 Z2076 57),(R (R (R Z3073 u44 44) u59 59) u64 64)⟩,⟨⟨Z429,Z4099,Z429,Z429⟩,(R Z1340 u92 92),(R u63 Z2392 63),Z3352⟩,⟨Z656,Z1553,(R u36 Z2661 36),Z3773⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u36 Z1842 36) u44 44),Z2862,Z3914⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4021,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),(R (R Z2194 u44 44) u59 59),(R Z3180 u64 64)⟩,⟨⟨Z497,Z4139,Z497,Z497⟩,(R u28 (R u27 Z1402 27) 28),(R u108 Z2474 108),Z3519⟩,⟨Z723,Z1647,Z2691,Z3823⟩,⟨Z932,(R u37 Z1907 37),Z2911,Z3934⟩⟩,⟨⟨⟨Z172,Z4043,Z172,Z172⟩,Z1214,(R u37 Z2281 37),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨Z521,Z4162,Z521,Z521⟩,(R u85 Z1482 85),Z2588,Z3618⟩,⟨Z787,(R u101 (R u65 Z1703 65) 101),Z2766,Z3860⟩,⟨Z1018,(R u37 Z1961 37),(R u121 Z2936 121),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3982,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1077 21),(R u36 Z2023 36),(R u121 Z2976 121)⟩,⟨⟨Z334,Z4086,Z334,Z334⟩,(R u121 Z1280 121),Z2369,Z3321⟩,⟨(R Z587 u44 44),Z1532,Z2647,Z3724⟩,⟨Z820,Z1811,(R u63 Z2815 63),Z3895⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4006,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1112 85),(R u121 (R u106 Z2100 106) 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z459,Z4126,Z459,Z459⟩,(R u28 (R u27 Z1347 27) 28),(R u63 Z2401 63),Z3412⟩,⟨(R Z670 u69 69),(R u63 (R u27 Z1571 27) 63),Z2665,Z3780⟩,⟨Z901,(R u37 (R Z1888 u5 5) 37),(R Z2883 u64 64),Z3919⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4027,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),Z2222,Z3193⟩,⟨⟨(R u106 Z501 106),Z4145,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u28 Z1407 28),(R u121 Z2516 121),Z3525⟩,⟨Z762,(R Z1654 u92 92),Z2700,Z3828⟩,⟨(R u27 Z954 27),(R u37 Z1913 37),(R u57 Z2923 57),Z3938⟩⟩,⟨⟨⟨Z181,Z4047,Z181,Z181⟩,Z1218,(R u101 Z2310 101),Z3301⟩,⟨(R u27 Z532 27),Z1496,Z2594,Z3652⟩,⟨Z792,(R u36 Z1728 36),Z2771,Z3866⟩,⟨(R Z1036 u92 92),(R u37 Z1974 37),(R u121 Z2940 121),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3988,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1083 21),(R u36 Z2030 36),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z370,Z4090,Z370,Z370⟩,Z1313,Z2379,Z3328⟩,⟨(R Z612 u92 92),Z1539,Z2651,Z3756⟩,⟨Z830,(R u36 Z1819 36),Z2838,Z3900⟩⟩,⟨⟨⟨Z87,Z4010,Z87,Z87⟩,(R u21 Z1133 21),(R u108 (R u106 Z2156 106) 108),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z481 u42 42),Z4130,(R Z481 u42 42),(R Z481 u42 42)⟩,(R (R u27 Z1367 27) u59 59),Z2435,Z3439⟩,⟨Z684,(R (R Z1605 u91 91) u127 127),Z2675,Z3786⟩,⟨Z922,(R u101 Z1892 101),Z2890,Z3923⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4031,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1191,(R u108 Z2255 108),Z3205⟩,⟨⟨(R u106 Z505 106),Z4150,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u28 Z1411 28),Z2562,Z3551⟩,⟨Z774,(R Z1658 u92 92),(R u37 (R u21 Z2720 21) 37),Z3832⟩,⟨Z969,(R u101 Z1935 101),(R u57 Z2927 57),Z3943⟩⟩,⟨⟨⟨Z258,Z4069,Z258,Z258⟩,Z1223,Z2332,Z3305⟩,⟨Z547,Z1507,(R Z2618 u59 59),Z3661⟩,⟨Z797,(R u106 Z1758 106),Z2792,Z3875⟩,⟨(R Z1041 u92 92),(R u101 Z1987 101),(R u121 Z2944 121),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3997,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1103 85),Z2053,(R u121 Z3028 121)⟩,⟨⟨Z403,Z4095,Z403,Z403⟩,(R Z1336 u92 92),Z2387,Z3333⟩,⟨Z645,Z1543,Z2656,Z3761⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1828 36),(R Z2856 u127 127),Z3905⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4014,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),Z2181,(R Z3155 u127 127)⟩,⟨⟨Z491,Z4135,Z491,Z491⟩,(R u28 (R u27 Z1398 27) 28),(R (R Z2458 u44 44) u64 64),Z3488⟩,⟨Z719,Z1634,Z2682,Z3810⟩,⟨Z926,(R u101 Z1898 101),Z2907,Z3930⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4037,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1198,(R u108 (R u106 Z2265 106) 108),Z3209⟩,⟨⟨Z516,Z4155,Z516,Z516⟩,(R u21 Z1449 21),Z2577,Z3579⟩,⟨Z779,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2746 85) 101),Z3840⟩,⟨(R Z988 u91 91),(R u101 Z1940 101),(R u121 Z2931 121),Z3951⟩⟩,⟨⟨⟨Z287,Z4073,Z287,Z287⟩,Z1227,Z2344,Z3309⟩,⟨(R Z564 u91 91),Z1517,Z2630,Z3668⟩,⟨Z808,(R u36 Z1771 36),Z2797,Z3879⟩,⟨(R u85 Z1062 85),(R u101 Z1997 101),(R u57 Z2948 57),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3978,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1073 85),(R u36 Z2017 36),(R u121 Z2973 121)⟩,⟨⟨(R Z323 u5 5),Z4083,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u57 Z1245 57),(R u106 Z2362 106),Z3317⟩,⟨(R u28 Z577 28),Z1527,Z2644,Z3719⟩,⟨Z815,Z1808,(R u63 Z2811 63),Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4002,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),(R u57 Z2080 57),(R u108 Z3095 108)⟩,⟨⟨(R u65 Z443 65),Z4100,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u28 (R u27 Z1343 27) 28),(R u63 Z2394 63),Z3372⟩,⟨Z657,(R u63 (R u27 Z1560 27) 63),Z2662,Z3775⟩,⟨Z883,(R (R u36 Z1843 36) u44 44),Z2863,Z3915⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1167 85),(R (R Z2195 u44 44) u59 59),(R Z3181 u64 64)⟩,⟨⟨(R u106 Z498 106),Z4141,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u28 (R u27 Z1403 27) 28),Z2488,Z3521⟩,⟨Z724,Z1648,(R Z2694 u100 100),Z3825⟩,⟨Z934,(R u37 Z1908 37),(R u57 Z2915 57),Z3935⟩⟩,⟨⟨⟨Z173,Z4044,Z173,Z173⟩,Z1215,(R u37 Z2285 37),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R u27 Z522 27),Z4163,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u85 Z1487 85),Z2589,Z3620⟩,⟨Z788,(R u101 (R u65 Z1704 65) 101),Z2767,Z3861⟩,⟨Z1022,(R u37 Z1969 37),(R u121 Z2937 121),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3983,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1078 21),Z2025,(R u121 Z2977 121)⟩,⟨⟨Z335,Z4087,Z335,Z335⟩,Z1288,(R u106 Z2372 106),Z3322⟩,⟨(R u108 Z598 108),Z1533,Z2648,Z3735⟩,⟨Z822,(R Z1812 u100 100),(R u63 Z2823 63),Z3896⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4007,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R u121 Z2102 121),(R u57 Z3111 57)⟩,⟨⟨Z460,Z4127,Z460,Z460⟩,(R u28 (R u27 Z1349 27) 28),Z2417,Z3420⟩,⟨Z674,(R u63 (R u27 Z1572 27) 63),(R u36 Z2666 36),Z3782⟩,⟨Z903,(R u101 Z1889 101),(R Z2884 u64 64),Z3920⟩⟩,⟨⟨⟨Z139,Z4028,Z139,Z139⟩,(R u85 Z1171 85),(R u108 (R u106 Z2250 106) 108),Z3199⟩,⟨⟨Z502,Z4146,Z502,Z502⟩,(R u28 Z1408 28),Z2537,Z3531⟩,⟨Z771,(R Z1655 u92 92),(R u37 (R u21 Z2710 21) 37),Z3829⟩,⟨(R u27 Z956 27),(R u101 Z1932 101),(R u57 Z2924 57),Z3940⟩⟩,⟨⟨⟨Z184,Z4048,Z184,Z184⟩,Z1219,(R u101 Z2311 101),Z3302⟩,⟨Z539,Z1500,Z2595,Z3654⟩,⟨Z793,(R Z1737 u42 42),Z2773,Z3868⟩,⟨(R Z1037 u92 92),Z1983,(R u121 Z2941 121),Z3961⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3990,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1085 21),Z2031,(R u121 Z2981 121)⟩,⟨⟨Z385,Z4092,Z385,Z385⟩,Z1319,Z2382,Z3329⟩,⟨Z618,Z1540,Z2652,Z3758⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1821 36),Z2839,Z3901⟩⟩,⟨⟨⟨Z88,Z4011,Z88,Z88⟩,(R u21 Z1140 21),(R u108 (R u106 Z2158 106) 108),(R u121 Z3137 121)⟩,⟨⟨(R Z482 u42 42),Z4131,(R Z482 u42 42),(R Z482 u42 42)⟩,(R u28 (R u27 Z1395 27) 28),Z2439,Z3446⟩,⟨Z687,Z1606,Z2677,Z3787⟩,⟨Z923,(R u101 Z1894 101),Z2897,Z3925⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4032,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1192,(R u108 Z2259 108),Z3206⟩,⟨⟨Z506,Z4151,Z506,Z506⟩,(R u28 Z1413 28),Z2563,Z3563⟩,⟨Z775,Z1659,(R u101 (R u85 Z2736 85) 101),Z3833⟩,⟨Z972,(R u101 Z1937 101),(R u57 Z2928 57),Z3944⟩⟩,⟨⟨⟨Z259,Z4070,Z259,Z259⟩,Z1224,Z2333,Z3306⟩,⟨Z551,Z1510,(R Z2619 u59 59),Z3663⟩,⟨Z798,(R Z1761 u100 100),Z2793,Z3876⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),(R u121 Z2945 121),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3998,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1104 85),(R Z2058 u100 100),(R u121 Z3039 121)⟩,⟨⟨Z404,Z4096,Z404,Z404⟩,(R Z1337 u92 92),(R u63 Z2388 63),Z3337⟩,⟨Z647,Z1544,(R u36 Z2657 36),Z3762⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1831 36),(R Z2858 u127 127),Z3908⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4017,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1157 85),Z2185,Z3158⟩,⟨⟨(R u106 Z492 106),Z4136,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u28 (R u27 Z1399 27) 28),(R Z2459 u64 64),Z3491⟩,⟨Z720,Z1635,Z2684,Z3817⟩,⟨Z927,(R u101 Z1901 101),Z2908,Z3931⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4040,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1201,(R u108 Z2268 108),Z3210⟩,⟨⟨(R u27 Z518 27),Z4156,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u85 Z1475 85),Z2580,Z3598⟩,⟨Z781,(R u37 (R u1 Z1678 1) 37),Z2753,Z3854⟩,⟨Z989,(R u101 Z1941 101),(R u121 Z2932 121),Z3952⟩⟩,⟨⟨⟨Z288,Z4074,Z288,Z288⟩,Z1228,Z2345,Z3310⟩,⟨Z565,Z1518,Z2636,Z3670⟩,⟨Z809,(R u36 Z1773 36),Z2802,Z3880⟩,⟨(R u85 Z1065 85),(R u101 Z1998 101),(R u57 Z2950 57),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3979,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2019,(R u121 Z2974 121)⟩,⟨⟨Z331,Z4084,Z331,Z331⟩,(R u121 Z1268 121),(R u106 Z2367 106),Z3318⟩,⟨(R u28 Z579 28),Z1529,Z2645,Z3721⟩,⟨Z817,Z1809,Z2812,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4003,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1110 85),(R u121 (R u106 Z2093 106) 121),(R Z3100 u92 92)⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u28 (R u27 Z1344 27) 28),Z2395,Z3390⟩,⟨(R Z668 u69 69),(R u63 Z1563 63),(R u36 Z2663 36),Z3776⟩,⟨Z899,(R (R u36 Z1844 36) u44 44),(R Z2880 u64 64),Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4025,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1168 85),(R Z2196 u59 59),(R Z3182 u64 64)⟩,⟨⟨Z499,Z4143,Z499,Z499⟩,(R u28 (R u27 Z1404 27) 28),(R u57 Z2490 57),Z3522⟩,⟨Z747,Z1652,(R Z2696 u100 100),Z3826⟩,⟨Z936,(R u37 Z1910 37),(R u57 Z2916 57),Z3936⟩⟩,⟨⟨⟨Z175,Z4045,Z175,Z175⟩,Z1216,Z2299,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u27 Z528 27),Z4165,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u85 Z1488 85),Z2591,Z3632⟩,⟨Z789,Z1712,Z2768,Z3862⟩,⟨Z1028,(R u37 Z1970 37),(R u121 Z2938 121),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3984,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),(R u36 Z2028 36),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z344,Z4088,Z344,Z344⟩,(R u28 Z1302 28),(R u106 Z2373 106),Z3325⟩,⟨(R u108 Z600 108),Z1537,Z2649,Z3737⟩,⟨Z823,(R Z1813 u100 100),(R u63 Z2824 63),Z3898⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4008,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),(R u108 (R u106 Z2145 106) 108),(R u57 Z3112 57)⟩,⟨⟨Z470,Z4128,Z470,Z470⟩,(R u27 Z1352 27),Z2426,Z3432⟩,⟨Z675,Z1582,(R u36 Z2667 36),Z3783⟩,⟨Z904,(R u101 Z1890 101),(R Z2885 u64 64),Z3921⟩⟩,⟨⟨⟨Z141,Z4029,Z141,Z141⟩,Z1180,(R u108 (R u106 Z2252 106) 108),Z3200⟩,⟨⟨(R u106 Z503 106),Z4148,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u28 Z1409 28),Z2541,Z3545⟩,⟨Z772,Z1656,(R u37 (R u21 Z2716 21) 37),Z3830⟩,⟨Z959,(R u101 Z1933 101),(R u57 Z2925 57),Z3941⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4065,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1221,(R u101 Z2317 101),Z3303⟩,⟨Z543,Z1503,(R Z2615 u59 59),Z3656⟩,⟨Z795,(R u106 Z1755 106),Z2776,Z3873⟩,⟨(R Z1039 u92 92),(R u101 Z1985 101),(R u121 Z2942 121),Z3962⟩⟩⟩,⟨⟨⟨⟨Z35,Z3991,Z35,Z35⟩,(R u21 Z1086 21),Z2045,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z400,Z4093,Z400,Z400⟩,Z1331,Z2383,Z3330⟩,⟨Z622,Z1541,(R u36 Z2653 36),Z3759⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1822 36),Z2842,Z3903⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4012,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1142 21),(R u106 Z2168 106),(R u121 Z3138 121)⟩,⟨⟨Z488,Z4133,Z488,Z488⟩,(R u28 (R u27 Z1396 27) 28),(R (R Z2456 u44 44) u64 64),Z3467⟩,⟨Z717,Z1608,Z2678,Z3789⟩,⟨Z924,(R u101 Z1895 101),Z2902,Z3926⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4035,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1196,(R u108 (R u106 Z2261 106) 108),Z3207⟩,⟨⟨Z512,Z4152,Z512,Z512⟩,(R u28 Z1414 28),Z2565,Z3570⟩,⟨Z776,(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2742 85) 101),Z3835⟩,⟨Z981,(R u101 Z1938 101),(R (R u57 Z2929 57) u59 59),Z3946⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4071,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1225,Z2339,Z3307⟩,⟨Z556,Z1513,Z2621,Z3665⟩,⟨Z805,Z1765,Z2794,Z3877⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),Z2946,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3999,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),(R Z2059 u100 100),(R (R Z3050 u91 91) u127 127)⟩,⟨⟨Z405,Z4097,Z405,Z405⟩,(R Z1338 u92 92),Z2389,Z3339⟩,⟨Z648,Z1545,Z2658,Z3763⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u36 Z1839 36) u44 44),Z2859,Z3909⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4019,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1158 85),(R (R Z2191 u44 44) u59 59),Z3178⟩,⟨⟨(R u106 Z495 106),Z4137,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u28 (R u27 Z1400 27) 28),(R (R Z2460 u44 44) u64 64),Z3505⟩,⟨Z721,Z1641,Z2686,Z3820⟩,⟨Z929,(R u101 (R Z1904 u69 69) 101),Z2909,Z3932⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4041,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1203,(R u108 (R Z2274 u100 100) 108),(R u63 Z3231 63)⟩,⟨⟨Z519,Z4157,Z519,Z519⟩,(R u85 Z1478 85),Z2583,Z3604⟩,⟨Z784,(R u101 (R u65 Z1692 65) 101),Z2764,Z3858⟩,⟨(R u28 Z1006 28),Z1958,(R u121 Z2934 121),Z3953⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4075,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1231,Z2349,(R Z3311 u127 127)⟩,⟨(R u28 Z568 28),Z1519,Z2641,Z3680⟩,⟨Z811,(R u36 Z1774 36),Z2803,Z3881⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),(R u57 Z2951 57),Z3974⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
