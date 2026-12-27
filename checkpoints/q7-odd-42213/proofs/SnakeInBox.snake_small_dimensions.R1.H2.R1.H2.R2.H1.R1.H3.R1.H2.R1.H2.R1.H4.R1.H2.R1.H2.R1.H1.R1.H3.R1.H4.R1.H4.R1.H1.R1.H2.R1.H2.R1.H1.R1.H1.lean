import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2753376 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16980549861) (lf 57349) (lf 57349)) (lf 56628003282983) (lf 35738356211743) (lf 68725987057749)) (node (node (lf 42333143965709) (lf 140204578824383) (lf 42333143965709) (lf 42333143965709)) (lf 12684992677) (lf 55531042086981) (lf 53332690051105)) (node (node (lf 810733704834072708) (lf 3244363) (lf 810733704834072708) (lf 810733704834072708)) (lf 1466419) (lf 7315529805) (lf 7584161833)) (node (node (lf 88521357615255) (lf 125355600674856) (lf 88521357615255) (lf 88521357615255)) (lf 106115288703145) (lf 8855446076609906966672) (lf 1144046262788341966))) (node (node (node (lf 2508919334607006007301) (lf 7986667575) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 127005875364007) (lf 106115691405471) (lf 123709890928797)) (node (node (lf 96217938927759) (lf 141304224555201) (lf 96217938927759) (lf 96217938927759)) (lf 11879702695) (lf 1630279) (lf 15504023779)) (node (node (lf 100615985488007) (lf 3285391) (lf 100615985488007) (lf 100615985488007)) (lf 2213861519564692815892) (lf 1695823) (lf 1941613)) (node (node (lf 35736342749213) (lf 125356540198966) (lf 35736342749213) (lf 35736342749213)) (lf 12550824091) (lf 6241820693) (lf 141303419363537))) (node (node (node (lf 4764852231) (lf 2072701) (lf 4764852231) (lf 4764852231)) (lf 101716168335525) (lf 9371810785588751483038) (lf 69825498701855)) (node (node (lf 7674638256168252850316) (lf 3293455) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446959) (lf 118211393151111) (lf 1892455)) (node (node (lf 120409073885339) (lf 1753174) (lf 120409073885339) (lf 120409073885339)) (lf 9002857885867424645268) (lf 14966972559) (lf 139104396091565)) (node (node (lf 123705863938193) (lf 125357748158536) (lf 123705863938193) (lf 123705863938193)) (lf 33538661785629) (lf 122609976533143) (lf 958515))) (node (node (node (lf 22541129293831) (lf 9445872513900345131228) (lf 22541129293831) (lf 22541129293831)) (lf 1433773) (lf 106115691323553) (lf 140202833862863)) (node (node (lf 14161240211) (lf 3326251) (lf 14161240211) (lf 14161240211)) (lf 132503030849681) (lf 114912455598217) (lf 62129454243941)) (node (node (lf 121508719730843) (lf 126454307012636) (lf 121508719730843) (lf 121508719730843)) (lf 855785096552431766) (lf 132505178595529) (lf 69826572574767)) (node (node (lf 99517413531813) (lf 126458870415456) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472861) (lf 14967087323) (lf 2056403)))) (node (node (node (node (lf 1204357) (lf 16443547829) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 69823350956063) (lf 68725718556749)) (node (node (lf 112710479126669) (lf 1153061709118554302) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 125907840344261) (lf 141302345490593)) (node (node (lf 1237015) (lf 3342673) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 7315628109) (lf 128108608659625)) (node (node (lf 122606352326807) (lf 139649252048936) (lf 122606352326807) (lf 122606352326807)) (lf 105565532881064) (lf 5839151123) (lf 1974385))) (node (node (node (lf 13221568645) (lf 8523849851) (lf 13221568645) (lf 13221568645)) (lf 1035923583082487942) (lf 140200686117047) (lf 139103053717709)) (node (node (lf 783713206245908614) (lf 1157564758318907584) (lf 783713206245908614) (lf 783713206245908614)) (lf 12819226791) (lf 56630687948871) (lf 59930162274341)) (node (node (lf 819742003734659206) (lf 3187075) (lf 819742003734659206) (lf 819742003734659206)) (lf 4279914871868140847124) (lf 6375989319) (lf 68727060930637)) (node (node (lf 53330676293663) (lf 139650191573046) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026805) (lf 121510330671253) (lf 141303419347153))) (node (node (node (lf 9597689991) (lf 563017031416119388) (lf 9597689991) (lf 9597689991)) (lf 128105521160359) (lf 35738356260897) (lf 69825364418639)) (node (node (lf 1543675923) (lf 3293473) (lf 1543675923) (lf 1543675923)) (lf 62126769446957) (lf 1035941177416278150) (lf 4353927054535982596134)) (node (node (lf 981886983952629915) (lf 1966192) (lf 981886983952629915) (lf 981886983952629915)) (lf 4353710855362368127014) (lf 62127843434569) (lf 130307497500845)) (node (node (lf 1008894837821505680) (lf 117661971955796) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 95509714816837451367415836) (lf 122060220711062) (lf 1007715))) (node (node (node (lf 9740205138888510980100) (lf 9335178535360133824700) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1417261) (lf 106115557105825) (lf 122610245099679)) (node (node (lf 46732801122323) (lf 3277117) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766673) (lf 1044945627757707400) (lf 7584161895)) (node (node (lf 6936696433977169445004) (lf 100066161770526) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 31339772813353) (lf 132505178595473) (lf 13503584177088541343790)) (node (node (lf 125906229469349) (lf 126459138850916) (lf 125906229469349) (lf 125906229469349)) (lf 139100905906333) (lf 14967070931) (lf 1728691)))) (node (node (node (node (lf 1409359877) (lf 974951) (lf 1409359877) (lf 1409359877)) (lf 10847144912193109417990) (lf 34638307647519) (lf 123709890978005)) (node (node (lf 918820095555379332) (lf 141304359002353) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228259887) (lf 125907571875973) (lf 1153045214564942032)) (node (node (lf 30238650327047) (lf 3293533) (lf 30238650327047) (lf 30238650327047)) (lf 12148170899) (lf 15906513101) (lf 132506789388489)) (node (node (lf 122606218043535) (lf 123157382692916) (lf 122606218043535) (lf 122606218043535)) (lf 8254906427) (lf 14295916691) (lf 508967238281003088))) (node (node (node (lf 11074183301) (lf 8523833403) (lf 11074183301) (lf 11074183301)) (lf 26940786663461) (lf 105015911309471) (lf 8265136760400524181660)) (node (node (lf 927837191354310790) (lf 3195139) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040583343) (lf 12027736546106405347334) (lf 4280131071041755185188)) (node (node (lf 1269787) (lf 1277980) (lf 1269787) (lf 1269787)) (lf 103916265447573) (lf 14027448519) (lf 68726792233005)) (node (node (lf 10625756950164884652048) (lf 123158187999296) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 68723570860085) (lf 1098995421161226388) (lf 141303419117745))) (node (node (node (lf 10134610055) (lf 4612235521360850026556) (lf 10134610055) (lf 10134610055)) (lf 6789194545579406164104) (lf 292768064398032928) (lf 105784551419033653416149022)) (node (node (lf 10134659219) (lf 3211559) (lf 10134659219) (lf 10134659219)) (lf 62126769446929) (lf 5436416009) (lf 128108608413863)) (node (node (lf 51129505521691) (lf 92369446043676) (lf 51129505521691) (lf 51129505521691)) (lf 105015777091751) (lf 44535388905489) (lf 1080994217999302828)) (node (node (lf 55528357437477) (lf 139652204838996) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665309) (lf 712777) (lf 811059))) (node (node (node (lf 92918464454789) (lf 69826438225983) (lf 92918464454789) (lf 92918464454789)) (lf 4094009381) (lf 9445602264933595545760) (lf 140202699579551)) (node (node (lf 10182981046450943836164) (lf 3178821) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 132504104607913) (lf 181425459019852) (lf 7047274537)) (node (node (lf 8117414155484147122316) (lf 123155906297886) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 3825655849) (lf 132506252353741) (lf 132507192058031)) (node (node (lf 125905692565637) (lf 131956831289446) (lf 125905692565637) (lf 125905692565637)) (lf 9298023808194401632412) (lf 16846119067) (lf 958565)))) (node (node (node (node (lf 4630618117) (lf 8523800663) (lf 4630618117) (lf 4630618117)) (lf 100616656707719) (lf 96111964126363120197550110) (lf 121510733455517)) (node (node (lf 17043571204103) (lf 141304358904001) (lf 17043571204103) (lf 17043571204103)) (lf 7449468967) (lf 125908377182341) (lf 1153045214564843680)) (node (node (lf 10256777031044682629126) (lf 3318163) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1482805) (lf 15906611405) (lf 1080992019110461608)) (node (node (lf 8191210140627843072142) (lf 109963377180726) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 12685107355) (lf 981902380739747986) (lf 132507192107241))) (node (node (node (lf 1105927) (lf 17114816731) (lf 1105927) (lf 1105927)) (lf 3837174991453258285064) (lf 140200551833775) (lf 69825498701915)) (node (node (lf 114910844559501) (lf 3293443) (lf 114910844559501) (lf 114910844559501)) (lf 35737416622121) (lf 127008023060679) (lf 8707908163813707907236)) (node (node (lf 87421711769747) (lf 1490998) (lf 87421711769747) (lf 87421711769747)) (lf 9002857885867424759972) (lf 14966972615) (lf 139104396091621)) (node (node (lf 106113677910161) (lf 139650862661696) (lf 106113677910161) (lf 106113677910161)) (lf 68723839311925) (lf 6376054855) (lf 9445818464107209818288))) (node (node (node (lf 13355901063) (lf 139105067049149) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034123400) (lf 141300197744829) (lf 123710025195679)) (node (node (lf 10403111059) (lf 3195179) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 110514274869385) (lf 1044962122311188646)) (node (node (lf 3394471143134332092428) (lf 109961632350236) (lf 3394471143134332092428) (lf 3394471143134332092428)) (lf 105015642742935) (lf 62127843385361) (lf 69826572574823)) (node (node (lf 55528894341157) (lf 131955757547606) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138589) (lf 1794139) (lf 2007267))) (node (node (node (lf 756683911430455428) (lf 572024230268092478) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879686309) (lf 1613893) (lf 9371954918371161129118)) (node (node (lf 99516339626117) (lf 3293511) (lf 99516339626117) (lf 99516339626117)) (lf 8855234388183685070992) (lf 14631420108) (lf 7047258185)) (node (node (lf 34636831121431) (lf 138549069316126) (lf 34636831121431) (lf 34636831121431)) (lf 4362543145) (lf 123709085524113) (lf 140203773452495)) (node (node (lf 1026919682362613892) (lf 139654083887216) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 35738356244535) (lf 53332555816989) (lf 8389566549))))) (node (node (node (node (node (lf 155655) (lf 16980549845) (lf 155655) (lf 155655)) (lf 30239321546759) (lf 69823350956087) (lf 68725987057741)) (node (node (lf 86321394720901) (lf 140204578693311) (lf 86321394720901) (lf 86321394720901)) (lf 11611185293) (lf 55531042021381) (lf 436900847076114464)) (node (node (lf 954848892909928580) (lf 3293515) (lf 954848892909928580) (lf 954848892909928580)) (lf 3691421747) (lf 5436448781) (lf 7047028777)) (node (node (lf 122606352326811) (lf 126455112319016) (lf 122606352326811) (lf 122606352326811)) (lf 105565532897460) (lf 1728595) (lf 1080995317645164718))) (node (node (node (lf 9463472261) (lf 974905) (lf 9463472261) (lf 9463472261)) (lf 127005338427527) (lf 140200686117051) (lf 139103322218701)) (node (node (lf 113810124972175) (lf 141303419248833) (lf 113810124972175) (lf 113810124972175)) (lf 12819243183) (lf 56630151028807) (lf 15436906723)) (node (node (lf 118208171532423) (lf 3309935) (lf 118208171532423) (lf 118208171532423)) (lf 4279914871868140961828) (lf 5436465223) (lf 68727060930661)) (node (node (lf 53328528793629) (lf 126456051843126) (lf 53328528793629) (lf 53328528793629)) (lf 16845856923) (lf 51132995510293) (lf 132507191877809))) (node (node (node (lf 2617434119) (lf 68727732019293) (lf 2617434119) (lf 2617434119)) (lf 101716705222823) (lf 9371806279240076607646) (lf 69825364451415)) (node (node (lf 7674638256168252850312) (lf 3178773) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605737) (lf 127007486173319) (lf 56631493189671)) (node (node (lf 120407194820755) (lf 1835104) (lf 120407194820755) (lf 120407194820755)) (lf 1499191) (lf 16040714383) (lf 132507057627309)) (node (node (lf 123708011454621) (lf 126457259802696) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810925) (lf 122060220809414) (lf 1007735))) (node (node (node (lf 40134925950983) (lf 9445872513900345131196) (lf 40134925950983) (lf 40134925950983)) (lf 1532077) (lf 141300197744817) (lf 123710025097375)) (node (node (lf 7748434236364146507923) (lf 3178801) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766697) (lf 1044949476249747652) (lf 7047274597)) (node (node (lf 103914654638229) (lf 138548935098396) (lf 103914654638229) (lf 103914654638229)) (lf 855784546461073558) (lf 114912858284177) (lf 69826438291535)) (node (node (lf 95119098552453) (lf 131956428636256) (lf 95119098552453) (lf 95119098552453)) (lf 103915996946589) (lf 14832853203) (lf 2056371)))) (node (node (node (node (lf 1204359) (lf 16443416757) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 34638576148511) (lf 68725718556701)) (node (node (lf 95118293049477) (lf 1153061709118423230) (lf 95118293049477) (lf 95118293049477)) (lf 8707709976289488437388) (lf 112713432342661) (lf 141302345474257)) (node (node (lf 30238650327059) (lf 3227987) (lf 30238650327059) (lf 30238650327059)) (lf 3691405331) (lf 3984911095072614285324) (lf 132506789404873)) (node (node (lf 87421577519247) (lf 105565196386356) (lf 87421577519247) (lf 87421577519247)) (lf 1531963) (lf 12470404365078758055954) (lf 62129856946257))) (node (node (node (lf 10000375941) (lf 8389615707) (lf 10000375941) (lf 10000375941)) (lf 1035927981128999046) (lf 106115691307167) (lf 121510330736797)) (node (node (lf 927828394321764486) (lf 1157563658807279808) (lf 927828394321764486) (lf 927828394321764486)) (lf 11745419407) (lf 47834057990151) (lf 4280131071041755430980)) (node (node (lf 963857191810515078) (lf 3219847) (lf 963857191810515078) (lf 963857191810515078)) (lf 101716973740181) (lf 7449731143) (lf 68727060930605)) (node (node (lf 35736342732817) (lf 109964048269376) (lf 35736342732817) (lf 35736342732817)) (lf 35738222026781) (lf 1098999269653364932) (lf 141303419347121))) (node (node (node (lf 10134560903) (lf 563017031416119356) (lf 10134560903) (lf 10134560903)) (lf 101716168319113) (lf 35738221944865) (lf 52232641437727)) (node (node (lf 5570207763) (lf 3178789) (lf 5570207763) (lf 5570207763)) (lf 35737416572945) (lf 1035945575462789254) (lf 4353900032388126785574)) (node (node (lf 981886983818403986) (lf 2064508) (lf 981886983818403986) (lf 981886983818403986)) (lf 4353710855362368126998) (lf 62128917192783) (lf 139104127393965)) (node (node (lf 1008911880453079196) (lf 123159530176596) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557187765) (lf 999917328870719638) (lf 1007699))) (node (node (node (lf 92918464454791) (lf 9445872510601273245884) (lf 92918464454791) (lf 92918464454791)) (lf 3288703013) (lf 106115288670369) (lf 140202699612319)) (node (node (lf 29139004465157) (lf 3211583) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607917) (lf 1044949476249747592) (lf 62129454243913)) (node (node (lf 8117288054694580748428) (lf 105563719991326) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 3825655861) (lf 123709085556937) (lf 13503584176538181550126)) (node (node (lf 125905424130181) (lf 131956697071716) (lf 125905424130181) (lf 125905424130181)) (lf 7084401006900703232156) (lf 16846151899) (lf 1126034062429536434)))) (node (node (node (node (lf 2483101701) (lf 974935) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 69823216672815) (lf 139103322218715)) (node (node (lf 918828891648401540) (lf 141304359002337) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 125908377247941) (lf 1013431976714698912)) (node (node (lf 47830836371463) (lf 3342685) (lf 47830836371463) (lf 47830836371463)) (lf 12550856883) (lf 14832738501) (lf 132506789388457)) (node (node (lf 8191075032088930599054) (lf 125356405981236) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 4501284810151336230938) (lf 14698602707) (lf 508967238281003056))) (node (node (node (lf 13221666949) (lf 17114833147) (lf 13221666949) (lf 13221666949)) (lf 31338833174565) (lf 140200551866551) (lf 9298167940976811278492)) (node (node (lf 1187857) (lf 3227907) (lf 1187857) (lf 1187857)) (lf 16040452239) (lf 118211393167559) (lf 130307766132933)) (node (node (lf 17044376608787) (lf 1294366) (lf 17044376608787) (lf 17044376608787)) (lf 101716973625493) (lf 14966989007) (lf 13429734148748914294828)) (node (node (lf 88521357631633) (lf 125357211287616) (lf 88521357631633) (lf 88521357631633)) (lf 68723570860061) (lf 9003002017000365523092) (lf 9445818464107210014928))) (node (node (node (lf 11208351879) (lf 563013732344234044) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034123428) (lf 292766964886405152) (lf 105785658228184424664121374)) (node (node (lf 10403094675) (lf 3227943) (lf 10403094675) (lf 10403094675)) (lf 91880723694654925561987088) (lf 3837283095438648967176) (lf 131407143297191)) (node (node (lf 51129505521685) (lf 98966515908636) (lf 51129505521685) (lf 51129505521685)) (lf 105015777091735) (lf 62128917192781) (lf 1135039063399170220)) (node (node (lf 29139809902597) (lf 123159664394326) (lf 29139809902597) (lf 29139809902597)) (lf 139100906021045) (lf 794709) (lf 679987))) (node (node (node (lf 110510650499205) (lf 572024230805094494) (lf 110510650499205) (lf 110510650499205)) (lf 7315234853) (lf 9445602264933595480224) (lf 140202699514015)) (node (node (lf 99516339626131) (lf 3342661) (lf 99516339626131) (lf 99516339626131)) (lf 132503030800529) (lf 1695949) (lf 7584161893)) (node (node (lf 8117414157133615890572) (lf 125354929586206) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35737953542185) (lf 123709085556881) (lf 140203907735759)) (node (node (lf 125906229436549) (lf 138553901154406) (lf 125906229436549) (lf 125906229436549)) (lf 9298010295745849426076) (lf 9224371956933029675162) (lf 958549)))) (node (node (node (node (lf 2483200005) (lf 8523800631) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 96114251527134608856825886) (lf 139103053766813)) (node (node (lf 43432789811215) (lf 141304358772929) (lf 43432789811215) (lf 43432789811215)) (lf 4228243471) (lf 954875284611965060) (lf 1153045214430625952)) (node (node (lf 100615985488019) (lf 3309933) (lf 100615985488019) (lf 100615985488019)) (lf 31339638579237) (lf 14832738445) (lf 1049465172316979368)) (node (node (lf 8191210140077751713934) (lf 116560447045686) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 16845873339) (lf 1744981) (lf 141303419363565))) (node (node (node (lf 1543577607) (lf 17114816699) (lf 1543577607) (lf 1543577607)) (lf 3837174995301750325256) (lf 140200551833759) (lf 69825498701911)) (node (node (lf 6493974569610265067656) (lf 3326211) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941189333009) (lf 118210990497927) (lf 9003056068993060733092)) (node (node (lf 102815008792731) (lf 1572928) (lf 102815008792731) (lf 102815008792731)) (lf 9002857885867424759956) (lf 16040714439) (lf 132507057823949)) (node (node (lf 123705863954577) (lf 116561655005256) (lf 123705863954577) (lf 123705863954577)) (lf 35738221912093) (lf 6376054807) (lf 9445818464106941382832))) (node (node (node (lf 13356032135) (lf 141304224653501) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034107016) (lf 106115691389105) (lf 123710025162959)) (node (node (lf 12013723795) (lf 3244331) (lf 12013723795) (lf 12013723795)) (lf 132503030849705) (lf 128107132035271) (lf 1071984270166769830)) (node (node (lf 88521223397525) (lf 116558702215196) (lf 88521223397525) (lf 88521223397525)) (lf 855785096552530086) (lf 62128917192721) (lf 62129856897103)) (node (node (lf 55528894275589) (lf 138552827412566) (lf 55528894275589) (lf 55528894275589)) (lf 139101174472885) (lf 6376104027) (lf 2007251))) (node (node (node (lf 900799099506311300) (lf 572022031244836926) (lf 900799099506311300) (lf 900799099506311300)) (lf 12685025453) (lf 55530505183301) (lf 9371954918370892693662)) (node (node (lf 117108525670533) (lf 3342663) (lf 117108525670533) (lf 117108525670533)) (lf 8855301943827497320592) (lf 1679437) (lf 7047258153)) (node (node (lf 52229017165847) (lf 139648580960286) (lf 52229017165847) (lf 52229017165847)) (lf 106115288719541) (lf 132505178546321) (lf 140203773452463)) (node (node (lf 1026919682631049348) (lf 139654889193596) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 35738356244511) (lf 68725718605909) (lf 8389566517))))) (node (node (node (node (node (lf 141838207991812) (lf 16980549813) (lf 141838207991812) (lf 141838207991812)) (lf 56628540153895) (lf 35738356146207) (lf 53332555702301)) (node (node (lf 95117487743109) (lf 140203773386943) (lf 95117487743109) (lf 95117487743109)) (lf 15906218149) (lf 11953868503918762827780) (lf 123710025212065)) (node (node (lf 954862087519248530) (lf 3342667) (lf 954862087519248530) (lf 954862087519248530)) (lf 3959857203) (lf 6241755205) (lf 132506789404901)) (node (node (lf 88521357582479) (lf 131952670539816) (lf 88521357582479) (lf 88521357582479)) (lf 101717040857256) (lf 6107603027) (lf 1144046262788145326))) (node (node (node (lf 10000343173) (lf 860217) (lf 10000343173) (lf 10000343173)) (lf 127005875298439) (lf 106115691372719) (lf 123709890863261)) (node (node (lf 113811198713999) (lf 1157564759124345056) (lf 113811198713999) (lf 113811198713999)) (lf 11879702671) (lf 56630687899719) (lf 1876069)) (node (node (lf 118209782210711) (lf 3342703) (lf 118209782210711) (lf 118209782210711)) (lf 4279914871868140961812) (lf 6376005711) (lf 62129722662989)) (node (node (lf 35736342749201) (lf 131953610063926) (lf 35736342749201) (lf 35736342749201)) (lf 9224227824150620029082) (lf 4280059003001081724948) (lf 141303419347177))) (node (node (node (lf 4764917767) (lf 68727329366109) (lf 4764917767) (lf 4764917767)) (lf 97318121824393) (lf 1581121) (lf 52232909938719)) (node (node (lf 7674638256168252833928) (lf 3211543) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 127008023044231) (lf 61029808136231)) (node (node (lf 837756402579759250) (lf 1867876) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638441930791) (lf 8781650092566125265038) (lf 139104127590605)) (node (node (lf 123708011454609) (lf 131954818023496) (lf 123708011454609) (lf 123708011454609)) (lf 68723570810909) (lf 122060220809366) (lf 974931))) (node (node (node (lf 40134925950981) (lf 9445872513900345000124) (lf 40134925950981) (lf 40134925950981)) (lf 1532079) (lf 141300197744801) (lf 140202833862815)) (node (node (lf 1220629) (lf 3211569) (lf 1220629) (lf 1220629)) (lf 97318390276241) (lf 936859236700815496) (lf 57731273498697)) (node (node (lf 121506840682645) (lf 139648446742556) (lf 121506840682645) (lf 121506840682645)) (lf 1515577) (lf 132506252353743) (lf 69826438291503)) (node (node (lf 125905692598437) (lf 138553498501216) (lf 125905692598437) (lf 125905692598437)) (lf 139100905971885) (lf 16846135515) (lf 1859795)))) (node (node (node (node (lf 9798992004) (lf 1135041811574325428) (lf 9798992004) (lf 9798992004)) (lf 10846928735012546469894) (lf 69823216705591) (lf 68725718491165)) (node (node (lf 112710479093893) (lf 1153061708313116862) (lf 112710479093893) (lf 112710479093893)) (lf 1433647) (lf 125908377215173) (lf 123709890896033)) (node (node (lf 47830836371475) (lf 3277139) (lf 47830836371475) (lf 47830836371475)) (lf 12282405043) (lf 14027432133) (lf 132506789404841)) (node (node (lf 105014032031895) (lf 116560312827956) (lf 105014032031895) (lf 105014032031895)) (lf 4228358203) (lf 14430150867) (lf 62129856946225))) (node (node (node (lf 11074117765) (lf 8389615675) (lf 11074117765) (lf 11074117765)) (lf 1035927981531652230) (lf 140200686117039) (lf 139103053717661)) (node (node (lf 927837190414786694) (lf 3162371) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452263) (lf 56630687883271) (lf 4280131071041755430948)) (node (node (lf 963870386419851410) (lf 1179664) (lf 963870386419851410) (lf 963870386419851410)) (lf 103915996995733) (lf 7449862223) (lf 68726792429645)) (node (node (lf 53330676293661) (lf 116561118134336) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311931) (lf 990909030104334484) (lf 132507057660081))) (node (node (node (lf 11208302727) (lf 563017031415988284) (lf 11208302727) (lf 11208302727)) (lf 101716705222793) (lf 292768064666533936) (lf 69825364418591)) (node (node (lf 5570224147) (lf 3227941) (lf 5570224147) (lf 5570224147)) (lf 62126769446953) (lf 1035945575865442438) (lf 4353927054535982366758)) (node (node (lf 981886983952621714) (lf 2080894) (lf 981886983952621714) (lf 981886983952621714)) (lf 4353683833214512447510) (lf 62127843434513) (lf 1135039063399366860)) (node (node (lf 1351717) (lf 126458065109076) (lf 1351717) (lf 1351717)) (lf 106115557187741) (lf 712789) (lf 1007667))) (node (node (node (lf 110510650499207) (lf 2089087) (lf 110510650499207) (lf 110510650499207)) (lf 4094042157) (lf 7121298999747529801888) (lf 140202699579599)) (node (node (lf 46732801187861) (lf 3277119) (lf 46732801187861) (lf 46732801187861)) (lf 132503030833297) (lf 1044949476249731208) (lf 62129454243881)) (node (node (lf 8117414157133615939732) (lf 109961766567966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953558569) (lf 132505178579145) (lf 140203907735783)) (node (node (lf 99517413499013) (lf 138553766936676) (lf 99517413499013) (lf 99517413499013)) (lf 9298023808194401697964) (lf 14967070875) (lf 2007157)))) (node (node (node (node (lf 4630585349) (lf 974903) (lf 4630585349) (lf 4630585349)) (lf 96218610196615) (lf 69823216672799) (lf 123709890977949)) (node (node (lf 918828892453732493) (lf 141304359002305) (lf 918828892453732493) (lf 918828892453732493)) (lf 4228243495) (lf 117111747289221) (lf 1153045214564941984)) (node (node (lf 47832447049751) (lf 3211615) (lf 47832447049751) (lf 47832447049751)) (lf 12282388627) (lf 15906480325) (lf 128108474212521)) (node (node (lf 8191210140627843104918) (lf 131953475846196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819341499) (lf 14430134419) (lf 508967238012370992))) (node (node (node (lf 13221798021) (lf 16980599003) (lf 13221798021) (lf 13221798021)) (lf 26940786663433) (lf 140200551866527) (lf 9298154428528259072156)) (node (node (lf 1771031555610981269512) (lf 3252619) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 8781505959783715618958) (lf 127007486189767) (lf 9003074085041039229124)) (node (node (lf 32437673631771) (lf 1376296) (lf 32437673631771) (lf 32437673631771)) (lf 103915996881045) (lf 16040730831) (lf 13429788193594314162220)) (node (node (lf 106113677910173) (lf 126456722931776) (lf 106113677910173) (lf 106113677910173)) (lf 35738221977645) (lf 1098999269653250196) (lf 9445818464107210014896))) (node (node (node (lf 13355835527) (lf 139105067180253) (lf 13355835527) (lf 13355835527)) (lf 8560081976655523119240) (lf 106115691421873) (lf 123710025195735)) (node (node (lf 12013707411) (lf 3309863) (lf 12013707411) (lf 12013707411)) (lf 91882494582086001678942224) (lf 114912455614661) (lf 1071984270166999238)) (node (node (lf 51131384569877) (lf 100066027552796) (lf 51131384569877) (lf 51131384569877)) (lf 101717107859607) (lf 53331750395921) (lf 1135037413527748780)) (node (node (lf 55528894308389) (lf 125358687682646) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021021) (lf 696393) (lf 4501537042519412064306))) (node (node (node (lf 110512261111941) (lf 572024230805094462) (lf 110512261111941) (lf 110512261111941)) (lf 7315365933) (lf 9445602264933327044768) (lf 8265145767599913156766)) (node (node (lf 117108525670547) (lf 3211591) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607889) (lf 1794253) (lf 62129454227529)) (node (node (lf 1302559) (lf 126454441230366) (lf 1302559) (lf 1302559)) (lf 4362543157) (lf 132505178579089) (lf 140203907735727)) (node (node (lf 810742502202318980) (lf 139653412798566) (lf 810742502202318980) (lf 810742502202318980)) (lf 9298023808193998979228) (lf 1810525) (lf 958517)))) (node (node (node (node (lf 4630683653) (lf 7986798679) (lf 4630683653) (lf 4630683653)) (lf 127004935774343) (lf 96114251522628260181950494) (lf 123709890928845)) (node (node (lf 9961593105864873598982) (lf 141304224686305) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7449600047) (lf 1026932878649892996) (lf 1859683)) (node (node (lf 118208171532435) (lf 3342701) (lf 118208171532435) (lf 118208171532435)) (lf 33538930286629) (lf 15906480269) (lf 1080992019110232232)) (node (node (lf 1318945) (lf 117659958689846) (lf 1318945) (lf 1318945)) (lf 12819325083) (lf 51132995624981) (lf 132507192107217))) (node (node (node (lf 2617319431) (lf 16846119099) (lf 2617319431) (lf 2617319431)) (lf 3837174995301750308872) (lf 140200551768223) (lf 53332690001951)) (node (node (lf 7674566190327676371080) (lf 3350935) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695688745) (lf 127007083520135) (lf 9003074083391570215076)) (node (node (lf 120407194837147) (lf 1638472) (lf 120407194837147) (lf 120407194837147)) (lf 9002839869819446395028) (lf 13893165199) (lf 132507057823917)) (node (node (lf 123708011454623) (lf 117661166649416) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311917) (lf 52232641372183) (lf 9445818463007429755056))) (node (node (node (lf 7305658333200028598407) (lf 141304224522429) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 385069) (lf 106115691389089) (lf 140202833862871)) (node (node (lf 14161207443) (lf 3260715) (lf 14161207443) (lf 14161207443)) (lf 106114751783057) (lf 114912455614601) (lf 1071983720075411622)) (node (node (lf 103914654638235) (lf 123155772080156) (lf 103914654638235) (lf 103914654638235)) (lf 855785096552530070) (lf 101553310987325458780586000) (lf 62129856897071)) (node (node (lf 10773132750418941878276) (lf 139652339056726) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 106115557073053) (lf 6376087635) (lf 2007219))) (node (node (node (lf 900812293645844612) (lf 141304358887615) (lf 900812293645844612) (lf 900812293645844612)) (lf 11879686285) (lf 55531042054213) (lf 9371950412022486253726)) (node (node (lf 117110136348821) (lf 3162443) (lf 117110136348821) (lf 117110136348821)) (lf 8855301943827497287824) (lf 5436448837) (lf 57731139051561)) (node (node (lf 52231030448159) (lf 109962437656616) (lf 52231030448159) (lf 52231030448159)) (lf 101717107974313) (lf 132506252353681) (lf 131407143362735)) (node (lf 1368103) (lf 69823350956091) (lf 51133398294557) (lf 7852564565))))) (node (node (node (node (node (lf 1106053) (lf 16443547861) (lf 1106053) (lf 1106053)) (lf 56627600613383) (lf 69823350956079) (lf 68725987057693)) (node (node (lf 95118293082253) (lf 1153061709118554334) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 117111747322053) (lf 123710025113761)) (node (node (lf 954862087519248516) (lf 3211601) (lf 954862087519248516) (lf 954862087519248516)) (lf 3557187603) (lf 7315497029) (lf 128108608659657)) (node (node (lf 105014166282391) (lf 138549740404776) (lf 105014166282391) (lf 105014166282391)) (lf 105565532897448) (lf 6107619411) (lf 1144045712428351662))) (node (node (node (lf 11074084997) (lf 2056315) (lf 11074084997) (lf 11074084997)) (lf 819750800968704134) (lf 106115691372703) (lf 139103322218653)) (node (node (lf 96217938911367) (lf 1157564759124345024) (lf 96217938911367) (lf 96217938911367)) (lf 16040468655) (lf 56629748359175) (lf 59930162520101)) (node (node (lf 118209782145159) (lf 3252619) (lf 118209782145159) (lf 118209782145159)) (lf 4279896855820162596884) (lf 7449747535) (lf 62129722662957)) (node (node (lf 53328528793617) (lf 138550679928886) (lf 53328528793617) (lf 53328528793617)) (lf 1548349) (lf 117112149942421) (lf 132507057856721))) (node (node (node (lf 4765048839) (lf 68726792364093) (lf 4765048839) (lf 4765048839)) (lf 101716168335497) (lf 35738356260913) (lf 69825364451359)) (node (node (lf 1204243) (lf 3277079) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 963883583378350214) (lf 4353927054535982596166)) (node (node (lf 981871590655615122) (lf 1884262) (lf 981871590655615122) (lf 981871590655615122)) (lf 2287648496959042666518) (lf 1712209) (lf 139104127590573)) (node (node (lf 864779649745649808) (lf 139651399532616) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723570745373) (lf 118211594469526) (lf 974899))) (node (node (node (lf 40134926016521) (lf 9445872513899808129212) (lf 40134926016521) (lf 40134926016521)) (lf 12483674284) (lf 106115557171361) (lf 140202699612375)) (node (node (lf 29139004465171) (lf 3326257) (lf 29139004465171) (lf 29139004465171)) (lf 132503030833321) (lf 8560226109437932765320) (lf 57731273498665)) (node (node (lf 121506840682637) (lf 92369580261406) (lf 121506840682637) (lf 121506840682637)) (lf 35737953558581) (lf 123709085573265) (lf 13503521126143398363182)) (node (node (lf 99517145063557) (lf 139653010145376) (lf 99517145063557) (lf 99517145063557)) (lf 139100905971869) (lf 14832853147) (lf 1859763)))) (node (node (node (node (lf 1089541) (lf 1040503) (lf 1089541) (lf 1089541)) (lf 10847144907794660253702) (lf 69823216705567) (lf 105180088500219139439820828)) (node (node (lf 112711552966797) (lf 1148555359906676926) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 117111478853765) (lf 141302345474209)) (node (node (lf 47832446984211) (lf 3178845) (lf 47832446984211) (lf 47832446984211)) (lf 12550840499) (lf 14832771277) (lf 128108608430249)) (node (node (lf 122606218076311) (lf 117659824472116) (lf 122606218076311) (lf 122606218076311)) (lf 4094124083) (lf 14698586323) (lf 62129722499121))) (node (node (node (lf 13221601413) (lf 8523833435) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 140200686117023) (lf 139103053652125)) (node (node (lf 927837191354318991) (lf 3187075) (lf 927837191354318991) (lf 927837191354318991)) (lf 12819226767) (lf 12027664488512367419398) (lf 4280113054993776934948)) (node (node (lf 963870386419851398) (lf 100065222246416) (lf 963870386419851398) (lf 963870386419851398)) (lf 103916265447589) (lf 4058707078566841466894) (lf 68726792429613)) (node (node (lf 53330676293649) (lf 117660629778496) (lf 53330676293649) (lf 53330676293649)) (lf 33539064504349) (lf 1098999269653364884) (lf 141303419314353))) (node (node (node (lf 13355786375) (lf 563017030879117372) (lf 13355786375) (lf 13355786375)) (lf 128105521160329) (lf 292768064666533920) (lf 69825364353055)) (node (node (lf 3025491222364862709779) (lf 3309861) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 62125695639569) (lf 1646665) (lf 131407277777063)) (node (node (lf 1286173) (lf 86871887822876) (lf 1286173) (lf 1286173)) (lf 4353710855362368028694) (lf 62127843418185) (lf 1135039063399366828)) (node (node (lf 29140078370853) (lf 138552693194836) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472891) (lf 794711) (lf 811091))) (node (node (node (lf 110512261111943) (lf 69827243663423) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 9445602264933595545776) (lf 122609976598687)) (node (node (lf 46732801122309) (lf 3350935) (lf 46732801122309) (lf 46732801122309)) (lf 106114751733905) (lf 745551) (lf 7047274569)) (node (node (lf 8117414157133615939724) (lf 117658348077086) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4362543159) (lf 114912724066449) (lf 132507192058063)) (node (node (lf 125906229502117) (lf 139653278580836) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401697948) (lf 14698569883) (lf 1024117)))) (node (node (node (node (lf 2483134469) (lf 8523800679) (lf 2483134469) (lf 2483134469)) (lf 127005338443943) (lf 69823216607263) (lf 139103053766869)) (node (node (lf 918828892453707908) (lf 141304358904033) (lf 918828892453707908) (lf 918828892453707908)) (lf 3154436111) (lf 125907840311429) (lf 9445746397716005126304)) (node (node (lf 47832446984199) (lf 3277151) (lf 47832446984199) (lf 47832446984199)) (lf 837769598330101906) (lf 13758931085) (lf 132506789159081)) (node (node (lf 8191210140627843104910) (lf 105565330604086) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 12685107379) (lf 14698569875) (lf 508966138500743216))) (node (node (node (lf 7231862348606289805445) (lf 16980598971) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3837174995301750325284) (lf 105015642808479) (lf 1826911)) (node (node (lf 97316511015049) (lf 3260675) (lf 97316511015049) (lf 97316511015049)) (lf 1450033) (lf 113812943986823) (lf 9003074085041039229092)) (node (node (lf 50029859676187) (lf 1474612) (lf 50029859676187) (lf 50029859676187)) (lf 6936804533563976614036) (lf 14027448463) (lf 13429788191944442740780)) (node (node (lf 123705863954589) (lf 138551351017536) (lf 123705863954589) (lf 123705863954589)) (lf 35738221977629) (lf 1761367) (lf 8892402629997261095088))) (node (node (node (lf 11208417415) (lf 139105067180221) (lf 11208417415) (lf 11208417415)) (lf 8560118005452542083208) (lf 106115691421857) (lf 140202833862875)) (node (node (lf 14161191059) (lf 3162411) (lf 14161191059) (lf 14161191059)) (lf 91882494649641645491191824) (lf 128106595147973) (lf 1071984270166999206)) (node (node (lf 3394471143134332141588) (lf 105563585773596) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 100617327796375) (lf 62127843418129) (lf 1957999)) (node (node (lf 55528088969221) (lf 126458199326806) (lf 55528088969221) (lf 55528088969221)) (lf 106115557138605) (lf 794697) (lf 2056437))) (node (node (node (lf 110512261177481) (lf 572024230804963390) (lf 110512261177481) (lf 110512261177481)) (lf 3984766962290204639244) (lf 9445602263833815416992) (lf 9371954918371161194654)) (node (node (lf 117110136283283) (lf 3227975) (lf 117110136283283) (lf 117110136283283)) (lf 8855301943827497320616) (lf 1794255) (lf 62129454227497)) (node (node (lf 52229017165851) (lf 131951999451166) (lf 52229017165851) (lf 52229017165851)) (lf 3825639465) (lf 132506252353737) (lf 132507191861423)) (node (node (lf 1026915284316102788) (lf 138554572243056) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1564735) (lf 68725987057755) (lf 8389566565)))) (node (node (node (node (lf 4630814725) (lf 7986798647) (lf 4630814725) (lf 4630814725)) (lf 100617059360903) (lf 106115691405495) (lf 139103322218709)) (node (node (lf 87420906365063) (lf 141304224686273) (lf 87420906365063) (lf 87420906365063)) (lf 4058562945784431820814) (lf 1026937276964839556) (lf 6913040483)) (node (node (lf 118209782145171) (lf 3211631) (lf 118209782145171) (lf 118209782145171)) (lf 33538661720085) (lf 8707854109071898083468) (lf 1080992018976014504)) (node (node (lf 18144022470673) (lf 123157516910646) (lf 18144022470673) (lf 18144022470673)) (lf 16845889723) (lf 6241820741) (lf 132507192107185))) (node (node (node (lf 4764803079) (lf 1144052860663316666) (lf 4764803079) (lf 4764803079)) (lf 97318121824421) (lf 7084410014100092207262) (lf 69825498701903)) (node (node (lf 7674638247921714299016) (lf 3178761) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622097) (lf 127008023109831) (lf 9003074085041038983332)) (node (node (lf 120407060603027) (lf 1736788) (lf 120407060603027) (lf 120407060603027)) (lf 9002857884217955877012) (lf 16040845519) (lf 139104396091597)) (node (node (lf 106113677893777) (lf 123158724870216) (lf 106113677893777) (lf 106113677893777)) (lf 68723839311901) (lf 4353854987594686316566) (lf 1007733))) (node (node (node (lf 1122313) (lf 139104127525053) (lf 1122313) (lf 1122313)) (lf 163831125229612) (lf 141300197744825) (lf 123710025162911)) (node (node (lf 12013756563) (lf 3309867) (lf 12013756563) (lf 12013756563)) (lf 132504104607919) (lf 128106595147913) (lf 1908841)) (node (node (lf 121506840682651) (lf 125354795368476) (lf 121506840682651) (lf 121506840682651)) (lf 828762948696850582) (lf 123709085573321) (lf 69826572574799)) (node (node (lf 10773348923201055662084) (lf 125359358771296) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 139101174472877) (lf 4501428942933745877018) (lf 2056419))) (node (node (node (lf 24740957921293) (lf 140204578824415) (lf 24740957921293) (lf 24740957921293)) (lf 15906250925) (lf 46734143692805) (lf 1843297)) (node (node (lf 117110136283269) (lf 3195211) (lf 117110136283269) (lf 117110136283269)) (lf 8855301943827363070096) (lf 6241787981) (lf 7584161865)) (node (node (lf 3468132018089646800910) (lf 123156577386536) (lf 3468132018089646800910) (lf 3468132018089646800910)) (lf 106115288719529) (lf 8855378520966094717072) (lf 140203773255855)) (node (lf 30239724216359) (lf 35738356211759) (lf 68725718605853) (lf 7852564533))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6844fec401089d 0x175c2e989ba93ff 0x27242e789ca9403 0x174c2e689d29407) (w 0x1f741a04a039406 0x7b41f18337866e 0xc341ae4a0581f2 0x3e40f38336940f)) (q (w 0x282e41488769413 0x5a2506c81b082a 0x99a507c2810506 0x1a6a211c423085a) (w 0x202c24f4a119136 0x1f5c4334a139012 0x19b42e1486790d6 0x1b2c3e8834c90d7))) (q (q (w 0x285e3208a0c942b 0x1ae635c87d90d7d 0x21d235fc7e70dad 0x1f844434a198eb2) (w 0x1ce4019849c9437 0x20d443085ab0b5e 0x51250ec58f1006 0x5320adc15b01a6)) (q (w 0x287e0b581730732 0x13e2510c7cd0695 0x28963318a238cb2 0x16b62da87db0b59) (w 0x21842dac7e10b5d 0xc0c1a54a279006 0x2182515c1151453 0x2132516c8031066)))) (q (q (q (w 0x3cc0b44a2f9052 0x12cc2e44a318272 0x123c2d84a338cb6 0x99a51bc0ff146b) (w 0x1b1a210c4210856 0x2254432442b8d3e 0x24ac47f4a399066 0x28f62bb86909477)) (q (w 0x28e251fc83310c9 0x252c4a6880b07b6 0x28e2520c93f1276 0x2192521c3db100a) (w 0x2916449883307ca 0x1e52523c43d04cd 0x12ec02e4a498dd2 0x293621d835c9497))) (q (q (w 0x24e449a837f1275 0x2946526894c949f 0x1b62529c36b064d 0x295e25c8a558436) (w 0x24d252cc4b90db1 0x251c4a0893d14ae 0x294449c4a5b9272 0x29762c285a494a3)) (q (w 0x24f449a870f14b5 0x12e42e34a5b928e 0x2986414887294bf 0x298e49a83811275) (w 0x21d2532c4870b55 0x20cc4314a679052 0x29ae25d85c894d3 0x29aa536c40310ed))))) (q (q (q (q (w 0x224c51f4a6f8cba 0x29ce37189de94e3 0x21d22d2c7f30b49 0x231408c4a75901e) (w 0x29de1718266918b 0x294e3fa830314a5 0xa5e14d82970691 0x1a6a14dc4870b59)) (q (w 0xfdc2284a798aee 0xca43e0832094f7 0xca639c88668643 0x1f0640288031319) (w 0x21da4c6c80f10ed 0x24644814a7d904e 0x29fe12f84f111be 0xcea540c21906bd))) (q (q (w 0x2a1607b8a838622 0x11ba543c0f70019 0x12ec0064a8985e2 0x2a360f083369517) (w 0x2014547c3db10c9 0x2a4e1d388649523 0x238612f88bd11c1 0x16ba54ac7db0b8d)) (q (w 0x10bc0cc4a978b1a 0x2a6e18a835c9533 0x219254ec7d10d5d 0x99a54fc3e7100a) (w 0x200c2d74aa1906e 0x14342754aa38c5a 0x9e41334aa589d2 0x2aa639f8866954f)))) (q (q (q (w 0x12ec2e34aab8c5e 0x18ac07a85ac955b 0x1bcc4a24aaf890e 0xc540064ab19292) (w 0x2ad61f3833a9567 0x99a55bc21306c1 0x1a7c3574ab98866 0x2af62af84f89577)) (q (w 0x219a344c68910c9 0x20bc43b4abf8e42 0x2b0e39c87b29583 0x17ca562c7e906bd) (w 0x188c3484ac7906a 0x2b2e180835e9593 0x21ea46fc8df04bd 0x87412c4acd8eb2))) (q (q (w 0x189c54f4acf8e1e 0x2b4e29d878695a3 0xd7a56ac8a30f75 0x2ace10d84bd1566) (w 0x13e256bca0b1295 0x218256cc5e10a26 0x4fc2f94adb8fba 0x1d64363413f8b2e)) (q (w 0x199454c4add8d3e 0x201455a4a99837a 0xbc412c4ab5861a 0xf144264adf8e2e) (w 0x2a1a571c60715c3 0x17943f54a8781fe 0x2b9e315829a95cb 0x2132574c19d08a5)))))) (q (q (q (q (q (w 0x2b642d74aeb8bea 0x100c1a44ad98b62 0xaa4150846c95db 0x2bb640d8aec95df) (w 0x1faa578c48d0d75 0x6a44994af3907a 0x13c451d891e95eb 0x8da57cc76715ef)) (q (w 0x10242284afb839a 0x2bfe419888695fb 0x22ca580c0671259 0x2c0e00288db124e) (w 0x1ad435d82850ea5 0xf4c1f28266960b 0x2c261df884c960f 0x1ab2585c3030645))) (q (q (w 0x186c2f94b0d8f92 0x1d1435a4b0f827a 0x2c4e18183489623 0x22405e4b1586ce) (w 0x2c6640d8b14962f 0xf561ea83e904cd 0x38a1f4c8bd1175 0xa0413348bb8622)) (q (w 0x281c19e833b0862 0xc4c3f548bd861a 0x2a0e0798a829637 0x1bdc58ec1d5046d) (w 0x2c861898266963f 0x2c62591c8291091 0x20d43f54b198806 0x2c9e20a8876964b)))) (q (q (q (w 0x11ca594c41f08e1 0x1c8c4d24b2b874e 0x1d0c27c4b2d9342 0x2cbe3dd87b50a62) (w 0x2cc63dd827f0f65 0x1d52515c8211455 0x99a599c7b31662 0x1cac4254b359076)) (q (w 0x2ce615b8452966f 0x108259dc78d1095 0x6d423b847507ba 0x2cfe3908848967b) (w 0x22ce45a88b30009 0x11ba45ac7f91099 0x1d525a0c2a90542 0x2d0e3da87bb0a22))) (q (q (w 0xd325a2c13b0329 0x164c5794b478f9a 0x2d26470892495e7 0xd725a5c5071091) (w 0x2d3e1108b4d9642 0x1faa5a8c30d0671 0x99c5a78313073e 0x85c1334b538442)) (q (w 0x2d5e1fb887496ab 0x2d42581cb0304bd 0x1f341924b5983de 0x236e46d825e96b7) (w 0x1aaa5aec7d10691 0x24042784b5f8f92 0x2d861e582669203 0xf461f183d104cd))))) (q (q (q (q (w 0x17ca5b1c7e3067d 0x2d9641c866b027a 0xcea58fc2cd163d 0x37c18b4b678502) (w 0x2da63a386b681bf 0x125b5c7cd10ed 0x2222456c8af115a 0x19ac44748af8852)) (q (w 0x2dbe09e84f896db 0xd3a5b8c3130749 0x22225b9c8210802 0x1f1c1a34b759066) (w 0xa1c1f54347869e 0x1d9c1fe8b48869f 0x2dde4398877053a 0x2de607285f50b5d))) (q (q (w 0x325bdc4990d75 0x164419f8b7d806a 0x2a1c2d785ad0fd2 0x2e06391884896ff) (w 0x10ec4474b838fee 0x2e1e04380c0970b 0xc945c4c7cd1099 0x2e36180835c9717)) (q (w 0x1faa5c7c4990b59 0x38a5c8c591062a 0xc545c9c0f50272 0x10d44474b958b22) (w 0x29b640d8a6c972f 0xc925ccc13d02d9 0x100458a4b9b81da 0x2e762c685c4962b)))) (q (q (q (w 0x2e7e1d183a10fd5 0x2e8639583c31095 0x28ee2788a3b1229 0x2e5a1f6c39907d9) (w 0xaac0564b979076 0x2d861eb8b609747 0xfd25d2c28107e1 0x2dba1f7c3ef04c6)) (q (w 0x28940cc81950a7a 0x289632f869287eb 0x13b25b7c4790b59 0x16342d84ba7804e) (w 0x2eae2ca87ea9753 0x21da5d6c19d089d 0x1ab25d7c64d0812 0x1ed25d8c3270fa2))) (q (q (w 0x7da5d9c7bb0a22 0xce423b80f904f2 0x2ed60e183d90676 0xc406881ef0206) (w 0x2d84133833b16a2 0xb745b04bb7861a 0x108a5dcc47508e2 0x2eee238847705d2)) (q (w 0x218c3f182790671 0x1d644394bbd84fe 0x4d409b8a7e977f 0x18743088abc9783) (w 0xbac3cc828a957b 0x98413184409787 0x2f1e35086d8978b 0x2f2600480070255))))))) (q (q (q (q (q (q (w 0x99a5e5c08702e5 0x9ec17c4bcd8ef6 0x2f3e23a8471054e 0x170a5e8c65b0b85) (w 0x13e45e9c5930caa 0x13945eac55f0ad6 0x2f662ca85c697af 0x70c0b94bdb823e)) (q (w 0x10a432e888a97bb 0x159c2b984f897bf 0xf341ee826697c3 0x2f96332888a97c7) (w 0x21325f3c69f0d91 0x1fe45f4c8290c16 0xc3c0fb833897d7 0x70c23b4bed84c6))) (q (q (w 0x16402d835e97df 0x2fce0e6833697e3 0x1e125fac6350d21 0x1d9453f4bf78a76) (w 0x1a8436b4bf98ec6 0x2ff63ac8be697f7 0x16fa5ffc64d1419 0xb7c23a4c018fa6)) (q (w 0x11dc2128be29807 0x2f8c5944c0588ea 0x301417582df04ce 0x301e3e486c69653) (w 0x188c604c56b0d35 0x1fdc39788509817 0x1c8c11986ac90a3 0x8ce34f8bfd0fee)))) (q (q (q (w 0x1af2606c72110c5 0xbac2104c0f866a 0x1a62608c47108ee 0xf1c4284c138cbe) (w 0x159432d869890a3 0x195430a8694982b 0x8ce40b8232982f 0x212a5f4c3c517d1)) (q (w 0x1c8c3584c198e46 0x171c368835e9837 0x307e2fa85ac983b 0xcf419d83951749) (w 0x30861508474974b 0x99a611c7e30675 0x11dc20f842505d6 0x8841ad4c2588e2))) (q (q (w 0x30a63ab86c6984f 0x17d4615c7ef145d 0x16b406e8b7c985b 0x2a1c19e8c2d0b5e) (w 0x1b2a617c94b1016 0x30ce34f8c318942 0x87c6178beb127d 0xc341b28a0706b6)) (q (w 0x10941ec8931074e 0x252c1b8893916c2 0x30be1bb893707b6 0x2b6461ac5cd127d) (w 0x1974095894101a2 0x1f5c3f086610cca 0xab410f8889111a 0x253444d8a0706b6))))) (q (q (q (q (w 0xd945b08425185e 0x24dc1b88939061a 0x3445034ad986ee 0x2dfc0f98103185f) (w 0x25144048b510676 0x252c4a4894d0466 0x226c0e1868f0de2 0x2bbc4a388a11146)) (q (w 0xd94110821f1682 0x10941bb8937061a 0x10941ad83711272 0xdc449c830d06ca) (w 0x99a347c377126e 0x11c40f78aef883e 0x70c5a8830d176a 0x2ed609d83a496ff))) (q (q (w 0x2eda61bc80f1415 0x252c45088670c3e 0x8bc5a88285186e 0x24e41bb893706ca) (w 0x2ede347826706e2 0x2edc56bc80515ad 0x49c49989410c9a 0xd7c1fb8427083e)) (q (w 0x24e4186836506b6 0x203c1bb893706e2 0x2b5e4078ad6976f 0xd6a61cc64d186d) (w 0xc341ad4c3b8852 0x2b5c068833a987b 0x24cc2db864d0256 0xbac5c08948987f)))) (q (q (q (w 0x310459f828a9883 0x251449f88290c16 0x2024405802b1296 0x2d4419b87ed100a) (w 0x3450281ed1262 0xd7c61f8941023e 0xfdc213841f04ce 0x30ec4a68bb7187a)) (q (w 0xdc449c830d06ca 0x1fb63478377126e 0x18dc1ac87db0b89 0x10a44a6864d1282) (w 0x17125dbc4271266 0x252261fc00d0b2a 0x251c5bf82331146 0x30fc00582250206))) (q (q (w 0x250431b8359045e 0x24cc214894d0c9a 0x7b4186833b084e 0x2d440f789450df6) (w 0x99c1b287ed176e 0x1a3c1b88939083e 0x8ce2cd8377126e 0x228443187e10b89)) (q (w 0x8cc5ce893e96ff 0x2d441428b7f1296 0x18dc3268941176e 0xd641bb893706ca) (w 0x253421389330fda 0x24e420f82670852 0x32119c68f06e2 0x172406b8b7f97e2)))))) (q (q (q (q (q (w 0x30dc4a64bb78b8a 0x31062e68940987f 0x187c342893f176e 0x252c450886708ee) (w 0x9e414281ed187e 0x99c1868b510676 0xd644a6823315ae 0xd941fb8429083e)) (q (w 0xddc49b83711272 0x8ce56c87ed0d1e 0x9e60128027066d 0x99a56bc48b17ad) (w 0xbac0a38bb7874a 0x228c612846f0386 0x21cc3ab86d50e3e 0x2534407882915ae))) (q (q (w 0x195432e865b09f2 0x24f256bc5c30c6e 0x30fe25c8bd78baa 0x2b5a5efc89b17bd) (w 0x47c0068279187e 0x1f643eb830d024a 0x24fc402894b0fb6 0x15c11488091016)) (q (w 0xdc449c8233140e 0x8bc1bb893706ca 0x1a3e56c87ed0d1e 0x310256bc07909d5) (w 0x24dc405893f0d1e 0x30bc006468f86ee 0x30fe2e8893c985f 0xc46178057140d)))) (q (q (q (w 0x8cc3478b510676 0x24e41868ad90fda 0x24ec1bb8371126e 0x1bc44e1423386ca) (w 0x15c113468f8e06 0x218a3f6c2a906b2 0x203c5664ad98e72 0x2a9e1518aa6959b)) (q (w 0x2a9a617c04f0db1 0x11dc19d8341061e 0x2a9e31b8c368683 0x266a621c75914c1) (w 0x2222622c99d0b9a 0xce2623c6dd0fbe 0xcf2624c7d90fce 0x1eea625c7d90fce))) (q (q (w 0x12626c7110aee 0x1fc5e043e987d2 0x55e0cf815702b2 0x26620cfc65d0b91) (w 0xb7c5b04c4f8baa 0x314e2ac879698a3 0x30862128c2106b5 0x27aa457c7d7115d)) (q (w 0xd7a62ac7010df6 0x17344ed4c57844a 0x11d42128b6098b3 0x12943664c5b88ee) (w 0x317e050819898bb 0x2eba630c09f0185 0xe542204c639032 0x2ae621c8ab898cb))))) (q (q (q (q (w 0x319e40481f30679 0x2224634c2ad06b5 0xd7a635c8330872 0x31b61868a070552) (w 0x26ba637c83704ce 0x31b46324c718b9a 0x12f42754c65940e 0x31d61fb8c3698e7)) (q (w 0x17125b3cb670679 0xfdc1b04c778cba 0x1d643c94c7983fa 0x2fce1d38bf298f7) (w 0x223a638cc711359 0xe6c3f54c7d8eae 0x2fae1df8bea98ff 0x5ca640c3bf145d))) (q (q (w 0x1a7c3654c83805a 0x1c844138868990b 0x20644148bae990f 0x31b445e8c64975f) (w 0x252245ec30d0676 0x281a167c92d059e 0x31ac5834c658852 0x2cd44444c89861a)) (q (w 0x323624681f69917 0x323e2bb870b09d5 0x324602680530175 0x4b6097800b0259) (w 0x4be0de842108e9 0x324e00580070205 0x8ca2acc5591259 0x187c2d7423386f2)))) (q (q (q (w 0x1cec24486b4992b 0x32661538b34992f 0x326e1ef83cf04cd 0x3276130826507e5) (w 0x2fa264fc6a10da9 0x1d5c36e4be98ff6 0x328e13f86b69943 0x323a652c377126d)) (q (w 0xefc4aa4ca7897a 0x1dd459a4ca9934e 0x222a655c88d1116 0x1f34413834b07ee) (w 0x1c0c38089c4995b 0x2e5c5238caa995f 0x31446124cb18eda 0xbac23b4c5b98b6))) (q (q (w 0x1f7c35e4cb387ae 0x222a65bc861196b 0x32e659a8267086a 0xd061ed834108e1) (w 0x32ee016828303ed 0x37a5d1c0531745 0xdec63240df8742 0x29164028a448743)) (q (w 0x2bc2567c06f159d 0x20045b44af1900e 0x2dee4038b7a96d3 0x2c7a632c8171431) (w 0x4545b94b1f86e6 0x32de4008cb696e7 0xfd25dec3e51779 0x1b845fe43f5836e)))))))) (q (q (q (q (q (q (q (w 0x32f640d887697fb 0x12656c7c31959 0x22c400248b99172 0x1645b80049163) (w 0x97a45bc8d704bd 0x237412f48d791b2 0x236647e84f084bf 0x13c246ec8ff09e1)) (q (w 0x241427848fd9206 0x23fe485858a89e3 0x22da2c5c90d0b15 0x24a446c48b79252) (w 0x22c649588b091b3 0x237246bc92b11ad 0x249c46648dd9256 0x234e49388d2919b))) (q (q (w 0x23fa47bc92711ed 0x248400248ff924e 0x97e490825e800b 0x2322460c9191181) (w 0x246447c48c99232 0x240e48c891091f3 0x23f245cc9191171 0x23bc47348fd9232)) (q (w 0x23be4028bbc91cf 0x2ff2482cb4f06c1 0x13d450e490b902e 0x24460ea8bb0921b) (w 0x246650d877309f1 0x1f9442987210d79 0x201c2d685b10bea 0x249e2008a2a9243)))) (q (q (q (w 0xc8a494c1d50d61 0x13e2495c1d5153a 0x1cfc48c8a1d8cc2 0x187c2d78a270b1e) (w 0x123c00649199006 0x16bc2d68591153b 0x258a5a7c8030c3e 0x27025d8c3b70772)) (q (w 0x2c0a5dec7030df6 0x74c5fec307060a 0x13b265fc321064a 0x33062bb8711091a) (w 0xcf45b3802703ed 0x24ae3ff892a9987 0x1c442bb849109d9 0x331e1db8452998b))) (q (q (w 0xd2a664c7fb1831 0x3062665c401022a 0x195c50e4c198fee 0x33361438864943b) (w 0x14543f08ccf8ea2 0x200c2d785ad19a3 0x28aa669c61f144e 0xcea515c41506d6)) (q (w 0x1f8c41d8b6707e2 0x335e181832499ab 0x2ae41ae4cd986d6 0x3376204844e99b7) (w 0x314a663c375198d 0x13aa629c2d10e46 0x26ea66fc5770e2e 0x10fa4ddc5cd0ba2))))) (q (q (q (q (w 0x20cc57f888b0562 0x2042a8850a99c3 0x11ee396860d08f6 0x1546325864511f9) (w 0x27fa671c2d108a1 0x79c19e4ce586de 0x33a6402830d19cf 0x270637986ff1381)) (q (w 0x27c266ac7d719a9 0x2182675c6e30de6 0x1fc44f64ccf999e 0x15943484ced8fde) (w 0x2662678c66119df 0x264a679c96d0802 0x333a4c9c7f10fea 0x20cc67ac5ab0a2a))) (q (q (w 0x33de30f8803145a 0x1b5a493c367124d 0x326267cc76d0436 0x11c4445888d04f6) (w 0x3266338842f08ea 0x33ee0ea87ff0645 0x11c416e82e915dd 0x109423a4aef88ee)) (q (w 0x2bbc64d82dd19fb 0x340623c85b299ff 0x332666487cd19f5 0x340e0938c9106bd) (w 0x1b74682c75710e9 0xce2683c7df104e 0x2fb41878d098062 0x23bc151826717db)))) (q (q (q (w 0xd061a0847708e2 0x5ca685c8f10909 0x2122686c3371976 0x343e3fb86ad0f92) (w 0x2a82688c2850ea1 0x2a86433886504fe 0x344e10082071605 0x1e4a68ac8331115)) (q (w 0x20141a04d178eae 0xa140fb434187b6 0x1f8c19c833b0062 0xcea68cc86710ca) (w 0x99a5f6c30f17da 0x2b02174c2e905ba 0x154c2784d1b8c72 0x1f842e3454b8a96))) (q (q (w 0x347e1028be69a3b 0x114a5dac30f1769 0x164c5874d21859a 0x38a587c8350cd2) (w 0xc44691c595023a 0xd2a692c0f30272 0x109c1ae4d278616 0xc341bd8d29824a)) (q (w 0x34b61bd8b509a57 0x2192697c8110d8d 0x97c4744d31906e 0x145c04b43c98792) (w 0x23a601a849c812f 0x21ea699c2050d95 0x139269ac4150c82 0x3f42d74d37896e)))))) (q (q (q (q (q (w 0x34ee402862d1a73 0x21aa69ec51910c9 0x18a45324d3f8966 0x350e07f85ae9a83) (w 0x3126a2c7cd0691 0x31826a3c08300e6 0xdec1ae4c6180da 0x352e20788769a93)) (q (w 0x25664ac84b912c1 0x29aa6a6c7f10d61 0x1c8c3554a6b8246 0x35464148c189a9f) (w 0x106c6a9c25f11d9 0xbc24e441b871a 0x5cc2d98d558a2e 0x2ab26abc80b01fa))) (q (q (w 0xc243ea4aad8246 0x356e416884c9ab3 0x202c51b4d5d8766 0x1d7410086c8946f) (w 0xa4414988749abf 0x358e44a8a689ac3 0x359643a87570f71 0xcdc19f830d070d)) (q (w 0xa3c6a28d609acf 0x22dc4714d458522 0x12e42e14d6985ae 0x1cd613787349ad7) (w 0x7424283e911e5 0xc341bd833a9adb 0x35c64488afe9adf 0x34526b9c43b1a29)))) (q (q (q (w 0xf5c6554d759122 0x22641bd842908de 0x35e63e886ca9aef 0x356a6bdc2910691) (w 0x2d7c4244d7d875a 0x1b2a6bfc72d09fa 0xa3c5f34045808a 0x1a7c3564d818526)) (q (w 0x20141ed8d6e9b07 0x11602180449b0b 0x1eea6c3c3f70691 0x1a7c3554d898eda) (w 0x20141ed8b509b17 0x14243584d8d86f6 0x1f8c4324d8f8a0a 0x238448e4d91867e))) (q (q (w 0x263239ac7351b27 0x36426cac3fd1062 0x12e436a4d91900a 0x366634f80449b2f) (w 0x32126cdc58d0b65 0x1c844304c859022 0x367e1fe844e9b3b 0x3686405858d1a71)) (q (w 0x1a9e42186a70fa9 0x3522421cb5f1095 0xfec2274d49861a 0x1db44554da3875a) (w 0x297a6d2c88b111e 0x20445f34da78b1a 0x36ae3208c369b53 0x21da6d6c0ff0019))))) (q (q (q (q (w 0x4242e44daf87ee 0x36ce09283629b63 0x36d625086370b91 0x27405a4db78212) (w 0x2d631f8876813b 0x11426dcc3bf08a5 0x20c443a4dbb880a 0x16c428986329b7b)) (q (w 0x37063b98afe9b7f 0x20141f2874114d1 0x28c2b480c09b87 0x2d5e3ab8b569b8b) (w 0x15a43b784bf0a89 0x28fa2b4c66f0146 0x1cca51fc8051122 0x1d9a48dc8fd1236))) (q (q (w 0x20ac4264925924a 0x367e1d68d9e9b8f 0x1b5a6e4c40708a1 0x347a6e5c7710442) (w 0x22446e14dcd902a 0x35dc1758caa9b9f 0x11ba6bbc8990852 0x16ba6e8c37b084e)) (q (w 0x2c405f4dd38fd2 0x21e440b87669bab 0x23b420e4dd790ee 0x23b63ef888e883b) (w 0x171a6ecc51302e5 0x375a6edc4bb024e 0x29fc48f83fd1062 0x1f0c43c4dd791ba)))) (q (q (q (w 0x1f34536487990f6 0x108c655487b8696 0x108c6454ddd9132 0x322e44c82eb05be) (w 0x202c1ec80fd1add 0x1fdc39688489adf 0x347c29586ca9bbf 0x81440f869f0dce)) (q (w 0x1c2c3b68bb29bc3 0x378e44c876d1916 0x17226b5c58d1ad5 0x379e0848de58942) (w 0x1c2c6f4c4b909d5 0x16c4289849c9bd7 0x2407b8ded8b5e 0x37c641b88629bdf))) (q (q (w 0x345457f82b11971 0x1640944df39b86 0x1f7c36a4df58b86 0x10f46554df7910e) (w 0x2c263038b089bf3 0x37ee31f863911f9 0x21e26fec81b10e9 0x207c6994dff8eae)) (q (w 0x38060928a4c9a67 0x380e17582df04cd 0x1b626e1cdc30845 0x13e2702c5cb0fca) (w 0x32ec0b44e078966 0xb840604e09867e 0x383627e86aa9c17 0x28da43dc81b10f5))))))) (q (q (q (q (q (q (w 0x122c2764e0f8b1a 0x384e41588489c23 0x170a70ac3bd08a5 0x13a270bc4b30cde) (w 0x21ea70ccaa5093e 0xa4271487b8806 0x127c2714e1b89d6 0x387e20084509c3b)) (q (w 0xcea710c0f70b61 0xac43c14d099a12 0x389668a8aff1c47 0x1712713c04b09c9) (w 0x4241a34df59bea 0x20fa715c5c91c53 0x49c2e44e2d8bca 0x16540064e2f8976))) (q (q (w 0x38061868e009c63 0x5ca719c7731665 0x18a45164e358112 0x10dc6134e378e7e) (w 0x3f41e8833a9c73 0x32ec3f4833e9c77 0xafe15f8dba9c7b 0x12726c0cd8108a1)) (q (w 0x11c2574dbb8a2a 0x3906105834c9c7f 0x390e29385230d8d 0x391606180230181) (w 0x170a723c21306b5 0x1c3467c4e498cce 0x392e1dc884a99f3 0x13e2726c53b0991)))) (q (q (q (w 0x394630e8e4f8c22 0x3640a64e538b56 0x15562aa86829cab 0x1a6272bc403089d) (w 0x396e3318e598abe 0x6540c982af0159 0x310e40b8c42855f 0x15062a080510161)) (q (w 0x263272ec5390999 0x1a143444e5f8c6e 0x398644e88608d13 0x2182731c61f0b59) (w 0x380c67e4e658e72 0x399e61283cf1936 0x1c8c421c7f71085 0x322a735c47d1cd3))) (q (q (w 0xe9c5754c8b8eda 0x30be0268c2e9cdb 0x21e2737c73b0f79 0x1c843554ca19942) (w 0x260437989849ce3 0xab436982289ce7 0x22545ba4e7580b6 0x399e44f8e669cef)) (q (w 0x39e62e285390991 0x39ee3ad84a30d8d 0x32cc73ec42308e1 0x3a061048be69cff) (w 0x3a0e4be86ef1305 0x31ea646c48f1919 0x3a1e3908e858dd2 0x30aa744c6bf06b5))))) (q (q (q (q (w 0x7bc35b4e8b874e 0x1a8435b4e8d8e7a 0x3a4640c8a0a9d1f 0x171a634c2b118d1) (w 0x32342d64e938b1a 0x3a5602b8228991b 0x3a5e1f0862d1471 0x353a5dfc817177d)) (q (w 0x16342d54d4f8fee 0x222c6348b349d33 0x16aa74dcab9111a 0x323419e4e9d891a) (w 0x3a8615082289d3f 0x187c4334ea386c2 0x3a9e2bb87bc9d4b 0x2d6267fc1c519fd))) (q (q (w 0x3e46334b5987c6 0x3aae0938e929d53 0x3ab634f86e10d59 0x63e0c4818f02d5) (w 0x1a6253ac82914e9 0x1a843f54eaf8aee 0x3ace1dc8cc89d63 0x3ad62d580330b5d)) (q (w 0xcdc19d831116f9 0x3f41ec85b31d6f 0x2cee59d88749d73 0x16b275dc7751119) (w 0x1a5a75ec0fb091e 0x3b0644e8ebf8afa 0x1de4761c4b50da9 0x3b1e3b688869d8b)))) (q (q (q (w 0x287a764c3b919c9 0x157c3494ecb811a 0x69457e4ecd8cb6 0x3b46330888c9d9f) (w 0xedc1924ed38ee6 0x3b5e14281f49dab 0x219276cc7790db9 0x12342d84edb87c2)) (q (w 0x200c31688689dbb 0x387670d8e1c9dbf 0x3b8675385770e7e 0x200441983df10c5) (w 0x20cc5684ee38e8e 0x3b9624686b895a3 0x1a6264ac8031929 0x14e42e34ee78ace))) (q (q (w 0x144c2d84ee98b8a 0x36fc2d74eeb8b5e 0x3bb616584509b7f 0xe8e1d1839d1115) (w 0x16b2777c82914d9 0x6ec34c4ef18c3a 0x170c02c85c49de7 0x3bde28a87509deb)) (q (w 0x130609184c10b91 0x1ada77cc1230b95 0x15c2e34efb8e72 0x3bfe0db86949dfb) (w 0x3c062a386370d21 0x3c0e39c873f0939 0x388e4438e231115 0xc0c3fd83670649)))))) (q (q (q (q (q (w 0x73407289209e0b 0x3b72783c323064a 0x200c6a04edd900e 0x2882784c58d1a83) (w 0x209c4c64a21902a 0x3c362b084ec9e17 0x3bd2732c8011cc9 0x197c5354f0f8fc2)) (q (w 0x3c4e2b586929e23 0x3a7278ac75914e9 0x12342d64f178b1a 0x3c6e2c885ae9e33) (w 0x37c278ec1ab08a5 0xa8c3dc4df18e72 0x3c8614487529e3f 0x1a4a791c5911db9))) (q (q (w 0x19545634f258cc6 0x2a3e4508a8e958f 0x113256cc80115b1 0x200c74b4f278806) (w 0x195c41c85f29d2f 0x14cc29a888c9e53 0x3cb677a800c9e57 0x16ac797c7e110c1)) (q (w 0x3cc6401850d0a22 0x1b6a799c4150695 0xef459b4f358972 0x18940db8692966f) (w 0x3ce6201834a9e6f 0x1d4a779c6651de5 0xb343ca4f3b850e 0x3cfe1f383289e7b)))) (q (q (q (w 0x3d0641983e715b1 0x37ca7a1c5610f75 0x12342714df39122 0x3d1625985610e22) (w 0x1c6a7a3c7770f69 0x12d42754f49845e 0x3d3629984e49e97 0x170a7a7c7730f75)) (q (w 0x163469f4f518992 0x3d5610e82569ea7 0xd8a54bc803152d 0x164c2e24f5787ee) (w 0x3d6e3f286b49eb3 0x1ad27aec83317bd 0x1f6c3f286bb1dae 0x3d7e2bb84ec9daf))) (q (q (w 0x33727b0c21b04ad 0x200c2d54f63876e 0x224c5164f658c3e 0x86c1af4f678c3e) (w 0x3dae27a86789ed3 0xcf27b6c6370d25 0x37027b7c30d1012 0x10ec1b14dc18cc2)) (q (w 0x3dce1be833a9ee3 0x3dd61be81e91edd 0x95a7bbc06f04ad 0x13927bcc70f00ea) (w 0x145424f4f7b80e6 0x38ca7bec4e31c36 0x38ce44b84f30aca 0x2cd41e884351769))))) (q (q (q (q (w 0xbb41708bb584ce 0x17142628e309eff 0x2240b54e318b92 0xa9c3c24f818c4a) (w 0x29de16c8a769f07 0x3e1610b82db04b1 0x13b429d804f0999 0x16a424f4f8789c6)) (q (w 0x176c27845a98066 0x1db436d4f898a12 0x10342098a7e9f17 0x3e3e01a81f49f1b) (w 0x8327c8c3e712ad 0x3e4e36386cb0532 0x39ea7cac6a114a9 0x6f464c46eb8dd6))) (q (q (w 0x3dc45d4c999136 0x164c5634e7b8b22 0xe740a54ac78c26 0x157c2b584f89f2f) (w 0x1f8460788689f33 0x27c2607c7e50fb6 0x2dd27cdc6ef0dfe 0xe541334f9d9572)) (q (w 0x3e7e4328861050e 0xcae06a832b062d 0x3e86016802304a1 0x3e8e018802504a1) (w 0x3c5a5fecbfd0649 0x164c7244f17900e 0x2b8e4148ae29c93 0x2f1a7d2c3c31099)))) (q (q (q (w 0x315437889f10972 0x3e527d3c6df195e 0xf844314f958e12 0x29927d4c7d90fbe) (w 0x1f943ec8a658c3a 0x3eb613988529f57 0x3ebe15985430f05 0x3eb61e18fad0645)) (q (w 0x12c2610c7e31841 0x3fc6734fb18a46 0x49c5404fb39016 0x3ed60d0844e9503) (w 0x9412b4fb7877e 0xa8c1294fb983ce 0x86406c812a9f77 0x2fee1108bfa9f7b))) (q (q (w 0xcf27dfc58d1db9 0x7bc5b44fc18fd2 0x10545108cbc9f87 0x3f163b68b74997b) (w 0x31927e3c6a11b2d 0x145424d4fc98806 0x223c3f085ca9f97 0x3f3e31b8bbe9f9b)) (q (w 0x3f46414863b10e5 0x32cc5b084231805 0x1dcc7a14c039cfe 0x87425e86d89cff) (w 0x3f4e0f1825a9e87 0x2afa7eac5110d69 0xa243a84abf874e 0x189c4324fd78a3a))))))))) (q (q (q (q (q (q (q (q (w 0x3f6e3f085b29fb3 0x21927eec0e516dd 0x14cc34d4fdf8c5a 0x32163718c849fc3) (w 0x126a52bc6a114ad 0x15c43de4fe3806a 0x15f434c4fe58e7e 0x3fa62c68c949fcf)) (q (w 0x222a7f5c3e11555 0x201c6aa4fed904e 0x35562d781730b5a 0x294a7f7c8070b5d) (w 0x15e46a34ff181ca 0x6442a04ff38382 0x150628e8f208323 0x3b8a2d4c5130b51))) (q (q (w 0x22447e24ee3912a 0x3f1644f8fea9e43 0x33c2674c37d19d1 0x1b8c6d44cf1912e) (w 0x2d664048b589b53 0x3cc274ec8071d39 0x20046f84f318a1e 0x2a3e4028a8e9be3)) (q (w 0x3d026a1c80b1a85 0x1c347c24f419122 0x3e060e08f809f0b 0x243252bc70914ad) (w 0x206c69a490d8c2e 0x2b763708adc9a6b 0x24a2665c8211995 0x1bd462949298ffe)))) (q (q (q (w 0x314e4198cd48deb 0xafa66ac80b1bdd 0x1c047d342bf834a 0x2b8e3fd8ae29bdf) (w 0x246262dc37b18b5 0x224c67b4919912e 0x377e27f8dde99ef 0x38ea6a2c81b1a89)) (q (w 0x201468c4e3b9016 0x300e44c8c029a33 0x33fa6e1c8991b85 0x202c75c4cff9142) (w 0x353e3798d4e9d73 0x35fa488c7ff1221 0x21143534d7f8fee 0x21161648e148d4f))) (q (q (w 0x3b8274fcb671d3d 0x98417f4ee1913a 0x2408342fd85fa 0x13dc33d4105820a) (w 0xde449a41078cee 0x19de3738dcc85ff 0x335233dc81715b9 0x20647e84add8b22)) (q (w 0x33663fa8cd899ab 0x3a7a6bfc4ff1afd 0x1bec4f44dcd9016 0x3445ec4e9f8de2) (w 0x3e9e0ea8a5297b3 0x3f46289851702dd 0x1aba7f5c1e11b19 0x3fd634f81d50ffe))))) (q (q (q (q (w 0x2a7a79fc6271e7d 0x200c31680fd0b6a 0x3a0e3478e829fef 0x3fd2580cb011279) (w 0x3f5c0b94ff58dc6 0x3240228b029faf 0xc9c1918291071a 0xc0c589834d046e)) (q (w 0xc8a7fcc205103e 0xc0c7fc823704da 0x441934ff9840a 0x3fe611c83031ff2) (w 0x2bfa7fdc1db064d 0x225c75f4ffd9126 0x3ffe102834c9d7f 0x5cc00481b70299))) (q (q (w 0x400665d81f702e2 0x400e41a861b153d 0x219a802c6a30fd5 0x15e434d50078a2a) (w 0x402e2898fe2a013 0xa445aecb5d0d91 0x129436342918526 0x20cc3f544a58d3e)) (q (w 0x1d041f28866a01b 0x18840e1869aa01f 0x194a808c8a30aee 0x1aaa329c8dd122a) (w 0x2a1c2d749158e4a 0x40562c985caa027 0x405e087830b0699 0x277280cc49d0b65)))) (q (q (q (w 0x25ea31ec6410c7a 0x18f631e896f0c76 0x27044f586f91389 0x27063bd86da92df) (w 0x406e40988151339 0x223a80ec7231d59 0x2c3460c501f8ef6 0x2f365e686dc961b)) (q (w 0x21a27f0cfe10d29 0x19742e550218c4e 0x15c43128696a047 0xa3c14c8794a04b) (w 0x2f962178be4a04f 0x3dca2c5c5dd0b15 0x10c08c45dd861a 0x172208cc34b0692))) (q (q (w 0x17227b9c05700b6 0x38c2814c04b009e 0x40ae004865f023a 0x1ab4283872714fd) (w 0x12e45e9502d8d5e 0x105408a834697a7 0x3dee2478f7aa05f 0x40c6417864310e5)) (q (w 0x21d2819c1bb0325 0x192453f4a219442 0x159c27c50358c86 0x35ce4498d72a06f) (w 0x83a3e3c7c716d5 0x113a5b5c8b911aa 0x40e620481a906ea 0x171c29c85e10cf1)))))) (q (q (q (q (q (w 0x3f1e3838fc6a077 0x1a8410d87090dad 0x40fe03b892ca07b 0xc4016814d02e1) (w 0x22b445f41718012 0x233e45c88cea083 0x234c106504383be 0x15b43d9420d91b6)) (q (w 0x186c27c50458e7e 0x2fba317c62f208f 0x187c49f4bef97c6 0x41262e785cd1286) (w 0x412e2f0853f09f1 0x290c28c8ddd1cee 0x370c1ed88051ac6 0x412c68a4dc39b9e))) (q (q (w 0x290c28c88951cee 0x373e1ed88051ac6 0x412e1a687d10d91 0x13e2824d0491485) (w 0x2bfc2f0904d8cda 0x413c8248940a09f 0x358c5218519112a 0x37d2827c3db100a)) (q (w 0x250419c87e90622 0xa1482788852092 0x10bc1ed88051ac6 0x37d66e784230852) (w 0x250c824c5d3127d 0x414e309861720a3 0x13e43bc8d1f128d 0x1bcc6fa8a6320a6)))) (q (q (q (w 0x25148278757102a 0x10a421189391dc6 0x14646e189491b9e 0x20141ed8a431ac6) (w 0x47c2e24d1f888a 0x144c8034d638b2a 0x219c41a86309b87 0x7541934dcf90c6)) (q (w 0x96401382529beb 0x2b6e3f18adaa00f 0x15664a485591279 0x27d2652cca51269) (w 0x1b6a827c80f1022 0x243c307505396aa 0x6c821505591b2 0x1ae2821c323064a))) (q (q (w 0x14943c8505783e2 0xfaa82cc75f10e6 0x2d4282dc26104ca 0xa4c3b3505d86fa) (w 0x336c1098b208ecf 0x3b45c5505f86c2 0x2ae444750618c16 0x2561448094a0c7)) (q (w 0x26ec4de85d51391 0x419601284e49377 0x3eca833c48f0b5a 0x13c2634fb386fa) (w 0x41ae38286d6a0d3 0x3be2836c1d50479 0x8141a4506f898a 0x41ce102823aa0e3))))) (q (q (q (q (w 0x41c6408830320e1 0xdac514507586ee 0x28664148a18a0ef 0x282c83cc64717f1) (w 0x3794366507b90ea 0x41f63958a7e9bcb 0xd72839c37120e5 0x29fa74ac35b1d2a)) (q (w 0x71434d507f8bb6 0x1adc7c786b4a103 0x420e2c487d49f1f 0x24d2842c0e519b1) (w 0x68457e50878466 0x422e08a887aa113 0x423601980d30019 0x3d92847c7c70691))) (q (q (w 0x163475a50918b1a 0x1712849c61f1006 0xdbc7934ac5958a 0x42562de83469e4f) (w 0x425e13882750d59 0xd6a84cc6211b41 0x3bd47a8509b8fba 0x8146bc8aeca13b)) (q (w 0xef453f4d79902e 0x22c4462509f875a 0x410403448b18616 0x77446688da918b) (w 0x20ac2fd8848a083 0x428e31b908ea143 0x423a852c205068d 0x100c40b8d79212a)))) (q (q (q (w 0x16c77e5095840a 0x429e02d84c89dfb 0x3ab2854c75d14fd 0x42ae3fd872303aa) (w 0x2862856c8291095 0x17dc5fc4a198806 0x42c611886c8a15f 0x42ce393872514fd)) (q (w 0x132250cc8171431 0xc40fa405580aa 0x42de1828322a16b 0x42e631f876310e5) (w 0x2e4a85dc6211449 0x2e4e2c883150236 0x1abe0eb84830d5d 0x29d285ec3fd1b79))) (q (q (w 0x15e4349478b8f16 0x430614a823aa17f 0x430e46d82031165 0x2122862c2cd0899) (w 0x212a863c82b0bb6 0x281a864c82d0762 0x9b453f50cb86fa 0x433e07d8d54a19b)) (q (w 0x434634f847d1a9d 0xef4869c2c90899 0x435e1bf8474a1ab 0x113a86cc8d711a1) (w 0x13fc3c850db87ee 0x83a27fc7291092 0x43663b0820fa1b2 0x237a7f7c0e51fdd))))))) (q (q (q (q (q (q (w 0x435a86ec40707fa 0x301c63250d7884e 0x193484550df8eb2 0x436686c8878a117) (w 0x1ae25c7c0fb171d 0x1b3226cc4df09b2 0x5ec22744df83fa 0x438e0d2844ea1c3)) (q (w 0x2efc872c7c90d91 0xa7436450e78eb2 0x19c46d250e9852a 0x2c4c1188322a1d7) (w 0x1446350ed889a 0x205483b40058232 0x75434f8ff88233 0x3fe607788b2918f))) (q (q (w 0x12c401f80470475 0x14b42928794807f 0x35ce3328d72a1df 0x8a2878c8931a29) (w 0x43ce0cc80530556 0x3f6644e83e71fb1 0x43d621d88971119 0x371e3f985fb1b8d)) (q (w 0x3e4287bc72f1095 0xc40814f9187b6 0x346287ccd851b1a 0x40c287dc3db1142) (w 0x209c43950319026 0x227479f50fd90d2 0x43fe416884a9e7f 0x44060da81c312e1)))) (q (q (q (w 0x440e0ea83b70641 0x44161da81d90641 0x2b4287bc3bd21ed 0x2534498894b1126) (w 0x24ca568c9371286 0x138a883c9391ae6 0x3432884c70b0aee 0xc2446f510b87c6)) (q (w 0x1ce438887bca21b 0x444632b84f8a21f 0x43fa6ffcdff0db5 0x80453f50ff875a) (w 0x89436c51138952 0x209c6d7835ca22b 0x107c21282669b5f 0x8f288cc35d222f))) (q (q (w 0x1e42008c0110036 0x236a291c5230a56 0xed419042bb8576 0xa6446d511b839e) (w 0x352e4188d4aa23b 0x21e288fc26f0479 0x1db464f51218ec2 0x17ec48051238e0a)) (q (w 0xb1415d51258c12 0xa3c46282388577 0xaee45988db0576 0x236a162c3b1216d) (w 0x8da85bc3fb080a 0x223a15dcd130576 0x26c2689c1990a86 0x279a893c89d113e))))) (q (q (q (q (w 0x224c4d851299142 0x44a44dc512b912a 0x1db444449b9a256 0x1a843b6906aa253) (w 0x44ae214888aa0d7 0x33a896c2050d99 0x1ad2099c133021a 0x1dec7fe512f8fbe)) (q (w 0x44ce38286b4a263 0x7d2087c10f1a4d 0xb343cb4d278e8e 0x5540a9844ea26b) (w 0x44de413888682ab 0x24e2899c6a12265 0x2d8419b913986f6 0x35664168d58a277))) (q (q (w 0x44f64a181bd1265 0x11b262dc8a318b5 0x4841b0513f856e 0x343c5f98852a283) (w 0xa5453a4bf38e46 0x35dc49c51438532 0x29fc2058652a28b 0x1f3442546539f1a)) (q (w 0x1fcc30588529f1b 0x441e883894ca28f 0x138a48bc25f122d 0x22644f151498e1e) (w 0x14543aa514b9136 0x3f9e0e28fe6a29b 0x108a7c5c70d1f15 0x6f44a7514f87ae)))) (q (q (q (w 0x108a880d10112ba 0x4546238847705c6 0x1c4c0f2873d0d6d 0x79439e86b8a2a7) (w 0x20428551558e26 0x45661e78a76a2af 0x456e2118a7708e9 0x11dc238841f14ed)) (q (w 0x326c53b8cfca2bb 0x3aea67ed15d079e 0x33828afcb07087a 0x6047de4ce1861e) (w 0x99c18983a506b6 0xee44294fbda0be 0x410c135844ca2c3 0xed446f51638646))) (q (q (w 0x188c27c51658752 0x1dec3bc8f9f22cf 0x224c4198ffd1a2a 0x1c4c39c86b8a2d3) (w 0x45b621e888ca2d7 0x45be49880ed126d 0x223280fc43d203d 0x1c5c75351718eae)) (q (w 0x45d61b78938a2e7 0x28fe448915f147d 0x457e179871704b1 0x391a885cb592215) (w 0xf4454651779572 0x24b2546c4391572 0xf748ad5179834a 0xf3644d9151079a)))))) (q (q (q (q (q (w 0xf7616d82e704cd 0x25aa8a8c13b04cd 0x77a8adc1b70386 0x441c4a5517b9196) (w 0x20240f4905ca20f 0x10dc2188266a2fb 0x70c1f0915ca2ff 0x456486b518186fe)) (q (w 0xb641718fbca1af 0x13c27dec42908de 0x104255817f026e 0x12ae29d88868083) (w 0x2c1a82fcab920bd 0x411443187bd054e 0x4116402873f0ada 0x456610a80a700b9))) (q (q (w 0x328c1c28110cd 0x24c48c2c0f301f2 0x462641585dea30f 0x462e2bb87170f75) (w 0x1c343b682e70f69 0x463e1868f68a31b 0x1c3c7b487e714a9 0x464e1688cc6a323)) (q (w 0x462a8cac7210d59 0x465e17887171f0e 0x45728ccc2192281 0x308c54850d7a1ae) (w 0x4602611c80507b6 0x6f486b51819142 0x1c4c0fd50d79142 0x21d28cdc25104b2)))) (q (q (q (w 0xa8c128519d8ec2 0xa0c0fd519f960e 0x468612a8d47018a 0x468e7ca8bf72079) (w 0x11328d2c2730645 0x2e8486e88750f1a 0x469e41483b91096 0x46a643a87670899)) (q (w 0x468603b85792341 0x46ae4a590d71275 0x2ca28d6c5650d2d 0x2d141334b299146) (w 0x35842264b45a2fe 0x46c63b08792a35f 0x1c4c39c8801225d 0x460449851b39cca))) (q (q (w 0x7ec12951819296 0x2acc8c851b5a00e 0x46462b087869567 0x11ca8dbc40d11b5) (w 0xb645f151b99c06 0xda8aed15d180a 0x25722a0c6b90a82 0x13928ddc60b0c02)) (q (w 0x22f28dec56b0916 0x46fe1868b672232 0x2da28cfc335233d 0x1dc8af51c183ca) (w 0x470e3b886d6a2bf 0x333c43085110d2d 0x471641988930cca 0x301a8e3c89d1cc9))))) (q (q (q (q (w 0x1d1c1334c078eb2 0x472e289849aa393 0x19f27aac70f1ea9 0x12842df51cd89ea) (w 0x6fe0df846ca39f 0x1ada5afcb5f1701 0x3e8a5c0c6bb1f96 0x35848d851d1845a)) (q (w 0x1adc0198fcaa3a7 0x1bc7aa4fcb8d76 0x1d7410486c89eab 0x41f6394907c8ebb) (w 0x18548eac62509f1 0x47663e4902ca3af 0x254e4a983e11315 0x1e4a4c5c29910e9))) (q (q (w 0x223a8edc7970a4e 0x189c77f51dd8efe 0x32e66fc8cb89dff 0x3ff26fcc1c322b9) (w 0x122435c515d8ef2 0x178431851df8e76 0x46be20391aea3c3 0x251a8d8c2c12361)) (q (w 0x1d5c36d51e38cf6 0x6647d7888ea3cb 0x7946518254a3cf 0x47a6150822c9947) (w 0x3d828f5c25b04ae 0x17ec53f51ed8e12 0xa5420d51ef8c12 0x1cce6c987328837)))) (q (q (q (w 0x1a6a6c9c43706c5 0x15b43de51f18ae2 0x37e61bf8df8a3e7 0x24c21e6c1c30799) (w 0x82c58151f58c16 0x47e62ad8794a3ef 0x3ce618183671e71 0x47ee31383d514e1)) (q (w 0x40f28fec4091599 0xb6455051ff8ef2 0xc4c8e18266a403 0x480e8bf83630fce) (w 0x1d14244912f10c1 0x445c237512f9002 0x48161bf82f10e82 0xdfc67e88331f79))) (q (q (w 0x112e22587969f7b 0x21928b3c61322cd 0x184c7cf520787aa 0x20cc68a91692262) (w 0x249e4938932a2d3 0x1ab2904c2a31541 0x108a905c69f03aa 0x14fc68a4ee39dc6)) (q (w 0x3a52906c8331112 0x2442907c35b1682 0x2d8a908c321157e 0xab43c14b639976) (w 0x48563b786daa427 0x1eea90bc49f09cd 0x1d7c8ec52198ede 0x352c43c88770ec2)))))))) (q (q (q (q (q (q (q (w 0x1ad469386baa3b3 0x7cc35d4d279002 0x15843de521b8922 0x20d4701848909f2) (w 0xddc49a521d8d6a 0x3bee4008efaa43f 0xd6a62acc551ce5 0x29dc12c4e738626)) (q (w 0x37c43ef921ca443 0x487639c880115b2 0x1b5a911c77b1ced 0x1bec4a252258ef6) (w 0x24d43808948a44f 0x260c38089f0a453 0x48b63ab8d34a457 0x2060ac808102ad))) (q (q (w 0x1b6a0abc83716e1 0x108c9114159896a 0x4872911cc9b07be 0x17c272521d8e22) (w 0x435e1bf90d6a45f 0x443a918cfeb222d 0x12c03d510f8aee 0x48069008472a467)) (q (w 0x46d61bf82132369 0x48d64f586e913d1 0x48de3da87711935 0x48526f8cdf11c05) (w 0x1d048c65215896a 0x99c5aa9224a31b 0x2c462448b10a44b 0x219290cc5612431)))) (q (q (q (w 0x1d0413352398c36 0x20dc6e588672477 0x1ed291ec8650fbe 0x17ca91fc74104f6) (w 0x49063ed87d70282 0x13e2761c76f1d85 0x1dd47ce52438e7e 0x360e3738d82a48b)) (q (w 0x21a2923c7770f65 0x2fe230dc8350c36 0x492643b887307fa 0x99a21ac435148d) (w 0x1f7c41b8a479b96 0x436e0ce90daa497 0x3e72747c7051d1d 0x1e0c5ba524d8ef6))) (q (q (w 0x493e331869096eb 0xa9417b52518abe 0x14ba929c0c5017a 0x45fc482409b8136) (w 0x495645c91648a5f 0x30a92bc511199d 0x48345ba52598382 0x496e1ca83ea96eb)) (q (w 0x2a4a92bd25710c1 0x8846c94a93904e 0x1d1c8c18b689b27 0x460e3bd8bfa96d3) (w 0xc8a854c75b2151 0x17bc2cc525d839e 0x2c6c1d280e181c2 0xbc04b45ef8626))))) (q (q (q (q (w 0x25628e8094812f 0x3eca80ac6672029 0xdf48c74fb3861a 0x477e38891dea31f) (w 0x370290ac70b2429 0x226c5f24dc19126 0x3f9644e8fe497cb 0x298280bc821202d)) (q (w 0x1fbc591525f901e 0x3f664028fd89647 0x446a087c821021d 0x6dc85d511b86e6) (w 0x3ce640d8f38a177 0x443a90dc8092435 0x1c2c761510f913a 0x37ce3388df29d87))) (q (q (w 0x3e9239ac26f0e69 0x1ffc7fd4fa58ff6 0x129640e84a49ff7 0x44b2839c6f120e5) (w 0x1ff4357512d903e 0x2e863fd8ba08d5f 0x4ca85cc8172171 0x1fdc60d41338b12)) (q (w 0x2ca60e18b289837 0x4582725c7fb1c95 0x207c3ae51618ff6 0x33f61bf8cfc8ebb) (w 0x404a7d6c7fb1f59 0x1fec83052619016 0x35e61b68d78a0c3 0x3382931c81b211d)))) (q (q (q (w 0xdf45464ce1861a 0x481644f9204951b 0x3b82873c81721cd 0x1fbc4264ee1a21e) (w 0xa461048290a4cb 0x36ba84ac36d2129 0xcc48cf4daf8fc6 0x482e373920aa33f)) (q (w 0x335a44ac8951f79 0x203c5104fbd86ce 0x46860e091a09443 0x49225f9c7f117e5) (w 0xf9c5415249902e 0x374c19d5267900a 0xf9c07e88050c5a 0x129637284a49ba7))) (q (q (w 0x4182759c3731d65 0x207c1485269878a 0x49ae44991688523 0x469a5f9c6f317e5) (w 0x44c47cf51a78ff6 0x189c68c51319a2a 0x184c348526d87ce 0x233c0ee526f8cb2)) (q (w 0x219c41b923a919f 0x49c61ea923b90ca 0x49ce2b087770f75 0x288a93ac64d23f9) (w 0x6dc77f8fe11816 0x3e1c3d94a238c4e 0x49e63f18362a4ef 0x13ac36d85370f09)))))) (q (q (q (q (q (w 0x12f410e805d22b2 0x456613a87928a6f 0x317e8bf8c5f1689 0x29a251fc665147d) (w 0x1bb411b4d3d9a7a 0x1dae5a4876aa4f7 0x13925a4c13d0329 0x6b4498527d8b52)) (q (w 0x20141e98beca4ff 0x19cc21e91dca503 0xa8c2f0888ca3bb 0x1c4482287b50c62) (w 0x1dd47a08e650e72 0x22444198ad9160e 0x20dc14290009e83 0x400680188671b22))) (q (q (w 0x48ba822c5670d2d 0xe5421f52838942 0x2a7a942d05b16ea 0x2a7e1f386272002) (w 0x3f5c0b98b632041 0x22741f38627100a 0x1d2c27c4a9f953e 0x25f65de897c8e97)) (q (w 0x3a7c4c086e31305 0x2d8e37889469307 0x489c49a5001926a 0x1ba43788984a043) (w 0x25f437c8980930b 0x1bc44fa497d977a 0x1c0c4c04bbd9312 0x143424d52278df2)))) (q (q (q (w 0x1dd43d9528789aa 0x3d0456c8577160e 0x3d0639c88331122 0x4a2630986590d29) (w 0xd72792c55f1e49 0x12f4006528b8fce 0x3c848c68ab8a51b 0x29cc4f04f219122)) (q (w 0x2514371894694e7 0x2c1c6988266a31b 0x41a48294d31900a 0x3e1613287711f0a) (w 0x2192675cceb2469 0x4892829c7df0fb2 0x2ae41ad87e70626 0xac48d152258436))) (q (q (w 0x48d61ba8936a347 0xd6a947c1091e71 0x217c69882131f76 0xc340f486b910b6) (w 0x216e8be83e506fa 0x270e4e286e91385 0x2ff24e2c1d52421 0x1ffc882832103b6)) (q (w 0xf601e821083b7 0x398a5fec835199d 0x12345788d270062 0x1a4a693c6a10e0e) (w 0x16445514fbb8ace 0x488c51c521181ea 0x4a463b887ba9473 0x2dec949c0310b59))))) (q (q (q (q (w 0x11a494852958932 0x29e4385923d1936 0x4a5e450861f0aee 0x28b294cc70b2479) (w 0x33364018833199a 0x27aa94dc91112bd 0x2e324cac9951222 0x113c19289eb87ee)) (q (w 0x4a7648889ee971b 0x24427efcfdf1261 0x1c8449e8945244e 0x24d443392990652) (w 0x372615c8dc8a44f 0x4a6644e889113cd 0x265294fc6fb1221 0x1d1c2a38c55226a))) (q (q (w 0x18dc5a986970e82 0x1f843f18daf06be 0x3a9482988650e42 0x2b2a4cac61f1006) (w 0x75458f832703fa 0x20c07d81729597 0x45940e988b8963f 0x2d4e051819883a7)) (q (w 0x1c1c5784daf8cc6 0x4042d752a18d42 0x11c49048476a547 0x29c44ca894ca413) (w 0x187c4018935194a 0x30fa4cac3891276 0x754952c9451a4e 0x4aa61d392a78642)))) (q (q (q (w 0x24d46528813132a 0x173c4a18939126e 0x265608485cd127e 0x459403388c90361) (w 0x11448ce823b076e 0xd7c1fb81fd089a 0x21a43f1882706ba 0xb340ba852f0e8e)) (q (w 0xc9c3b081d280cf 0x193422687cd10f2 0x44c086817918c6 0x43616687f515fa) (w 0xe9c19289eb0899 0x24f4086893300ce 0xb3456589451a4e 0x22744a692291292))) (q (q (w 0x329440989951126 0x24e449b87f5126a 0x173c4a1861f1006 0xe2449d85cd127e) (w 0xb3453d41138212 0x489c3f1894906ba 0x24d449b8ca510ca 0x24ca0d8c3891276)) (q (w 0x22740db8949021a 0x29c40d88931129a 0x6745c683a7076e 0x24d465281090226) (w 0x200c49c89370fea 0x250c2e6893f0c3e 0x4361c4893b0b9e 0x24cc3a38e3904cd))))))) (q (q (q (q (q (q (w 0x48a44888c63128a 0x1c843f18827106e 0x3a944329227129a 0x187c401893514e2) (w 0x4a9a089c5cd127e 0x250c2e6893f194a 0x6c649a89370b9e 0x251469380671279)) (q (w 0x253449a89371596 0x250c401861f14e2 0x1df411082b480cf 0x22c27c82fd04ce) (w 0x6340c58083011a 0x5b40b9813d0276 0x48408d800d01f6 0x24ec4a1861f00ce))) (q (q (w 0x23e401f40679292 0x14ac3b085d111be 0x19343e588790b7e 0xb344098c630812) (w 0x24cc0db8066807f 0x22749148949007e 0x29c40898931129a 0x6c41d383b70752)) (q (w 0x24ec1c4911b021a 0x24d465288130d82 0x200c49b87f51272 0x250c2e6893f0c3e) (w 0x2444952403f8b9e 0x3a9491387212452 0x228449a8937194a 0x24fc4a1861f1006)))) (q (q (q (w 0x250c01f92a90b9a 0x24dc49a8939127e 0xfe2e68ca50b9e 0x94c803828503f5) (w 0x23612f841c80cf 0x28f2086c2a304cd 0x13b2089ca790312 0x3ad494641b18ad6)) (q (w 0x1f9c3f4831514aa 0x21a40178fda83a7 0x6dc07d8fd702e6 0x48143de42fd8c3e) (w 0x31a45fb441d85e2 0x414c3f186d714aa 0x2dea297c21b10ca 0x3d82464c6a103d6))) (q (q (w 0x341a9917f03c6 0x40f24cac1210236 0x2d5c91f49eba346 0x493252ad20306c6) (w 0x187c44991fb199a 0x1fa467a8ada9597 0xf0446f4b578fc6 0x143424e4b8d875e)) (q (w 0x22569118894994b 0x1cfc6a087e11cc1 0x224c332913099eb 0x6844984d419066) (w 0x21044a691071596 0x14da71cc8031272 0x14de387812100de 0x3449880d11729))))) (q (q (q (q (w 0x160c1928eb5076e 0x48440064b958fa6 0xedc49882fd1faf 0x3217ec803074e) (w 0x1c3c4648e9d0b22 0x44c607d8fd6a237 0x1a4c2758637239d 0x6ac496857900ee)) (q (w 0x2d3c5ca91311262 0x1fd440988030a6e 0x24fc387819d0c3e 0x123c9464b958b9a) (w 0x1dc90884ed09d6 0x68449689310af2 0x24ca898c70f034a 0x174449e9131172a))) (q (q (w 0x24fc71c886d1272 0x29e461f4b958b9a 0x187c0ce8b95113a 0x9525cac5cd127e) (w 0xadc16881cd207e 0x446c17e84530642 0x252430f821b0a6e 0x468449642fd8e1e)) (q (w 0x48d457e8ce3056e 0x446a71cc4091292 0x24c281fcf95097a 0x38e466e911b876e) (w 0x1c3c81f82fd1266 0x24e410d85d1127a 0x2e542e6893f0c3e 0x21b401f8937246a)))) (q (q (q (w 0xd8c089893285fb 0x74c22783f70812 0x48f41d385d1127a 0x86c17e889d0e1a) (w 0x24fc30f88031272 0x24dc91a8b950b9a 0x1046004113807e 0xb04470832503b6)) (q (w 0x1d144a284530592 0xfac27c838b09f6 0x198432b83a71262 0x2b2c66689490c6e) (w 0x224c9358f6714e2 0x44c4a691071e42 0x24e401f8841172a 0x24dc3fa88131006))) (q (q (w 0x24fc30f893b246a 0x19642f940418b9a 0x3eac7b284f9211a 0x2d3c36b87df0fca) (w 0x364c79285370f0a 0x1c3c89881d31266 0x86c0ce85d1127a 0x173449f861f1006)) (q (w 0x24c2089c86d0212 0x11441db82b72342 0xfdc671892d089e 0x1c3c81f81d306c6) (w 0x252408985d1127a 0x200c01f89390436 0x24fc30f9235126e 0x24ca089c1090b9a)))))) (q (q (q (q (q (w 0xc043e68c6314aa 0xe9c3fa8813064a 0x44c44e870d247a 0x200c01f89390436) (w 0x24fc30f9235126e 0xd8a089c1090b9a 0x33341f58ab90626 0x25344498a711596)) (q (w 0x187c02081090226 0x200c01f89390436 0x10649d85cd127e 0x250a089c3050649) (w 0x10602082fd8b9e 0x33f40e9845706b5 0x4a5c450861f0a5e 0x173c49e89430e1e))) (q (q (w 0x24fc401821b0ba2 0x16dc44a837f0b9a 0xfe01f89390082 0x402020c57909d9) (w 0x16b43f085911db6 0x1234450861f1d3a 0xfae3ff8df483a7 0x6740d590091259)) (q (w 0x288c49883b7089e 0xdac1818ccb1266 0x250c30f85d1127a 0x100c2e6893f0b9e) (w 0x200c6a089268a5f 0x14de2e6893f0c3e 0x43623ffc3b51f79 0x2c6408b85bb1b2a)))) (q (q (q (w 0x25243ff84031e72 0x1b04117852f113a 0x173c4a18537129a 0xfac4a2452f8fea) (w 0x250c29789351a4e 0x24ec2e885cf127a 0xdac18185cd127e 0x2daa297c937007e)) (q (w 0x10c14c89451ff6 0xd2c08788750e8e 0x48041fb84211626 0x219c1c28827045e) (w 0x44f41d3920910ca 0x20845158cd91266 0x24fc40183030686 0x14de49b836b0b9a))) (q (q (w 0x4a243ffcc0b09f1 0x19fc499913d1cb6 0x14dc4a648219142 0x19fc450861f1472) (w 0x173449f88030d82 0xfe17e852f007e 0x3f8434d8f3109f1 0x19fc499913d2512)) (q (w 0xedc7ef452f8c3e 0x481a29bc803074e 0x289a44ac8030c5a 0x200c55185ad19a2) (w 0x13cc8e649278c5a 0x29560e08ec09447 0x4822565c49309f1 0x2dae1f088a10386))))) (q (q (q (q (w 0x249e3168f19124d 0x19d627984f50ce9 0x3c25cad1931259 0xc8a456c8ad1186) (w 0x29ea668c8ad0036 0x1a4c166835b033a 0x1c3c29f89350712 0x12f411286d90dba)) (q (w 0x24ec91a8ec31292 0x16ec0fe8ca094f7 0x24e479c84031632 0x334c450893b14f6) (w 0x121c7cc84f91d86 0x3c643f487e50b1e 0x187c64a8e63097a 0x173c49e8943169e))) (q (q (w 0x24dc01f80e50ba2 0x16ee4a685cd127e 0x29ee20981ff1625 0x2b2a650c60514fd) (w 0x398c66986610cae 0x200c449926b1232 0x39449f85bb05fa 0x44d201fc5cd007e)) (q (w 0x218434d87210a8e 0x2184189834e8b77 0xd3e93c836310ca 0x2466286853509f1) (w 0x2434669c57109f1 0x349e53c869b1fc2 0x271449580e51a01 0x3f741904d019006)))) (q (q (q (w 0x24926a0c1d51256 0x3ac45c492591c2 0x12747b24df581ce 0x2e366fa8b8c9c73) (w 0x33ea6fac8011d1d 0x1fc13b4ec18606 0x1c447ad8edc80ff 0x9de4018739091a)) (q (w 0x35b2790c0eb1ff5 0x16aa6b6c321060e 0x3d6e40186170b1e 0x3ffa00bc01703bd) (w 0x11e46c54fab8606 0x3f7e3f4835a9fbb 0x27127fdc0e51545 0xe042374fff81ca))) (q (q (w 0x78419c503f85e2 0x98c22150d98702 0x36ec2d9444384c2 0x16cc0048dbaa20f) (w 0x24ca195c32b062e 0x19dc49c5131822a 0x13e28b2c935128a 0x10f47cf51938e8a)) (q (w 0x1f7c56c51a19066 0x2c0e0ec8b0295b3 0x3b6e401862d1db5 0x39948d988351595) (w 0x46ce30b84f8a347 0x28b466785150b59 0x24a2516c8331006 0x1c842d9892988f2)))))))))) (q (q (q (q (q (q (q (w 0x465473051cd8fc2 0x340467d87e10fa2 0x34060ea861f1006 0xe9c75291cd10c9) (w 0x200c4e280e51a02 0x119c6934d018c3e 0x1f842d54d278c3e 0x473629f87b8a32b)) (q (w 0x33c28e7c6571d8d 0x17444e352018c3e 0xdec68481f6a40b 0x481e1ed830d1b1a) (w 0x482687d844514c5 0x1c6c102902f1041 0x24f43859087128e 0x15943bb87bb0ba2))) (q (q (w 0x44e427c8d311c06 0x2a4441a883721f6 0xf6c752873f2412 0x441a817c61f201e) (w 0x28f40a2800901ee 0x13e42c786571e52 0x38dc7b38a3f2402 0x200c1c3894d2502)) (q (w 0x441e1a1861f1fee 0x253449c92451a61 0xcf2900c61f201e 0x1fa439f8dcd11d2) (w 0x200c64a8a271cc6 0x326c91d48e98c3e 0x185c31484f89b9b 0xf747a38266a413)))) (q (q (q (w 0x1ce43ef88372382 0x10b47684f478e26 0x3545a7832aa383 0x1e6418b80670016) (w 0x20d42c78e610fd6 0x24f2033c61f1006 0x19a18bc947094a 0x19f43b882ad0d46)) (q (w 0x24f40ba8a3d2316 0x16dc1a185d10a5e 0x187c6e6826505e2 0x466a033c86d1006) (w 0x2adc38b8bc92466 0x33fc88b91b50426 0x984178837f21ae 0xcac03389388657))) (q (q (w 0x16dc401861f1b9a 0xcae9218ea480cf 0x42144869243144d 0x187c486832b074e) (w 0x129671b91108657 0x187c1958a3d129a 0x195c68a432b926e 0x38dc6668ab909f2)) (q (w 0xcac30f894d1272 0x2407b90188657 0x13e42c78f29028a 0x3fdc4018e37147e) (w 0x187c8078d3104ca 0x1dd44a64a27a40a 0x34c416d8a272316 0x4812513c61f201e))))) (q (q (q (q (w 0x71a51fc61f19e2 0xb6c1798aa107aa 0x28f4928853f2316 0x187c4018a3f14f2) (w 0x200c75a8e38947f 0x3d1c8d14aa18c3e 0x251c3ab91649a2b 0x28e464d8c6b1cee)) (q (w 0x302c5ab846708ae 0x20cc6678a71187e 0x30fa51cc61f1006 0x464c2c78b579d3a) (w 0x38e67b3861f18d7 0x326c7a3c77f2381 0x4066401861f14e2 0x1df411184c30db9))) (q (q (w 0x4041568fa28447 0x28442c884671cee 0x326c53b8a2d19ee 0xf3c74b8ccd0846) (w 0x187c521925714e2 0x270a508c8031066 0x31ac50849c39f36 0x1a42635c61f1ece)) (q (w 0x1e0c4464e778abe 0x4027cdd05b24b6 0x58c49350d781a2 0x1d4475249279816) (w 0x333c3f183db21b2 0x1a4286cc8030c3e 0xdec87d51118ad6 0x1cfc3f08aa0a2cb)))) (q (q (q (w 0x200c6938ea510ca 0x119c34d4d278c3e 0x468e43292572337 0x16ac798919b1b85) (w 0x349c8d187e11542 0x1ee2550c61f1006 0x15949274d278f0e 0x464c7978f649e63)) (q (w 0x3cbe30f88031596 0x34c28aec66122b9 0x8144635193a01e 0x24dc07e8930918f) (w 0x360c1188da8a337 0x1c2c90c4d838fe2 0xf7c1ed8f8ea347 0x1ce473283290fbe))) (q (q (w 0xb861708266a36b 0xf611e803d046d 0x360e74287591b05 0x10624a9cf9112a5) (w 0xe465668bbf0722 0xd6a6cec8271b39 0x46544324f91844a 0x88c27c51959006)) (q (w 0x470610290e68447 0x439a3bfc77f22d9 0xa74046516d83fa 0x2efc6ce8e84a40b) (w 0x355c71e81729b3b 0x33ec6b6892a9c7b 0x75c11b4d6d83aa 0x1d6c254842aa433)))))) (q (q (q (q (q (w 0x488e63e87928eb7 0x439c56682950721 0x1ae4350871c8723 0x1d6481852278d7a) (w 0x33466688cd8a467 0x33628d0d1a11119 0x158c7a5523b81ce 0x1c5424684e69e97)) (q (w 0xf948bb8b0689cf 0x1b328bbc30d06fa 0x227c81f523d8942 0x2bc2918c3db2462) (w 0x143435a523f8e2a 0x1ba44a452438a22 0xb6c9485245928e 0x34c080524da326))) (q (q (w 0x488420f8e7281a7 0x4a840f4803e9ce7 0x25146808936a49f 0x421c8938993126a) (w 0x24ec8178a40a4d7 0x187c2e6884124d6 0x260c2e7912705fa 0x277c4638990a05f)) (q (w 0x25fe4f0897f133e 0x227449a8d011289 0x173c93582fc9323 0x20d4939867c9a03) (w 0x2a4452182df037a 0x34048c9893b1487 0xbf430f8a79147a 0x260c2e785b7224e)))) (q (q (q (w 0x264449b4d01987e 0x173c4c9897f1323 0x1faa4bfc2ff1306 0x1eec42b8f870b4e) (w 0x15dc44e88031d4e 0x23a41d3832d1672 0x29e40ce83871a32 0x25fc17e861f113a)) (q (w 0x30fc680844505fe 0x441a196c6a30b6e 0x111444e90871cae 0xe1c68c83a71272) (w 0x111430f8a79033a 0xcb438d902f12fe 0x2d5a196c2fd113a 0x200c39c8e610fc2))) (q (q (w 0xcb617e832d0c3e 0x49aa38dd0871321 0x25fe17e85cf1306 0x1ce4246871124ed) (w 0x403c903893a9323 0x187c196880312fe 0x227461f85771322 0x1c6a4bfc5b705fa)) (q (w 0x200c67a471b9326 0x2a4c63149938c3e 0x49bc27c4a9399ba 0x2d5e4998f311673) (w 0x187c40192011526 0x264c549c89d210e 0x26444c1897f0e36 0x30fc2bb8a79033a))))) (q (q (q (q (w 0xd0c17e861f113a 0x38e2196c5b7065a 0xb1c6a9471ba032 0x36741c882011062) (w 0x2ba21c8d0e7177e 0x20cc53885bb074e 0x199449945bb859a 0x1d5c1fb81a1111a)) (q (w 0xe9c3c9844d08a6 0x25347b38a710e42 0x3fdc30f88031262 0x42f4889497f859a) (w 0x2ba601681f49323 0x36725b2c58f16c9 0x28e44a6852f0c9a 0x402251cc61f1006))) (q (q (w 0x24ec51c82cf038a 0x24ea51cc9490c3e 0x28e651c8cf59142 0x1d646ce8f011e79) (w 0xb3440185bb129a 0x421c4c2861f1292 0x30fc49a82fd1472 0x1c944c845bb865a)) (q (w 0x19ec5f390310e4e 0x204c4a687591d0a 0xbf4449832d130a 0x25244a28935059a) (w 0xbf449a8a390b76 0x1e522ddc32d187e 0x26463ac8d9d1e02 0x28e6276804f09c5)))) (q (q (q (w 0x264238dc71b1275 0xc8419287d12162 0x82680c7590fea 0x29fc15d850309fa) (w 0x1f2441881331c86 0x81c11882350f9a 0x47048738bbf0722 0x1e442a386910c6e)) (q (w 0xb1c3ac88132062 0x34044a98991057a 0xe9c390871b129a 0x204c401919510c2) (w 0x12348438985099e 0x3c640728e9d0fc2 0x8667a89490c3e 0x3d6c27c86611ced))) (q (q (w 0x200c4308745091a 0x253430f8e9d0fc2 0x26144a482cd1322 0x200c19689350042) (w 0x16ec17e861f187e 0x21a414090b48267 0x253474287210d7a 0xb3424688030632)) (q (w 0x24dc7438c0e8463 0x25241668231129a 0x1f943f0848d1e32 0x86010861f1d3a) (w 0x82118c12106c5 0xbf42dd81331126 0x251c61f832d126a 0x8340ec902c8043))))))) (q (q (q (w 0x2b346a584ad052a 0x28ac33d8be72062 0x1fc440987590c9a 0x115c72341338d3e) (w 0x253211ac7e91936 0x290c93984a500ce 0x30fc38b8a79147a 0x449c49d8dcd05e2)) (q (w 0x842e788030b6e 0x4ca033c2fd0c3e 0x4652099c8130eb6 0x200c0198eb5046a) (w 0x8bc09942bb99fa 0x25344108949128a 0x4652099c8a11422 0x24dc86c83db090e))) (q (q (w 0x25343ac83170266 0x252449d88a11422 0x187c0338ceb128a 0x3ed2033c02105fa) (w 0x16f45664133876e 0x28fc19542c78cf6 0x494459c432b913a 0x289a196c9930aee)) (w 0x3e6a1c8c89d147e 0x199466781b709e6 0x224c5388ccd238a 0x129630f88031066)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,19607857378574915031216417081984598020),(8,3837174995301750185989),(11,10773348923201055662093),(16,1139537163857494103),(30,5963285945831437142467741565132836),(31,139103724535895),(32,8560302670631463428232),(34,4353900032388126400519),(42,1035941177416278159),(51,76473044619837021635665984),(63,32643210955081356404826129),(64,1866174820317666737132482733441041),(70,38083487868852574695555102),(74,130302598054029),(75,108313439338637),(77,33248928387619565296934929),(78,44863027004546143139845368848773611526),(90,4686022498754461556798),(105,810733705236750468),(111,100067639189659),(112,117661972979867),(130,116560313417877),(131,1144037465621446814),(134,105015844151468),(135,391847256200241171),(137,4279914873517609754644),(140,34088551882774),(150,117659959279767),(151,77379554359465331444252831),(153,2398355983549021282333),(159,9224371956933029240979),(170,3431387165774374477845),(171,9334908288592877379738),(172,8781695141206782714022),(173,837758051981418645),(184,544759510679549850211432243333),(199,67405731727066671241920652),(200,122607224676495),(207,1148541614467629206),(216,8560302672830822645896),(223,58337681405931764137042065),(233,5132053813682349049980729400131716),(237,250083535194077072818136317958),(262,17531416839961858464342022),(263,30829748429675369062522886),(273,8523413695430057648263),(280,7010587004609114660999),(281,15099961385),(282,626461437836681584736734617761),(303,220455974060076),(315,9335137994715606622356),(316,846777897163235461),(328,3837386668883222863919),(331,4353683833214512521231),(333,990909029768831124),(343,549707643026093256057979797638),(349,42540427859505031512272859942693806213),(351,292764765259030545),(354,4612208468423514431524),(355,38387564200851427450929175),(359,131951059410985),(368,1085469776657350801),(372,106115355779217),(382,1835095),(383,11274821689),(395,1035937872840794199),(400,270246767524872212),(404,9445872508951536042172),(405,5132046384832744701639543143514199),(406,633901773564549400448388898975),(411,846777897163456660),(416,633901773084789919550507647136),(419,279253966913847318),(423,348491185511860379494719260180405955035286),(456,42041723991981112383819563859872563287),(464,1148524020133961878),(465,1153061707239088283),(484,37478951172067865758367772),(486,9408852893623251181725),(488,103915996954781),(490,139100905914525),(494,132503634845865),(500,224851335888900),(501,3726494533608876089364),(502,9298023808193998979227),(503,1135012671898681500),(506,68009604521225754697244822),(525,38083524784862568407949342),(526,5192923329041046888836042277183657),(528,106115691282591),(529,140200686117036),(533,4353927054535982620742),(538,140200551743647),(545,1144019320927789214),(549,34156139369251541522817057),(573,4612140924325849178129),(594,42374274409554657825765206468725211295),(597,9445881521098123239623),(608,999917328669073543),(620,8707894637619850805385),(623,6161744005855139651654),(627,69218862422772157221511304),(632,224306412503116),(639,37783433390990833404936269),(657,508966138500735047),(663,9445872500154369056798),(667,77380587633854573407871029),(672,5111761501465224958596606862622853),(677,1837530776884428881),(680,1824010081726464031),(682,3579091739247328362513),(684,131954818285649),(692,8892371093253319286929),(709,14757823148216879308818),(722,414377900465750036),(724,125359158239381),(726,120960574849172),(730,1130537661654278292),(750,9002857885317668872340),(759,5071206583964293841118646878298295),(781,9335151509363181977757),(791,139103053660317),(798,1144031963700273247),(809,1947346557761733558664032065798188),(826,1008928926440464542),(827,495452590638030889),(829,572019281996062790),(836,76473782561664169179316385),(839,126457259827241),(851,309520677154868823049275588645),(855,3837377684775725506565),(860,1062977070777794724),(863,1071984270166614182),(885,4353940564784773193801),(890,4612194980715517452305),(921,33853944789819433645621292),(922,37480832969660160073408558),(933,1139541012484047021),(941,35667481111223211886567503),(942,4169432591651031146543),(947,13503521126143398363185),(949,38085258954455229361668140),(959,9445881505703953555615),(965,4686036006805369921598),(992,139104663273524),(995,69825297104947),(1014,105014636109975),(1023,77380587521267340966174880),(1040,1139534414273323038),(1057,4612172464368527114300),(1058,4612194960923167137824),(1064,4612235513113438691357),(1069,76473118411307575621886121),(1075,1153060608667254972),(1077,1148536116574019782),(1084,69826371108926),(1085,4685896368825085386774),(1098,9445872513898264248477),(1110,3099179116718851145732),(1111,9445881518350417797303),(1112,25993934493262710520725508),(1113,218254266122244),(1114,563017029805318204),(1115,213858904293420),(1116,222652312633348),(1117,7748447747163028619411),(1118,628947291516348159281778049172),(1120,3318031),(1122,2656412220204165152772),(1123,287233524986002377671688233001),(1124,8560329707623531487365),(1126,3252517),(1127,15717659148632992979664900),(1129,3252519),(1131,216057927548972),(1132,213861052039244),(1133,217707194990636),(1134,216060075294796),(1135,222105241501740),(1136,224854020571180),(1139,3350833),(1140,42540427911503047814804612005028495508),(1142,1148548762098712766),(1143,9445872477612233072813),(1147,3252551),(1148,3318087),(1150,222657145061452),(1151,14647120165776485146642),(1152,217709342736460),(1153,3318109),(1154,8523251547150365327510),(1157,572019281996062758),(1158,9445872508950864896200),(1160,32644834507256671550906388),(1162,35063018201414797586178116),(1163,192968183365676),(1164,131406270963909),(1165,33853944789827131569438764),(1168,567040920524460993512635007036),(1170,33854018585804027250196524),(1171,5192923328738557202039949128867997),(1172,7268503610982702424105),(1173,31435797858561011640344617),(1196,7932996253789706584092),(1207,131956697792617),(1214,125357748715625),(1215,348491185126477262537880024326132403208233),(1217,126459139391593),(1218,131952670482535),(1221,4686022498752112484391),(1222,69827176415294),(1225,9335137992516583399625),(1226,574474000741979680196294533256),(1244,1157564200911634496),(1245,14363033800),(1248,9408884439712303276198),(1249,131956832010345),(1250,5192923322689463487415883728756756),(1269,76775645023141754001875113),(1278,2398346976349900767263),(1279,2398346976349900759069),(1280,14228717665),(1281,15034138836),(1282,828761848849604741),(1283,855785096552554646),(1284,6936804533563372576901),(1285,572025880072405054),(1286,572025878461472799),(1287,6383316631413488566420),(1289,1103494072113733764),(1290,292185285143004287182836121622),(1291,572025878662799391),(1292,4686036006804967137335),(1293,1153061708313116883),(1294,140202833862860),(1295,544759509646406076895413289100),(1296,4685968424769855873046),(1297,1144036915261579422),(1298,8302025743298779676831),(1300,4353710855362368151574),(1302,633902378470248623924932419732),(1303,572025879938170940),(1304,56826191963905616159858828),(1305,1013428127551529110),(1306,9002970490153102114949),(1307,959382182841196677),(1308,1044949476249731207),(1309,192970331111500),(1310,9445818456959444811977),(1312,8117382613242311508032),(1313,23386847569632814702843151508792665889727080423585),(1314,9408979012007419617453),(1315,72846340961487380228268204),(1316,508967237945262128),(1317,64987179143083960426365063),(1318,9408668240540568117398),(1319,101709120978984),(1320,6789203547280028713014),(1321,30240126828564),(1322,76473450434700800018325649),(1323,8523427204579471057065),(1324,8560329705974398525606),(1325,8338387735762541396008),(1326,4280059006299817934868),(1327,1040449725517078678),(1328,572025880072536158),(1329,101716972797992),(1330,9003024534998502449353),(1331,572025880072536126),(1332,9445881522748867313852),(1333,999917328266420359),(1334,572024229194113079),(1335,9408852905719019782279),(1336,9408979022453115945148),(1337,1035953273654026336),(1338,69827377872958),(1339,106115355779241),(1340,9445818456959310438560),(1341,38387748456597691010768937),(1342,1130473333377974334),(1343,3320765255823988736044),(1344,7932928714643804070023),(1345,9002857885867424587923),(1346,9002970478057333629075),(1347,117110136283270),(1348,77380144655278989490192553),(1349,968384434159108228),(1350,77076068480927015890034836),(1351,9335178524913699397813),(1352,9445872513898734166197),(1353,2821372337204693661824102023828003989290926112),(1354,134704604430486),(1355,1139531666433941652),(1356,9408852893621573304462),(1357,855785096552300691),(1358,959377234770149510),(1359,626466576951970530033482834068),(1360,633901773084934050682777379001),(1361,1139527817807241364),(1362,1044947826982305928),(1363,122604070346814),(1364,9445872508950931939516),(1365,9445872508949925167261),(1366,968389382095757447),(1367,959379434061930643),(1368,16107995241),(1369,69822882502625414171771012),(1370,9334881264245931221140),(1371,7010591510958125162646),(1372,140200551833772),(1373,4280113056093489889316),(1374,1013431426489131209),(1375,1153060607592603709),(1376,572022030171070526),(1377,77380587593335931865440464),(1378,8191322743814277611670),(1379,1139534415481462938),(1380,9445872500154973159629),(1381,1031444175731146949),(1382,572019281996005438),(1383,8523301086745796616327),(1384,567521729212481564),(1385,1144045712428294318),(1386,72846562326919316090921136),(1387,574467049787519330996378976388),(1388,9445872508951536099516),(1389,1153060608667254963),(1390,1026937826452086931),(1391,72845197092194933510815880),(1392,4612235521359775965213),(1393,572025878662783005),(1394,9003029042996780351666),(1395,959379434061930644),(1396,810742502202318989),(1397,995364245313847356),(1398,4685765759488022167590),(1399,77378373745326616365760657),(1400,8560320698775009566884),(1401,9003029041897000100018),(1402,86867928686625),(1403,201766424133708),(1404,33854018585810625662386222),(1405,6087893949474945703974),(1406,4685765759487552258079),(1407,1153061709319880926),(1408,109960826789897),(1409,250081419315593285390900969476),(1410,623995533130310267332200071364),(1411,139100905971886),(1412,4612235521360111607837),(1413,4279914871868275204132),(1414,309520072839564499570345345060),(1415,1139531116677685405),(1416,76473561146694288360972489),(1417,4353710855362368151590),(1418,4353724365611360108575),(1419,62871706505693199774892168),(1420,571992890495377446),(1421,9224471039422762541239),(1422,31435797804513967284232230),(1423,66498779238544706290983045),(1424,100617327853740),(1425,69827377856604),(1426,9335151503865624019122),(1427,4686022498754260033567),(1428,8892344059559383851165),(1429,9445602264932790042685),(1430,8855464076159572877366),(1431,633898146676441616215547707565),(1432,9445818464106941382829),(1433,633901471333153050184327495884),(1434,140204578291884),(1435,4612235521361185349677),(1437,2576175541550174941237294320287793),(1438,9445602261634255151261),(1439,1067421839351775324),(1440,9445602263833815408807),(1441,633901471333153050184327233708),(1442,549700692219197856098387468438),(1443,4538430497678596292630),(1444,67103463518288104782012566),(1445,4612235521359776161861),(1446,7010591510958058078358),(1447,9335065928324669931654),(1448,9002857885867559002276),(1449,67103020796430335752716433),(1450,1040433780048076967),(1451,633901773564549400448053379102),(1452,8449437548707872874653),(1453,4538421492678432038932),(1454,292187098568775819360322641958),(1455,309520072839564499570345607236),(1456,106115557138606),(1457,15435898921),(1458,9408830389920711565469),(1459,9002839869819446468756),(1460,77380587552798587014054061),(1461,76473561115164140952289437),(1462,9408965508355296051359),(1463,120960574455877),(1464,9224227824150620070042),(1465,3210026233591257939999),(1466,77380661434356521609183406),(1467,2576168112700791985351292166348844),(1468,1098995421160382485),(1469,8560320698775009263749),(1470,108312969494662),(1471,7342632904285098229892),(1472,604184865318429938479321612420),(1473,563017031214735452),(1474,9408965508355497320607),(1475,62870636653085369849487502),(1476,563013731270230067),(1477,37783211921946417150992404),(1478,2250741493063529701382),(1479,1031445275242373253),(1480,9224471039422963835027),(1481,959367336615452819),(1482,5313171235723928666141),(1483,1148548761762881695),(1484,66499000599473590939918484),(1485,35061984985563544215240733),(1486,122060220833942),(1487,1099002567986733211),(1488,563017031214342189),(1489,113260906021007),(1490,5111771392894879038909064716451988),(1491,8560226109437798293637),(1492,1098996520874180756),(1493,9224471039423098011795),(1494,725115278295793720),(1495,572025877991792671),(1496,1134992872366907445),(1497,9445818464106941358256),(1498,9408654724793481027741),(1499,75564874335436931207626906),(1500,77378373754333815486283921),(1501,77380661164111953577377937),(1502,1144040760464621673),(1503,572024230469492830),(1504,23576857594774246954082331),(1505,596759340850327303037004316812),(1506,1144019871287582878),(1507,1044962122512515238),(1508,117658348609669),(1509,66497856833787026402869393),(1510,77077544414117043620905126),(1511,5192891141994123632034088530215056),(1512,1013428127752904902),(1513,1040455223679312073),(1514,1013428127685746886),(1515,1638485),(1516,118210788761747),(1517,118210789040275),(1518,68010194790013415992754316),(1519,9408965501208202059959),(1520,123709689569425),(1521,106115557081245),(1522,1148555359034024095),(1523,4353927054535982620710),(1524,572025877857476637),(1525,572025877857574941),(1526,73752887558569537844977832),(1527,77379554359465331444269213),(1528,896317493198864519),(1529,55617266090229096805867612),(1530,5192920848324896149781944565596316),(1531,1144046262788087982),(1532,38387490413869084560539692),(1533,8781695141208258961583),(1534,633901773675297423283573186764),(1535,572025877991710751),(1536,4353854987593880854550),(1537,9408924951217289207968),(1538,77378373727311667630702749),(1539,38387933203293494263472198),(1540,9445746396615486808224),(1541,9445872500153832251552),(1542,9445872513900344737901),(1544,77380144655277889709932703),(1545,9445746393866908729503),(1546,9445818456958974943392),(1547,9445746396066401747101),(1548,563017031214735420),(1549,4612194982366663966756),(1550,576949881706115761722038304918),(1551,117111142907997),(1552,77380513590157164810723488),(1553,77380587498735597457416340),(1554,77380144655277889710121120),(1555,8523251547150365376687),(1556,8818075149170713051206),(1557,69827377725500),(1558,121504558719036),(1559,1044962122310688903),(1560,7342335623273948921894),(1561,7342335623273948946470),(1562,1736791),(1563,69827377741886),(1564,572025877991768095),(1565,9408708773487305965734),(1566,855785096552554662),(1567,1638487),(1568,1753173),(1569,572025879736934494),(1570,117661972742198),(1571,77380661366797577248817318),(1572,1022420481855627428),(1573,1022418282630906004),(1574,77380144857962415681773744),(1575,109963377287222),(1576,1085473625753428145),(1577,77078282130749907755303060),(1578,131956697530473),(1579,8523224525002509566087),(1580,138552827412565),(1581,8892344059559316725920),(1582,35667370430758768689618982),(1583,549700692145356836058130727057),(1584,62871559003799854343397511),(1585,572024228724351007),(1586,572024230469492798),(1587,8449437547608159715461),(1588,1076461478293684399),(1589,42540468506036442838453442480067387479),(1590,828762948898250902),(1591,76473819184913246393303190),(1592,117661972824128),(1593,8560329696077853819015),(1594,105011884302430),(1595,1148541614467727510),(1596,828762946816958503),(1597,4685981960860727042096),(1598,1148555358832672879),(1599,9003029036947452944562),(1600,4686036008453496381469),(1601,66497856797758229383905413),(1602,56631627399206),(1603,9335151500565008048237),(1604,77380661434328480975610037),(1605,1148550411634352305),(1606,66498779297098099254927508),(1607,8892371098750475092104),(1608,6494006103054195196039),(1609,116558702747783),(1610,1139534415078768788),(1611,73753367372096930460573897),(1612,9408852905718483189919),(1613,139101174472878),(1614,1135011022027219100),(1615,1071984270167023814),(1616,240188478467435059386320781341),(1617,604184865318429917036764512392),(1618,1026935627428962436),(1619,8892371098750474584199),(1620,9297978754048064987190),(1621,9445881516150320775340),(1622,77380661294680600052424726),(1623,131954817966121),(1624,77380661380308377741394079),(1625,77380144655275690485457056),(1626,9261364533069014925476),(1627,77380587570812985120686244),(1628,9445881516150320627871),(1629,125355601207437),(1630,4685896363877215756310),(1631,2352908083755225051477265568923654),(1632,8892362091552025682056),(1633,604183654732200676539210301577),(1634,8892362091551219843205),(1635,292763116058705949),(1636,37783101282014371540017193),(1637,3210026233591258038303),(1638,9445881522747256512685),(1639,633901773896676373164203933900),(1640,19275509809857718602521618117485019142),(1641,1085491219885859022),(1642,572025879535558743),(1643,4279914871868275204116),(1644,32989040254996),(1645,9408668240540568223894),(1646,4685765761687112384543),(1647,8892344063958369771656),(1648,633902378470167539337812926622),(1649,4169256928722756567057),(1650,292766964819157021),(1651,73751264213560905203613829),(1652,9334876759545986842757),(1653,131956832239721),(1654,16913301621),(1655,9445818456959444811983),(1656,1148550411231920335),(1657,7379517371482253041727),(1659,77078356133923176916361426),(1660,9408924972110828724393),(1661,3726512549656854413353),(1662,9445872482560169549984),(1663,9335065917328413089937),(1665,4361173682034490242070852326752391),(1666,1076430138118160446),(1667,75868618468384028733915198),(1668,9002857885867424759941),(1669,14315051745353585434628),(1670,4624934140076169162931527503552660),(1671,4612172464368527310884),(1672,1080994217999302821),(1673,631424986090556572836222460054),(1674,633901773933556344464890044585),(1675,1076422440597127216),(1676,633901773084911518939671339176),(1677,572022030372397118),(1678,138003139313814),(1679,140204712665269),(1680,4169256927623245013024),(1681,7932901679850289528979),(1682,968373436358566035),(1683,5192925804921273132636621099106478),(1684,7932969247590541836447),(1685,968380035039142047),(1686,9002880406064719110308),(1687,495453140528414790),(1688,9445872497403442348204),(1689,3837386691973973729321),(1690,572017632325591071),(1691,7674777890300112208007),(1692,9003002017000365400221),(1693,1139527817807437981),(1694,77380661434362020106969276),(1695,1148536116574019785),(1696,544757996422839463842226282537),(1697,990909030104211589),(1698,571987942693019695),(1699,62871559003799854209179781),(1700,869299193969549462),(1701,572022030170808351),(1702,486445941139210276),(1703,563012082607079492),(1704,572025879736918076),(1706,544758000333995134207485255828),(1707,4624934147632914851794182187778205),(1708,37783285817029995511898167),(1709,563013731270230075),(1710,563013731270221853),(1711,35667481111223211684913193),(1712,572024230804594735),(1713,122060220588179),(1714,5192893616968061177324143782051902),(1715,73751559392992931148497044),(1716,33852284393686771224117264),(1717,1040453574143418569),(1718,17282012676570774013580267975096999942),(1719,959372835784401053),(1720,1148557009375576286),(1721,1148557008301383839),(1722,1148557009375445182),(1723,9408924967160811806901),(1724,38387232159441056772317225),(1725,35665377961693286708404262),(1726,563013731270271035),(1727,563007134804615245),(1728,2393581855892634859270609645723680),(1729,4685981960860659916841),(1730,1139516820879220884),(1731,7047187691703095410726),(1732,77380661380308928101482672),(1733,4280131071041889673284),(1734,1139516820879220900),(1735,4280113054993441464356),(1736,77380587498732848476881044),(1737,8523220018653901873302),(1738,69825297129531),(1739,8781695141208057897161),(1740,4353900032388327727111),(1741,9003002018100078477460),(1743,4686035980413735206944),(1744,990910129817165981),(1745,4611978784842518364191),(1746,631425591586592153365460287678),(1747,1040449725718405270),(1748,60480052568102),(1749,572025878662856735),(1750,959366236432646278),(1751,68009715161141307633746065),(1752,122060220710935),(1753,7932955736241568268447),(1754,118207567093831),(1755,118203875909655),(1756,4611978783192714051613),(1757,1067478469435760772),(1758,572022031244574779),(1759,623995532539951397781544075412),(1760,1148557009375469775),(1761,1153060606586691772),(1762,72845418376549429549342860),(1763,68725584339004),(1764,4685765759487485222944),(1765,8892375605650314944687),(1766,77380587606848379209392302),(1767,5192923329947888899567644306800796),(1768,77378373745326066475860127),(1769,1139527816062607517),(1770,4219251282054889266484086431613062),(1771,2576143346645639595222488381243436),(1772,61964717119179488180207756),(1773,968389382095954055),(1774,1148550411030372524),(1775,563017030409265229),(1776,463926292258414633),(1777,9408924972109419585729),(1778,549710362740067835722366509094),(1779,122060219670551),(1780,8560329699926614810760),(1781,8892371093253386739848),(1782,73752887671172173986431108),(1783,1080982119209836585),(1784,77380587593330981445533873),(1785,9408979020803177095327),(1786,9335137998565105508516),(1787,77380661366798129219485894),(1788,9445746381770603176093),(1789,1824027674583752780),(1790,572024230267830327),(1791,70126220825214540153864254),(1792,9408807852679108141215),(1793,132504104681649),(1794,70126220933327874010955926),(1795,981902929958609095),(1796,40546078726349731936860903593536077972),(1797,72845455265533976401526924),(1798,35062833733974060490694733),(1799,968391031363379333),(1800,8560226111637156855941),(1801,563013732344234075),(1802,4611978783192714158112),(1803,968389382498754719),(1804,70126110207819738898301060),(1805,1044949476249747589),(1806,70126110207823587592184006),(1807,2398328961401165709343),(1808,9002970490152766840979),(1809,77380661420845722727334094),(1810,77380661434356521609445582),(1811,7674750867053080666247),(1812,680077632351952934),(1813,67103315980310429141753894),(1814,1144052860663341242),(1815,999917328266616967),(1816,1040453574142902404),(1817,77078319244940828349309135),(1818,66498484090639526938181777),(1819,9445881522748665798861),(1821,7859141737249454276765),(1822,332153477575373346155962212367201870258324),(1823,12027664488512367419431),(1824,35667111960142563879600135),(1826,7674638256168252850309),(1828,140202431144134),(1829,563017030878896181),(1830,1076486768202145926),(1831,1013431426489106636),(1832,123709890928846),(1833,9003024534998502457540),(1834,981886983952621719),(1835,4685765761687112572960),(1836,9445746397715132653728),(1837,9445746389468392456351),(1838,1035950524204638342),(1839,122604070322238),(1840,76473782561672966145056988),(1841,1139534415078654100),(1842,9445872513900143747292),(1843,9335137974922451017888),(1844,4612194982366663966780),(1845,37783101295547712356819004),(1846,995399429887311988),(1847,77380144830940816776732848),(1848,8744279165676485886020),(1849,70124818809623892112752776),(1850,131404995559591),(1851,9445746397716005118153),(1852,69521167673658758919274630),(1853,959366236768223379),(1854,77380661164111953577476256),(1855,77380661380308926490812592),(1856,35667370430758769628995631),(1857,126457260343401),(1858,572019282331623472),(1859,1067422938259316784),(1860,71939646596756617003720870),(1861,103912372674652),(1862,73753367372096930460377261),(1863,9003096605238333579428),(1864,572025878461734974),(1865,118211795796118),(1866,69520245219352135872135336),(1867,1148557007496159389),(1868,1098999269787607236),(1869,77380661294714143680905388),(1870,1031445275242807497),(1871,126459138875433),(1872,1035925232349929606),(1873,569509848836932696514374058118),(1874,9445872506202488479932),(1875,77380144848956865694474416),(1876,8449437547608159789189),(1877,968391031162069127),(1878,4280153591239049781284),(1879,9445818456959444656288),(1880,9224471042172816867506),(1881,4612194980714980483113),(1882,1098999269653364869),(1883,73751743860435318383739014),(1884,544758000333963606812479692934),(1885,9445881516150320775343),(1886,990909029500035205),(1887,77077913344508114605703313),(1888,3726512549656988655657),(1889,1085494518957596873),(1890,9408884439714182586569),(1891,9445881521099398504670),(1892,4611978782643293773853),(1893,4462669916623847844076646281920645),(1894,8302025743298712903840),(1895,4685765759487552249873),(1896,9445881514501254799550),(1897,9445881516150522241214),(1898,35061247097784547854753812),(1899,70126147096801536703266948),(1900,9408879933364501004454),(1901,9445872513898264404125),(1902,1031441426750709908),(1903,9335178530960543547549),(1904,626470506219336877185846263984),(1905,1148557008569901247),(1906,8707908163812835532964),(1907,9445746397715132317841),(1908,118211594543254),(1909,1098995421161300116),(1910,2398355983548215984145),(1911,572025878461554743),(1912,1013427027905642644),(1913,9445881507353287975057),(1914,122060220809351),(1915,1080994217999245484),(1916,8191322758108935348359),(1917,9335137996365948010660),(1918,118211594215559),(1919,9445872500154972758173),(1921,9335137999112780685444),(1922,4611978785392207241236),(1923,4645199220934945468666830402265138),(1924,1139528917520589001),(1925,137997232881726),(1926,8892375592454497796232),(1927,138003609215111),(1928,1013428127148531847),(1929,8302034753246612496544),(1930,572025879736934462),(1931,1031445275377049801),(1932,1031445275242733716),(1933,1098999269652856979),(1934,2398346976349430980625),(1935,77380144857966262831538351),(1936,3726494533608875991045),(1937,1031441426146295955),(1938,8302025738900263403679),(1939,571992890830938160),(1940,9408852908469007302810),(1941,1153061706366836926),(1942,999917328870293636),(1943,77380587539285588571758798),(1945,38387748456597690809311254),(1946,8781695141207319584934),(1947,8302034746649542385821),(1948,571992890495377430),(1949,1135039063399170237),(1950,4169459613797343305769),(1951,9335137994716411764893),(1952,631425893486010170043717460149),(1953,8560329705973458739335),(1954,8892362086054467592393),(1955,9445881507353221144751),(1956,1049465172316979241),(1957,8560329695528098078856),(1958,8228180212511533465736),(1959,77380661380308926557970608),(1960,69521425950599287018160262),(1961,1148536116775346377),(1962,8523301086745326813319),(1963,824256599484973119),(1964,122060489285782),(1965,139102919499972),(1966,9408979012007084171447),(1967,8892375602350102446216),(1968,70126220762173494038659208),(1969,38385793101724776877252637),(1970,1139534415078768836),(1971,1148557009039925461),(1972,8523224525002509721750),(1973,9371954918370355814558),(1974,1013430876397371487),(1975,8449437548707872800916),(1976,9408663734191356371094),(1977,122060220457095),(1978,1031424932129874068),(1979,70125113957521374682841223),(1980,69822882502617717389164677),(1981,7859249834636969386117),(1982,71637415128354257066598598),(1983,77077913146324987896111249),(1984,8301958157414907936913),(1985,1144046262788145329),(1986,40047699464041621140919992578110488745),(1987,72241878047169870420320452),(1988,1837528577726980174),(1989,9408924972108949561510),(1990,563013732343971891),(1991,604186074354943536044875022504),(1992,8523251547150365376647),(1993,5963320608758734235036160794886150),(1994,1040457421293019305),(1995,981889732597473426),(1996,123709689569481),(1998,9445881522748464226476),(1999,77380587633871626241040558),(2000,6789194545579405975685),(2001,6789194545579406041221),(2002,563017029805056045),(2003,454893802491289620),(2004,9445872506202622533789),(2005,35667111960142564081082390),(2006,4612100380382988746797),(2007,131957436235919),(2008,12027736547755672788998),(2009,959367338091946117),(2011,4611978786491785797661),(2012,70124486754712069675851909),(2013,8302034753246746378385),(2014,4279937392065435312148),(2015,1031442526463664276),(2016,9002961468658854166676),(2017,9335097462319832539309),(2018,1139543210634780829),(2019,1071983720276877513),(2020,4686022496006085025847),(2021,604184865318429938479321612437),(2022,77077802650529023699435670),(2023,1004372544080191591),(2024,7564052382712339865754),(2025,70124486732196270763475077),(2026,73753035317191154398240964),(2027,1139527814250283140),(2028,9335178533710127866013),(2029,9261364524271848161428),(2030,7268539641978946379877),(2031,950363987329343654),(2032,1153045214430617760),(2033,954875284611965093),(2034,9335137996365679403184),(2035,9445818456959444590737),(2036,1139534415213011092),(2037,9334921796642577686697),(2038,1153061707239112827),(2039,1031445275242807317),(2040,81917307691044),(2041,8301940153461960220805),(2042,463926291520200745),(2043,1153060607123431581),(2044,14647097629632178044934),(2045,1139527817807241237),(2046,1148557009174143198),(2047,5192923322691123707918055683563561),(2048,15436415081),(2049,1153060607526084765),(2050,9224471041622993944754),(2051,8560118009301034123397),(2052,9445746396615218036881),(2053,995412079304810661),(2054,9408979022453182972082),(2055,9445872508950931742893),(2056,8892344070555641061533),(2057,9003002017000365400198),(2058,1148538315932745878),(2059,391843957598109715),(2060,77380661434348274131263681),(2061,14362787959),(2062,4612208498113482891300),(2063,9408965504507206557855),(2064,15302197353),(2065,9408852905719624155286),(2066,77380144799411770892746909),(2067,508963937866604583),(2068,122060220211335),(2069,1040455223410417811),(2072,69826371084375),(2073,68010268423848631332905102),(2074,38386900045993434027507756),(2075,1013429776953213073),(2076,4685909879624235917343),(2077,628941248031114869486241693846),(2078,1071983720276615337),(2079,77380144655278989490167977),(2080,17531343052985563626119172),(2081,19275834328411376955447910882055700486),(2082,77379554490089513927573649),(2083,1139532215585702045),(2084,1736801),(2085,292187098568775816061720510486),(2086,1148540515157467340),(2087,17047535735),(2088,1835220),(2089,1153060608063275196),(2090,29017651170518961356374044),(2091,8707908163811694452869),(2092,38387896309805347112812623),(2093,864795044384989340),(2094,9002857885317668872356),(2095,9408668240540165546134),(2096,4612068857384821760029),(2097,9408965508355497320620),(2098,7674750867053080649861),(2099,8117526773515532419205),(2100,963883583378350217),(2101,1148550411634647206),(2102,31435797804513967284232200),(2103,8523395679382683246727),(2104,3800308533151081603113),(2105,463901001410486280),(2106,463904850171043881),(2107,531458844581601302),(2108,314470321470438058718078009375),(2109,21104030036379032638833935969002291231),(2110,37783101318059662709833774),(2111,28715419661567709145317420),(2112,9445746396615688069265),(2113,36876591452319023966339091),(2114,81917643251765),(2115,15100870713),(2116,4685765759487552249885),(2117,4685864843627693793311),(2118,108312298430598),(2119,38387748627738325342937126),(2120,1139534415213011140),(2121,1139534415213011077),(2122,38387232159450402621153321),(2123,4280113054993776877613),(2124,1013428127954018461),(2125,1103486374659940518),(2126,8486502191235264528584),(2127,37782252628212986168188974),(2128,563013732344225877),(2129,67402300447969143364706342),(2130,3800308533151081504790),(2131,1035941177416278183),(2132,34156250045217882449068076),(2133,4612194981816908029993),(2134,572025879938302012),(2135,2576175538225075449395465706487852),(2137,34156176249234388490338350),(2139,1783461190794838047),(2140,572024229798355023),(2141,8302003224201131188381),(2142,572022031244599355),(2143,8302034753246343725201),(2144,31434395851961616512131080),(2145,143617668984422448746939432964),(2146,4169256928723025199145),(2147,563013732344258651),(2148,563013732343963701),(2149,855784546662424726),(2150,27203708975711765798461486),(2151,544758000333995134207485255813),(2152,4612194981816908292169),(2153,4169256928723025199149),(2154,4612194960923569881133),(2155,810733704968315012),(2156,42540427909027167736233862451151937705),(2157,860276043876368440),(2158,1819524072808636460),(2159,38387748713329811161399358),(2160,28714386571833191145136151),(2161,2398355985748245864465),(2162,4538430527368699109414),(2163,4685981958661636603942),(2164,4353900032388126728239),(2165,5172638446277362920366002385961119),(2166,19608465858292478390265315173784240169),(2167,508963938873499696),(2168,1148557008301703358),(2169,569519520464782982939780833430),(2170,77077913403056559163367583),(2171,4612235521360380043309),(2172,76472380379407893694480530),(2173,626466576952146184164456439976),(2174,5132053815797784654234915712122974),(2175,563013732344012859),(2176,869283245211238428),(2177,30527775274229687845625876),(2178,3726535067654991224852),(2179,348491185451032967698879417573990453985335),(2180,8892371098750475092164),(2181,4462585730052859261148631011664020),(2182,1819484489450373164),(2183,9335137994716411928752),(2184,9445746397716005101769),(2186,8560329705973257527431),(2187,106115691372716),(2188,7121271975400583823510),(2189,85766269542453),(2190,1783486479226732583),(2191,32947065759492297493610504),(2192,572019281391763503),(2193,1148550411634647238),(2194,1783494178157273166),(2195,1157564208629153856),(2196,9445881521099398504638),(2197,9445881521098123124919),(2198,4058752127206894788649),(2199,77380587552798586611278025),(2200,86867257516055),(2201,9003096605238333579460),(2202,4169450606598088564777),(2203,1153061708313116795),(2204,106115288703030),(2205,7121258459652959666230),(2206,106113677393950),(2207,7121298999747529670705),(2208,7010591510957521100935),(2209,69827377356839),(2210,9408924967160811790390),(2211,563009332753956893),(2212,8523332621290513662121),(2213,1157565304919687264),(2214,1135037413527691436),(2215,1148524020670898357),(2216,783720903834050715),(2217,9003096601389706879145),(2218,1085493417432424617),(2219,32644391690834856225513489),(2220,4169459613796068098093),(2221,1013398437381013534),(2222,1148557008704381135),(2223,8892235968219517862033),(2224,563009333223759925),(2225,157907634919772905433600648421216595623942),(2226,626466576952146184164389331112),(2227,139103322218702),(2228,77380661434358720699834590),(2229,9335137994714465509540),(2230,6161784539901053427806),(2231,98966516178965),(2232,1153061707239112815),(2233,77380144848953015792959657),(2234,12214345785),(2235,9408978992213727289513),(2236,79169199546399),(2237,14315123785353289572356),(2238,1031427681043259561),(2239,105015642783903),(2240,8301904128514037088284),(2241,9408884439714383716527),(2242,99516339626118),(2243,99515802632220),(2244,4612109407376003186714),(2245,77380144857960215047700649),(2246,15436906601),(2247,1040432131384615062),(2248,76775681952659249403863214),(2249,9445872508950931742894),(2251,42540184495352216030265569345459986601),(2252,7010591510957722427527),(2253,117107988004892),(2254,4686022498755535159343),(2255,626455393059973521956687487112),(2256,633902378470266643821134315679),(2257,9445818460256972906672),(2258,35062870429279082273718317),(2259,1000293939749577531904976420917),(2260,498194489141433155398324351000794326597688),(2261,68008866579393667404890176),(2262,77380144799411771899764896),(2263,38387896309778955612127279),(2264,4685981960860726730799),(2265,1139532216055480524),(2266,5192923329948073403046525343899816),(2267,14610393298168948572204),(2268,77380144655278989490208928),(2269,1008892086827327573),(2270,8301958181607116439685),(2271,76775792385399871753076884),(2272,38387564205356127059632169),(2273,8892375605650314879142),(2275,9335178533710396661980),(2276,1139541013222080686),(2277,995412079304810628),(2278,77380144848951916751347888),(2279,77380661420846272550281435),(2280,4665409825786960047547857780129925),(2281,38387896309805347112812591),(2282,1013431426824650909),(2283,123709890871453),(2284,172883050861813886856789872520580766662687),(2285,508966138500735024),(2286,1148555357825917087),(2287,1085493418036633764),(2288,8265145769249046364316),(2289,1035897740867706950),(2290,1044962120431878255),(2291,5172633491494854327299237135769750),(2292,1035927981732978822),(2293,574473698252265855907775185030),(2294,69823915520293541906776200),(2295,37782363340203724858834988),(2296,9445818456959310471328),(2297,77380144848956864352297136),(2298,85770296336469),(2299,255033179546521786635035754500),(2300,4169459613798484017169),(2301,9408979022453115568285),(2302,4685981958111276572703),(2303,9408879935013768323241),(2305,596757225156310956348273844374),(2306,38085258778803848509489182),(2308,139103053717710),(2309,4280131070491999248425),(2310,1153061709319626942),(2311,5192866369290580309388714533339304),(2312,139102516387987),(2313,1080995317645164711),(2314,1085494517682479270),(2315,4706083592785844875715963922743428),(2316,31435797804511218035376133),(2317,8560320698774204096645),(2318,77380587593330981982445756),(2319,11274756149),(2320,70124818818631641123307656),(2321,631424986090479969307869380656),(2322,77077581330115492394139817),(2323,604187283428337088971148689572),(2324,16107503721),(2325,1080990365681262694),(2326,1076430136439922719),(2327,936859236700815369),(2328,9335137974922383892649),(2329,572019281995980887),(2330,12080128057),(2331,5192923329041194570895914067009712),(2332,77380587633871626173907101),(2333,270246217769000979),(2334,7342335626572550955046),(2335,8449626716386238996644),(2336,9039904516195933970589),(2337,9003056068993060839629),(2338,16108011625),(2339,77380144848956864553672879),(2340,314473646016437503046470606892),(2341,76473819441645366543835308),(2342,5192923329041046992433678455840937),(2343,76473081517828775259480151),(2345,4868293345967529398097962876371080),(2346,19647295310230786880356356),(2347,633901773896676373164203933905),(2348,68009751991577410062631048),(2349,7084410015749225414812),(2350,35061062630343810759368745),(2351,69827377872990),(2352,990909030104211590),(2353,4685896367175817945126),(2354,68727664771132),(2355,1139511872942481555),(2356,562996686424023069),(2358,633901773084934034738583503005),(2360,77380587606848379209236637),(2361,77380144830928721678827695),(2362,4685981958110806810655),(2364,1130507972356915350),(2365,34155954685620428516671524),(2366,68916926115773679280496776),(2367,85768417058849),(2369,936859236565573641),(2370,348491518001450541242993035496662464970908),(2371,954878033323925636),(2373,1022421581367271574),(2375,680113367083835445),(2377,990909029164556421),(2378,8560320698775479427205),(2380,1157564208629399648),(2381,4624775659569672199898780066349076),(2382,5152296578070586704073847222902804),(2383,3984951614273510252564),(2384,1040457422299799716),(2385,604181237950603209043914932356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753376,get4 s2753376 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753376 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x253420182c71e71 0xc0c6658933094a 0x25244a284450632 0x44443ab8316858f) (w 0x224c3328ccf2342 0x10044a689331066 0x251430f88030806 0x9ac00f88ce894b)) (q (w 0xe9c7568d8b089a 0x200c7b38a710e42 0xe4419545038c3e 0x19ec2dc8acc8657) (w 0x15dc8458b568723 0x111444e832b1326 0x36b22dcc36f0c3e 0x33dc51680390b22))) (q (q (w 0xe444a688930a06 0xb1c2528937021e 0x30fc3f885b91292 0x84117836f128a) (w 0x43e17e861f00ce 0xb1e44e861f0659 0xb6c1798895038d 0x318c3ab88272316)) (q (w 0x18dc53c844510f2 0x102444e861f147a 0xcac61f82c71266 0xbf403384450042) (w 0x416c49383168657 0x333c5ba91770eae 0x29c46668f9d1572 0x24e44a688331126)))) (q (q (q (w 0x11140108803128a 0x43c17e861f00ce 0xb2474243178656 0x40c4256820d2166) (w 0x204c33d875b17ce 0x8bc20383fd0eb2 0x25144a483911292 0x84087832b062e)) (q (w 0x13e2033d18d00ce 0x42fa087c5610ada 0x34548e343178382 0x4a644a1832b8c3e) (w 0x24ec80c8c6a865b 0x26e419682fd129a 0x287444543918b9e 0x20cc7b388930e8a))) (q (q (w 0xbf403383f7129a 0x24b48048c3e894b 0x6744a4844d05a2 0x200c53883a7089e) (w 0x2534449861f06ea 0xcb41c882fd094a 0xcb62e7802100ce 0x14ba1c8d1270655)) (q (w 0xcb420a893b1142 0xaec78c44a585fa 0x24e44508c3f03a6 0x200c2528a4f1276) (w 0xbf430f8319045e 0x14ba0e9c02100ce 0x25244508acd0c9a 0xbf41c881d31276))))) (q (q (q (q (w 0xcb403380210b9e 0xaee44e832a83a7 0x40427c81b71e49 0x1f942c88b11252a) (w 0x1c5474e8f191eb6 0x30fc30f8803091a 0xaec4a492751266 0x19c01081d305fa)) (q (w 0x48fa0e9c32d0632 0xaee61f8e9d0fca 0xbf430f893703d2 0x86033802103a6) (w 0x251a033c4090265 0x107c5b840218042 0xcae84b83c883a7 0x3d0a196c03f0041))) (q (q (w 0xcfa1c8c7e50e1e 0x2c1a1e4c8691a22 0x441a111cb4f0446 0x25fa252c2fd113a) (w 0x24d44a4894d1126 0x193459344ada10e 0x43ec41088272272 0x2104520893b151e)) (q (w 0x25a281c8130b9a 0x30c05e84e504fa 0x88e11183c8812f 0x30fc196861f0a05) (w 0x422c25243c985fa 0xcb41638a931266 0x15dc1e48445210e 0x187c53c819d1326)))) (q (q (q (w 0xb1e61f82fd113a 0xe1c6c88dcb160d 0x32544748c8d0fca 0x227430f900f0e16) (w 0x163c2438222894b 0x398c3f087e90fca 0x88e30f8803192a 0x15e404f806d012d)) (q (w 0x24c40ce81ab125a 0x8c61128230812f 0xfdc2018939061a 0x4224499809708a2) (w 0x3f40068931097a 0x12b411180f701fe 0x421c49a8949059a 0x30fc1968021058e))) (q (q (w 0x464a04bc3c905fa 0x15dc926422384ca 0x952163c70f113a 0x1b6c7c29069065e) (w 0x49341ee87710aca 0x1c3440188652326 0x187c807822316aa 0x470c69843c9913a)) (q (w 0x2d5438683c90fbe 0x227430f900f0446 0xf261d38bac8447 0xf7610d837d1879) (w 0x398c2c883911539 0xccc12a44ad992a 0x157c67b8f83159e 0x1bc1c884eb0db6)))))) (q (q (q (q (q (w 0x3416384bd043a 0x187c25680f701fe 0x25c61f82c78e1e 0x25e17e8021065a) (w 0x842db82230659 0x25c4be896f05fa 0x1b6c25e8a868447 0x1dc425287bb0542)) (q (w 0x28f42bb91931486 0x187c62a889d14f2 0x25c19682c70dbe 0x8417e82230b6e) (w 0x32606488ac812f 0x1af2111c1a11c3d 0x138a163c1f30932 0x3dc0068f99097a))) (q (q (w 0xbf430f8c8d1eb6 0x493c3a3832d03e6 0x4a8424687070d6a 0x8404b86a1187e) (w 0xfdc1ad40219006 0xcb656091d8812f 0x1f841c8c65d0b85 0xd82256cbdf094b)) (q (w 0x1bc46974503a14e 0x1d438b8fd28a5f 0x16ee07f8c668b73 0x170a2dec60124c9) (w 0x18dc43c471b8b1a 0xd8456283f7112b 0x23a63b78c9e919f 0x21e2493c7db0b85)))) (q (q (q (w 0x14cc83249538812 0x25fe0ff90c292fb 0x22b24c8c7211c95 0x22cc48091250bfe) (w 0x4d609a8392915b 0x1a4a4c9c7fb19ad 0x3eea4dcc6590c22 0x1bdc3c94a118cc6)) (q (w 0x206c7404a278e46 0x3044628812e9457 0x224c712412f9966 0xe640ae8144945b) (w 0xda1ccc18101b2 0x98c144828502b6 0x1d4426a84dd001a 0x219c40085c31dea))) (q (q (w 0x3640c0839910ca 0x13dc486857e947f 0x3a7492b490d89ea 0x184c41a890d0aee) (w 0x8449f490d8b1e 0x2432521c5cd1483 0x7cc006490d9006 0x290c7ac894094e3)) (q (w 0x2a4e30986950302 0x290c5498ac71281 0x2b061b589389527 0x15dc34a8a3f0b89) (w 0x31042c98ac70d22 0x28fe309883509ea 0x1322567cef50991 0x170c77a8129148e))))) (q (q (q (q (w 0x219c3a087a71eb2 0x2b1c0a0815d20a6 0x1a4434a84f70b26 0x184c41a813f1526) (w 0x11bc1aa86d682bb 0x107c3d687a70f3a 0x4a40a2905310ce 0x3d6477a80d90732)) (q (w 0x13dc2c98ac7213a 0x1a540e18a930d22 0x28fc5eb47a78c26 0x15f43d381c6947f) (w 0x219c13188010ea2 0x3641cc814510ca 0x1a5441a84f51eb2 0x2b1c54986130d22))) (q (q (w 0x7040ae857e8733 0x1a5427a84f70732 0x26ea0aec6130d22 0x844d74399921a) (w 0xf4c0ad457f935a 0x163c64a898f0be6 0x24fc30988350042 0x2a4c41a87c110ca)) (q (w 0x28fc0ae86130d2a 0x3ad406985f282b7 0x26ec401858f192a 0xe640e0815b0632) (w 0x184c34a8691106a 0x243449f40d382ba 0x1a440698a3f0af2 0xdfc55b40d38c26)))) (q (q (q (w 0x57602d836282b7 0x22841ccc65501a5 0x1f6c11a88648f4f 0x243661a89408f83) (w 0x25024c7c803127d 0x25023d3ca430f4e 0x195c89549bb9486 0x33f41bd8340947f)) (q (w 0xbe45a0835a8683 0x7bc88b846f1be2 0x363418683db1142 0x43e2523c37b19fe) (w 0x187c34289c91ac6 0x291c1a0926d21f6 0xd0652188a106f6 0x42447528da71b75))) (q (q (w 0x9841ef8229127e 0x228408f911906be 0x250418a800b0012 0x12cc2e149c99486) (w 0x424c0808c949527 0x2dac4a08ac78b1a 0x27244c7893f0c3e 0x321a0c3411486)) (q (w 0x3c246ed8e0717b6 0x22842c690931542 0xd0449f89410f4e 0xf7c57443419486) (w 0x1d1428f8867196e 0x263e450856b0912 0x3cb24e4c65b1ced 0x424c797865b1ac6))))))) (q (q (q (q (q (q (w 0x22843d389410b1a 0x290c1a0893f1543 0x2a865218aa08683 0xf6c9188dc321b1) (w 0x370c27c4ae99142 0x358c1ae865b08ae 0x33f45638315023e 0x26ec8488ae91bf2)) (q (w 0xdfc3d388a11542 0x47c88c43418682 0x2a861868feb21f2 0x2a821a0c341127d) (w 0x107c0a44aa186fe 0x165408f835d01c6 0x1d2c4334ae9862a 0x1d2e51985c50d0a))) (q (q (w 0xdfc22b8ab71935 0x14f429d82b4956f 0x188c34285c309f2 0x14c428884f8964f) (w 0x362a59cc5c30d22 0x11a40ab4b5588fa 0x21d20abc46114ee 0x1a245624b57a1ca)) (q (w 0x86455b87e30fba 0x33f41bf81271502 0x14ec3dc4ac59142 0x1a1c2e084e496d7) (w 0x94456d8b39006a 0x2adc1098b2706b6 0x1e9c22b8c9b046a 0x1d44508cfd06fe)))) (q (q (q (w 0x1f8431187c0846b 0xd64519874b09f2 0x11bc88b81e304a2 0x345eb8075046a) (w 0x2ba40a38157158a 0x53c67e8aa1020a 0x111442091812356 0xd042cd87a71142)) (q (w 0xd042e6894106fe 0x1adc1418f8e82af 0x1a1e6208340846b 0x2023a5c65b1525) (w 0x2061d38c9b051a 0x219a3e0ca4722c9 0x386c0064a4788d2 0x12cc7178d631527))) (q (q (w 0x24da550c65b0abe 0x24a4e2c945138a 0x24e0b7816d0056 0x263a562cbd70681) (w 0x196c72c498f8c46 0x1cfc5238fe495b7 0x188c605912f18aa 0x228436f8aa109f2)) (q (w 0x1a1c56281570f4e 0x45bc4c789c4948f 0x188c49a90871142 0x188c60581c30f82) (w 0x2b141a081571142 0x20460647c1948e 0x6742fa85211222 0x9c74386bc8103))))) (q (q (q (q (w 0x251c4a482cf09ca 0x251438387110922 0x24b48b789370102 0x340e290f91262) (w 0x189c3f087db0fca 0x2b6c5508e2f1ac6 0x27242af84b30e96 0x20843e084f90cb6)) (q (w 0x2b14523894d126a 0x55c84386871eba 0x1e9c45083410b36 0x170c3f286dc8103) (w 0xd063f285c282af 0x3b9a343c53109f1 0x42479947a78cb6 0x24dc8b78cd88f83))) (q (q (w 0x24e4313861f127e 0x218c1ed83a70102 0x1394275849f0d66 0x187c4938f0f2052) (w 0x3e6427c89c90cb6 0x22841cc8e07001a 0x24dc7d389449043 0x2048b78939126a)) (q (w 0x7ec128893f0386 0xf7c23383db08d2 0x15c2728dc30912 0x302c2b58f090096) (w 0x21821efc4bb1142 0x24da4c7cd1d152a 0x21941d3893919b2 0x24fc52f916f0fb6)))) (q (q (q (w 0x302c0e180810e32 0x3df439f8d1d151e 0x13940378f090e8a 0x2284311898f0a2a) (w 0x341ef84bb0ad6 0x1c09443df9042 0x214a4e2c3df1043 0x2d92427c84f0f7e)) (q (w 0x12fc36a4a478c32 0x47c0064a8f8ef2 0x410a562c127152b 0x40d2574c72b0e46) (w 0x1e12593c3bd075a 0x29dc2204b39910a 0xd841af82a30626 0xd8c121835c8547))) (q (q (w 0x43c2121d17f024a 0x16c83544418cba 0xf0c92e4b65a246 0x209c72f85c496e3) (w 0x1fa47754b758fc2 0x312c5bd4bad8fba 0x20248094c0b83e6 0x303e2fb84f0981b)) (q (w 0x165418a811f01c5 0x30463f485c281c7 0x1cde470891d0e6d 0x40e248ec3b72071) (w 0xc4c7014c3d8772 0x314674a84751897 0x20b6416882b20f9 0x1e4262ac1e304a1)))))) (q (q (q (q (q (w 0x2f8c2384c63a152 0x3440954c6b8386 0x1f344c886b8991b 0xee41908325039a) (w 0x173401089ca9323 0x12bc47b88da993f 0x32de1dc844c9967 0x1272666c7391be9)) (q (w 0x142482a4ccf9596 0x28ee51d865099af 0x288267ac65d1ff9 0xb345134a218806) (w 0x16b42fa884e99ef 0x28ea354c4790d52 0x18947894cff8ec6 0x3a407780049a03))) (q (q (w 0x14a453f4d118606 0x14f42a18fcc9a2b 0x3a47fc4d1d8332 0xabc29e81929a5f) (w 0x132438d42af8b92 0x354e26485ca9a63 0x30226c8c5310991 0x10346de4c098c3a)) (q (w 0x1b2471f86c69b3b 0x37d690f8cc89b5b 0x2e72709c5f71c25 0x6f46094e1f8cba) (w 0x170c0948d911c4b 0x143c34a4e398b8a 0x390e30886949c7f 0x19546984e478caa)))) (q (q (q (w 0x1c845914d3189ee 0x397e0928f709cb3 0x3c9a731c6371419 0x1fbc41484031676) (w 0x39de18f8c1a9677 0x38e429d84291119 0x38e644d865d0992 0x317a740c5791449)) (q (w 0x102461b4c5f824a 0x3b9e40385b09d0f 0x1b6436a82ad0f09 0x3c4e4148b829e03) (w 0x16aa797c6ed2381 0x39460f4f319016 0x3cce18687ea983f 0xecc1e391d314fd))) (q (q (w 0x1c7a7a1c60d0bfe 0x3d7636e86d50436 0x3bd27b8c65b1de9 0x17c427c4f858caa) (w 0x3e3e35084bf0fd6 0x3e6e73d8591173d 0xe54130842d07e1 0xdf410c825087e3)) (q (w 0x3ed644980d29f3b 0x138c7ddcfd51609 0x43bc3af925e9f9b 0x41f41e3884a9fab) (w 0x15f48404feb91c2 0x15c61d4ff99146 0x4026186837b0742 0x2c8c82c8f431831))))) (q (q (q (q (w 0x36027a1c7231052 0x33ea6c0c69f21d2 0x6942294b899712 0x1f24426500f8596) (w 0x17fc3068a7ea027 0x23a21d9c3b3078e 0x6f472d48e9897e 0x406601a92929cb7)) (q (w 0x1ad2816c48d1dad 0xb745f1502f8e76 0x40b68168edc85bb 0x3d62821c2cd24f5) (w 0xb3465b505b8cd2 0x42063e68c18a0cb 0x446280ec7fb2039 0x18743434b219642))) (q (q (w 0x1a1e34a86990c22 0x171c2f085391595 0x170a29cc58d1c62 0x1722845c6d50a7e) (w 0x2b4a84ec53b0a7e 0x186427c50a78562 0x12fc5e850b18c56 0x42ce728901897a3)) (q (w 0x47c2710c80b1c41 0x228c81f50b58c3a 0x34406c8168a17f 0x43662f3814ca187) (w 0x213a710c5911c41 0x3c62877c3c70e56 0xfb40b950f18c42 0xefc78e43ed82d6)))) (q (q (q (w 0x404e2fa90129e3b 0x2b2a87cc6551eb1 0x12e488450fb8cd2 0x27762e789dca20f) (w 0x1a4a889c6190b5d 0x3dc2d751238c42 0x32892c80b0b22 0x113a893c03101aa)) (q (w 0x44be1df840306ce 0x36228b2c1a51dd9 0x1d0c8f94d89912e 0x13cc27b8632a2ef) (w 0x16062998580a303 0x3b2a778c4931de1 0x4152765c4f50c4a 0xacc05851958a0a))) (q (q (w 0x2f3e5e788888567 0x1a628d0c2b104cd 0x7f448551ab830e 0x470670385c69217) (w 0x16347848b9d0cd2 0x47400651c5824a 0x47667188123238f 0x37b28f8c0070201)) (q (w 0x18dc43d5201a1ae 0x49360e0869aa40f 0x1ef43dd82872341 0x30b434b51a1872a) (w 0x493e0928b9c985b 0x49463d982df0f0d 0x3ab292ece710f69 0x1fc43938e8504d6)))))))) (q (q (q (q (q (q (q (w 0x3a162628eaa8e4f 0x11ba935c30912fd 0x49443de4c4b9896 0x49b63b88b42a4a3) (w 0xb7660282dd15dd 0x37c2577c56d1cdd 0x1faa602c2df1936 0x34406a85c50bd6)) (q (w 0x14e406d87ea81ab 0x3542d785b10bca 0x14e635088070b1a 0x14e26f8c73b2265) (w 0x4942e545398012 0xace2a182b29cdf 0x143427088070939 0x3b1a270c5ad0b5e))) (q (q (w 0x286c435526f9132 0x49de29a853124eb 0x429293dc4031bf9 0x1a7c6a750a58802) (w 0x1160228e409a9f 0x390644f8c9b2439 0x2196434879b10c9 0x30124a9c64112a5)) (q (w 0x3b8c9064c05913e 0x1fa41ab85ca9dc7 0x483625086c686af 0x160e2c187cf0b86) (w 0x1a8438382ad0db1 0x1e063c087850972 0x28b23e7c5791de5 0xc241c94a2d8cba)))) (q (q (q (w 0x3dae2798f6aa503 0x35c2944cfe51c0d 0x23a26b8c7730cda 0x6cc62f48e98e0a) (w 0x1ef444c878698bf 0x13142e3528d8f6e 0xc5408f835ea523 0x1bc25b84e6a527)) (q (w 0x164407a85b289cf 0x172294bc807091a 0x9c43585299a41a 0x4a9e8748874a54b) (w 0x42d2954c1fd1909 0x2c8f852ab9146 0x16ac84685f2a3e3 0x4ab63eb85f2a11b))) (q (q (w 0x439a0a1c1431a45 0x42b263ccacd18f2 0x20e47114d238fde 0x201c24c8d9aa15b) (w 0x38de4488e36a55f 0x222c7cf82b115fd 0x200c4488aff9066 0x1d648728dfc9f3f)) (q (w 0x1e126fec81f0806 0x2b146d352b18562 0x145c24d52b3891e 0x1e7c35c52b5805e) (w 0x1c4c012803304b6 0x4ade0f3837d1eea 0x2ba295cc04b0019 0x213442987c9008a))))) (q (q (q (q (w 0x1fbc3748cd901ce 0xf141b58303102a 0xe5413d810c90a7 0x4a2574c251021b) (w 0x19742e1819f0b2a 0x2cdc3e68b70a577 0x1fdc70952bd8ff6 0x128426f8db29c27)) (q (w 0x4942e285c90fd2 0x5600a848489bf 0xfee20283fb116d 0x13e295fc4bd2229) (w 0x1d4c2f292c19d86 0x1ad40f785b30a32 0x4a842c880f71722 0x486c0068809091a))) (q (q (w 0x2b92961c6a1257e 0x345c6cb4ae58b2e 0xb3438085cd13b6 0x45f44fb89b7130e) (w 0x1c84143873d1a5a 0x202435081ef0d6e 0x345e38392c3139e 0xd4455c92b10dad)) (q (w 0x4b0e18685ef0676 0xc3419d83551175 0x7bc68b8b80a58b 0xd8a5c0c8090d42) (w 0x345e1108bfb0562 0x13e42638c972585 0x1b641b1853b072a 0x2c404830d0d42)))) (q (q (q (w 0x16542c887e104c6 0x4b0e2cb80dd01ae 0xc341ca83510675 0x4b06960875286a3) (w 0x1aec35b85150936 0x17bc50383d3065e 0x98c00488090d42 0x3742ca85910fc2)) (q (w 0x4b0c36b432f8b2e 0x1a8406b832f06a2 0x325c263432f9012 0x14ec5fb811f09f2) (w 0x2c36c86d706c6 0x1fac59a839f107a 0x2024350830d065e 0x4b021a8c26304ca))) (q (q (w 0x3f2c35d86b70a2a 0x3dc0688a070666 0x20f41cf8351258a 0x1fac5cf88370736) (w 0xc343508263065e 0x3b1441f432f9012 0xefc4ad435189ee 0x212c42491bb135a)) (q (w 0x3c0426a86910fde 0x17942f58839114e 0x1fac413835109f2 0x3dc06b8fcb1702) (w 0x1cf419f8d2d01e6 0x1adc28a8721050e 0x99c0f78fc30d76 0x202418686a10442)))))) (q (q (q (q (q (w 0x4ac21a8c32f0012 0xccc44086b70e7a 0xd8c1af87eb04ce 0xc3406880d71a2e) (w 0x1b6429d832f1012 0xcce35083510dae 0x7bc35b8287067d 0x20d427c44d59012)) (q (w 0x497c4ee45979622 0x2ebc4b845ef8c7a 0x17bc4f389b113a6 0x17bc62c89ce8bdf) (w 0x498458292870d22 0x20fc71684f50bd6 0x131c3f58597114e 0xdec08f811b01ba))) (q (q (w 0x460c8e18c691a2e 0x1d5c19984d504ce 0xd4436c86d70a76 0x1a84004800b065e) (w 0x31fa06ec809061a 0x13dc19f82670b32 0x1adc2638fcb0e7a 0x202400381f32436)) (q (w 0x21948e586b4865f 0x1e1458387392496 0x1b5c02c84c31a2e 0xc3495f82250db2) (w 0x343508fc31012 0x17344e8433381ba 0x1df426386d886a3 0xcfc583822117f6)))) (q (q (q (w 0x1c0f9921b1f96 0x202418686a10666 0x1d4c1e982668667 0x3f2c24b84d5067e) (w 0x486c19786bb0d6e 0x2fec112800d03e6 0xc3435086d70daa 0x2eda197c0dd1012)) (q (w 0x1dec55c80e1160e 0x3f0c199900d1066 0xcbc404830d0d42 0x2df495f849a81c3) (w 0x1d4c58286b703e6 0x2cd43f5859909ea 0x374404830d0d42 0xcce197876d01c2))) (q (q (w 0xcc7e592bf0019 0x1a840f784d50d76 0x165e06e8809061a 0x1ad43cd879d0d21) (w 0x17a42f184f50936 0x280c1cf87eb0b32 0x1b6402c8bf706c6 0xc3435092bf044a)) (q (w 0x3419780dd1012 0x165c199826701ba 0x17a42f186908667 0x1e6c3ce87eb09f2) (w 0x280c3a9839b0ede 0x1adc7e58497067e 0xccc0f9921b0d76 0x202418686a104ce))))) (q (q (q (q (w 0x3862cb80e1065e 0x164006921b098d 0x8843be8d170db2 0x37418686a101c2) (w 0x202474640e1865e 0x2b2c81784f8865f 0xd8c1cf87eb0b1e 0xc3436984c700b2)) (q (w 0x372c19782671012 0xcce3b780e10d42 0x126e5388b7b0019 0xccc36c84c7844a) (w 0xcce07086a101ba 0x37435084c70dad 0x169c35d44c781c2 0x2ae43f581ef09aa))) (q (q (w 0x345c1b18bf71102 0x126c11286d900b2 0x374404830d0d42 0x32070c4c701c2) (w 0x38419992bf2436 0x38606e86a1098e 0xcce35080dd0935 0x1d4a263c4c52229)) (q (w 0x1adc27c83d30ede 0xcc5be8497067e 0xf4e40486a1001a 0x2bcc1e98a710d75) (w 0x1b54110859704ce 0x374404830d0db2 0x1a8407084c70666 0x470c42b875287a7)))) (q (q (q (w 0x164c13387eb0442 0x125c19f84f915e6 0x7cc35d86b71f96 0x20241868597001a) (w 0x1a84263833301ba 0x3841e984bf0972 0x1d1455c883e81bb 0x38627a839f0e92)) (q (w 0x4962199c5931649 0x3e401b43d38ae6 0x3743838bd689ab 0x16661a985c48b2f) (w 0x322cbc597127d 0xd8c02c85a78236 0xc340f981ef22fe 0x3743838c3e8bc7))) (q (q (w 0x146427c45e99282 0x202495782c70bca 0x18ac2f181488bdf 0x124c07085b30d7a) (w 0x3e6c1b18f8f0be2 0x17bc006811f1cf6 0x12fc2c68a870fd6 0x1b442cb85e9098a)) (q (w 0x374404830d0d42 0x3cea262cbdb01c3 0xb1c19f88550a32 0xb1e40492af03e6) (w 0xd8c29f887f2561 0x49c11285cb0dba 0xb1e07f82c68b2f 0x165c16384c50019))))))) (q (q (q (q (q (q (w 0xc34350858d0fd6 0x38406e87051012 0xb1e41d8bcc81c3 0x17a2262c62910d1) (w 0xb343c940e181c2 0x34b22cbc9351292 0x202488b8b6103de 0xbfe17f893a8bc7)) (q (w 0x22f22f4c12718ad 0x17be1868b6719b6 0x1c1c31ecbd7127d 0x26aa06ec0dd01c2) (w 0x2b2c35a40e18baa 0x130c76c46bd900e 0x18648f844c3844a 0x1b462c785b10b56))) (q (q (w 0x1b4e5fb8265107d 0x1e3429685db15f1 0x11344c688750526 0x20a47258509101e) (w 0x1e163f783b9145e 0x3c723cdc61d09f1 0x15b4276483d8596 0x1e9a42bc48710ab)) (q (w 0x402c66647a7838a 0x2bda432c7392266 0x30ac42591a90a12 0x176c414880f0fde) (w 0x14b43f78829109a 0x3afa43fca75186e 0x201c75848818382 0x1f24614888e917b)))) (q (q (q (w 0x9bc425495b904e 0x29824eec3bd089a 0x48aa538ce91053a 0x1c244644985930a) (w 0x2bde44d8f469193 0x2a12588c2b11671 0x197c9274a859016 0x2ce632b8fb4964b)) (q (w 0x36ba0adc42502b5 0x18748884b7d8376 0x29563138a549703 0x28fa5cfc0ff1815) (w 0x1fec8644a3f9072 0x2f362c98f84976f 0x2bba5fbc1bb1d01 0x16347734aef8e22))) (q (q (w 0x302e40d8d9c97f7 0x131262bc66d24ed 0x10942f144c59006 0x31663fc90a08bc7) (w 0x4a7a63fc89f2439 0x227c6e64c9786ee 0x29ee1b48a7a9a2f 0x1d6a6cec3732205)) (q (w 0x1ff45aa475b903a 0x34763398d1c96ab 0x3b2a5b8c7fb16e1 0x12fc8454daf8012) (w 0x38b608691a09b9b 0x4af273dc66d24e9 0x1f7c1634e8186e6 0x3a363888f40858f))))) (q (q (q (q (w 0x4ba758c89f2369 0x8bc6fa412f9146 0x3afe3798e6a9beb 0x437a760c3691d81) (w 0x207c8254ecb902e 0x107644f841c9db3 0x1125c4c7f71711 0x1f142c14045903e)) (q (w 0x1e161ba87848b07 0x38f2373c6e7118d 0x1bcc7a147c581fa 0x2cee4078b3a918f) (w 0x132a1f7d28507dd 0xa9405844cb9c72 0x24ca152c0c5017a 0x38f64a68e39975e))) (q (q (w 0x25ca773cbaf1299 0x3622780c9750dc6 0xdfc1294f418aee 0x12246f84f4385e2) (w 0x225c41c91ce9be3 0x3e163908d229e8f 0x13e27c7cab91955 0x36227cdc94d1cfe)) (q (w 0xa8436b4fb59916 0x2c2a7e1c7df166a 0x1fbc1e18d2304e6 0x3fac3078b22a017) (w 0x13c441487ef20fa 0x13e2487c8d9121e 0x441c4748bd30912 0x20ac2ed884c9fd7)))) (q (q (q (w 0x40be3a1851ea01b 0x98c132878320c5 0x2c08f8d52a117 0xdec88b835a9aa7) (w 0x24005807ca143 0x35ee6bd8236a193 0xe3e1c7838d0695 0x2966350870714b1)) (q (w 0x3bd286fc3ad23dd 0x227475251038cba 0x3c6e07a8f1a9d4b 0x304a776c1ab1dd9) (w 0x382a609c65f1c7e 0x195427c4e0b8afa 0x149492f4e3f8cb6 0xdac80545258a4e))) (q (q (w 0x402e8a982668a4f 0x438e1ba83b921c5 0x402e3f383132015 0x1b32888c3d51dbd) (w 0x390a88ac295053a 0x315c34c4e438cb2 0xd7c60e8228a2a7 0x249a5f8c5c117e2)) (q (w 0x1bf48364c1d959e 0x46863bd8b34a0db 0x37f637682051bf9 0x46a627185131c39) (w 0x2fc263dc6ed18f5 0x2fc62e3911904c2 0x2fea8dac6211d79 0xdf46734bfb8932)))))) (q (q (q (q (q (w 0x81450a4ce7861a 0x381a8ddc8110de2 0x18542f951cb9a02 0x184474e51cf827a) (w 0x1d47e9521d8b1e 0x48ae0f5825a9fa7 0xbe2927cc9d1681 0x11c413d8bcf1842)) (q (w 0x294a5e7c42908ea 0xdac3fa8b0b171a 0x35e42508e2a9843 0x496620491649af3) (w 0xd7a93ac7db1f81 0x10048b25277861a 0x4a1e25b84eaa50b 0x362e3f886e31b15))) (q (q (w 0x3152739c21b1ce5 0x315620f911714ee 0x1d5270ac2c31c29 0x348a144c2890a3a) (w 0x29c228ec72f212e 0x225c51e463b8c76 0x3c761688f1ca12f 0x306a46cc8d91a15)) (q (w 0x384c2a54d0b88f2 0x12542d64e138e46 0x4a7e6348e94892b 0x221a170c2ed05c1) (w 0x1f6c60e52af8fae 0x124403a84ec983b 0x384603a8e10a563 0x1f9476b802715e1)))) (q (q (q (w 0x4af63fb90f695e3 0x4b063c18b35111d 0x29e2747c8071d1d 0x402a961c8a3037a) (w 0x15f4349500b8fba 0x4b1e14386b6a58b 0x136403d802920ad 0x94c8f682e504fe)) (q (w 0x1c2402c922503ca 0x223a8f6c21b1f2a 0x226c51f5225a4f2 0x99c59a8b1aa593) (w 0x4b2e3a486bc9637 0x492272cc5f51cb1 0x19c45ce52cda06a 0x7f491252cf824a))) (q (q (w 0x489636386cb0eae 0x3028dcc89f2371 0x402c1ae52d18112 0x1d4915500b82b6) (w 0xf3416e8bcea457 0xffc45b42dd9136 0x20c42069280879b 0x8143788d78881b)) (q (w 0xd046cb48318806 0x8b21a0c4b90e16 0x6dc8914bcf809a 0x6946714d798cca) (w 0x112c42552818802 0x42b2225c54f0e52 0x226c34850ad89ee 0x15629e8054a5a7))))) (q (q (q (q (w 0x20146028bed1c05 0x34625f6c2f107b6 0x22745614d198652 0x35ee0ff8d7a9587) (w 0x46b296acc05221d 0xf1466c51ad8cc2 0x4b665b08936a5af 0x3b6e4018fdb1db5)) (q (w 0x3ed2294c5290d8d 0x465a7dac5770e16 0xf6c49b4fdb8aee 0x2d2e2828b4aa32f) (w 0x3dc65e68f7109f1 0xcbe3508705065d 0x222a76cc2051db1 0x1db487a52db9072))) (q (q (w 0x2b2644e8ac8a1eb 0x2e6296ec39b04cd 0xb0448d4b998c32 0x47b44f552df94fe) (w 0x47b610d835b1ed2 0x2efa970d2910019 0x187424a4c07980e 0x314e6298936a5c7)) (q (w 0x34ca185c30b24d5 0x2fb423b4cb39966 0x199c856526b87b6 0x4b9e07a800ca5cb) (w 0x3ec51a52e981f6 0x1ef41589190946b 0x1ed222dc45b0f6a 0x1e1a3dac7bd2322)))) (q (q (q (w 0x3c4400651918562 0x3fc60e68ff0a5d7 0x2e7232cc659239d 0x385c85851cf823a) (w 0x473c976c00d1d7a 0xa7a8e7c58d14d6 0xa5c3b282090522 0x4fc54542918826)) (q (w 0x1a5209fc8390cce 0x2e2214bc1c30c42 0x24a42d6429f8bea 0x47da494c5f5108e) (w 0x205483b834d052a 0x3d6214ac30306d6 0x28344bb51f78cce 0xa6e30e829aa5df))) (q (q (w 0x3f3225bc4b709c5 0x145c6ec4fcd8d42 0xcdc01a8eb71426 0x37662c385de9427) (w 0x420a75bc37b126d 0x1342725083860e 0x164272405b80b6 0x12e438c84eca5e3)) (q (w 0x18749719067004a 0x1d52979c48f0ad6 0x3a9c9158e111fa6 0x421c7e9c2f10e2e) (w 0x4bd62bb88a306ca 0x228c040837f1fa5 0x19747c74fd38aee 0xd849278b209f1f))))))))) (q (q (q (q (q (q (q (q (w 0x3a52927d1171a92 0xe5e64e83f3072e 0x25321f9cc4b241d 0x1c84625c94b1a46) (w 0xe5c62d86850a3e 0x1c2c01183f3074e 0x13e470d848b237a 0x15dc32d86550b82)) (q (w 0x493c7c791171fa6 0x8e04088a31652 0xe5a245c5190ea9 0x1ee4385929f061a) (w 0x228c04084691d4e 0x12e470d4c5b8aee 0x1c6c31a520f8e16 0x13dc97bc65b1392))) (q (q (w 0x4be63c38ad309e6 0x4bee259865b0a89 0x4bf64a58b231299 0x13e432a86910bea) (w 0x1ee4390874325f6 0x10a421280a925f2 0xfcc0e28461222e 0x228c7128007184a)) (q (w 0x15dc90780811652 0x4be43dc40a99fa6 0x445c2128455050e 0x11562bb88a30102) (w 0x309616f846918a1 0x1ee462d826125f1 0x228c23a85770102 0x122c0118a3c98a3)))) (q (q (q (w 0x8e04088a3050e 0x228c22a8c2518a1 0x1f8c94f4c259652 0x10a432e8bdf111a) (w 0x33140128f6e98a3 0xa1c011839703e6 0x2ca404083f3184a 0x3f4c2bb920f18a2)) (q (w 0x115405440239146 0x228c5948c510046 0x8e2bb920f1fa6 0x348a054c3c51261) (w 0x24c44a58397878a 0x475434d4455929a 0x70c60b8c15184b 0xf145174c179146))) (q (q (w 0x1fd44a689311296 0x2048eac5f518b7 0x4a7e2bb8c17126e 0x4a764c1929d1311) (w 0x261e4c3891113d9 0x4a741cb929b12a1 0x24fa94dc98312a3 0x4a7607285a125c6)) (q (w 0x1ee43ab8a611299 0x252c94e929b0e42 0x28f431b904f18b6 0x13e42bb920f15de) (w 0x4bd494f8a3d0caa 0x15dc60b89371fa6 0x8c451837b0102 0x13dc25992f698b7))))) (q (q (q (q (w 0x475434d520f89e6 0xdec49b8c5b08d6 0x15dc60b920f0046 0xc8262dc0811146) (w 0x24c449f83c522de 0x2f0c0e6894b126e 0x119c8bb8b810a36 0x3abc34884f905d6)) (q (w 0x197451f888d1f1e 0x305c9078c5b0852 0x20497a802306f6 0x45da011c5771146) (w 0x8c486446785d6 0x19f46f184cc982f 0x2e0430e92c320ce 0x228c27984f5182e))) (q (q (w 0x305e01180070aee 0x10a451f8ed309f1 0x1c2c7af4a3f9146 0x419c2d684cd004a) (w 0x1c2bb84f90c22 0x12d48844c5b891e 0x11842358ea2a213 0x1ee439092fc9d47)) (q (w 0x6f42fa8bc91d46 0x397429d8699147a 0x28fc00385771146 0x316c8848fd30102) (w 0x2f046ec4fd3891e 0x103c20b872d14fe 0x20a461b8b2310a2 0x2514499894d0c9a)))) (q (q (q (w 0x2044a589411262 0x419c38885f51cb6 0x316c2908fd31c36 0x28fc2bb88a3236a) (w 0x1a642f0869a90a3 0x305c428890c9783 0x3a9a011c9490046 0x12c1b048518e22)) (q (w 0x1c444a24c17809a 0x1d5c53f87b30e5e 0x213492f860d0bfe 0x30dc3908417081e) (w 0x1ece41487ef1a46 0xdec49286c107e5 0xf1c1e2893724be 0xfdc20b838d074e))) (q (q (w 0x24c43268c370f66 0x20433f913d1296 0x148480885771146 0xdec054893687e7) (w 0xfdc42683a708e2 0x252c41487ef186e 0x29e434c85f50c6e 0x228c040894d07e6)) (q (w 0x25121f9d0110aee 0x251c23c848d1b16 0x45cc8d18f870e42 0xfcc17887172316) (w 0x28fc2bb88a309f2 0x86c7a143f3921a 0x1d5413082850f0e 0xbc438b918b22e6)))))) (q (q (q (q (q (w 0x2b5a3d9c8a30102 0x4a8a53cc2251cea 0x1e43ec800b1a5a 0x24da56bc4eb0db2) (w 0x2b5c25e926108aa 0x1c843aa8285050e 0x2ccc53c858f2022 0x13dc90e87b30102)) (q (w 0x15dc45186111ff2 0x11a40e98e0288ab 0x2f0451f84551d4e 0x28f42f685eb0aee) (w 0x1d5222ac8a30c22 0x11543c3925104c2 0x15dc45180811666 0x115690e84f7147e))) (q (q (w 0x2d2c3968ddf22ad 0x147492f8bf90c1a 0x20a461b869f081e 0x24c44a2892d128e) (w 0x1c2c499894b129a 0x33b431b84550dbe 0x487451e92c31ff2 0x28fc1f985d90c22)) (q (w 0x243480888a30102 0xfce01189491282 0x381a22ad0f909f1 0x17ae08f8bdb21f2) (w 0x49c5e68a3309f1 0x1ecc2f5800c8f67 0x25421f9c02307e6 0xd8c73a87b90e42)))) (q (q (q (w 0x3d7c5f88ea308ba 0x34449b898317b6 0x343ee807901ca 0x3fe42d68f311d3a) (w 0x121c6ed8a650cba 0x40445c0861d1812 0x1b042bb88a30b1a 0x11ac3dc4951a10e)) (q (w 0x1e1c28985150d36 0xd8c1ae821f00b6 0x29bc27985771146 0x11ae6ed87e9024e) (w 0x109470187431a4d 0x11ac51fc41f222e 0x15dc451812714de 0x13cc51f446b89e6))) (q (q (w 0x1b044c18986947f 0x20342d680e512a2 0x135c39085190fd6 0x2ecc3dc883f0d46) (w 0x3a8473a826515de 0x13d404090870452 0x352449b836317b6 0x15dc2ca8c77147e)) (q (w 0x3418a811f1146 0xd741bf86c108d6 0x47c2ca8c77147e 0x1b04235800d062a) (w 0x493a26bc5771146 0x1c5c6fc8467158a 0x2036451808106fe 0x1c2c3dc8c510f0d))))) (q (q (q (q (w 0x98417591770e86 0x228c0408b29249e 0x251a4a8c4f30aee 0x70c4ac49878e16) (w 0x14645ed83970d36 0x27d4928800d0e42 0x15dc040846b13e6 0x119c7c7893709e6)) (q (w 0x25441bd88a3130e 0x1341b1446b901a 0x37ac5ed87e9001a 0x445c23584b914be) (w 0x15dc451898708ce 0x2732235c4d7158a 0x4aa26bc9d70b9a 0x34486b867d2012))) (q (q (w 0x2e0430e829b2586 0x13d427988a32022 0x20366bb89368d37 0x1e1a34dc69b1219) (w 0x56c8c5846720be 0xdfc17887171566 0x22ba0adc4f31146 0xd8c5328229055a)) (q (w 0xc542c8815b1bc6 0x10a41d0810123e2 0x187414d92c30cfa 0x1a6c48690111702) (w 0xfcc27984f508d6 0x8e4a488a30046 0x305485a8e4709f1 0x8e011893c82b7)))) (q (q (q (w 0x29fa1f9c6411415 0x35bc49b469b976e 0x48c41ed8d18915f 0x2a224a8c89f06f6) (w 0x201c6cd495986fe 0x348c1398320930f 0x105c53f42738786 0x406400649cd881e)) (q (w 0x47c8df4a79a24a 0x383c6ed800d150e 0x174c49f880b0b1a 0x24dc1bd85cf1282) (w 0x8c4a1893d10da 0x40fc6458ea09513 0x1cc54a4ab388de 0xa243aa80bf0cea))) (q (q (w 0x15ec3dd87b90e22 0x1dd415582898392 0xf641eb8b6108d2 0x402461d81891566) (w 0x452c6018d770742 0xc341bd89e70852 0xe840c482888ceb 0xdec44c8c031aee)) (q (w 0xf2c70183d707b2 0x2d8415682ab043e 0x237439888d68313 0x1b2c2958769123e) (w 0x35743e4882b0d92 0x1fbc303884f109a 0x27ec4b289f5209e 0x309c1098189177a))))))) (q (q (q (q (q (q (w 0x7f45b09117051a 0xe9c33a830d06f6 0x25320c4c3d707b2 0xc341bd81891876) (w 0x40245598c3a8313 0x6244a684291132 0x24f401189491512 0x62649b830d06f6)) (q (w 0x15b48bb870b147d 0x1b400642898852 0x7245bf857b09ca 0x1d041448dcf150a) (w 0x37440b285a903ee 0x25446848c7f08de 0x36346c2926b17da 0x227c402923107b6))) (q (q (w 0x24dc1bd830d0312 0x59649e80231292 0x7e401880350b61 0x123c01585b08313) (w 0x34949894086f7 0x49c4a043cb8452 0x16a65ce894087b7 0x1e1c29f83cb07b6)) (q (w 0xdec048857b0f72 0x109438581890516 0x107c70191170512 0x15ec0e440918fc2) (w 0x109c73380910f7a 0x107c70184251c82 0x219c316802110c6 0x24644f91170e82)))) (q (q (q (w 0x2441a991c11281 0x107c70182890042 0x1d0443188350fc2 0x4732048c89f222e) (w 0x172a0c4c6790ac2 0xdee1a98a031c0e 0x1ee48d18ad309c9 0x9c01a810f09f2)) (q (w 0x399c0b3828b03f2 0x2446e7818906f6 0x109c43187e1106a 0x380c14484251c82) (w 0x445c3a08867083e 0x8c8284091913e 0xc6401180911006 0x2464a4893d02ca))) (q (q (w 0x137436c8fa90391 0x1ed42bd8e730436 0xdfc38b8cfd083a 0x445c70187410122) (w 0x252444f893d0046 0x326c2128427083e 0x482c4a24091884a 0x200c8244167926a)) (q (w 0x6264a485f51a2e 0x69c23982f51259 0x9400641f9833a 0x381c2728bdb0513) (w 0x3c242d88f5b1bb6 0x41242a388030b1a 0x190423c81f90d06 0x24d449989451fea))))) (q (q (q (q (w 0x2444ac81650312 0x252449e8c7f113e 0x25340118943128e 0x7e601089408313) (w 0x327c4e9437b9406 0x8c0c4837a8797 0x250c8e290488313 0x8c0c4837b07b7)) (q (w 0x1e7c36a4189927a 0x57c25c886720a6 0x3e440c081c90256 0x241418981d301b2) (w 0x11bc17a82eb1c06 0xbd6385889f1cce 0x1c2c3cf8d971405 0x17b40c18678883b))) (q (q (w 0x12e436c83550b96 0x3b0c20e8473121a 0x219c82987db1006 0xbd4385889f1a2e) (w 0x11cc3d691a88307 0x227c63f863102be 0x1cfc25c85e70e16 0x471406c814682bf)) (q (w 0x51e2f38da70c5a 0x1f6c36c835514bd 0x51c0af88630fb2 0xbd4385889f0972) (w 0xfc0e981831282 0x4944a041478632 0x47840e485e70336 0x4afc05690470c62)))) (q (q (q (w 0x1ef43ec88030af6 0x1d04233886710c6 0x380c8dc82672346 0x227c18c803f028e) (w 0x119c27c40ad8e16 0x1f7c41a924b1d86 0x8c0c4870b015a 0x24f444f809102ca)) (q (w 0x15ec05540ad9292 0x1eec1b1818500a2 0x8848d187e7056a 0x2ae3858dcb0ee2) (w 0x51e3fa8167128d 0x3c248d9415f82ca 0x59e4a189412092 0x57c39087b90eee))) (q (q (w 0x2ac011857b1486 0x2444ac893d05be 0x51a0afc949113e 0x1ddc3dc81838e42) (w 0x227c0e4862f0ac2 0xdec1ed894905be 0x2ac0b2802302be 0x2b416f82652372)) (q (w 0x31fc44f809112b2 0x219a0afc949127a 0x46e4055815f0306 0x31fc056826505be) (w 0x227c0b2893d12b2 0x2502048c0911292 0x88401f86db0972 0x2ae18c870b0ee2)))))) (q (q (q (q (q (w 0x8da056cc9b028e 0x3b46b68735040e 0x33ec1908507060a 0x24c44a381d51256) (w 0x260c90f8935128a 0x210449e80ab015a 0x326c14683e1074e 0x2ae0b289490122)) (q (w 0x3ac41bd85b702cd 0x2ac388880124e6 0xb7c44f893d0046 0x2ae4a480911936) (w 0x401c03785a70391 0x2adc109922122be 0x2ac1bf871719fa 0xf8464d83cf05be))) (q (q (w 0x227c49e80230122 0x180c85740919292 0x235c47584188157 0x3b633484f8815b) (w 0x2cd441c92cb09f1 0x57e3358b48828f 0x4b6a0b2c7cd1c95 0xa0412941678cae)) (q (w 0x2fbc4aa418384f6 0x24440728928830b 0x320c4c1d51a1e 0x4a420cdcebd1e36) (w 0xef447041d38246 0x5960b28324840f 0x3bfa13dc1c305b9 0xa7c6a042818cbe)))) (q (q (q (w 0xad621c8c26853f 0x4b8216ec425184d 0x1fdc58642df958a 0x43640b442f58e46) (w 0xf3e5e08c2486f7 0x3ad21edc3d102e5 0x12fc36d4419a162 0x189c926441d8ede)) (q (w 0x141e143875489bb 0x169e39187f716bd 0x125627c90b10929 0x13a436d891909d5) (w 0x17b65d0869a8bcf 0xd2c1a480431a21 0x7f470246318606 0x19d679c8b190212))) (q (q (w 0xffe20183ff0ed5 0xc2e1a5830b068d 0x43b234dc7791da1 0x2ee2365c30306da) (w 0x444a39acbbb229e 0x1aa417a47698b1e 0x31ca354c7231086 0x384c89a4777985e)) (q (w 0x65a37bc7230dee 0x2ed20cbc0a1087a 0x10f60cb8169010e 0x13a23cfcf991c35) (w 0x179a3d6c4bd185e 0x3f022f3c04b00ae 0x1ed66a180ff2032 0x3c4a475c82f1475))))) (q (q (q (q (w 0xece4148c190766 0x304a482c5f71099 0x46944254911837a 0x427248cc7fb0786) (w 0x28b467a8c572356 0x12ac60e491f8cba 0x2fd2255c7d7124e 0x388c44384f30a6a)) (q (w 0x54c1924929a15a 0xc0c1b3912f145e 0x27521b3c3bf0ff6 0x213a4a8c9730cbe) (w 0x1fec42183250b46 0x25663108f1a9087 0x210e39190811085 0x280e2ca811d0b89))) (q (q (w 0x123490e8f9909d9 0x13e47cc9286947f 0x2a2618e8c189487 0x410a559c1a70d05) (w 0xfe41e64ab7840a 0xfe613f9056879b 0x185c401908d0b5d 0xf6449b4ad3906a)) (q (w 0x2b5e56585aa87b3 0x388a586c4f517f9 0x1f6c3eb8d3f0cba 0x2c3630b8b0c9693) (w 0x2cfa5afc7591a69 0x2cfe44387b9104e 0x344a5b0cd09126d 0x19cc5a94bb98ce6)))) (q (q (q (w 0x1f5c3f085b096a7 0x2ef63858f349777 0x1a4a531ca63126d 0x243a5f7d21d1f32) (w 0x302c27f86490826 0x1fbc818925f14ea 0x4742e44bf19052 0x2ff65e9879e97eb)) (q (w 0x1f60618e4500f9 0x2e1c05d804f1b21 0x3d02605c055010e 0x426449b4c1d8e16) (w 0x3e6493e8690984b 0x309e5e684bb2052 0x2b22628c0fd126d 0x3c7c4444c5b8ae2))) (q (q (w 0x19c465c4c738eea 0x2e2e3fd8b8a9973 0xf6a188c311126d 0x1f5c65a40fd81fa) (w 0xedc5ad8b0887b7 0x35843ca4b5b8ff6 0x34463b4cb58ec2 0xf8c49b4cfb81ae)) (q (w 0x7b60f6893687c7 0x24da0f0c1e1126d 0xcf449b43398672 0x28165028936867b) (w 0x24da503ca07126d 0xf5c49b433b8676 0xcfe19f893687af 0x24da19bc337126d)))))))) (q (q (q (q (q (q (q (w 0x282449b4a319462 0x40618c81009413 0x24da07cc0f9126d 0x3dc49b40f381e6) (w 0xcc6198893681ef 0x24da07fc0ff126d 0x202c49b4805900a 0x202640489369017)) (q (w 0x24da1c0c381126d 0xdf449b41e783ce 0xc36186893686fb 0x24da187c30f126d) (w 0x7bc49b41e983d2 0x7ce0f9893683df 0xe121c4c3190711 0xc641c143858632))) (q (q (w 0x7d618c81f48707 0x24da0fdc31903f5 0xf9c49b4335866a 0xf961f2893687cf) (w 0x24da522ca45126d 0x2d4449b4ab5956a 0xf461e8893696a3 0x24da06fc31901bd)) (q (w 0x9e449b43a18742 0x23be477893684f3 0x24da5b3cb67126d 0x2c1c49b4ba5974a) (w 0x32266448936960f 0x24da636cc6d126d 0x312449b4c6798ce 0x327618c8c9c9893)))) (q (q (q (w 0x24da67ecd3b126d 0x33a449b4d099a4a 0x330e661893699d3 0x24da688cd49126d) (w 0x359c49b4d139be6 0x34966ab89369a33 0x24da56ecadd126d 0x28dc49b4d279a56)) (q (w 0x34ae71d8936946f 0x24da543ca87126d 0x382449b4d0d9a1a 0x300e60189369a5b) (w 0x24da69dce01126d 0x2d6449b4d3f9b42 0x2a46548893696b3 0x24da6a0cd43126d))) (q (q (w 0x3ae449b4d439d52 0x355e7dc89369a93 0x3b5a45dc8bb126d 0x383c49b4d678632) (w 0x35be7ba89369adb 0x24da6bbcf6f126d 0x498449b4d859efe 0x17762ee89369b1b)) (q (w 0x24da6cdcf3f126d 0x3fdc49b4da1a006 0x41618c81049b97 0x24da6e7cfb3126d) (w 0x417449b4d1f9a3e 0x376686589369ba3 0x24da637cc6f126d 0x2fcc49b4ddf9fb2))))) (q (q (q (q (w 0x37ae89c893697e7 0x24da670cce1126d 0xc648b74df3a28a 0x38068c389369bf3) (w 0x24da702d18f126d 0x2ed449b4e09a33e 0x383e89d8936976b 0x24da709d17d126d)) (q (w 0x2a3449b4e3ba216 0x308e6118936951b 0x24da541ca83126d 0x2a7c49b4dd39ba6) (w 0x39069338936953f 0xfba722d21b126d 0x216c49b43ef8632 0x391e746893690b7))) (q (q (w 0xd3a72dc3192469 0xc6492d434f8632 0xf761ee89369ccf 0x24da3e2c7c5126d) (w 0x2e7c49b4e73a326 0x4be0978936973f 0x8d2606cc0d126d 0xc6401f42358632)) (q (w 0x39d618c90d6807f 0x24da563c319158d 0xc641f64e8da24a 0x3a8e798893687db) (w 0x24da754cf33126d 0x3e7449b4eb1a17e 0x388671089369d73 0x4802542ca85126d)))) (q (q (q (w 0x402449b4ec38632 0x3b5e95b89369da3 0x24da2f1c5e3126d 0x135449b45ef8bde) (w 0x126e24d893689ab 0x24da368c3190da1 0xc648f84effa30a 0x16ee2dd89369e3f)) (q (w 0x24da06ec0dd126d 0x49dc49b4f31a142 0x2bc618c8af09e67 0x24da79ad275126d) (w 0x284c49b4ce799ce 0x29e653c89369427 0x40b25f6cbed126d 0xcbc49b43198632))) (q (q (w 0x1cd639a8936865f 0x24da21ec43d126d 0x34e449b47b58f6a 0x3f607e89369a73) (w 0x2e6a49bc7f51321 0x1d646d64b9b8606 0x474c2f64f3f8d3e 0x20a4391905918b2)) (q (w 0x193c32389cc8bdb 0x3d060e78320939b 0x1cec3de850d0d71 0xe346b090cc9e87) (w 0x348c82c8793218e 0x203c27f8a6114ea 0x243a1c6c8290fde 0x193c51d840f082e)))))) (q (q (q (q (q (w 0x2ac4734490f8c8e 0x28ca734c9451292 0x3dbe2208a2d06a6 0x3b8c53483ef160d) (w 0x290c272849f0d66 0x197495d80072052 0x157c279891f0732 0x2d248fd8a2d0a76)) (q (w 0x110467a82b11126 0x20ec18787ea8563 0x29fc24085a687df 0x127e3918c5923de) (w 0x157e1e88bcb1769 0x29fa359ca8d07b9 0x31a43c14845908a 0x2f2e68492ea923f))) (q (q (w 0x70415082ab0185 0x2f4c8564c6987a2 0x197434c8eaf1f32 0x16344038ad69d5f) (w 0x126c3f28edc95af 0x138c276804f150e 0x4724888449b9c42 0x4392771c7e30626)) (q (w 0x3447964f758f86 0x19742c69093192a 0xeb41034f2d9c3e 0x55c3f6888e840f) (w 0x172476287790e1e 0x12e42e187e50fc2 0x223c3678e1a82af 0x17247b987ed001a)))) (q (q (q (w 0x12e42e185950fc2 0x10f40cb83d08d9f 0x10f61df88b4832f 0xa220b2c7fb02c9) (w 0x28fc78c85911e3e 0x197484b42899d3a 0x93412282a28fdb 0x13b427187b70b82)) (q (w 0x21cc24387170eae 0x1c8414f84f912ce 0xee461b8d230812 0x203c414863706ea) (w 0x93675e92e6848b 0x1c8c1b1916d13d1 0x33ac61b839707ee 0x3c5c267802308d6))) (q (q (w 0x29943ee84871d46 0x18dc06880090b1a 0xa6c5ec84b91ac6 0x27cc33d80228547) (w 0x3c5c26782a313da 0x2f6425c84a11e12 0x4aa41af42a38536 0xf146fa898906fe)) (q (w 0x27ec4f789f50046 0x3c2478b84cf0546 0x2f7c3ee84871d46 0x3442c68a650fae) (w 0xa6c5ec84b90942 0x11ae391838c8547 0x259401186e30eb2 0xa8c4b1895f12c2))))) (q (q (q (q (w 0x133c5578bd90972 0x2f7c14d8f091e2e 0xa8e2c68a650fae 0x376c00691b51261) (w 0x2f7c4a647dd8b1a 0x376c0068eb50fae 0x1f5c75a48b58b1a 0x26265ea906692cf)) (q (w 0x128425c867b13e5 0x344f680231312 0x16346ed8f17099e 0x3c5251fc8b50102) (w 0x25cc4f48c43121e 0x12e41cb87230e52 0x8c00689891ada 0x3c5c2cd84cf0cfe))) (q (q (w 0x16dc2c68ddb164a 0x1f7651f88b50fba 0xa8e3ee82a30bd5 0x25d4621824512ed) (w 0x2c942db89511e02 0x197431b858d0e96 0x91631b8e870caa 0x113c1fb92a906c5)) (q (w 0x27bc4bd89f50342 0x9144a547dd92ca 0x2abc5d883750fba 0x12e42b58f091276) (w 0x17ac18a865d0942 0x3a346b18bdb023e 0x9161518b251e2e 0x71c130827f1ba9)))) (q (q (q (w 0x19743f686930e9e 0x147c0d08f6313f6 0x934012802b12c6 0x2c9478b800d12f2) (w 0x15ac122874b1bb6 0x3a8c1ba829b1e12 0xa8c49d858d090e 0x147c39081648fbb)) (q (w 0xdd4072800d0056 0x16342438ea30772 0xa6c151893b0fba 0x16346ed82450ad6) (w 0x1ebc84588a68fbb 0x1a4c27681c7017e 0x229c34a47af8d22 0x15dc2bc908b038e))) (q (q (w 0x51413280b10f5e 0x19542f980250056 0x424c27c87d70b5a 0x2c948da8eb5091e) (w 0xa8c2c6874b1bb6 0x376c00687dd048a 0x13e20a2c2450b1a 0x1d2c3ee814517a6)) (q (w 0x2f4c4a341458b1a 0x16345e88946848b 0x25d40de8a2484cb 0x41dc79c8415136a) (w 0x28344ba42a3902a 0x4245ce86370cbe 0x15ac0a289a30546 0x121c7518f0913e6))))))) (q (q (q (q (q (w 0xefc4da42a38b1a 0x93444d896119b2 0x27d488187ed1692 0x27cc75180e50546) (w 0x3c24243829b14ca 0xa8e0a289a30b1a 0x916132824509f1 0x4ae427242658546)) (q (w 0x12e44c480d10547 0x121c14d82651b4e 0x3a4a122c2450ad6 0x1ebe25d82659c4e) (w 0x98413f838323a1 0x147c512874f037a 0x3401592f30252 0x1b040a28f1701a2))) (q (q (w 0x3a8c14d8f09048a 0x15ac243858d0f5e 0x27ec96b896484ff 0x33ac4088c071352) (w 0x4bbc4fb474f8d82 0x12843a789f9134a 0x2e742e386370cbe 0x3c5c126827f1c3e)) (q (w 0x3a8c7848245028a 0x16343d7829b01ca 0x253a13fc56b090e 0x252c5068cd9078a) (w 0xa6a3eec939129a 0x15ac24387af049a 0x13b43d2851e916b 0x147e73a80250056)))) (q (q (q (w 0x1f7432f8b81173a 0x3947518f09028a 0x121c2c6827f0fda 0x1f7645a829b0ad6) (w 0x34409490bb0a3d 0x1f7431b8b81173a 0xa6c75187af04fe 0x5142c6856b090e)) (q (w 0x3ad495684f884ff 0x1d2c5ce8e750302 0x26820c0c27f0b1a 0x10ac3668981040a) (w 0x2db41c1875723d6 0x33a28fc6c117ca 0x106c43882950b06 0x41dc529838f04e2))) (q (q (w 0x18dc1818cd9142a 0x231c4aa40cf9022 0x33c4d389a91342 0x147c45384451292) (w 0x6344088ceb1582 0x136c3eb85f30262 0x406427c80250aee 0x1a54563800f1d6a)) (q (w 0x4240688e750d26 0x1c6c5ce81810942 0x51478b858d0e96 0x39413f82450d82) (w 0x2a1c78881750c6e 0x3dc400640cf9e22 0x16346b6827f04e3 0x3a34138438f9d1a))))) (q (q (q (q (w 0x1ebe06881288837 0x33c1c78f1f173a 0x4702067c1450c6e 0xe3e7b8812921f2) (w 0x1f7613f81450b1a 0x3443f6ca3308a9 0x3c4454348b584fe 0x147c3a7894892a3)) (q (w 0x136c0c6881119d6 0x1a4c3eb85f30aee 0x3ad480c84f9004a 0x25440808ac70302) (w 0x1d2c5ce871b0942 0x22d43ee8f110cbe 0x51478b858d019e 0x39413f82450d82))) (q (q (w 0x3af407a8270819f 0x33e13f858d019e 0x33c7b88a9d0b59 0x17ca0c0c27f0b1a) (w 0x13e432a8f5901b2 0x16bc3eb874b0302 0x33e2c6827f019e 0x45ca0c0c82920f5)) (q (w 0x252a0c6c8a305e2 0x1d2c27c42459856 0x1634067861d0c22 0x362c3918948819f) (w 0x9c8ef845484ff 0x188c7034455998a 0x228c71244db8c26 0x17fc67f451f8aee)))) (q (q (q (w 0x1d3e6158a75186e 0xefc3a7860d1855 0x1f7666a8bf08e9f 0x2654006818304f1) (w 0xf7408d812122fe 0x60e10d837d1c0a 0x20a450589dd2069 0xd243e88d32916b)) (q (w 0x28cc2ca89c492a3 0x30a450d496597a2 0x19740cf8c770942 0x7c8204977912e) (w 0x1c8c68785a71aba 0x221c232888e8b4f 0x20e4333888692f7 0x8dc1378d229303))) (w 0x26261bb81cf0786 0x265661b907914e9 0xe3e3f48311071d 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,19607857378574915031216417081984598020),(8,3837174995301750185989),(10,11953868503918762827785),(11,10773348923201055662093),(16,16980287575),(17,1013416031312281672),(30,5963285945831437142467741565132836),(31,139103723774005),(32,8560302670631463428232),(34,31435871780643096209276935),(42,126457260597391),(45,936859236566360199),(51,4685765759487887794205),(62,515043509127709532470593568902),(63,32643210955081356404826129),(64,139103321989303),(70,38083487868852574695555102),(72,9372085506265330876488),(73,544755279439118145865691381904),(74,130302598054029),(75,828762948696850495),(77,33248928387619565296934929),(78,44863027004546143139845368848773611526),(84,85770296074293),(85,314474553005990655443782287404),(86,19345137664825822487609374),(90,4686022498754461556798),(100,3099179117818564100100),(103,123709488275657),(105,1153060607929073883),(106,73752813911220226362613907),(110,127008962437172),(111,100067571884085),(112,109964048375872),(113,968374535534575763),(118,1004420928229703839),(121,86321663205428),(123,117107988783156),(124,86321663090740),(126,66498779175494311507755060),(127,117107988668468),(128,702643465285042229),(130,116558702747701),(131,1144037465621446814),(134,12819341489),(135,132505782591689),(137,4279914873517609754644),(140,34088551882774),(150,117659959279767),(151,72846082535910470965256244),(153,2398355983549021282333),(154,36874525164759746403885085),(159,631415919036265033522105000068),(161,8080642276071874658451),(162,8302025743299115557047),(163,631425288691045456954275774638),(170,3431387165774374477845),(171,9408879931166014693577),(172,8781695141206782714022),(173,9445818456958974992544),(174,7342659925882862485639),(175,77077101530108795473338518),(178,37782916652444047859163156),(179,1153061707440677054),(184,544759510679549850211432243333),(192,2576175540340695539128430949138463),(193,8560329682331811176500),(194,5192853989889966067631084611747868),(196,4320462763232461652628909836378153),(198,8892393616748611903657),(199,67405731727066671241920652),(200,122607224676495),(203,5172564142671518223299024740556852),(205,9003002016999761223814),(207,1148541614467629206),(216,8560302672830822645896),(223,58337681405931764137042065),(233,1040449725516734599),(237,250083535194077072818136317958),(240,95119098552372),(243,92919806599220),(244,125905424130100),(246,95118829854772),(247,125905692565556),(249,125905155432500),(250,774711505958502453),(252,16980295893),(253,1026915284114505781),(259,1842040971433844782),(262,17531416839961858464342022),(263,30829748429675369062522886),(273,2398328961401165701149),(280,8523251546600273862791),(281,15099961385),(282,604186074354943536044069462069),(289,64986515114355347831464095),(290,138546988679228),(294,8117526769664288530566),(303,220455974060076),(306,64987622054120955110260871),(312,8302003222551595204740),(313,4686035975465530138644),(315,9335137994715606622356),(316,846777894210412596),(317,77077876451004021852266653),(319,1080932636958695492),(320,9445872500154502996125),(324,574473397533615127272243822645),(328,314472437127551890268254257199),(330,255033179546553311831286497284),(331,9445746397715535241373),(333,1013427027905683604),(335,527400239504812618151795007529),(337,62871559102898836817985668),(338,515045321926098099812703469702),(343,549710363109187388973622886534),(344,5172640919135090053105432797978806),(345,131402243891334),(346,9408879910273146044591),(349,8449599694786327248983),(351,292764765259030545),(354,4612208468423514431524),(355,9408970008105223291046),(359,131951059410985),(366,8523265057949247488175),(367,8523364151434700537988),(368,132503634845841),(372,106115355779217),(378,4612194982366663901220),(382,1835095),(383,12886278201),(389,292172589687836830055383875588),(390,12282388532),(391,12550823988),(392,12013690932),(395,8302034753246343700625),(396,574473397090807676367725953077),(400,270246767524872212),(404,9445872508951536042172),(405,20605386951702276787919143794842648604),(406,21103888044655015485447982483543195679),(407,1085494519158644788),(408,103916265185332),(409,9335151503865624060082),(410,103914923008052),(411,846777896022474804),(412,9002857885867223318580),(413,9002857885867223187508),(414,9002839868169239298100),(415,9002857882567748780084),(416,8892402627247810994377),(419,279253966913847318),(423,348491185511860379494719260172708702502965),(424,139652204838999),(427,8191322751510859112615),(435,4686035980413466746909),(445,4482878044082744748514611005898892),(446,101717107875892),(448,106115288604724),(449,105565532897333),(450,101717040758837),(452,105565532782645),(454,4686036006805437251688),(455,557138004968402315688916795444),(456,1148541614467727558),(459,572025879400980509),(460,1153060607929049303),(464,1148524020133707828),(465,1153061707239088283),(473,38388006967745192149762077),(484,851268844621643832),(485,139103255052384),(486,1751935993403334700),(487,9445746390018483814557),(488,103915527053364),(489,68009641311112967805321352),(490,139100905914525),(491,106115557072948),(492,106115556941876),(493,1130533264211607716),(494,1040435979809529908),(495,76472860093842898354847876),(497,103915459944500),(498,139100905906228),(499,139100905775156),(500,224851335888900),(501,3726494533608876089364),(502,5111711971772292256281481385705525),(503,9408938480159858057268),(504,9408974489714014150812),(505,4686036009553343528991),(506,68009604521225754697244822),(508,8560320682279919001733),(509,1751935993403244575),(511,274853519207739438184538759212),(518,571990141984759834),(524,9002970490153437732997),(525,557139516531559262187364057140),(526,8892375605649576943782),(528,106115691282591),(529,140200686117036),(533,4353927054535982620742),(538,140200551743647),(542,4612235508165166768157),(544,1148557008301646014),(545,1144019320927789214),(549,2535603292889062637182083565887521),(554,596756318240729450374000459909),(557,42540448193915069576445252782882545849),(563,77380144830927622167339181),(565,4686036006805437218917),(573,4612140924325849178129),(581,1135037413527888044),(586,8043739796118229385349),(589,70126147105815334437290036),(591,2535581006341135234067634657280044),(594,1148555908790018246),(597,77380661398322226495414472),(598,9408852905718818807991),(603,8560226112736668975239),(608,999917328669073543),(609,9408879933364500881543),(610,9335178530960543686844),(611,8560329705974398378119),(613,5172583969359073119696191598248070),(618,59243416400315122732539956),(619,126458200227942),(620,8707894637619850805385),(621,9335065932723656401095),(622,9445872500154033217681),(623,4503227303658292203797579224121447),(624,66498779337650835523969156),(627,69218862422775455957721223),(632,224306412503116),(639,37783433390990833404936269),(641,569514685130579030131716055190),(643,1135037413527748797),(654,38388006981257641843245101),(655,8892344071655152689311),(657,508966138500735047),(658,69827377635407),(659,572025875844210733),(660,35667370430758769427996751),(663,495452590436827177),(667,77380587633854573407871029),(668,8523427206779434082451),(672,5111761501465224958596606862622853),(677,1837530776884428881),(680,1824010081726464031),(682,3579091739247328362513),(684,131954818285649),(687,5172559195142638352926123196817460),(692,8892371093253319286929),(703,1139528366354497600),(704,8855446084306689687696),(705,8191322703127045267539),(709,14757823148216879308818),(715,8855193820598371156033),(716,8191322758108465799351),(722,414377900465750036),(723,170160459558577920281425906312898146533405),(724,122060086100054),(726,120960574849172),(730,1130537661654278292),(732,72845197051658139086430341),(733,8449568153646620778548),(734,563017030140862524),(750,9002857885316863393844),(753,1031430430359216180),(755,70126220915305778919956615),(756,8523364137141049639047),(757,8302003219252859297939),(758,2576175540341064600132136995487797),(759,73751559374979630942552116),(781,9335151509363181977757),(791,139103053660317),(792,2393537284609615510740887507550229),(797,4686036009553343733807),(798,1736904),(809,1947346557761733558664032065798188),(812,9224385467181551575197),(826,4706091023448653364388929567383605),(827,495452590638030889),(829,572019281996062790),(835,9445746397715535290528),(836,76473782561664169179316385),(839,126457259827241),(845,9445881510652964102334),(851,309520677154868823049275588645),(852,64380760693736904388812860),(855,3837377684775725506565),(857,77077544220446314779017268),(860,1062977070777794724),(862,71335183677961896652873934),(863,1071984270166614182),(869,292188910518474554870438731817),(871,631419243692949442043017756839),(872,9002997513399798128693),(873,76776087835077566113988807),(883,35062649252997782615531561),(885,4353940564784773193801),(890,4612194980715517452305),(891,123315045795672892948095017),(909,122060220833990),(915,572019281996062765),(921,33853944789819433645621292),(922,77380661164109752943386676),(923,37480722248663321169739820),(933,1013428127752904905),(935,2576175535806965506194185419735069),(941,4169432591651232735311),(942,4169432591651031146543),(947,13503521126143398363185),(948,1098998719897116820),(949,38085258954455229361668140),(955,8560329705973928763527),(959,9445881505703953555615),(960,76775645059170552631640265),(962,4686036000755103023157),(965,4686036006805369921598),(973,1013431426824708302),(975,8560302679977648242821),(979,9445746393866841890961),(982,8560329705973458960519),(983,819742003734683782),(985,8302003219252859297927),(986,9003002016998620176436),(992,45641635694902519617962015),(994,40546078805587566669428973854493220916),(995,69825297104947),(999,9445881507352818213009),(1006,314474553079809160783900344375),(1014,1013428127350202518),(1023,77380587521267340966174880),(1026,16980549684),(1028,16443547700),(1029,16443416628),(1030,9408924967160811806772),(1040,819742003734659205),(1046,4612240023311276949550),(1048,549710361891450029595083333673),(1054,4611978783192244264977),(1057,309519165813126859626188832821),(1058,20771479569277307081928691176251441184),(1063,68726725247036),(1064,77380144848955216427032752),(1065,309519165776192822588979085341),(1066,8892375591354986168456),(1067,8892375595753301155976),(1069,76473118411307575621787700),(1074,626471413245770012429454573768),(1075,1153060608667254972),(1077,1148536116574019782),(1084,69826371108926),(1085,4685896368825085386774),(1087,314474553042879622397307617336),(1088,77077913344508114605678737),(1098,122604070223934),(1110,309513120224685469469543284740),(1111,959372835784204340),(1112,25993934493262710520725508),(1113,218254266122244),(1114,172884213976882440366860515295660314394670),(1115,213858904293420),(1116,222652312633348),(1117,7748326147773932134452),(1118,9224412494277075681458),(1120,3318031),(1122,2656412220204165152772),(1123,4686036009554417590301),(1124,1040457422299537541),(1126,3252517),(1127,64986552030355444596727918),(1129,3252519),(1131,216057927548972),(1132,27203930345656096844718084),(1133,217707194990636),(1134,216060075294796),(1135,222105241501740),(1136,224854020571180),(1139,3350833),(1140,1085494519158989007),(1141,314473947989642491072568983582),(1142,1148548762098712766),(1143,9445872477611964604468),(1147,3252551),(1148,3318087),(1150,222657145061452),(1151,14647120165776485146642),(1152,217709342736460),(1153,3318109),(1154,4612235521360111820860),(1157,752170964343382117),(1158,1753300),(1159,21104030014089462544586353473114071071),(1160,9445746393866707673247),(1162,35063018201414797586178116),(1163,192968183365676),(1164,4612235488371809861677),(1165,33853944789827131569438764),(1166,4685909879623765975069),(1167,72544367756486159990448306),(1168,567040920524460993512635007036),(1170,33854018585804027250196524),(1171,134705074331846),(1172,42540468503563585627910612355464724636),(1173,31435797858561011640344617),(1179,574473396463276047658897547284),(1192,2393581855891491147623942169370662),(1193,572017632325672991),(1196,1099002018432000147),(1197,631416522428849307759711936582),(1202,5132021626032032848575880892956830),(1203,1130524467044958341),(1207,131956697792617),(1211,5172611204040121640278458912006242),(1213,9408965508355497402529),(1214,67405252300894482151415941),(1215,17531453724441157293981700),(1216,1153061708313092311),(1217,126459139391593),(1218,131956831748201),(1219,8449599695888791928980),(1220,38388006927186405009727526),(1221,4686022498752112484391),(1222,69827176415294),(1223,77380587570808036982833302),(1224,4706086063827157612110217707167764),(1225,4611956265195047133204),(1226,314474552710721133830688047135),(1244,8302021238599640678559),(1245,2072790),(1248,9408884439712303276198),(1249,131956832010345),(1252,9445746396616157946057),(1254,4685900878472496381983),(1262,37783433390964441904250925),(1269,76775645023141754001875113),(1278,2398346976349900767263),(1279,2398346976349900759069),(1280,14228717665),(1281,122060220391571),(1282,828757449729155124),(1283,855785096552300596),(1284,6936804526965497307188),(1285,572025880072405054),(1286,572025878461472799),(1287,6383316631413488566420),(1288,8302025738897511932049),(1289,487805201781084197268556398644),(1290,292185285143004287182836121622),(1291,572025878662799391),(1292,4686036006804967137335),(1293,1153061708313116883),(1294,140202833862860),(1295,544759509646406076895413289100),(1296,4685968426419123314710),(1297,1144036915261579422),(1298,8302025743298779676831),(1299,4612194985665198686249),(1300,4353710855362368151574),(1301,38387453524891685272084527),(1302,77078356133924276428005582),(1303,572025879938170940),(1304,56825417196149820548546612),(1305,1013428127551529110),(1306,9002970490153102188677),(1307,959382182840803380),(1308,1044949476249731207),(1309,29017724957496355706208286),(1310,9445818456959444811977),(1312,16979255380),(1313,70125999554378543873982599),(1314,9408979012007419551796),(1315,1148538315798208669),(1316,508967237945262128),(1317,64987179143083960426365063),(1318,9408668240540568117398),(1319,101709120978984),(1320,6789203547280028713014),(1321,30240126828564),(1322,9335137992517186986129),(1323,8523427204579471057065),(1324,1040457422434017446),(1325,8338387735762541396008),(1326,4280059006299817934868),(1327,1040449725517078678),(1328,572025880072536158),(1329,101709120962600),(1330,9003024534998502449353),(1331,572025880072536126),(1332,9445881522748867313852),(1333,999917328266420359),(1334,572024229194113079),(1335,9408852905719019782279),(1336,4686036009553142407215),(1337,1035953273654026336),(1338,69827377872958),(1339,106115355779241),(1340,990909027083927604),(1341,4686004449718382747689),(1342,1130473333377974334),(1343,3320765255823988736044),(1344,7932928714643804070023),(1345,9002857885865813893172),(1346,959370087072161844),(1347,117107988676660),(1348,37783433377473433895870501),(1349,968384434159108228),(1350,77076068480920418014887988),(1351,9408884439714182652111),(1352,9445872513898734166068),(1353,8560226109437932355718),(1354,968374535333134468),(1355,1139531666433941652),(1356,9408852893621573304462),(1357,855785096552300691),(1358,959377234770149510),(1359,626466576951911978840079106100),(1360,8560302678328783478967),(1361,1139527817807241364),(1362,1044947826982305928),(1363,122604070346814),(1364,9445872508950931939516),(1365,9445872508949925167261),(1366,968389382095757447),(1367,959379434061930643),(1368,16107995241),(1369,3579091739247529680913),(1370,9334881264244320534580),(1371,34155954726157224149065764),(1372,140200551833772),(1373,4280113056093489889316),(1374,1013431426489131209),(1375,1153060607592603709),(1376,12214280245),(1377,76473450493253093336817872),(1378,118209782145156),(1380,9335137992517187403981),(1381,1031444175731146949),(1382,572019281996005438),(1383,69521425950599287018160327),(1384,567521729212481564),(1385,9335052420825128517766),(1386,72846562326919316090921136),(1387,8449599697538193727694),(1388,9445872508951536099516),(1389,9445746393866841956512),(1390,1026937826451808308),(1391,72845197092194933510815880),(1392,4612235521359775965213),(1393,572025878662783005),(1394,9003029042996780089491),(1395,959379434061930644),(1396,57733181584613656612864136),(1397,995364245313847356),(1398,4685765759488022167590),(1399,9445818459157327061168),(1400,4706086068968265568331063597539381),(1401,9003029041897000100018),(1402,86867928686625),(1403,1148541613930717359),(1404,33854018585810625662386222),(1405,6087893949474945703974),(1406,4685765759487552258079),(1407,9445881522748867199196),(1408,109960826789897),(1409,250081419315593285390900969476),(1410,623995533130310267332200071364),(1411,139100905914420),(1412,4612235521360111607837),(1413,4279914871868275204132),(1414,77380587606847829990662357),(1415,1139531116677685405),(1416,1080995317175402687),(1417,4353710855362368151590),(1418,4353724365611360108575),(1419,62871706505693199774892168),(1420,571992890495377446),(1421,77078024029469556937703596),(1422,31435797804513967284232230),(1423,66498779238544706290983045),(1424,7121271975400315388054),(1425,69827377856604),(1426,1013428127954034847),(1427,314474552415622775944287592494),(1428,8892344059559383851165),(1429,9445602264932790042685),(1430,8855464076159572877366),(1431,633898146676441616215547707565),(1432,9445818464106941382829),(1433,633901471333153050184327495884),(1434,140204578291884),(1435,4612235521361185349677),(1436,140204712927451),(1437,4686036006802416959543),(1438,9445602261634255151261),(1439,42540468476325277321991509630268637276),(1440,9445602263833815408807),(1441,633901471333153050184327233708),(1442,549700692219197856098387468438),(1443,4538430497678596292630),(1444,633902378175100719845426782409),(1445,563017031415865413),(1446,7010591510958058078358),(1447,9335065928324669931654),(1448,9002857885867558862900),(1449,77076658808251026444042385),(1450,3984965150914137202761),(1451,38387748699819012279222310),(1452,8449437548707335872564),(1453,37782510824072227024248852),(1454,292187098568775819360322641958),(1455,4685981958111477817375),(1456,9002857885867223064628),(1457,15435898921),(1458,1148550411634647175),(1459,9002839868169843277876),(1460,77380587552798587014054061),(1461,77380144848943670346965168),(1463,120960574455877),(1464,4611938249146934599721),(1465,3210026233591257939999),(1466,1130521714037350462),(1467,2576168112700791985351292166348844),(1468,1098995421160382485),(1469,8560320698775009263749),(1470,8301967182756440096913),(1471,7342632904285098229892),(1473,563017031214735452),(1474,9408965508355497320607),(1475,62870636653085369849487502),(1476,37782658519624205864443945),(1477,4612100382582213353492),(1478,2250741493063529701382),(1479,1031445275242373253),(1480,9224471039422963835027),(1481,959367336615452819),(1482,5313171235723928666141),(1483,1148548761762881695),(1484,66196547783641049131622548),(1485,35061984985563544349483037),(1486,122060220833942),(1487,8560320691626237272116),(1488,563017031214342189),(1489,113260906021007),(1490,5111771392894879038907413972549684),(1491,8560226109437798293637),(1492,1098996520874180756),(1493,9224471039423098011795),(1494,117111747141780),(1495,572025877991792671),(1496,1134992872366907445),(1497,9445818464106941358256),(1498,9408623198495705374772),(1499,68726724976693),(1500,77078245304819051872379030),(1501,138003005079700),(1502,8892402627247341117606),(1503,572024230469492830),(1504,1153045214363517088),(1505,596759340850327303037004316812),(1506,1144019871287582878),(1507,1044962122512515238),(1508,117658348609669),(1509,68010010358585532997468212),(1510,123709756727431),(1511,1035927981531652233),(1512,1040455223410835663),(1513,1040455223679312073),(1515,1638485),(1516,118210788761747),(1517,118210789040275),(1518,68010194790013415992754316),(1519,9408965501208202059959),(1520,123709689569425),(1521,106115557081245),(1522,1148555359034024095),(1523,4353927054535982620710),(1524,572025877857476637),(1525,572025877857574941),(1526,9335137974922450968628),(1527,69219305207690767401296032),(1529,55616048501530842670792756),(1530,999917328065093779),(1531,8302025743298309906577),(1532,38387490413869084560539692),(1533,1031442526463230085),(1534,70126220946838673094656133),(1535,572025877991710751),(1536,4353854987593880854550),(1537,9408924951217289035828),(1538,1139543212245393585),(1540,9445746392767196111008),(1541,569512871704852527901645709457),(1542,8449599694789078466612),(1543,15053106167432971141196),(1544,122060220711091),(1545,9445746393866707402911),(1546,9445818456958974943392),(1547,855785096552194183),(1548,563017031214735420),(1549,4612194982366663966756),(1550,9408924972110761762992),(1551,117111142457365),(1552,2029380564179484909574),(1553,77380587498735597457145908),(1554,1013428127953821748),(1555,633894217187867485108874420359),(1557,69827377725500),(1558,633893310382759229058416877628),(1559,1044962122310688903),(1560,7342335623273948921894),(1561,7342335623273948946470),(1562,1736791),(1563,69827377741886),(1564,572025877991768095),(1565,9408708773487305965734),(1566,4686035998006323879967),(1567,1638487),(1568,1753173),(1569,572025879736934494),(1570,117661972742198),(1571,77380661366797577248817318),(1572,1022420481855488052),(1573,139654889046076),(1574,77380144857962415681773744),(1575,109963377287222),(1576,117108525670452),(1577,77078282130749906077515828),(1578,477902588161269455430951698565),(1579,1153061706769506511),(1580,68726725238869),(1581,1139543211977195725),(1582,35667370430758768689618982),(1583,67103315912816914783772817),(1584,62871559003799854343397511),(1585,2292179711696996144672912345350188),(1586,572024230469492798),(1587,8449437545956878884916),(1588,557135888794662531743066685492),(1589,77379554359468630516023453),(1590,828762948495392820),(1591,76473819184913245789143092),(1592,117661972824128),(1593,77380661420846272885686447),(1594,105011884302430),(1595,1148541614467727510),(1596,455617248347862551842549194846),(1597,4685981960860659482665),(1598,1148555358832672879),(1599,9335137994714801250492),(1600,4686036008453496381469),(1601,66497856797758229383905413),(1602,56631627399206),(1603,9335151500565008048237),(1604,77380661434328480975609908),(1605,1148550411634352305),(1606,963857191810539654),(1607,8892371098750475092104),(1608,6494006103054195196039),(1609,116558702747783),(1610,1139534415078768788),(1611,486444288650321940),(1612,9408852905718483189919),(1613,139101174472878),(1614,1135011021691519029),(1615,139103254085719),(1616,240188478467435059386320781341),(1617,604184865318429917036764512392),(1618,1026935627428962436),(1619,8892371098750474584199),(1620,9297978754048064987190),(1621,9445881516150320775340),(1622,77380661294680600052424726),(1623,131954817966121),(1624,77380661380308377741394079),(1625,1159778962943551258738346680586494669800939526),(1626,38387896309805346844180527),(1627,4611978786491785977904),(1628,9445881516149850865823),(1629,125355601207437),(1630,4685896363877215756310),(1631,2352908083755225051477265568923654),(1632,8892362091552025682056),(1633,604183654732187160241427783732),(1634,8892362091551219843205),(1635,292763116058705949),(1636,37783101282014371540017193),(1637,3210026233591258038303),(1638,1139543212379906212),(1639,65894316409826377138217092),(1640,19275509809857718602521618117485019142),(1641,1085491219885859022),(1643,32946770778245046251143196),(1644,32989040254996),(1645,9408668240540568223894),(1646,4685765761687112384543),(1647,8892344063958369771656),(1648,633902378470167539337678536756),(1649,4169256928722756567057),(1650,292766964819157021),(1651,9002835359620735737908),(1652,9334876752947507666996),(1653,131956832239721),(1654,16913301621),(1655,9445818456959444811983),(1656,1148550411231920335),(1657,7379517371482253041727),(1658,1148557009174143191),(1659,4612194985665198825513),(1660,9408924972110828724393),(1661,1148541614467227795),(1662,1139527817807241268),(1664,8302034745000006516893),(1665,4361173682034490242070852326752391),(1666,1076430138118160446),(1667,75868618468384028733915198),(1668,968361341596360756),(1669,7268580177124371767332),(1670,4624934140076169104380334099824692),(1672,869299193969295412),(1673,9408979020803176914996),(1674,28715308972093318854197292),(1675,9335151512112028197038),(1676,73751559392985784054349876),(1677,572022030372397118),(1678,77076954032733892203765910),(1679,140204712665140),(1680,4169256927623245013024),(1681,69827377856572),(1682,4624934147632914851794180778467380),(1683,968380035038961716),(1684,7932969247590541836447),(1685,7859141735599918260276),(1686,40546078726348824873525280700976234548),(1687,1787975784867209222),(1688,69521536649080877033783430),(1689,3837386691973973729321),(1690,572017632325591071),(1691,7674777890300112208007),(1692,9003002017000365203508),(1693,9408807852679107960884),(1694,77380661434362020106969276),(1695,990910129816969268),(1696,990909030103818292),(1697,8449437545957482864692),(1698,571987942693019695),(1699,62871559003799854209179781),(1700,544758000333963606810868891700),(1701,572022030170808351),(1702,486445941139210276),(1703,563012082741321796),(1704,572025879736918076),(1705,569519521387309359252769267859),(1706,544758000333995134207485255828),(1707,70124486700667223738982452),(1708,37783285817029995511898167),(1709,563013731270230075),(1710,563013731270221853),(1711,35667481111223211684913193),(1712,572024230804594735),(1713,122060220588179),(1714,5192893616968061177324143782051902),(1715,70126147096801535897665589),(1716,33852284393686771224117264),(1717,1040453574143418569),(1718,968391031362986036),(1719,1031424931324395572),(1720,1148557009375387855),(1721,1148557008301383839),(1722,1148557009375445182),(1723,8449437548706731819060),(1724,9408852904619977990301),(1725,292185283408942786960655982628),(1726,563013731270271035),(1727,563007134804615245),(1728,292185285143143903719154114592),(1729,4685981960860659916841),(1730,77077913128300693647663156),(1731,7047187691703095410726),(1732,77077913376038260135559344),(1733,59380540940356),(1734,990909030103826484),(1735,4280113054993441464356),(1736,1035942826683719814),(1737,8523220018653901873302),(1738,69825297129531),(1739,8781695141208057897161),(1740,4353900032388327727111),(1741,9335137994716411568180),(1742,3726535066004918345748),(1743,4686035980413735206944),(1744,1153060607525888052),(1745,4611978784842518364191),(1746,631425591586592153365460287678),(1747,1040449725718405270),(1748,60480052568102),(1749,572025878662856735),(1750,6612357717889013334045957464637512),(1751,68009641239055924328562821),(1752,122060220710935),(1753,7932955736241568268447),(1754,118207567093831),(1755,118203875909655),(1756,4611978783192714051613),(1757,1067478469435760772),(1758,572022031244574779),(1759,623995532539951397781544075412),(1760,1148557009375469775),(1761,1153060606586691772),(1762,72845418376549429549342860),(1763,68725584339004),(1764,4685765759487485222944),(1765,1153060607123234868),(1766,8560329705974398599375),(1767,959367337286344756),(1768,9002857885316863524916),(1769,1139527816062410804),(1770,4219251282054889266484086431613062),(1771,2576143346645639595222488381243436),(1772,855784545856962612),(1773,968389382095954055),(1774,1148550411030372524),(1775,9335178533710127669300),(1776,463926292258414633),(1777,9408924972109419585729),(1778,549710362740067835722366509094),(1779,122060219670551),(1780,8560329699926614810760),(1781,106115287662644),(1782,73752887671172173986431108),(1783,1080982119209836585),(1784,9003096602489420095689),(1785,9408924967160810750004),(1787,77380661366798129219485894),(1788,85767611654165),(1789,1824027674583752780),(1790,4685981958109330333737),(1791,70126220825214540153864254),(1792,81922609283100),(1793,132504104681649),(1794,1040432130579152948),(1795,981902929958609095),(1796,626455393059919477110750642228),(1797,72846082454832482526281868),(1798,35062833733974060490694733),(1799,7121226928956935422004),(1800,8560226111637157126277),(1801,1031427681043161140),(1802,4611978783192512798752),(1803,968389382498754719),(1804,70126110207819738898301060),(1805,1044949476249747589),(1806,70126110207823587592184006),(1807,1148541614467752086),(1808,117111142899764),(1809,77380661420845722727334094),(1810,9445746393866908999839),(1811,7674750867053080666247),(1812,680077632351952934),(1813,67103315980310429141753894),(1814,9445818460806795747517),(1815,999917328266616967),(1816,1040453574142902404),(1817,77078319244940828349309135),(1818,66498484090639526938181777),(1819,1148557009375371469),(1820,711638568502222913),(1821,4462585730052564090721055274074164),(1822,1144001175160021057),(1823,123710025162956),(1824,1139511871331786804),(1825,9445746396066267529375),(1826,8560320698774203703348),(1827,77078356138427325427032116),(1828,140202431144134),(1829,563017030878896181),(1830,1076486768202145926),(1831,1013431426489106636),(1832,123709890928846),(1833,9003024534998502457540),(1834,981886983952621719),(1835,4685765761687112572960),(1836,130306959990909),(1837,4362543157),(1838,1035950524204638342),(1839,9408807852129016660127),(1840,76473782561672966145056988),(1841,1004372544281042975),(1842,9445872513900143747292),(1843,7084410015748688412725),(1844,1080989263283650620),(1845,37783101295547712356819004),(1846,995399429887311988),(1847,8191322758108935544991),(1848,8744279165676485886020),(1849,9445872508950931685428),(1850,702644564997996597),(1851,309519165813126850280407080981),(1852,69521167673658758919274630),(1853,9445881514500583710918),(1854,77380661164111953577476256),(1855,77380661380308926490812592),(1856,4612194960922965811241),(1857,126457260343401),(1858,1040449725718257799),(1860,71939646596756617003720870),(1861,103912372674652),(1862,120960574447668),(1863,8892393620049025999012),(1864,572025878461734974),(1865,118211795796118),(1866,69520245219352135872135336),(1867,1148557007496159389),(1868,1098999269787607236),(1869,77380661294714143680905388),(1871,126459138875433),(1872,1035925232349929606),(1873,990909030104334388),(1874,9335137998564702724284),(1875,77380144848956865694474416),(1876,9224471039422762508340),(1877,968391031162069127),(1878,4280153591239049781284),(1879,9445881507353758081184),(1880,72846082535913771379269684),(1881,4612194980714980483113),(1882,1098999269653364869),(1883,106115288719412),(1884,55314850262481736611979316),(1885,9445881516150320775343),(1886,990909029500035205),(1887,4612194980716322824252),(1888,454896551404675113),(1889,4949472508331970144644142394802229),(1890,9408884439714182586569),(1891,9445881521099398504670),(1892,4611978782643293773853),(1893,4685981958661636407358),(1894,8302025743298712903840),(1895,4685765759487552249873),(1896,1148524020133584948),(1897,9445881516150522241214),(1898,35061247097784547854753812),(1899,72846599206873572265992244),(1900,33249297426071185527218198),(1901,633901772789732092961577214100),(1902,1031441426750709908),(1903,9335178530960543547549),(1904,626470506219336877185846263984),(1905,76473007658778392232575133),(1906,8707908163812835532964),(1907,1143983030667845663),(1908,118211594543254),(1909,1098995421161300116),(1910,2398355983548215959569),(1911,572025878461554743),(1912,1031448024021835924),(1913,9445881507353287975057),(1914,122060220809351),(1915,1080994217999245484),(1916,8191322758108935348359),(1917,9335137996365948010660),(1918,118211594215559),(1919,86321663098932),(1921,9335137999112780685444),(1922,4611978785392207241236),(1923,4645199220934945468666830402265138),(1924,1139528917520589001),(1925,137997232881726),(1926,8892375592454497796232),(1927,138003609215111),(1928,1013428127148531847),(1929,572025879736918108),(1930,572025879736934462),(1931,1031445275377049801),(1933,1098999269652930707),(1934,4612194960923167006737),(1935,85771907293237),(1936,3726494533608875991045),(1937,1031441426146295955),(1938,8302025738900263403679),(1939,571992890830938160),(1940,9408852908469007302810),(1941,1153061706366836926),(1942,1148557008301646037),(1943,4685981958111276490793),(1944,7121267469051774681140),(1945,828762947891413044),(1946,950360687451996212),(1947,8302034746649542385821),(1948,571992890495377430),(1949,1135039063399170237),(1950,4169459613797343305769),(1951,54168616986442990846114530782031233096),(1952,2213861519564357312532),(1953,77380144830940816575168676),(1954,8892362086054467592393),(1955,1148550411634614491),(1956,1049465172316979241),(1957,8560329695528098078856),(1958,8228180212511533465736),(1959,77380661380308926557970608),(1960,69521425950599287018160262),(1961,1148536116775346377),(1962,8523301086745326813319),(1963,824256599484973119),(1964,122060489285782),(1965,139102919499972),(1966,594283158466672309414565298359),(1967,8892375602350102446216),(1968,70126220762173494038659208),(1970,1139534415078768836),(1971,1148557009039925461),(1972,8523224525002509721750),(1973,1144037465621373086),(1974,1013430876397371487),(1975,5172640919135090053105432059650231),(1976,1013428127752880263),(1978,554003234286264358),(1979,70125113957521374682841223),(1980,69822882502617717389164677),(1981,7859249834636969386117),(1982,71637415128354257066598598),(1984,8301958157414907936913),(1985,1144046262788145329),(1986,130300651741244),(1987,72241878047169870420320452),(1988,1837528577726980174),(1989,9408924972108949561510),(1990,563013732343971891),(1991,77380661380305078736838828),(1993,5963320608758734235036160794886150),(1994,1040457421293019305),(1995,981889732597473426),(1996,123709689569481),(1997,633898146455017629239802724478),(1999,9408979020803647176917),(2000,6789194545579405975685),(2001,6789194545579406041221),(2002,563017029805056045),(2003,454893802491289620),(2005,35667111960142564081082390),(2006,4612100380382988746797),(2007,131957436235919),(2008,12027736547755672788998),(2010,9408924972110761763009),(2011,4611978786491785797661),(2013,623995533130310267332200112324),(2014,4279937392065435312148),(2015,1031442526463664276),(2017,77078282337941882249027756),(2018,1139543210634780829),(2019,1071983720276877513),(2020,4686022496006085025847),(2021,604184865318429938479321612437),(2022,5111771407403501718994231305486532),(2023,1004372544080191591),(2024,7564052382712339865754),(2026,4686036006805034360880),(2027,1139527814250283140),(2029,5192893615155299808378178881724585),(2030,7268539641978946379877),(2031,950363987329343654),(2032,1153045214430617760),(2033,954875284611965093),(2034,9335137996365679403184),(2035,9445818456959444590737),(2036,1139534415213011092),(2037,8892371100951109099721),(2038,1153061707239112827),(2039,1031445275242807317),(2040,90719708962869),(2041,8301940153461960220805),(2042,463926291520200745),(2045,1139527817807241237),(2046,1148557009174143198),(2047,5192923322691123707918055683563561),(2048,15436415081),(2050,9224471041622993944754),(2053,596756317060025227570069184662),(2054,563013731471810620),(2055,2398346976348961234961),(2056,8892344070555641061533),(2057,995364244911054908),(2058,1148538315932745878),(2059,391843957598109715),(2060,120960574595205),(2061,14362787959),(2062,4612194981816908029988),(2063,9408965504507206557855),(2064,15302197353),(2065,9408852905719624155286),(2066,77380144799411770892746909),(2067,508963937866604583),(2068,122060220211335),(2069,1040455223410417811),(2071,72845898136035275568423052),(2073,68010268423848631332905102),(2074,38386900045993434027507756),(2075,1013429776953213073),(2076,4685909879624235917343),(2077,628941248031114869486241693846),(2078,1071983720276615337),(2082,77379554490089513927573649),(2084,1736801),(2085,292187098568775816061720510486),(2086,1148540515157467340),(2087,17047535735),(2088,1835220),(2089,1153060608063275196),(2090,29017651170518961356374044),(2092,38387896309805347112812623),(2093,120410952949910),(2096,4612068857384821760029),(2097,9408965508355497320620),(2098,37783101119885884466307113),(2100,963883583378350217),(2101,1148550411634647206),(2102,30528070422134867668312072),(2103,8523395679382683246727),(2104,3800308533151081603113),(2105,463901001410486280),(2106,463904850171043881),(2107,531458844581601302),(2110,37783101318059662709833774),(2111,28715419661567709145317420),(2113,36876591452319023966363667),(2114,81917643251765),(2115,15100870713),(2116,4685765759487552249885),(2119,38387748627738325342937126),(2120,1139534415213011140),(2121,1139534415213011077),(2122,38387232159450402621153321),(2123,9408924968812025708745),(2125,1103486374659940518),(2127,37782252628212986168188974),(2129,67402300447969143364706342),(2130,31132238184038101944623126),(2131,1144045712428294335),(2132,34156250045217882449068076),(2133,4612194981816908029993),(2136,121510330744989),(2137,1013427027972497541),(2139,1783461190794838047),(2140,572024229798355023),(2142,572022031244599355),(2144,31434395851961616512131080),(2145,6936696433976968110220),(2146,4169256928723025199145),(2147,563013732344258651),(2148,109962438271113),(2151,544758000333995134207485255813),(2152,4612194981816908292169),(2153,4169256928723025199149),(2154,4612194960923569881133),(2156,995397782834733202),(2157,860276043876368440),(2158,1819524072808636460),(2159,309513120482948917892873568300),(2160,28714386571833191145136151),(2161,4611978786491584471057),(2163,4685981958661636603942),(2164,4353900032388126728239),(2165,5172638446277362920366002385961119),(2167,563012082002665501),(2168,8449622212786611527828),(2169,569519520464782982939780833430),(2170,77077913371531361771774111),(2171,4612235521360380043309),(2172,123709756727446),(2173,69219231389185426411004063),(2174,5132053815797784654234915712122974),(2175,563013732344012859),(2176,869283245211238428),(2177,1148541614467727495),(2178,3726535067654991224852),(2179,8892371098751414640836),(2180,8892371098750877769924),(2182,1819484489450373164),(2183,9335137994716411928752),(2186,4353900032386247680047),(2187,106115691372716),(2188,7121271975400583823510),(2189,85766269542453),(2190,1783486479226732583),(2191,32947065759492297493610504),(2192,572019281391763503),(2193,8302034749398522790045),(2195,98417364869254),(2196,9445881521099398504638),(2197,9445881521098123124919),(2198,4058752127206894788649),(2199,38388006751547119590703133),(2200,86867257516055),(2201,9003096605238333579460),(2202,4169450606598088564777),(2203,1153061708313116795),(2206,106113677393950),(2207,7121298999747529670705),(2208,7010591510957521100935),(2209,69827377356839),(2211,563009332753956893),(2212,8523332621290513662121),(2214,1135037413527691436),(2216,783720903834050715),(2217,77380661308245835431665824),(2218,1085493417432424617),(2220,4169459613796068098093),(2221,1013398437381013534),(2222,1148557008704381135),(2224,563009333223759925),(2225,157907634919772905433600648421216595623942),(2226,2398355983548215975953),(2227,139103322218702),(2228,77380661434358720699834590),(2229,9335137994714465509540),(2232,1153061707239112815),(2234,12214345785),(2235,77380144830927622167199917),(2236,79169199546399),(2237,14315123785353289572356),(2239,105015642783903),(2240,1135030266232430748),(2241,9408884439714383716527),(2244,4612109407376003186714),(2245,77380144857960215047700649),(2246,15436906601),(2248,1144045712428351679),(2250,29017651170518961356316700),(2251,139101174472756),(2252,7010591510957722427527),(2253,117107988004892),(2254,4686022498755535159343),(2256,1148555909729673388),(2257,9445818460256972906672),(2259,1000293939749577531904976420917),(2260,70126110248358183530209478),(2262,77380661380305079072579744),(2263,38387896309778955612127279),(2264,4685981960860726730799),(2265,1139532216055480524),(2266,1013427027636887685),(2267,14610393298168948572204),(2269,3800344561948100468758),(2270,8301958181607116439685),(2273,8892375605650314879142),(2274,9335020892328396513439),(2275,968361341193601156),(2277,557140121105158536195325821085),(2279,8191322759758404116637),(2281,38387896309805347112812591),(2283,123709890871453),(2284,1040453574142976132),(2285,508966138500735024),(2286,1148555357825917087),(2287,1085493418036633764),(2289,1035897740867706950),(2290,1044962120431878255),(2291,5172633491494854327299237135769750),(2292,1035927981732978822),(2294,72544072604065286315196585),(2295,37782363340203724858834988),(2297,77380144848956864352297136),(2298,85770296336469),(2299,140202431144086),(2300,4169459613798484017169),(2302,4685981958111276572703),(2303,9408879935013768323241),(2305,596757225156310956348273844374),(2306,38085258778803848509489182),(2307,8227819849765022523414),(2308,139103053717710),(2310,7342335626572550955106),(2311,77380550627777544346738844),(2312,139102516387987),(2313,1080995317645164711),(2314,1085494517682479270),(2315,4706083592785844875715963922743428),(2316,31435797804511218035376133),(2318,1031448024424554697),(2319,11274756149),(2321,631424986090479969307869380656),(2322,42373645531048732938889544133044355142),(2323,604187283428337088971148689572),(2324,16107503721),(2325,70126147051758943091368069),(2326,1076430136439922719),(2327,936859236700815369),(2329,572019281995980887),(2331,5192923329041194570895914067009712),(2332,77380587633871626173907101),(2333,270246217769000979),(2334,7342335626572550955046),(2335,8449626716386238996644),(2336,9039904516195933970589),(2337,9003056068993060839629),(2338,16108011625),(2339,77380144848956864553672879),(2340,314473646016437503046470606892),(2345,4868293345967529398097962876371080),(2346,19647295310230786880356356),(2347,633901773896676373164203933905),(2348,4685765759487082487825),(2350,42540184515161370876649045244567633988),(2351,69827377872990),(2353,4685896367175817945126),(2354,68727664771132),(2356,562996686424023069),(2358,5192920853160968421677524556570796),(2359,9408965510005369061569),(2360,77380587606848379209236637),(2361,77380144830928721678827695),(2364,1130507972356915350),(2365,572024230267854903),(2367,85768417058849),(2368,4169256925424154566673),(2369,936859236565573641),(2370,2398328961400695939089),(2372,5132046386948807724935747141689520),(2373,1022421581367271574),(2374,4888645092304779248445423617441966),(2375,680113367083835445),(2377,968375087236694163),(2378,8560320698775479427205),(2379,8449599694788474675347),(2380,549710362740067835722366509154),(2384,1040457422299799716),(2386,35062833733974058477264941),(2387,314473646569911890550188687407),(2389,8892344070555909496992),(2391,1153061708783010014),(2392,8560320688878599348357),(2393,8523364153085176357047),(2394,116561655931021),(2397,77077323003648562936660102),(2398,563017030409134125),(2399,8560329705973458854023),(2400,631421964071223004235155488940),(2402,8892344075504718184593),(2403,73753035317191153055801508),(2404,1148541614736023735),(2406,21103969142100037119945102567420575788),(2407,1148536116775149727),(2408,62871706577752443885592718),(2409,9408852909568586023105),(2410,9335137994716411928769),(2411,562980193548083220),(2412,106115557081140),(2414,138001394286764),(2415,2211030262009598127979195036737580),(2417,1013427027905249413),(2418,9445881515601102069975),(2419,959353042293014660),(2420,117108525670534),(2422,532378599941145819115001364614),(2424,7674750865950549016711),(2429,71939388270291888180371598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753376 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42424d2d0491395 0x33c75290931e06 0x3114040857e9353 0x252c2db8c9f0042) (w 0x276c59289a6938b 0x27964e789e512f2 0x26b44b58b250afd 0x370c667457f8102)) (q (w 0x326c45083991fc2 0x33c30f9093037a 0x26744b489972122 0x43f22bfc57f1336) (w 0x13e431b85ab0a2a 0x3ba482d85c52412 0x200c2c68c9b101e 0x25c44e5899f024a))) (q (q (w 0x27942bf89d31362 0x20449c457f938a 0x272e4a58943138b 0xd7411482491c21) (w 0x13e425c87e906c6 0x17242e2800d1f32 0x3c445198d631eb2 0x26c432f812501c2)) (q (w 0x272c4b5899718e2 0x104c14e857f0b36 0xfdc1468407082e 0x3ba487c8aca8493) (w 0x3f1a2bfc58d2122 0x1b1471549cb8f02 0x19748a949e58942 0x81440f895093df)))) (q (q (q (w 0xfdc8b8912c92a3 0xdec0b949f792a2 0x27ee0e7911e86f7 0x122439d87110d69) (w 0x2b1e1028b18947f 0x2db6388810f09d9 0x7f41af8e4b0619 0x205c3ac882917ce)) (q (w 0xf348bd4b818e46 0x4be0de812e879b 0x2e2a5eac50f0c65 0x32825f3c3c50c0e) (w 0x158c69b45f98bf2 0x301e2e7894097e3 0x39d42e48c299286 0x163c2f08edd004a))) (q (q (w 0x143c2bb856109f2 0x1c4424684e909c6 0x3b7489388bc98e3 0x37c4319858f0bca) (w 0x848c084cd2542 0x19fc63888070b6e 0x48ac73a900a8bcb 0x24ec8aa82f1222e)) (q (w 0xd941ba921f1582 0x3945f38711091a 0x3c247ad84f8993f 0x327c4a58f45091a) (w 0x17944a08fbf1262 0x327e30f83ca8bcb 0x3f6a650c5e51285 0x9403c4ccf9146))))) (q (q (q (q (w 0x1a6457881c51dba 0x1c442468e5d199e 0x1e64518cc10aee 0x1d40128af11db9) (w 0x396c4c84af1891a 0x39488480791276 0x3479184f91296 0x330490e861d15e2)) (q (w 0x1c442468c9f1942 0x1e62f287f518e2 0x179403c80cf1285 0x28fc660863280f3) (w 0x9dc18c87e500de 0x1c78f86d11dba 0x1c44246880700f2 0x164494a810080f3))) (q (q (w 0x1e42d585ad0fca 0x1e6388848d100e 0x28fc0378f0d09f1 0x1f942c78d67001a) (w 0x201c2d58b8f1e36 0x9de03c8711091a 0x359c006856109cd 0x1c44246859109f2)) (q (w 0x13e42b084b68633 0xc649738edc896f 0x9dc3158619096e 0xc66246871100f2) (w 0x186418c8af116d9 0x1c44246807904ee 0x1e4710800c80f3 0x15b451c4277891a)))) (q (q (q (w 0x1f9451b4319896e 0xc6413b44b79c8a 0x1c4403c84b7091a 0x12ec81484e884ef) (w 0x3475185e11852 0x12dc13b921d0b1e 0x1c4424680791c42 0x24d41b8893880f3)) (q (w 0xc662c784f884ef 0x1faa0aec05902b9 0x1fbc42444b78622 0x163e55c888889cf) (w 0x178642e9247160d 0x2fc222dc45f08b5 0x3adc1b045e580da 0x2b1468846338bc6))) (q (q (w 0x35b407b800c8da3 0x7b468c485d9f7e 0xe24628499187a2 0x1f843f18eeb149a) (w 0x15dc8914a378fae 0x260c03c8e8295e3 0x2e3e44b8ed29307 0x2fc66c280831b89)) (q (w 0x38d2638c6411a95 0x1fd476a4c9f8c56 0x33067cc86909943 0x10f2106c0470419) (w 0x20ac932443d8c16 0x488a667ca7f23de 0x1cac1648435104e 0x4482164c269166e)))))) (q (q (q (q (q (w 0x3e40b94cd5880e 0xfdc08c4cff8106 0x34de1358b0a9a1f 0x2f4c32e8f990d9d) (w 0x32d48138f748d9f 0x13c265ac759102e 0x36b26b3c6470c9e 0x21d446b87c911ea)) (q (w 0x3dd26c2c8171b7a 0xa3e40b8d61051e 0x41da0f9c1f3067d 0x160a021cb130086) (w 0x160e3ac87cb1f9e 0x39ea3e0c3030f81 0xcfa6dece070ee6 0x416424f4dc581ca))) (q (q (w 0x20a459b90ff2362 0x21a224fc7fd0e46 0x1ff641387c91ce2 0x219a13ac2752549) (w 0x33026f8c89d07ce 0x2ce632e88931672 0x13e2660c6231551 0x33d415886230ef2)) (q (w 0x24fa6fac0cf1672 0x2b2427c41f983f2 0xe646fa85771ae2 0x25344dd88a10cba) (w 0x844864ac98686 0xe6456d87fe9beb 0x172408490768fff 0x2b3431b869109b6)))) (q (q (q (w 0x24cc20a89491036 0x22841cc8f991c4a 0x36c2708c9bb1592 0x1f34348834b09b6) (w 0x206c56688750c6e 0x22543484e2b8eb2 0xe6451984f90c46 0x2d841ef48959142)) (q (w 0x170461187e317b2 0x465c45086850d12 0x3441ef4689900a 0x188c1c78b610676) (w 0xd9444a86890d22 0x38448cb88051c56 0x1d647128933082a 0x2b241a189491f32))) (q (q (w 0x22844dd87ff0732 0x462c8538f7c87bf 0x465c7588717031a 0xd94560827717da) (w 0x9de96a85771142 0x63417892891ef9 0x22841cc80cf0e2e 0x2aa20c6d2d50aee)) (q (w 0x1a261cc8e0709b6 0x219c3f086850b85 0x7dc19f489590c6 0x144094800901a2) (w 0xe3c3cc8a3325f6 0x1d0439f8f7d09f2 0x465c4028689112a 0x9dc0c6893520e2))))) (q (q (q (q (w 0x1b041ef857725aa 0xe64067886d0686 0x1ffc89e8415037a 0x2b2433f88a11376) (w 0x3a9c2348dc2831b 0x228438591070e7e 0x465c5608b9a84ef 0x1fcc1a18867074e)) (q (w 0x7f46838a9087bf 0xb3c11e926303aa 0x139449a908700be 0x145455889452292) (w 0x18dc13b83df0e8a 0x13e42b586230d22 0x6344a384b912ca 0x24c489e81bd082a))) (q (q (w 0xe643ff81c3038a 0xd0c4dd80cf127e 0x2b2440d88a10cfe 0x9de0048820831b) (w 0x41121efce750b91 0x14c41ef44698cc6 0x163414b86910b5e 0x844a0865b2126)) (q (w 0xf7e450861f1006 0x1a2608484150231 0x18f23a2c5d5127d 0x1b321efc3df031a) (w 0xe9c66c46cd9bce 0x20866fc893e8fff 0x39427c87ff1b85 0x42442c68c950732)))) (q (q (q (w 0x844a083df1142 0x106a1efc18d0c7a 0x7e484890931b86 0x24fc30f8a910fc2) (w 0x2f5c1ef91971142 0x52c819418d831a 0x30c03e90c90096 0xc0c3fa916280fb)) (q (w 0x262c589414b86de 0x34820fcc4131036 0x24ec4a4894b0772 0x16443518ea887bf) (w 0x2a1c0068d6f18a6 0xc341ee835b0432 0xd7a209cdcf1016 0xb9c10c8eb90096))) (q (q (w 0x2e9455c8a8703c2 0x106e186880b0826 0x7840068c6f1755 0x384c5a88b610d46) (w 0x2a047b48805160e 0x20fa3ffcc6d061a 0xe7c6b180d51106 0xe7e2ca86a30fd6)) (q (w 0x1cf431e84d917b5 0xe54086825b04ce 0xe7c70981e90e26 0x2a047b485ef150e) (w 0x1ffc636830d06ba 0xd948ba82ff06ea 0x30c42e3439f9276 0xd9479981fd1022))))))) (q (q (q (q (q (q (w 0x13662ca917506ea 0x20244a2918d0d3e 0xc347b48947073e 0xd948ba82ff06ea) (w 0x16e449e439f9276 0xe5408682670baa 0x1c5c7af89428b73 0x175449e85c78ba6)) (q (w 0x16e419b82790066 0x346e7893f03ce 0x2a041ae8c6d073e 0xd941ba830d05fe) (w 0x30fa1cfc93b22ea 0xd8408682530e2e 0x24fc54383350432 0xd941ba82ff0b9a))) (q (q (w 0x24ec1cf894122ea 0x173449f880b0bde 0xe7c4a0917506ca 0x38e219ac93b06ea) (w 0x8644a6836122fe 0xcec0f08a8719b6 0x202c4a5833516a2 0x25042e6893f0042)) (q (w 0xc3417f8365073e 0xcd649d917506ea 0x252c090841b1c79 0xd940108a8718a2) (w 0x24ec1ba82ff22ea 0x202c19d839f866a 0xc341b285cd127e 0x16e649d837522ea)))) (q (q (q (w 0xcdc01985c70c79 0x373c0f38279127e 0x2504540811f001a 0xc3417f83650b72) (w 0xcd449d917506ea 0x7f461989468b73 0x250c12b8f6119be 0x174c411871700ea)) (q (w 0x79c2cd863d104a 0xc341b28a81001a 0xbfc19a9175023e 0x17344a0893b06ea) (w 0x2a0400645c7928a 0x8410989412526 0x373c1868365160e 0x2a52411d17506ea))) (q (q (w 0x2a341ad48259502 0x220e773883f861a 0x252c20dc41b1dcd 0x20944a085b91046) (w 0x46c4998365061a 0x171c49f8dcf001a 0x24ec8ba82ff06ea 0x84c4414895866a)) (q (w 0x46c49988951a56 0x16e4411894b001a 0x373c4128941073e 0xbfc1ba830d066a) (w 0x24fc1b2893b22ea 0x86444148958b8e 0x225409089330836 0x252c4128941073e))))) (q (q (q (q (w 0x171c49f8dcf1046 0xdd418682ff06ca 0x16e419a893b22ea 0x8640258256873f) (w 0x163c8b58c4a8837 0x96c3ef87210f56 0x948aa86bb0d72 0x106c0068ed70066)) (q (w 0x35bc0f4871301a2 0x16e41d3839f1012 0xbfc8ba8365066a 0x418a19ac93b06ea) (w 0xa944a681cb0cba 0x13cc28887570eb2 0xa1c17d82430d92 0x84c3ef869d1e76))) (q (q (w 0x1ae442d825b03fa 0xac0128d570d76 0x202477f89490066 0x47b44a381e91c26) (w 0x1a74963402b861a 0x31b41ca84d904ce 0xac081882506ba 0x7a470988091dfe)) (q (w 0x17344a089471022 0xbfc1b291ed248a 0x24fc19a8375061a 0x18f2015c93b22ea) (w 0xae17f802b0e2a 0x2c1c1098e0906b5 0x1ffc5628b61004a 0x451a019c30d100a)))) (q (q (q (w 0x252c081c723077e 0x25142e689410066 0xbfc1b28e010056 0x252449d917506ea) (w 0x2ac2015c93f066a 0x39aa019d24501ba 0xcdc4a5893d074e 0x2b140f38ce91ef2)) (q (w 0x25144a48e050436 0x2ba41ad41cb9ade 0xf4408189308487 0x24f403a82430426) (w 0x33a419b894b21a2 0x35bc4a2830d03ce 0x4b942f588aa850f 0x2944546814909ea))) (q (q (w 0x43445c0893d129a 0x165445d894b073a 0x209400687ff06ba 0x25140e58947050e) (w 0x2504540802b1ade 0xbfc1b2893f0b9a 0xcc4a4830d06de 0x24ec8ba8375066a)) (q (w 0x73417a894a8057 0xcf44a283a71046 0xc341b28d6f0676 0x202c19a80331292) (w 0x24ec8ba83750056 0x90c6e8414985fe 0xd7c55c804b03c2 0x864405830d0826)))))) (q (q (q (q (q (w 0x90e40988c68397 0x7a461f87151eed 0x72c4a68243128a 0x24c44a080211296) (w 0x2a1c62882191502 0xcd44a4802b0292 0x45d417f8375061a 0x40d2015c93b06ca)) (q (w 0x310c27f90bd080e 0x20a459b87591e2a 0x1bdc0db89428293 0x177465d893502e6) (w 0x24c42fa8c51067e 0x3c4c8d883a7040e 0x25143918d51118e 0x24cc0a4894701ba))) (q (q (w 0x173449f880b175e 0x253440787890066 0x90e3f7830d1276 0x111c2e880150479) (w 0x211c6c786b1116a 0xeb440787ef0b9a 0xf2143c20711e6 0x2c8c39688b5088e)) (q (w 0x73449a88d3050e 0xeb419f85dd11b6 0x202c1868343074e 0x20a43f7880f21ee) (w 0x13bc2e7860e850f 0x437481a890316ee 0x348c43f872d07fa 0x53c62882871856)))) (q (q (q (w 0x43dc2e6893f0d82 0x1fbc41480dd128a 0xa1e49d802b101e 0xa9614d89b909f1) (w 0x24b42be81bb187e 0x148449a8a87107a 0x250c47e83dd0462 0x17fc30683f721ba)) (q (w 0xefc615887f0c0e 0x252418682871262 0x43dc2e6893f0d82 0x24cc41480dd128a) (w 0x24ec01587ef175e 0x2bc42ee87c4850f 0x6744988c510c42 0x18dc22883a7077e))) (q (q (w 0x29c46b091af1286 0x202c14384070c76 0x203c01585cd127e 0x3744a488291276) (w 0x40840c18e38850f 0x24ec06e82870dbe 0xae422388b48307 0x81c4794287875a)) (q (w 0x8f411b80150402 0x24d455d8b4b050e 0x314419f85dd039a 0xc341d383bf1262) (w 0x8f6405859b1052 0x15dc6288f250549 0x2ac2ff89431262 0xff481a925f2492))))) (q (q (q (q (w 0x24cc229844d033a 0xac49d91af175e 0xa1e2fa880f1052 0x6cc6a38c610019) (w 0x6ec7b642a59726 0x181c2ff89432492 0x20a42bd82a51262 0x367c96642a58bea)) (q (w 0xbee41481ab0bfe 0x34ac00684372331 0x373c17d89311726 0x24b4165893506fa) (w 0x1cb414382b7054a 0x8f41228d23235e 0x1a7c28e8baf1266 0x133c03c8945231a))) (q (q (w 0xc3449d880f0056 0x251c4a588290fde 0x252c0c18949187e 0x25344a58243186a) (w 0x24f20c1c5b71bea 0x8f68c686ef00f2 0x373c4124243928e 0x4084122c37d1c0a)) (q (w 0x90e186824301ba 0x2a1a122c30d0489 0x369c6f642879d0a 0x2014143800d023e) (w 0xa1e74280dd0b1a 0x24f4152c5d71285 0xa1c6b6909305f7 0x185c7038bda850f)))) (q (q (q (w 0x3bac49e848f001a 0x250c2eb8ba914f2 0x201418689a9067e 0x25240c189410b1a) (w 0x126456242ff950e 0x1fac77486a3072b 0x3bac30b885909f2 0xbfc2c68ba90b5e)) (q (w 0xa1c402830d150e 0x46ca143c1831282 0x20142d78eeb1dd2 0x250414381270b1a) (w 0x26a415242ff8306 0x376c5bf893d0662 0x2c2c6830d1d56 0x252414382ff000e))) (q (q (w 0x3b2a143c1831282 0x12840ae894707ee 0xc345438eab1d0a 0x24f217fc7890066) (w 0x2b146b6839d8bae 0x250c2d792091dd2 0x163414382ff1fd2 0x20140c18941129a)) (q (w 0x734700833e850f 0x7f40cc823700a6 0x4946d981b70cbe 0xc341fb84091266) (w 0x3744a242ff9262 0x21dc4a387c90656 0x203c66a8d95159a 0x38c2195c7890066)))))))) (q (q (q (q (q (q (q (w 0x2a7c70080f9024e 0x31921cfc93101ba 0xe7c4a38c7b190e 0x43140ce832b0c6e) (w 0x8bc16682ff08a2 0x2014420893b0056 0x189c1f387890066 0xb3411b40339262)) (q (w 0x250c84380811276 0x3ccc0fe822f2092 0x1bb44028b51039a 0x1d647ba8c6485ff) (w 0x25047df893c8657 0x2044a180210bae 0x104e0409050873f 0x104a20dcf0b10c5))) (q (q (w 0x1c7411a439f873e 0x2a042f4816f1e2e 0x340a687df1282 0x3d476f8ee30042) (w 0x200430d80fb0c5a 0x117c232889f2092 0x250c2128c9b083e 0x1d1c2f184270102)) (q (w 0xfdc20d839f222e 0x250c32084251936 0x24cc214894d0102 0x445c3a38801084e) (w 0x170c4be8e74829b 0x3d6c9048e071dd2 0x1634784848d1e2e 0x842eb8941127a)))) (q (q (q (w 0x178c1cf814d020a 0x2ea20a6c0811286 0x123c2728235804a 0x3ba42e18ac50a66) (w 0x48242eb893d1c0e 0x163440186290c2e 0x251a1cfc0211282 0x3495992931216)) (q (w 0x16346ed85ab1d6a 0x844a0839f073a 0x41244a4839f9006 0x2044a1845f113e) (w 0x5344a28429129a 0x25341cf80908837 0x13e21cfc0811286 0xd4c3c48ee9161a))) (q (q (w 0xe7c048858d1e12 0x842eb8941127a 0x251420d84131006 0x10a40408943029a) (w 0x18dc32685a8829b 0x25341fb8353186e 0x252c21389330852 0x2a9c5ce439f829a)) (q (w 0x10a463a894c8827 0x16b220dc14d1296 0x3e8c01483c515d6 0x107c53b8c551b9e) (w 0x25341cf87f71052 0x25140a6894b0852 0x1a4472c87b8886f 0x1d9c8368ea288bf))))) (q (q (q (q (w 0x13e436084790c22 0x15c42b28d9109a6 0x23f4491845f0a8e 0x3f9c4968b0108f6) (w 0x231c3ab89491c06 0x10dc49a908714ea 0x1c6c14b84a11262 0x106c31b864f0c8e)) (q (w 0x47c0938359001a 0x33c49e86f90826 0x24cc20f83f70b1a 0x25344078945084e) (w 0x104e0a6894b0852 0xfdc2098c391281 0x10a44a684271266 0x250a209c14d1296))) (q (q (w 0x203c20983f387e6 0x24cc214894d07ee 0x104e0a6894b084e 0x106e4a58c391299) (w 0x228c21bcf151291 0xfdc4a38dab1286 0x24cc0a6894b0826 0x117e214894d084e)) (q (w 0x3e84971874d0515 0x4a4c16f81e31f46 0x24c2232c58d0436 0x231c2fa81891a92) (w 0x24d48438b231a46 0x2524742872308ca 0x1be46d589431146 0x203c2c6894b128a)))) (q (q (q (w 0x2ef43d084e288cb 0x12e445283590e16 0x24f40678a5f2566 0x25042c6845f08ca) (w 0x104c22c84630836 0x253488b83f7073e 0x53421389330852 0x104e6d5894c873f)) (q (w 0x2f445ce83951ca5 0x18dc32689410b1a 0x250c403894d186e 0x2b3c38d43958826) (w 0x1ee44a085650b1a 0x30dc3ab86370c9a 0x380c39e807914ea 0x2b12209c94d1146))) (q (q (w 0x104c21b441b9d6a 0x252c1cf8395128e 0x445c2138933029a 0x10a44a683f7083e) (w 0x205c1f9894a8827 0xe54209894d128e 0x24cc21483f7073e 0xe560a6894b084e)) (q (w 0x3f1c4a3439fa092 0x252443a87570eb2 0xfce407894b1052 0x24341f987890045) (w 0xe7c4a1863d099e 0x10a44a6814d072a 0x1d14011439f87ee 0x18242f643f38f12)))))) (q (q (q (q (q (w 0x203c75b84139646 0x203c209441f8e46 0x182c5c144138e46 0x7845408e0f1c02) (w 0x10de18688290686 0x70c71d85e91dfd 0x360c2fa8931128e 0x10dc49a8b23118e)) (q (w 0x1c8c20f8413061a 0x25041f989491562 0x251449f880f0b9a 0x104e2e9894287e7) (w 0xe5449f839f07e6 0x445c4a6814d1296 0x2f5a0a6c429084a 0x29d431b87570682))) (q (q (w 0x17344a08395986e 0x107e1fb83f39292 0x18f4212d1cb0b91 0x17644a18125036e) (w 0x6045fc8dfb1266 0xefc1d688df1262 0x18dc3b2872d0e5e 0x29d45918c2b1282)) (q (w 0x107c4a385cd186e 0x203c0a6893b07ee 0x4b14496441f8b36 0x47bc6cf819d034a) (w 0x1d8c3b2851d1476 0x1a7c61b8a750c6e 0x1fbc1fb8947231a 0x1a944a4893b0056)))) (q (q (q (w 0x17342fd86090bea 0x25041ca86011286 0x5341fb841f0b9a 0x459449643959292) (w 0x49403989351266 0x3422a8cc52562 0x2a842bb8d631c5e 0x263431b8bd70e22)) (q (w 0x251441485cd1282 0xe54828841f9292 0x24ec01583f70b36 0x18dc2cc4395829a) (w 0x250461b833b0b1a 0xc340c1880b18a2 0xe9c1df83b91262 0x24ec3f783f7109a))) (q (q (w 0x24fc414886d029a 0x1b0411e4437872a 0x25046128942847b 0xeb449881830156) (w 0x21b449d83bf0772 0xb546ce81828157 0x6840d581550e9e 0x246c34088e720aa)) (q (w 0x348c22685091f12 0x10dc2ed80ab089e 0x29d43b289dd0ec6 0xac3f783f7186e) (w 0x20a4436814d1276 0x24d2055c395127e 0xa641228d1915f6 0x24944a08c511ac2))))) (q (q (q (q (w 0xef40c1880b1262 0x1e141d383bf075a 0x30dc53a887f0a5a 0x20a4436893b0056) (w 0x25020aac947101e 0x24f2121c1830486 0x90a122c9450df2 0x24fc05581550f0a)) (q (w 0x24ec1fb8949072a 0x48a2055c86d029a 0x556558924513d6 0x309453f86031285) (w 0x24c487f90c7127e 0xecc391849f1e26 0x37486a8941128a 0x1d843c289470306))) (q (q (w 0x30dc53a852d0eb2 0x203c055878902aa 0xac3f783f710da 0x250a055c14d1276) (w 0x67457a80fd0c42 0x24d465d82cd08a2 0x31441e885dd1a32 0x556405802b1276)) (q (w 0x90e47089130c1d 0x43fc160882b0a0a 0x2bd465b8e4b22c2 0x5541dc8e69089e) (w 0x9a421c87ef127e 0x3edc49887891572 0x10ec49989450e46 0x24ec01580ab129a)))) (q (q (q (w 0x210a1cac3f7029a 0x49c77f43b38772 0x157221bca8d1c0a 0xa64483823b09a2) (w 0x35fc57a876b11ba 0x459489a845123b6 0x10dc49a8597059a 0x1fbc87f8c590766)) (q (w 0x1b043c48ab904d2 0x25143918fb71262 0x2ac4a6843b1266 0xfdc0a6893b0056) (w 0xe561ca85cd1282 0x295c52c86cf1285 0x25042cd863d0ba6 0x2b145ce44378b9a))) (q (q (w 0x47fc4648b1108ab 0xfdc8328935207a 0x1e24055894d0056 0x11660a6893b01ba) (w 0x24fa22fcb791099 0x2ac4a6843708b2 0x41a46514459872a 0x3e540f2923f23fe)) (q (w 0x419449a821b0e12 0x10dc49f880708b2 0xfdc1ca80dd0d42 0x2ae40a6893b0056) (w 0xaea1cac0ab129a 0x173c0f289430c42 0x4cc8328931126a 0x10ec4998ab907ee))))))) (q (q (q (q (q (q (w 0x24ec01580ab129a 0x4ce2e6893f029a 0xdf41f181cb150d 0x34620e5ce131ade) (w 0x43141d383bf2336 0x4cc0f781cb126a 0x253455c83f7100e 0x53449d802b0156)) (q (w 0x4652099c5cd127e 0x392c8b085cf1056 0x1d6c7db893102aa 0x4cc4a287231a9e) (w 0x10e41fb85cd127e 0x2ac4a6843b1266 0x24ec0158395128e 0x2bd41214133829a))) (q (q (w 0x113c160882b0a0a 0xee465b8e4b22c2 0x43fc0a7859b02aa 0x1fbc01589450e46) (w 0xb0410641559276 0x33dc3c986c90d8e 0x24fc62c84812152 0x1c8c6a790ff02aa)) (q (w 0x20441a189450d3e 0xc5a0aac93b0fde 0x250c8eb893d0cba 0x29fc2a585210a92) (w 0xb44160892d11c2 0x90e85487930f22 0xe9c15dce131269 0x13f44279161226a)))) (q (q (q (w 0x43fc62c82430c12 0x1f440ef8322886f 0xf8c49e86eb08fe 0x1ae41458715074e) (w 0x236c0f28087119a 0xb0496f8935125a 0x1e5479e82b705a2 0x42a439084790d4a)) (q (w 0x29bc38e445984d2 0xdf41a989431dfe 0xf4457a833f0d72 0xc3440481ef16b2) (w 0xac3c48cb708a2 0x55409989411276 0x2ae41348395128e 0x2ac4a6843b0872))) (q (q (w 0x44a231c3f7029a 0x11961d68d7d0b46 0xe9c22c84ef199d 0x21c14583e308ca) (w 0x1e3c49a892d03ca 0xadc16682d10582 0x10dc390872908c6 0x1fbc015881108f2)) (q (w 0x55409989411276 0x2ae41348395128e 0x2ac4a6843b0872 0x1b1a21bc3f7029a) (w 0x1f247ba8d2f008e 0x35f44268b8b11b6 0xc5c31e44598772 0x1164232c5f508c7))))) (q (q (q (q (w 0x2bd449689430cba 0x113c16882c10f1a 0x1fbc40883b9196e 0x29748544459927e) (w 0x431479e83ad108e 0xcfc1be80e5126a 0x20240f78b5907a2 0x1fbc1348459061a)) (q (w 0x2f5a22cc729127e 0xd4c4a18eff14de 0x2d641e88af5067e 0x1144186880903de) (w 0xac22c878f196e 0x55409989411276 0x2ae41348395128e 0x2ac4a6843b0872))) (q (q (w 0x24fc21b83f7029a 0x7bc6e285a488b3 0x1f2c1d3830d1012 0x1824273884f22c2) (w 0x116487f8c590486 0x24ec3f7893f086e 0x251c0aa81331282 0x10e455c8269072a)) (q (w 0x534055894d0876 0xf4468c443787ee 0x201c0f781cb18a2 0x1064755800c8397) (w 0x514605886b12b2 0x2bd449689430c42 0x113c15b82d1033a 0x201c0e583b9196e)))) (q (q (q (w 0xfdc0aa84370b1a 0x2ae413484390876 0xe544a380ab129a 0x25040a6893b0056) (w 0x3edc49841338266 0xac1fb8133028b 0x10ec499814d1276 0x30d2099c0ab129a)) (q (w 0x79449e8a5b2542 0x491491486ff0d42 0x4cc38086e91562 0x253455c83430f12) (w 0x17d459f41338156 0xacc8d681558cc2 0x2e1c06280490162 0x24b42be8897010e))) (q (q (w 0x2bd40d282b71286 0x1fbc227844d033a 0x72e4998fb71262 0x2c4159815502e5) (w 0x2e1c06280491c02 0x21c2be81c1112e 0x1da470340499262 0xd4c7498c5115ce)) (q (w 0x173c4058d2b1282 0x250c2eb893d2092 0x24c43f7892d0092 0xc341d389331f6e) (w 0x4cc4a481cb0772 0x253421d84391572 0x24ec1fb802b0156 0x2a046204049829a)))))) (q (q (q (q (q (w 0x2a346958e01127e 0xc34498843906fa 0x24b417080488163 0xee4058893522ca) (w 0xac1fb8fb70396 0x10cc21c814d1276 0x253421d89331572 0x12609989490156)) (q (w 0x47e2055c6e516a9 0x2c64a4892d059e 0x365a062ca171265 0x1e120aacdcd0f02) (w 0x195492041cb8806 0xb4625c839083df 0xa7a170c0e5126d 0x2044ce43958dfa))) (q (q (w 0x22ac3bf4419831a 0x139221bcbf10abe 0x96c49a4459821e 0x11ee1ec833684b7) (w 0xcf20f4c1e91269 0x175c4cc447f8622 0xe9618783a489a3 0x17047b5858109c9)) (q (w 0x1f5c3f1833a89a7 0x17d468585b289b3 0x13be03c89be89cf 0x194a27ac9831309) (w 0x117c4c944fd8c92 0x181c427445f8ff6 0x13444cf4505878a 0x95e12b89348a23)))) (q (q (q (w 0x49ba2a5cadf1269 0x16063368a8f0fbe 0x163e4ef86f9137d 0x165e1dc836f089d) (w 0x16347848ad31c0d 0x14b449245998976 0x1f1c2d4d27b0b4b 0x9248ce45b38f9a)) (q (w 0x171e28087368b73 0xf4200dc01b0191 0xdf4186835b0426 0x24fc4058cc28193) (w 0x84c15085cd0176 0x350c0418bb50142 0x46c700800d140a 0x29341ad89410242))) (q (q (w 0x176e21d830d1a76 0x19c473784a12449 0x173434f8941024a 0x202c404893f128a) (w 0x1776408843b0fb6 0x664130809f0451 0x17b621d867118be 0x30444485751155)) (q (w 0x3f405082ad0542 0x24fc010862b146e 0x2242f689410b9a 0xd8c0af8b5309f2) (w 0x63a060c43b061a 0x2f20c7c6732162 0x584795833f004e 0x12545f884371156))))) (q (q (q (q (w 0x291c0c781970316 0x1734041893f0042 0x46c4a08e01001a 0x177406081250242) (w 0x10ec2ed837d2002 0x251c57a892d24fe 0xc3433f81ad035e 0x30fa060c445033a)) (q (w 0x4840068161a36a 0x30d409289410236 0x3bca0c5c1251282 0x24820cbce4317c2) (w 0x252435489450932 0x494a21bc197112e 0x7b4013802d0ace 0x65c21b88972166))) (q (q (w 0x3fc6e787ef09ea 0x6ac49685cd127e 0x340c58931077e 0x494090811b1282) (w 0x35cc4a5819d088a 0xd8a016c0c11286 0x10ec0168dd921e6 0x250c0ce830d0cca)) (q (w 0x40dc634402d8182 0x73402f8d1907a6 0x252416682370476 0x22343eb8839112e) (w 0x421c49a844520c6 0x15cc968418b83fa 0x62c32b866109f2 0x98415682ab2002)))) (q (q (q (w 0xc341b18ea10452 0x62e4988e010092 0x28740b785f1111d 0x15cc8eb878309f2) (w 0x324405e82ed0ace 0x5be029804d010e 0x2e3c2be8b1709f1 0xf4c81b80c2832f)) (q (w 0xe940a0819705ee 0xf440b78b3504ce 0xd8c0268053043e 0x1114186818b0092) (w 0x1da427c41419262 0x30e1e980c30ace 0x98415385f120c5 0x3f40b58a1f143a))) (q (q (w 0x188400580b90ae6 0x20e427c40b998a2 0xa9c2a2906301fb 0x22450e888105ee) (w 0x30c05c80bd010e 0x30d4310880b18a2 0x14402c804b1282 0x5044988445024e)) (q (w 0x21b456881a5125a 0x250c01689330342 0xdea05cc19d0182 0x98c1f180872186) (w 0x20e432b90628187 0xa9c2b3857309f2 0xbda0b7c0bb017a 0x2ec05e816f0afa))))))))) (q (q (q (q (q (q (q (q (w 0x17344ac893e8177 0x30d20b7c11f1282 0x47c4a0816f1016 0x2ec041816f801a) (w 0x5be0b789428317 0x1d4c86892271289 0xcfc1e88e0b1292 0x25220cbc93d1082)) (q (w 0x222c4a2889721a2 0x24fc0cb87d71012 0xa4612865d127a 0x20c6d78073004e) (w 0xc340c5816f1792 0x30c55c8943128e 0x2cd405284f882df 0x197483180a59072))) (q (q (w 0x418a0c5cbc91b5e 0x3e040528197943a 0xacc0c5800d01b2 0x2e470080c302de) (w 0x250c222819d0282 0x24c4060886d15a2 0x24cc0d2892d0342 0x3641d240a5805a)) (q (w 0x282426c8267001a 0x281c06482130186 0x24c47008a8d107e 0x78475c40b986fa) (w 0x1ac1ad8ab905ca 0x2941be80b90432 0x24cc0d081a5125a 0xb60ce830d005a)))) (q (q (q (w 0x113487f920519ed 0xefc16682f503a2 0x252449887ef0e46 0xd0c4a28ab11296) (w 0x43d40ba80dd10da 0x421c49a8d730cca 0x1ae016843b07ba 0x25042e68161127d)) (q (w 0x99c3eb8990814b 0x1dac5cb8b85051a 0x33dc87f91db0eae 0xb3443684450e46) (w 0x1aa05cc2c9126a 0x49408d800d014a 0xb4186843b0462 0x2ec0448196814b))) (q (q (w 0x14402b80c3058e 0x1d5c8bc804b00b2 0x173449f8c5119ee 0x25044a48ad11266) (w 0x674222812b128a 0x19fc01680dd10da 0x14649a814f014a 0x18940478571205d)) (q (w 0xf8c72a8a1d1fa2 0x1f7c55c8433110e 0x15c02c86dd188e 0x1db47a388970256) (w 0x294016819d00a2 0x2dfc6ab8ce680a3 0x33e47c5870d0fb2 0x16610d837d061a))))) (q (q (q (q (w 0x221443e91d70d29 0x3d546248f5d0986 0x3e477f81e116fe 0x1645468ab907a2) (w 0x1441be83dd056a 0xb406e819d061a 0xf44507833680a3 0x1661a984391572)) (q (w 0xf448618cbb066d 0x1acc06e830d056a 0x1984447408981a2 0x5b43eb91d70ef2) (w 0x340427c40bb9a5a 0x1b5c44b871f096a 0x23b44468839058e 0x45e449940c1911e))) (q (q (w 0x195c33084f91f02 0xf8c1e8877b0182 0x16404483550176 0x14406880d90d66) (w 0xb406e819d061a 0x6844994051814a 0x144044c93100b3 0x1a2c9294051814a)) (q (w 0xf4444b8d0d04f2 0x37418682b51d36 0x223a05dc0830d66 0x475c86c87791076) (w 0x3060418cff02d2 0x20e416384bf09f1 0x3041e8877b111e 0x12406180bb06aa)))) (q (q (q (w 0x2b44700892d1b5e 0x67422281a5001a 0x197433f802d10da 0x22402c8127023e) (w 0x29449980a500a2 0x29657a894280a3 0x2fc424a40bb824a 0x63c4a580b91292)) (q (w 0x24fc0418021148e 0x1fc40d785cd125a 0x3470089432042 0x46c1ee89451282) (w 0xc34052843b0462 0xb406e86c1033a 0x2e60a780510176 0x2ee0d681a9129d))) (q (q (w 0x2e4060d27f1285 0x1ac060405180a2 0x1f5c5dc406b8112 0x7b40b9833f23ae) (w 0x3bfc09c800d0116 0x19940ca8b4507a2 0xc3421d82311b26 0x2c7c4ac800c8173)) (q (w 0x18f2064c6211016 0x24fc2e689410d9e 0x89411083d10192 0x2b44186804906c6) (w 0x381433f814f10da 0x2e449981a5125a 0x1ac0168051033a 0x25043eb90ea8173)))))) (q (q (q (q (q (w 0x24fc0f685cd067e 0x28c4317862b001a 0x2d4c043855f09f2 0x250c70081af125a) (w 0x6740af814f088a 0x364c1e880a5176a 0x2e4052843b0462 0xb4028830d00d6)) (q (w 0xaac7058948805b 0xe9c1e8893d1d7e 0x146041827900e6 0x282474a834105ed) (w 0x31a415082b30322 0x18f42bc8d47017a 0x319c041894500a2 0x30c08f8127001a))) (q (q (w 0x252c0248a0706b6 0x24b40ce830d156a 0x2504612893f034a 0x294222802d0306) (w 0xbfc4a4405182ea 0xf444a58c6f1bbe 0x31b449a8049178a 0x49c5408947140e)) (q (w 0x30940288e010bd2 0x5d405281831282 0x53c0168445061a 0x11140c140519266) (w 0x2502035c941005a 0x30e22280b98306 0x45fc5028b7f0b91 0x49432f8d09140e)))) (q (q (q (w 0x146186805100d6 0x23ba035c1af1285 0x340c4a582ed1152 0x21c186800d0092) (w 0x3424503917f140a 0xb40ce8445024a 0x144035892d014a 0x2d9a028c02d0186)) (q (w 0x2c944a58c93100a 0x111418680b90092 0x2248bf80c1005a 0x2240908a0700a2) (w 0x476411440c380a2 0x201458387ff16c2 0x31b450380491296 0x2e4092865f1e66))) (q (q (w 0x2240168445061a 0x14606180510182 0x1fbc3968b4b1b15 0x3e5c86480bc8187) (w 0x28cc03e819304fa 0x1f62b3865f0146 0x459c064cbf70c79 0x2e4592812516fa)) (q (w 0x24b40608445005a 0x13e2090c9310356 0x324311861300fa 0x674090917f0862) (w 0x6ac496812506fa 0xb405c8b251262 0x1f602880c1088a 0x252a064c0dd2041))))) (q (q (q (q (w 0x2c9449f807d17d6 0x3044a680b91262 0x39ba03ec02d088a 0x5cc3ed862507ea) (w 0x2d140f6808b067e 0xaac700800d07a2 0x53c32f819900a6 0x49418683631a12)) (q (w 0xa2c05b84d48243 0x5cc0f685190a26 0x21c700800d09f2 0x14c051813d07c6) (w 0x53c0cc819518be 0x49418683631a12 0x2de2248a0a8147 0x20a440785f524ca))) (q (q (w 0x24fc05b85bc827b 0x4f469f8829101e 0x250c49680a30c6e 0x674024812100d6) (w 0x111401680b9129a 0xa1c82840a380fa 0x111401680a31296 0x189c3a08df0816f)) (q (w 0x4f40198948827b 0x1fcc05b812122fe 0x28c4a58287127e 0x674222894d0172) (w 0x1441be8935005a 0x2c8a03ec07d029e 0x30b42fa84490f16 0x28e0ce85470d2e)))) (q (q (q (w 0x1441be80c92001 0x366c20f894a816f 0x253420483650f12 0x2e4612893f1266) (w 0x224222802d00a2 0x326352807d014a 0x3c54019c0331295 0x3744a380c91292)) (q (w 0x102402c837d126a 0x309449f87f31266 0x29404484450172 0x14403e802d129a) (w 0x24d424f80328193 0x24fc3f9805906fa 0x22422280b9184a 0x253440780b7014a))) (q (q (w 0x2514028807d005a 0x2aac71f40338192 0x1461f38a55113a 0xfcc3968181128d) (w 0x10244078b231afa 0x119441487f321ee 0x1444a58c370c6e 0x3244a280331292)) (q (w 0x30940d2893f125a 0x253405c89330812 0x224052802d088a 0xa145a8402d80fa) (w 0x110455c8c8914d2 0x2b0a019c8051126 0x1b7202cc5770e22 0x1dbc25f85cb06aa))))))) (q (q (q (q (q (q (w 0x2274660407d8cb6 0x2de4198d3c814b 0x2e64ce80211889 0x3b6a064c6672099) (w 0x1c5c49a41218c5a 0x50633784c0827b 0x29ea035c06b1259 0x1b843ad415f9036)) (q (w 0x5a607d849482c3 0x34e20b6c7fb0589 0x6ec508416f9016 0x60e40587b48303) (w 0x37c20abc66d02ad 0x6ec234418b8c4e 0x64603c8e46831f 0x21920c9c0cf1a61))) (q (q (w 0xc3479841979002 0x6be2ca8d52835b 0x3e3a10fc6ed1abd 0xdcc8324221912e) (w 0x8c61b68ab6844b 0x328213ec49116d9 0x2054021428786ea 0xa860678ee08087)) (q (w 0x352159c7651455 0xdc48dd40d581ae 0xad63f8851c81af 0x4a02162c81f1429) (w 0xa4c14742c786de 0x5961dc8164851f 0x231a164c3690dcd 0x1f0c4ad42e5901e)))) (q (q (q (w 0xbde1b7928485db 0x178217fc829235d 0x1efc3fe435390be 0xda61b7883086ab) (w 0xa421b6c26f25bd 0x1b8479f4291902e 0x6260c4829e86e7 0x1f5c5b392dd09b1)) (q (w 0xb8c49a437b8fc6 0xb9e173893485c7 0x24d20f1c1e31269 0xb6449a41e183c2) (w 0xbbe177893485b3 0x24d2178c2f11269 0x1c2449a43a58e26 0xf7638a893487a7))) (q (q (w 0x24d21f1c70d1269 0xdfc49a43f38e1e 0xe061c0893486ff 0x24d2179c2f31269) (w 0xb6c49a423f847e 0x1de03b893485b7 0x24d2038c0711269 0x79c49a406f80de)) (q (w 0xdf61be893483cf 0x24d2127c24f1269 0x85449a42138426 0x85e10b8934842b) (w 0x24d210ec21d1269 0x79449a421b8436 0x7ae0f5893483cb 0x24d203ac0751269))))) (q (q (q (q (w 0x90449a4247848e 0x92e12589348483 0x24d210cc2191269 0x94449a425384a6) (w 0x96612c893484a3 0x8aa12ac2551269 0x8bc113422b845e 0x8a61178228844f)) (q (w 0x7d20fbc22f03ed 0x8bc1c341f5845e 0xbe611782f8870f 0xe221fac22f0e31) (w 0x8bc1c24389845e 0x41e2698106845f 0x5221c2c5cd0fb9 0x203c6b24149902e))) (q (q (w 0x10c63fb85a6883f 0x348a21bc5e31a21 0x138a224c3c313f6 0x7a435d44659f32) (w 0xa140fa44699012 0x96224ac6bb0d6a 0x86c36c449f85e2 0x130e7f886ba8983)) (q (w 0x134e4078765254d 0x11a226ac2a9044d 0x3e1435c44f5874a 0x86c1bf83608a3b) (w 0x2f8a2afc4270a8b 0xd8423685678426 0x15ce1bf8125084e 0x163432e84cb0e35)))) (q (q (q (w 0xdfc23a4575819e 0xc2414c85b28b4f 0x49ec95e834b068e 0x9522d9c8290806) (w 0x172e179821b07c6 0x9c12592930019 0x127e1bf849e8497 0x95c1ad81e3222d)) (q (w 0x202c19f45db86fe 0x1b7411383e28bbb 0x3b1c3b687df0daa 0x178e8ee8bb48bc3) (w 0x17b641a83e12471 0x99a2f8c38108dd 0x3c12300c2e705b6 0x12442a0460f8772))) (q (q (w 0xdfc61d454183d6 0x206c1a546138436 0x1bfc4de463b8806 0x3439d8a3913b2) (w 0x164435a92952486 0x201c24985ab0fca 0x124c4038e990dbe 0x27c11445918c3a)) (q (w 0x22348d0888a813f 0x11ee628847a8c9b 0x18f2329ca411295 0xd8484d8fdf0836) (w 0x7ac129441b86fe 0x106e10d841a8ce7 0x163420d8bd11ca1 0x18f44a581331286)))))) (q (q (q (q (q (w 0xdac1bb893b1272 0x62220dc5d706ea 0x1ace4a2868b8e46 0x3c5462184ff121d) (w 0x4a62367c8290eb2 0x21d408486370f92 0x203c20a8119159a 0x49c1b046d58eb2)) (q (w 0x3ba428146d98432 0x24c2281c58d1d26 0xed486946e195c2 0x14d43bb8a928dcb) (w 0x3f1c38386a10f02 0x4b9c2d646e78972 0x3f32375c58d1bb6 0x10a42d346f7900e))) (q (q (w 0x1bf68588ebc8b4f 0x1bf47248619027d 0xee414f413f9ea6 0x1a2a30cc6fb06ee) (w 0x2602384c6fb06ee 0x4182386c7b10f46 0x361c447470f876e 0x44b469987570fa2)) (q (w 0x1b6a389c205103e 0x96a38ac4bd043a 0x394354471785e6 0x3bf4116471999b2) (w 0x1c7e73c8e928e3b 0xf4c35081eb16f5 0x1d1e21486d08e77 0x40723a6ceb51ce9)))) (q (q (q (w 0x39b419d431b8636 0xe5a3adc80b0b5e 0x160c3ea47678e46 0x7f46f24583902e) (w 0x1d6463c88cf0c6e 0x172402a81988eff 0x99c18985da8f03 0x95c17182d903f6)) (q (w 0xc4e1f9821b04b2 0x1226244871110a9 0x176e5668db51d95 0x8141b4863724c5) (w 0x1c7e2c6871e8f17 0x8d2027c04f1d25 0x12c02742358052 0x96c8f48256809f))) (q (q (w 0x1e36173825a84af 0x21fa3c7c1e91aed 0x2c723d1c4031676 0xa6458e47ab8df6) (w 0x294a14cc2bd144e 0x44a3d8c01f003a 0x1dac27f41138762 0x1efe28487328f6b)) (q (w 0x1f0e10d83d3178d 0x1f161ad810d04a5 0x299a38bc0710e2d 0x34523e5c4070eca) (w 0x21d42158a6121d2 0x20a440b869f17f2 0x1cbc0ec86ac8fbb 0x13bc4f147eb8ff6))))) (q (q (q (q (w 0x278453986e90dde 0x14c62988b6a89df 0x2c7411c80611ad1 0xebc61080e712fe) (w 0x7541f58d7b0782 0x1861818f211d82 0xf5c96c82130359 0x2c1c2878c72835b)) (q (w 0x20cc39f80b710c2 0x1d427640b7900a 0x1cf490b473f827a 0x199c80a8ddd0096) (w 0x2c0038a8b09f2 0x1b623ccc79d0f32 0x127a3cec42906fe 0x1fee037813d0432))) (q (q (w 0x1ff63b98c570f75 0x1f8c1eb81e10671 0x19b44bd8ddd0956 0x1ffe1c08c030ee6) (w 0x48dc1948c7f032d 0x208e60287050e72 0x20961f182172385 0x2d72418c13d23e5)) (q (w 0x3f947f1483f840a 0x1f7c30086b51df6 0x1ce41948e650736 0x33ba194c3a51002) (w 0x1a7492e439b8cb6 0xf8c3b8882505b6 0x634040899a8ee3 0x279441f4843935a)))) (q (q (q (w 0x3bea42ac41512a2 0xe940f4835315b2 0x14c629885c286a7 0xd65b4803503e9) (w 0xe9439e82e70f79 0x19748818f5083eb 0x216e5988fc290b3 0x1cd242fc76d1b12)) (q (w 0x125c1ed4735838a 0x9420f8c74903e2 0x25ea1edc07b03ca 0x2a1c3438af706f6) (w 0x1c6c42c91030a76 0x21621bdc65d0b1a 0x163438d888d0a76 0x3bac72744978cba))) (q (q (w 0x1d2654385af0d0f 0x218634d816709f1 0x2f7c0958f1f1759 0xd843f1831517ca) (w 0xdfc10d861304f6 0x2b12432c42910c2 0x163470f8bdf12ce 0x2e3c07e888a90d7)) (q (w 0x408a43ac65d01fb 0x12843ab81091436 0x8144fb883f068e 0x1ea41fc2330cba) (w 0x15c811407b842a 0x1db450d85e10dba 0x178632e8ec70fbe 0x21f62b887430f71)))))))) (q (q (q (q (q (w 0x17862f084bf09f2 0x34093815d2045 0x1d0c9468f4903e2 0x6bc3f087e30442) (w 0x15c432e8bdf1d76 0x4b242148b8f09f2 0xc540808bac835f 0x220660a84f883e3)) (q (w 0x220e0de8c131c86 0x13e204fc0a1013d 0x3a3a050ce430cc6 0x1a52331c1e50e7a) (w 0x287434ac699157a 0x1f8c48f48859812 0xdfc5ef888d0972 0x225632e8429095a))) (q (q (w 0x21d4116845d04a5 0x377423382850f32 0x39fc7538fb50cba 0x15dc17887bb0eea) (w 0x11745b3422d827a 0x3c3c3ed87e91116 0x3abc32e8c272206 0x20e428d84f8850b)) (q (w 0x146e446888b1786 0x13e453287e11111 0x1e665c7888d0cae 0x2ccc050853f0cf9) (w 0x14fe95586991782 0xcf233ec1e116a1 0x10ec8f3487583ce 0x49c79948a18ce2)))) (q (q (q (w 0x19f2454c37d0432 0xf96402837d07ca 0x1f847878e4d0b85 0x34ea33ec88b111a) (w 0x82c0a548b586fa 0x52e4088b150802 0x33d431385350d2d 0x14d632e8893145a)) (q (w 0x28b422090db13dd 0x316c27c46979126 0x2bfc6e091669177 0x1d0c047828a918f) (w 0x222c0f0883909f2 0x197444b8b8f1956 0x1dd41d1843e811f 0x164c30a89811e52))) (q (q (w 0x3d3a145c65d112e 0x7a47a184f90aca 0x1ee21d1c897074a 0x13e42be87550ee6) (w 0xa2c812892d0746 0x24c40ce81a5056e 0xfdc672844f089a 0x225c65c8cab1266)) (q (w 0x10fe1a1802b0cba 0xadc179917908a1 0x23c14583a28e87 0xac49984010e86) (w 0x164c32c408f8686 0x459c57f428b9072 0x197444b88c68b27 0x231e1718e7c8e87))))) (q (q (q (q (w 0x129c088820b0589 0x23264e2894a894f 0x108a13dc37f04f5 0x231c23b48cd85c6) (w 0xe0444d81c307b2 0x21342118fec918f 0x318a467c3a707ae 0x23762fb8603108e)) (q (w 0x1d42a0849105c1 0x358c4a2800d07ba 0x24e44a583b31c5e 0x2892170c3751292) (w 0x35c48b348e79f32 0x189c88d869691df 0xf3431846979672 0x3bc2d0814b1f5a))) (q (q (w 0xc0c66c8b0b01d2 0x252c17083b90766 0x49144a488110d2e 0x19742db87f5128e) (w 0x18547cd414b86ea 0x114c6fc82b70c4a 0xee42fa83751716 0x1a64477819d1296)) (q (w 0x15dc09e8897147a 0x104c32e886d0296 0x243449f893b0c7a 0x2d841098b068297) (w 0x336c55c8ac506b6 0x2014186837d07ca 0x199c670833285c3 0x64405b86a309f2)))) (q (q (q (w 0x344c4028d711122 0x6460f0878c816f 0xac2199c4811229 0x472a170c63d05c2) (w 0xc5c0e084eb0c2a 0x15021d9c57900ee 0x3c445e58eff00ea 0xecc49682c71266)) (q (w 0x23b21e6c3dd0f12 0xf747228aa10f06 0xdf41ad82130cba 0x148c4224541861a) (w 0x36046428c590666 0x15044a287230d3e 0x24cc1ad8da303fa 0xb40248d63001a))) (w 0x22a418688b506fa 0x1fcc0158939128e 0x148e4a587890cba 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,19607857378574915031216417081984598020),(8,3837174995301750185989),(10,11953868503918762827785),(11,10773348923201055662093),(13,3099219652964123844614),(16,16980287575),(17,1013416031312281672),(21,1572921),(22,100609676443681),(25,77078356066362032928514100),(26,42540427889220429376047691204699529257),(30,5963285945831437142467741565132836),(31,139103723774005),(32,8560302670631463428232),(33,279253966913970183),(34,31435871780643096209276935),(36,12819292285),(39,118211795296391),(40,76473450434696947499671604),(42,126457260597391),(44,9335137999664482885833),(45,936859236566360199),(48,19608384825225174022158476051040509981),(51,4685765759487887794205),(53,123154966519841),(55,110510113611816),(56,79723788017704),(58,110510113595432),(59,110510650499112),(60,132506520821961),(61,60452748093337568881442856),(62,4888632711090813229307391123071159),(63,32643210955081356404826129),(64,139103321989303),(68,86871888109601),(70,38083487868852574695555102),(71,23295369896493725197114355952382302024360998109224),(72,9372085506265330876488),(73,544755279439118145865691381904),(74,130302598054029),(75,828762948696850495),(77,33248928387619565296934929),(78,44863027004546143139845368848773611526),(79,8486254462465070981161),(80,77379554494589265062920351),(81,5192853998652575074272923622055969),(82,1139543211977056444),(84,85770296074293),(85,486445391383535689),(86,19345137664825822487609374),(88,8855085734207045771305),(90,4686022498754461556798),(91,631425893486001155147143053364),(92,139102583701558),(93,711654509541597217),(96,123155771826209),(97,563017030543646797),(98,711638568502304823),(100,140202699579596),(103,123709488275657),(105,1153060607929073883),(106,9003029041896999788691),(107,463909248217456662),(110,127008962437172),(111,100067571884085),(112,109964048375872),(113,968374535534575763),(118,1004420928229703839),(121,86321663205428),(123,117107988783156),(124,86321663090740),(126,77380661380305079206772926),(127,117107988668468),(128,702643465285042229),(129,4612194980716322758685),(130,116558702747701),(131,42207857199140497996365410265264685192),(134,12819341489),(135,132505782591689),(137,4612208468423514431508),(140,34088551882774),(144,77380587467212049937047700),(150,117659959279767),(151,8892344059559383654452),(153,105015642398833),(154,36874525164759746403885085),(158,132506789158952),(159,9408825884122061283485),(160,118211392823431),(161,8080642276071874658451),(162,5755947136689090527263),(163,631425288691045456954275774638),(164,314474553190503136026113531969),(165,9408875422067284418600),(166,12953575607),(170,5152326320672602235073673263988937),(171,1148544913002586313),(172,8781695141206782714022),(173,9445818456958974992544),(174,896320791733747847),(175,571987392802971689),(176,508963389520404559),(178,4612172442925030350868),(179,1153061707440677054),(180,981901830580838533),(182,562982392772861988),(183,990909030104014900),(184,544759510679549850211432243333),(192,1013430876330254481),(193,990909028358987828),(194,5192853989889966067631084611747868),(196,527400239652400104080341901353),(197,9335137998564702265396),(198,139103321989175),(199,9445746396615620681873),(200,72846340749789057327202344),(201,8486515704233505497222),(203,76473450461726246140805320),(205,9003002016999761223814),(207,1148541614467629206),(214,869298644212678696),(215,348491517758036865688078608058545054548009),(216,8560302672830822645896),(223,58337681405931764137042065),(229,4686036000755102965813),(233,1040449725516734599),(237,250083535194077072818136317958),(240,95118829191208),(241,95118829854760),(242,125905692565544),(243,90718635196456),(244,125905154768936),(245,125905155432488),(246,95118829854772),(247,74055008477141535223668893),(248,64382863883806373038817333),(249,73752924452052735045443636),(250,9445818459157528158248),(251,1026915284114505769),(252,4686022464666782310447),(253,1026915284114505781),(259,1842040971433844782),(262,21460573363691889757585447),(263,30829748429675369062522886),(265,100617059360808),(266,96218475716648),(267,127005338427432),(268,100616522227752),(269,127005875298344),(270,127004801294376),(271,4353940564784772931625),(272,9408924968811555643564),(273,2398328961401165701149),(274,4612194960923569856553),(275,819750800901324841),(276,1035923583015108649),(277,1035927981061619753),(278,348491517758024483265260529258380429369384),(279,101717039816745),(280,4169428067157797052452),(281,15099961385),(282,1098996520873697413),(286,132505446195303),(287,97317987590184),(288,101716034101288),(289,2843637681736598054615053583806941683260014636),(290,15302459497),(291,101716033871912),(292,572025328839942191),(293,64986515060305552884154408),(294,8117526769664288530566),(295,128105520898088),(296,6789194543930004275240),(297,8560118009300832780328),(298,8560081975006121230376),(299,574473698252265853157117050920),(300,8560118009300832550952),(301,8560118009300698333224),(303,220455974060076),(306,64987622054120955110260871),(312,8302003222551595204740),(313,4686035975465530138644),(314,4280113054991763611693),(315,100066162565253),(316,846777894210412596),(317,77077876451004021784944680),(318,8892362087702929145989),(319,1080932636958695492),(320,9445872500154502996125),(322,42540468444134907033371942057818513460),(323,292763116192899092),(324,574473397533615127272243822645),(325,9408852907918982635677),(327,572014334193311791),(328,38387232159433359519793199),(330,255033179546553311831286497284),(331,9445746397715535241373),(332,309519165813126843682800394281),(333,1013427027905683604),(335,527400239504812618151795007529),(336,626470506219336878835113705648),(337,62871559102898836817985668),(338,1835081),(343,549710363109187388973622886534),(344,5172640919135090053105432797978806),(345,4685941425715099918383),(346,4686036001857030864941),(349,1031427681042202664),(351,292764765259030545),(354,31435871654542306642804758),(355,508942495712010257),(356,4280108551391263760425),(359,131951059410985),(360,9408879932815282159817),(364,106114751782952),(365,132503030849576),(366,8523265057949247488175),(367,8523364151434700537988),(368,5172640919135090053105432796758056),(369,106114751766568),(370,572025879736918045),(371,132503030833192),(372,106115355779217),(374,77077212210552893074104390),(375,106114751537192),(376,132504104607784),(377,132503030603816),(378,4612194982366663901220),(379,292764215100563473),(380,8855234388183684874281),(381,1835208),(382,1835095),(383,38388006990243397869436975),(389,292172589687836830055383875588),(390,12282388532),(391,12550823988),(392,12013690932),(393,4685801179857093708947682840977448),(395,8302034753246343700625),(396,117112150016204),(397,37783101291044110850236467),(400,270246767524872212),(404,5192923329040936284947638702899240),(405,4685981958661636341798),(406,21103888044655015485447982483543195679),(407,1085494519158644788),(408,103916265185332),(409,35063018201414797586243661),(410,16174809145),(411,846777896022474804),(412,9002857885867223318580),(413,9002857885867223187508),(414,9002839868169239298100),(415,9002857882567748780084),(416,8892402627247810994377),(419,279253966913847318),(423,348491185511860379494719260172708702502965),(424,139652204838999),(425,5192923329040936266926642786893864),(426,626471412470813048267707555908),(427,8191322751510859112615),(435,4686035980413466746909),(436,67103315660577396190797865),(438,269901155030468521481835331633),(441,6612380003227904151515140037656648),(445,42540468449086667190567510202576732212),(446,101717106917416),(447,106115288719400),(448,106115287646248),(449,105565532897333),(450,38388006967750141697253431),(451,105565532897321),(452,105565531840553),(454,4686036006805437251688),(455,557138004968402315688916795444),(456,1148541614467727558),(458,527400239394006052919971323945),(459,572025879400980509),(460,1153060607929049303),(461,9445818456959310553295),(462,1638497),(463,125907034955959),(464,1148524020133707828),(465,631422266265797937140041416744),(466,132506789388328),(473,574472188497092523602652307496),(484,851268844621643832),(485,139103255052384),(486,2810205631051998704223773757683525872769204264),(487,9445746390018483814557),(488,103915527053364),(489,128108608659496),(490,139100905914525),(491,106115557072948),(492,106115556941876),(493,38053208316879080772360377612826083368),(494,128108474212392),(495,76171181937598936929083424),(497,132506789404712),(498,1139511322648936488),(499,139100905775156),(500,224851335888900),(501,3726494533608876089364),(502,5111711971772292256281481385705525),(503,9408938480159858057268),(504,9408974489714014150812),(505,128108608430120),(506,1080992019110461481),(508,8560320682279919001733),(509,1751935993403244575),(511,274853519207739438184538759212),(518,571990141984759834),(521,1835093),(524,1139534415145738326),(525,623991603198915137131885568053),(526,8892375605649576943782),(527,633898146602546530435076145214),(528,106115691282591),(529,140200686117036),(530,557140121105158536192708550806),(533,4353927054535982620742),(536,20771479603946580095619379956856193053),(538,140200551743647),(539,1031430429822074932),(542,563017029335392285),(543,2843688057486068204070639136467281864768782376),(544,1148557008301646014),(545,1144019320927789214),(548,314474552747524545036884975624),(549,2535603292889062637182083565887521),(554,999917329071923332),(556,8892312538760978399368),(557,5152328797761643523426853911519417),(559,4949435369220960920698839047266357),(561,8302034753247081898129),(562,8560302679977648242884),(563,77380144830927622167339181),(564,8560320698773867495464),(565,4686036006805437218917),(573,7859182271294428389428),(575,9002839860471584153652),(580,1085493418036633736),(581,1135037413527888044),(586,604184865318429929678664278057),(587,633902377621630835392587038910),(589,70126147105815334437290036),(591,72846340790326953545629736),(594,1148555908790018246),(595,31435871668053105524858887),(597,77380661398322226495414472),(598,9408852905718818807991),(603,9224471039422762213428),(608,8560329705973257527336),(609,604184865318429929679805145141),(610,9335178530960543686844),(611,8560329705974398378119),(613,5172583969359073119696191598248070),(616,109963377385526),(617,4686022491058282971183),(618,860287595594170409),(619,126458200227942),(620,1130506872912248884),(621,9335065932723656401095),(622,9445872500154033217681),(623,4503227303658292203797579224121447),(624,66498779337650835523969156),(627,40545774544665063296746855206834905124),(631,1035951073892573280),(632,224306412503116),(634,8892362092100639424552),(638,21103441779643301547947994440788197420),(639,37783433390990833404936269),(641,569517405693293012563434856598),(642,563009333559205917),(643,1135037413527748797),(648,123158725574710),(653,2854842513473898843519724286604945956590166180),(654,70126147029229946549542972),(655,8892344071655152689311),(657,1563334041482056781086432724122570487786334748661648883752),(658,69827377635407),(659,572025875844210733),(660,35667370430758769427996751),(663,495452590436827177),(664,633898146602609602275906805936),(666,631425893449107672498221351069),(667,77380587633854573407871029),(668,8523427206779434082451),(671,2854841154172281938007876078675436653315104928),(674,8523265061247782141992),(677,72845197092194933309243432),(680,1824010081726464031),(682,3579091739247328362513),(684,131954818285649),(687,8523265057397880832040),(691,7121294493397982355496),(692,8892371093253319286929),(697,532372554315810976548017905704),(698,631418941572175005576223408262),(703,9335083949321189236886),(704,77077913376038259464462529),(705,4361032538431605279573713259085874),(709,14757823148216879308818),(711,1026943873765417056),(712,8449622212786879537238),(713,77380661434358720297156814),(715,4611978786491718869024),(716,9335052418626105188551),(722,33854018585813373099032620),(723,77380661164109204261437480),(724,21103969164386584899639153138088656940),(726,120960574849172),(729,21104030026473698899040575318445711382),(730,1130537661654278292),(732,38387970114798789575049263),(733,8449568153646620778548),(734,563017030140862524),(739,37480722248666069948809260),(741,72846303851792363083071528),(749,64985297399527713069129790),(750,7859159749997756579892),(752,2854842513474000277851872620734457832185118893),(753,77078245304809156200603700),(754,932355636938809479),(755,70126220915305778919956615),(756,8523364137141049639047),(757,8302003219252859297939),(758,9445872510600132173981),(759,73751559374979630942552116),(760,77378373754336014173110312),(764,29319882571365127322697757),(768,132503634845736),(775,562985691240636436),(777,9408879915220948369448),(780,7858875980883390013481),(781,9335151509363181977757),(791,139103053660317),(792,2393537284609615510740887507550229),(793,8449478081103512387636),(797,4685765759488022167574),(798,1736904),(806,9445881510652762636460),(809,8322211924),(812,9224385467181551575197),(817,8892371100950303449128),(825,70126146975193350708174888),(826,4706091023448653364388929567383605),(827,495452590638030889),(829,572019281996062790),(830,77380661330763833568460990),(835,73752777026738178687090836),(836,680113366412730399),(837,527400239836867544817437417513),(839,126457259827241),(842,9445746397715535306912),(843,42374274409554657715039699424600588341),(845,9445881510652964102334),(851,309520677154868823049275588645),(852,64380760693736904388812860),(855,3837377684775725506565),(857,564565037826222866721197695017),(860,1062977070777794724),(862,71335183677961896652873934),(863,1071984270166614182),(869,292188910518474554870438731817),(870,549710361559440182909333717015),(871,21104030021522241047149958414679572511),(872,7932969250889076342836),(873,76776087835077566113988807),(874,532352604456918874331065786399),(876,7932955736791659372584),(880,5755947168028796092469),(882,4169256928722756739117),(883,76775645023141755612635282),(885,544758604907589913963547304068),(890,4612194980715517452305),(891,5111761501465298894218630996213956),(894,959379983817744517),(900,7858875987482875699241),(902,9408924965513020973233),(903,4612068860133600829469),(905,5172633486050039023532497707655209),(906,8781695141206379520040),(907,72846340749784110129520680),(908,527400239836867544817705869365),(909,122060220833990),(910,8486470663287214555303),(911,8486470664937689759878),(915,572019281996062765),(921,33853944789819433645621292),(922,77380661308229890432180276),(923,37480722248663321169739820),(925,1040457422299242536),(927,8892267502764569960488),(929,9408979022454189727959),(930,1736777),(931,9408807857626910064692),(932,73752776990707732131659828),(933,1013428127752904905),(934,604181237950603195849439879221),(935,2576175535806965506194185419735069),(941,4320673236011461069780877308756020),(942,4169432591651031146543),(947,4686036006804832821277),(948,1098998719897116820),(949,38085258954455229361668140),(952,5192893615455686147468369047617576),(955,8560329705973928763527),(959,4361173682033457003703250958745703),(960,569519521387264314457717989526),(962,4686036000755103023157),(965,532352604087808329931486060585),(967,8449437548705657290792),(972,5192928281708230571587023211667646),(973,1013431426824708302),(974,9408807857626910089256),(975,8560302679977648242821),(977,38388006918185803831509047),(979,9445746393866841890961),(981,3726494533608741871654),(982,8560329705973458960519),(983,819742003734683782),(984,37936842579973),(985,8302003219252859297927),(986,1405117108963969702188357307325834837925150764),(991,33853944789828779494457388),(992,45641635694902519617986591),(993,1040457421293019176),(994,574461306762619314506298589224),(995,69825297104947),(997,4686036009553746206767),(999,9445881507352818213009),(1006,2576175536109455283082613892792364),(1013,4612154448320548741165),(1014,1013428127350202518),(1021,8892235973168259457064),(1022,77380661380308927027732656),(1023,42540468476322859212093372939060543528),(1026,16980549684),(1028,16443547700),(1029,16443416628),(1030,9408924967160811806772),(1040,116558701961237),(1041,77380587593332083373277377),(1042,1085494518957334568),(1046,4612240023311276949550),(1048,77380144848942020676681768),(1054,4611978783192244264977),(1055,42540468436704240904005374886506061865),(1057,1139534415010627648),(1063,68726725247036),(1064,77380144848955216427032752),(1065,309519165776192822588979085341),(1066,36890437915568637709773684850060238879),(1067,8892375595753301155976),(1068,77077507516134644034158792),(1069,5192928283823850755916473766117553),(1070,8449577176790337634356),(1071,633902378396466153429483135184),(1072,9445881510652964077758),(1074,42540468473847281733939415269549449256),(1075,1153060608667254972),(1077,77077323026175909003010231),(1082,73751264200033611230380072),(1084,69826371108926),(1085,4685896368825085386774),(1086,77380144857960215316136109),(1087,314474553042879622397307617336),(1088,77380144799409572540940448),(1089,77380144799407923139190943),(1090,9445881507353623863456),(1098,42540468473845467976243591052923428904),(1104,5172633491494854295770191453479062),(1108,968374534258720808),(1110,309513120224685469469543284740),(1111,959372835784204340),(1112,25993934493262710520725508),(1113,218254266122244),(1114,9408807852127740657704),(1115,213858904293420),(1116,222652312633348),(1117,9335137992517187485902),(1118,9224412494277075681458),(1120,3318031),(1122,2656412220204165152772),(1123,9408852893621438283816),(1124,123708011151414),(1126,1148524020670799912),(1127,5192928275057367455544122800832564),(1129,3252519),(1131,216057927548972),(1132,27203930345656096844718084),(1133,217707194990636),(1134,20771479603947184743181294286099922988),(1135,222105241501740),(1136,224854020571180),(1139,68010194902618253036880031),(1140,1085494519158989007),(1141,314473947989642491072568983582),(1147,3252551),(1148,3318087),(1150,222657145061452),(1151,14647120165776485146642),(1152,217709342736460),(1154,4612235521360111820860),(1158,1753300),(1160,9445746393866707673247),(1163,192968183365676),(1164,4612235488371809861677),(1166,4685909879623765975069),(1170,33854018585804027250196524),(1171,134705074331846),(1172,42540468503563585627910612355464724636),(1173,31435797858561011640344617),(1179,574473396463276047658897547284),(1192,31435871654545605244936233),(1193,572017632325672991),(1196,1099002018432000147),(1207,131956697792617),(1211,5172611204040121640278458912006242),(1216,1153061708313092311),(1219,8449599695888791928980),(1220,38388006927186405009727526),(1223,77380587570808036982833302),(1226,314474552710721133830688047135),(1234,15034122324),(1236,9335137992516717682876),(1244,8302021238599640678559),(1248,9408884439712303276198),(1249,131956832010345),(1252,9445746396616157946057),(1253,76775645023141755612676297),(1254,4685900878472496381983),(1262,37783433390964441904250925),(1271,9445881507353758130336),(1275,5192928275054083547759193950183465),(1278,2398346976349900767263),(1279,2398346976349900759069),(1280,14228717665),(1281,122060220391571),(1282,828757449729155124),(1285,572025880072405054),(1286,572025878461472799),(1289,487805201781084197268556398644),(1291,572025878662799391),(1292,4686036006804967137335),(1296,4685968426419123314710),(1297,1144036915261579422),(1298,8302025743298779676831),(1300,4353710855362368151574),(1302,77078356133924276428005582),(1303,572025879938170940),(1306,9002970490153102188677),(1308,1044949476249731207),(1310,9445818456959444811977),(1311,9003096601389707141321),(1313,70125999554378543873982599),(1314,9408979012007419551796),(1315,1148538315798208669),(1316,508967237945262128),(1317,64987179143083960426365063),(1319,101709120978984),(1321,30240126828564),(1322,9335137992517186986129),(1324,1040457422434017446),(1325,8338387735762541396008),(1327,1040449725517078678),(1329,101709120962600),(1333,999917328266420359),(1334,572024229194113079),(1338,69827377872958),(1340,990909027083927604),(1342,1130473333377974334),(1343,3320765255823988736044),(1345,9002857885865813893172),(1346,959370087072161844),(1347,117107988676660),(1348,37783433377473433895870501),(1349,968384434159108228),(1351,9408884439714182652111),(1352,9445872513898734166068),(1355,1139531666433941652),(1356,9408852893621573304462),(1357,855785096552300691),(1358,959377234770149510),(1360,8560302678328783478967),(1361,1139527817807241364),(1362,1044947826982305928),(1365,9445872508949925167261),(1366,968389382095757447),(1367,959379434061930643),(1368,16107995241),(1369,3579091739247529680913),(1372,140200551833772),(1375,1153060607592603709),(1376,12214280245),(1377,76473450493253093336817872),(1378,118209782145156),(1379,4685936901221664596009),(1381,1031444175731146949),(1382,572019281996005438),(1384,567521729212481564),(1386,72846562326919316090921136),(1387,8449599697538193727694),(1389,9445746393866841956512),(1390,1026937826451808308),(1393,572025878662783005),(1394,9003029042996780089491),(1395,959379434061930644),(1397,995364245313847356),(1398,4685765759488022167590),(1399,9445818459157327061168),(1401,9003029041897000100018),(1403,1148541613930717359),(1404,33854018585810625662386222),(1406,4685765759487552258079),(1408,109960826789897),(1409,250081419315593285390900969476),(1410,623995533130310267332200071364),(1411,139100905914420),(1412,4612235521360111607837),(1413,4279914871868275204132),(1415,1139531116677685405),(1417,4353710855362368151590),(1420,571992890495377446),(1421,77078024029469556937703596),(1424,7121271975400315388054),(1425,69827377856604),(1426,1013428127954034847),(1427,314474552415622775944287592494),(1428,8892344059559383851165),(1429,9445602264932790042685),(1430,8855464076159572877366),(1431,633898146676441616215547707565),(1434,140204578291884),(1436,9408979012007419896009),(1437,4686036006802416959543),(1438,9445602261634255151261),(1440,9445602263833815408807),(1441,633901471333153050184327233708),(1442,549700692219197856098387468438),(1443,4538430497678596292630),(1444,633902378175100719845426782409),(1445,563017031415865413),(1446,7010591510958058078358),(1447,9335065928324669931654),(1448,9002857885867558862900),(1451,38387748699819012279222310),(1453,37782510824072227024248852),(1455,4685981958111477817375),(1456,9002857885867223064628),(1457,15435898921),(1458,1148550411634647175),(1459,9002839868169843277876),(1463,120960574455877),(1464,4611938249146934599721),(1465,3210026233591257939999),(1466,1130521714037350462),(1471,7342632904285098229892),(1473,563017031214735452),(1476,37782658519624205864443945),(1477,4612100382582213353492),(1478,2250741493063529701382),(1479,1148550411231813822),(1480,9224471039422963835027),(1481,959367336615452819),(1482,5313171235723928666141),(1483,1148548761762881695),(1484,66196547783641049131622548),(1486,122060220833942),(1487,8560320691626237272116),(1488,563017031214342189),(1489,113260906021007),(1491,8560226109437798293637),(1492,1098996520874180756),(1495,572025877991792671),(1496,1134992872366907445),(1497,9445818464106941358256),(1499,68726724976693),(1501,138003005079700),(1503,572024230469492830),(1506,1144019871287582878),(1508,117658348609669),(1509,68010010358585532997468212),(1510,123709756727431),(1511,1035927981531652233),(1512,1040455223410835663),(1513,1040455223679312073),(1514,9298167940976811319452),(1515,1638485),(1516,118210788761747),(1517,118210789040275),(1518,68010194790013415992754316),(1519,9408965501208202059959),(1521,106115557081245),(1523,4612122898381125427220),(1524,572025877857476637),(1527,69219305207690767401296032),(1529,55616048501530842670792756),(1530,999917328065093779),(1531,8302025743298309906577),(1532,38387490413869084560539692),(1533,1031442526463230085),(1534,70126220946838673094656133),(1535,572025877991710751),(1536,4353854987593880854550),(1537,9408924951217289035828),(1539,1753185),(1540,9445746392767196111008),(1542,8449599694789078466612),(1543,15053106167432971141196),(1544,122060220711091),(1547,855785096552194183),(1548,563017031214735420),(1549,4612194982366663966756),(1550,9408924972110761762992),(1551,117111142457365),(1554,1013428127953821748),(1556,1835222),(1557,69827377725500),(1559,1044962122310688903),(1562,1736791),(1563,69827377741886),(1566,4686035998006323879967),(1567,1638487),(1568,1753173),(1569,572025879736934494),(1570,117661972742198),(1572,1022420481855488052),(1574,77380144857962415681773744),(1575,109963377287222),(1576,117108525670452),(1577,77078282130749906077515828),(1580,68726725238869),(1581,1139543211977195725),(1582,35667370430758768689618982),(1583,67103315912816914783772817),(1589,77379554359468630516023453),(1590,828762948495392820),(1591,76473819184913245789143092),(1592,572022030372134943),(1595,1148541614467727510),(1596,455617248347862551842549194846),(1597,4685981960860659482665),(1598,1148555358832672879),(1599,9335137994714801250492),(1600,4686036008453496381469),(1601,66497856797758229383905413),(1602,56631627399206),(1605,1148550411634352305),(1606,963857191810539654),(1607,8892371098750475092104),(1611,486444288650321940),(1612,9408852905718483189919),(1614,1135011021691519029),(1615,64382863906313925882445969),(1618,1026935627428962436),(1619,8892371098750474584199),(1620,9297978754048064987190),(1621,9445881516150320775340),(1622,77380661294680600052424726),(1623,131954817966121),(1624,77380661380308377741394079),(1625,1159778962943551258738346680586494669800939526),(1626,4685981958661636489263),(1627,4611978786491785977904),(1628,9445881516149850865823),(1630,4685896363877215756310),(1631,2352908083755225051477265568923654),(1635,292763116058705949),(1636,37783101282014371540017193),(1637,3210026233591258038303),(1638,1139543212379906212),(1640,19275509809857718602521618117485019142),(1641,1085491219885859022),(1643,32946770778245046251143196),(1644,32989040254996),(1646,4685765761687112384543),(1649,4169256928722756567057),(1650,292766964819157021),(1653,131956832239721),(1654,16913301621),(1656,1148550411231920335),(1657,7379517371482253041727),(1658,1148557009174143191),(1659,4612194985665198825513),(1661,1148541614467227795),(1662,1139527817807241268),(1663,66497856775238581174181940),(1664,8302034745000006516893),(1666,1076430138118160446),(1668,968361341596360756),(1671,105007051874326),(1672,869299193969295412),(1675,9335151512112028197038),(1677,572022030372397118),(1678,77076954032733892203765910),(1679,140204712665140),(1680,4169256927623245013024),(1681,69827377856572),(1682,4624934147632914851794180778467380),(1683,968380035038961716),(1684,7932969247590541836447),(1685,7859141735599918260276),(1687,1787975784867209222),(1690,572017632325591071),(1691,35061062630344910472355885),(1696,990909030103818292),(1698,571987942693019695),(1701,572022030170808351),(1702,486445941139210276),(1703,563012082741321796),(1704,572025879736918076),(1706,544758000333995134207485255828),(1708,37783285817029995511898167),(1709,563013731270230075),(1710,563013731270221853),(1712,572024230804594735),(1713,122060220588179),(1714,5192893616968061177324143782051902),(1715,1837538473331490847),(1717,1040453574143418569),(1718,968391031362986036),(1720,1148557009375387855),(1722,1148557009375445182),(1724,9408852904619977990301),(1729,4685981960860659916841),(1730,21103725755664602350500046195415957548),(1733,59380540940356),(1734,990909030103826484),(1735,4280113054993441464356),(1736,1035942826683719814),(1740,4353900032388327727111),(1742,3726535066004918345748),(1743,4686035980413735206944),(1744,1153060607525888052),(1746,631425591586592153365460287678),(1747,1040449725718405270),(1748,60480052568102),(1749,572025878662856735),(1750,6612357717889013334045957464637512),(1752,122060220710935),(1753,7932955736241568268447),(1755,118203875909655),(1756,4611978783192714051613),(1757,1067478469435760772),(1758,633902378027427679816402960585),(1759,623995532539951397781544075412),(1760,1148557009375469775),(1763,68725584339004),(1764,4685765759487485222944),(1765,1153060607123234868),(1769,1139527816062410804),(1770,4219251282054889266484086431613062),(1771,2576143346645639595222488381243436),(1773,968389382095954055),(1774,1148550411030372524),(1776,463926292258414633),(1777,9408924972109419585729),(1780,8560329699926614810760),(1781,106115287662644),(1783,1080982119209836585),(1785,9408924967160810750004),(1787,77380661366798129219485894),(1788,85767611654165),(1789,1824027674583752780),(1790,4685981958109330333737),(1791,70126220825214540153864254),(1792,81922609283100),(1795,981902929958609095),(1798,35062833733974060490694733),(1802,4611978783192512798752),(1803,968389382498754719),(1804,70126110207819738898301060),(1805,1044949476249747589),(1806,70126110207823587592184006),(1807,1148541614467752086),(1808,117111142899764),(1809,77380661420845722727334094),(1811,7674750867053080666247),(1812,680077632351952934),(1814,9445818460806795747517),(1815,999917328266616967),(1817,77078319244940828349309135),(1819,1148557009375371469),(1823,123710025162956),(1824,1139511871331786804),(1826,8560320698774203703348),(1829,563017030878896181),(1832,123709890928846),(1833,9003024534998502457540),(1835,4685765761687112572960),(1839,9408807852129016660127),(1840,76473782561672966145056988),(1841,1004372544281042975),(1842,9445872513900143747292),(1843,7084410015748688412725),(1844,1080989263283650620),(1847,8191322758108935544991),(1849,9445872508950931685428),(1850,702644564997996597),(1851,309519165813126850280407080981),(1855,77380661380308926490812592),(1856,4612194960922965811241),(1858,1040449725718257799),(1860,71939646596756617003720870),(1861,103912372674652),(1862,120960574447668),(1864,572025878461734974),(1865,118211795796118),(1867,1148557007496159389),(1868,1098999269787607236),(1869,77380661294714143680905388),(1871,126459138875433),(1873,990909030104334388),(1875,77380144848956865694474416),(1878,4280153591239049781284),(1879,9445881507353758081184),(1881,4612194980714980483113),(1882,1098999269653364869),(1883,106115288719412),(1885,9445881516150320775343),(1888,454896551404675113),(1889,4949472508331970144644142394802229),(1890,9408884439714182586569),(1891,9445881521099398504670),(1892,4611978782643293773853),(1893,4685981958661636407358),(1894,8302025743298712903840),(1895,4685765759487552249873),(1896,1148524020133584948),(1900,33249297426071185527218198),(1902,1031441426750709908),(1903,9335178530960543547549),(1906,8707908163812835532964),(1908,118211594543254),(1909,1098995421161300116),(1910,2398355983548215959569),(1911,572025878461554743),(1912,1031448024021835924),(1914,122060220809351),(1915,1080994217999245484),(1916,8191322758108935348359),(1917,9335137996365948010660),(1919,86321663098932),(1923,4645199220934945468666830402265138),(1924,1139528917520589001),(1927,138003609215111),(1928,1013428127148531847),(1929,572025879736918108),(1930,572025879736934462),(1931,1031445275377049801),(1934,4612194960923167006737),(1935,85771907293237),(1936,3726494533608875991045),(1937,1031441426146295955),(1938,8302025738900263403679),(1939,571992890830938160),(1942,1148557008301646037),(1943,4685981958111276490793),(1946,950360687451996212),(1947,8302034746649542385821),(1948,571992890495377430),(1949,1135039063399170237),(1950,4169459613797343305769),(1952,2213861519564357312532),(1955,1148550411634614491),(1957,8560329695528098078856),(1958,8228180212511533465736),(1961,1148536116775346377),(1963,824256599484973119),(1965,139102919499972),(1967,8892375602350102446216),(1970,1139534415078768836),(1971,1148557009039925461),(1975,5172640919135090053105432059650231),(1976,1013428127752880263),(1978,554003234286264358),(1981,7859249834636969386117),(1982,71637415128354257066598598),(1985,1144046262788145329),(1987,72241878047169870420320452),(1990,563013732343971891),(1993,5963320608758734235036160794886150),(1996,123709689569481),(1999,9408979020803647176917),(2002,563017029805056045),(2003,454893802491289620),(2005,35667111960142564081082390),(2006,4612100380382988746797),(2007,131957436235919),(2008,12027736547755672788998),(2010,9408924972110761763009),(2011,4611978786491785797661),(2013,623995533130310267332200112324),(2014,4279937392065435312148),(2015,1031442526463664276),(2018,1139543210634780829),(2019,1071983720276877513),(2020,4686022496006085025847),(2021,604184865318429938479321612437),(2023,1004372544080191591),(2026,4686036006805034360880),(2027,1139527814250283140),(2030,7268539641978946379877),(2034,9335137996365679403184),(2036,1139534415213011092),(2037,8892371100951109099721),(2039,1031445275242807317),(2041,8301940153461960220805),(2042,463926291520200745),(2045,1139527817807241237),(2046,1148557009174143198),(2047,5192923322691123707918055683563561),(2050,9224471041622993944754),(2054,563013731471810620),(2055,2398346976348961234961),(2056,8892344070555641061533),(2057,995364244911054908),(2059,391843957598109715),(2060,120960574595205),(2061,14362787959),(2063,9408965504507206557855),(2069,1040455223410417811),(2074,38386900045993434027507756),(2076,4685909879624235917343),(2077,628941248031114869486241693846),(2084,1736801),(2085,292187098568775816061720510486),(2087,17047535735),(2089,1153060608063275196),(2092,38387896309805347112812623),(2093,120410952949910),(2101,1148550411634647206),(2103,8523395679382683246727),(2105,463901001410486280),(2106,463904850171043881),(2110,37783101318059662709833774),(2111,28715419661567709145317420),(2113,36876591452319023966363667),(2114,81917643251765),(2116,4685765759487552249885),(2119,38387748627738325342937126),(2120,1139534415213011140),(2121,1139534415213011077),(2122,38387232159450402621153321),(2123,9408924968812025708745),(2125,1103486374659940518),(2127,37782252628212986168188974),(2129,67402300447969143364706342),(2130,31132238184038101944623126),(2132,34156250045217882449068076),(2133,4612194981816908029993),(2136,121510330744989),(2139,1783461190794838047),(2140,572024229798355023),(2142,572022031244599355),(2144,31434395851961616512131080),(2146,4169256928723025199145),(2151,544758000333995134207485255813),(2154,4612194960923569881133),(2159,309513120482948917892873568300),(2160,28714386571833191145136151),(2161,4611978786491584471057),(2163,4685981958661636603942),(2164,4353900032388126728239),(2167,563012082002665501),(2168,8449622212786611527828),(2172,123709756727446),(2173,69219231389185426411004063),(2175,563013732344012859),(2176,869283245211238428),(2177,1148541614467727495),(2178,3726535067654991224852),(2179,8892371098751414640836),(2182,1819484489450373164),(2183,9335137994716411928752),(2186,4353900032386247680047),(2188,7121271975400583823510),(2190,1783486479226732583),(2196,9445881521099398504638),(2197,9445881521098123124919),(2198,4058752127206894788649),(2199,38388006751547119590703133),(2200,86867257516055),(2201,9003096605238333579460),(2202,4169450606598088564777),(2203,1153061708313116795),(2206,106113677393950),(2207,7121298999747529670705),(2208,7010591510957521100935),(2209,69827377356839),(2214,1135037413527691436),(2216,783720903834050715),(2220,4169459613796068098093),(2221,1013398437381013534),(2222,1148557008704381135),(2226,2398355983548215975953),(2227,139103322218702),(2228,77380661434358720699834590),(2234,12214345785),(2235,77380144830927622167199917),(2239,105015642783903),(2240,1135030266232430748),(2241,9408884439714383716527),(2244,4612109407376003186714),(2246,15436906601),(2248,1144045712428351679),(2251,139101174472756),(2253,117107988004892),(2254,4686022498755535159343),(2257,9445818460256972906672),(2259,1000293939749577531904976420917),(2260,70126110248358183530209478),(2265,1139532216055480524),(2266,1013427027636887685),(2267,14610393298168948572204),(2270,8301958181607116439685),(2274,9335020892328396513439),(2275,968361341193601156),(2277,557140121105158536195325821085),(2279,8191322759758404116637),(2281,38387896309805347112812591),(2283,123709890871453),(2284,1040453574142976132),(2285,508966138500735024),(2287,1085493418036633764),(2289,1035897740867706950),(2290,1044962120431878255),(2298,85770296336469),(2299,140202431144086),(2302,4685981958111276572703),(2305,596757225156310956348273844374),(2307,8227819849765022523414),(2308,139103053717710),(2310,7342335626572550955106),(2311,77380550627777544346738844),(2312,139102516387987),(2313,1080995317645164711),(2314,1085494517682479270),(2316,31435797804511218035376133),(2318,1031448024424554697),(2326,1076430136439922719),(2327,936859236700815369),(2329,572019281995980887),(2333,270246217769000979),(2334,7342335626572550955046),(2338,16108011625),(2346,19647295310230786880356356),(2347,633901773896676373164203933905),(2348,4685765759487082487825),(2351,69827377872990),(2353,4685896367175817945126),(2354,68727664771132),(2356,562996686424023069),(2358,5192920853160968421677524556570796),(2360,77380587606848379209236637),(2361,77380144830928721678827695),(2364,1130507972356915350),(2365,572024230267854903),(2369,936859236565573641),(2373,1022421581367271574),(2375,680113367083835445),(2377,968375087236694163),(2379,8449599694788474675347),(2384,1040457422299799716),(2391,1153061708783010014),(2393,8523364153085176357047),(2394,116561655931021),(2397,77077323003648562936660102),(2398,563017030409134125),(2399,8560329705973458854023),(2400,631421964071223004235155488940),(2404,1148541614736023735),(2407,1148536116775149727),(2409,9408852909568586023105),(2411,562980193548083220),(2412,106115557081140),(2418,9445881515601102069975),(2420,117108525670534),(2422,532378599941145819115001364614),(2424,7674750865950549016711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753376 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc854920d09d5 0x24b43e487290af2 0x35748778dc7109e 0x182c1df8f1d087a) (w 0x252c1ee83cd1262 0x24c21e6c7f306de 0x213c1de83bf0486 0x316487f83330b3e)) (q (w 0x2514391869f1a9e 0x18f42918947079a 0xb844a5865d0fe6 0x90e0a584130f12) (w 0x90e1218811128d 0x24ea199c3d1067d 0x2dc17042438486 0x71a05bc14b0c7a))) (q (q (w 0x46a45bf91d70e2e 0x7d42bb813d1c66 0x8841be8d6303c2 0x24e4757830d116a) (w 0x25242bb8897147a 0x23c49843cd8cba 0x10fc65c83a7077e 0x23e44b894b03ea)) (q (w 0x24c465683bf24c9 0x1a7c4bb91d70212 0x252c04789451c66 0x15dc09e881506de) (w 0x197444b8a3d0bea 0x2dc1e68949128e 0x23e49d863d0296 0x189430a8dbd09f1)))) (q (q (q (w 0xf3632e8897147a 0x71c0f087170019 0x22d4110837d1ac6 0x23a21fc65d1152) (w 0x17344a084130486 0x47dc3d7833e811f 0xe3c31a8e2d179a 0x7d48ef8cb91956)) (q (w 0xf342bb81e91012 0x463432e8897147a 0x225c1e68eaf087e 0x23c36f814b248a) (w 0x310420980b70c7a 0x434128408f927e 0xf7435a40b786b2 0x252c9348930821b))) (q (q (w 0x25041588eaf0386 0x2b04209889b0b9a 0x6fa0a5c08f0c7a 0x159c12c41bf85de) (w 0xdfc1778077037e 0x12b425988948487 0x23c31e84131136 0x268a0a5cc410296)) (q (w 0x27b21acc811102a 0x1d5c46789f30856 0x33ac26c8457111a 0x1284094810d19f6) (w 0xd642fa85190a26 0x13e4348839118ee 0x1f7c3f08f0f112a 0x24a45a4920f1f32))))) (q (q (q (q (w 0xb8464c92e51d5e 0x104c44d88c70cba 0x52c1c087f30c7a 0x31aa086cc41011e) (w 0x52e0e1847505b2 0x22ca086c10d127d 0x29fc48083af2476 0x10ae391850485c3)) (q (w 0x3104011822d1d5d 0x1e2431e84cf0826 0x24fc047810d1132 0x15ec33581c8811f) (w 0x2ecc3dd8c4d09f2 0xfc43ba8ebb1686 0x226473f8c0325b2 0x4361eb83d9232e))) (q (q (w 0x1e7c2ca85e70019 0x2f4c25c82d1033e 0x46e08d8362845b 0x2f5c1f9822d1281) (w 0x23e20985cd011e 0x1f7c42f8a8f19a5 0x3d1c44b865d1d8e 0x26042c084f887e3)) (q (w 0x2f7a21fc76d1132 0x24f222bc6130fc6 0xcda23ac9490dfe 0x1aec7e585151e76) (w 0xf4c0f488090d6e 0x1f7c80f44ad8d42 0x2ecc21f44d9904a 0xbc444c876d07c6)))) (q (q (q (w 0x19744498592887f 0x224c40291688a0b 0x23c49f45198cba 0x37dc3008b2e811f) (w 0x1db43328b971962 0x148e44b8f4707c6 0x1cc0368d630019 0x49e404f8ba28a83)) (q (w 0x4944508d1d0332 0x1f842508712813f 0x331a2b3c5c50b92 0xab411445818342) (w 0x5760ae888f06c6 0xab67d581090acd 0x28b22c9c2ab0451 0x2f22cfc89313de))) (q (q (w 0x20c8eb84e50a7a 0x24b423185790a82 0x27c2488933201e 0xee40ce8931128a) (w 0xf7c93490ab0092 0x38bc34b800d1296 0x24e431e893b1ac6 0x23c209865d06ee)) (q (w 0x49a40e189308107 0x226c31e88c91d5e 0x104c1bb89470106 0xab44a34083811e) (w 0x1c040418815013f 0x104c32e808f06ee 0x20e2e689411292 0x1e4a05ec7070459)))))) (q (q (q (q (q (w 0x118e16690c5157e 0x24ec5ef818d189d 0x1d5c1fb8b3908c6 0x457467a844122ce) (w 0x20c1bb88931066 0x252c04787010826 0x18f405e894488c7 0x23c20980831d66)) (q (w 0x475c96940bd88c6 0x24ec5e981571f32 0x2f4934863d1262 0x1974041837708c6) (w 0x31044a4808f0826 0x3b641fb8c7c8107 0x99a05ec205068e 0x2a2c77c43ef87de))) (q (q (w 0x320c19f4463801a 0x14642cf453d81f2 0x129625084a48a83 0x197411980d7017a) (w 0x8147148566817b 0x159c08480bc81af 0x258205ec2330cba 0x35e2008fb701ae)) (q (w 0xe420f9c80903e5 0x19743f088392396 0x19748fb84248723 0x33dc0f98944884b) (w 0x3bfc44783a70eae 0x38bc0248ac508a6 0xb3449c830d005a 0x24ec0f9c65d0466)))) (q (q (q (w 0x226c1c8894b084a 0x20c29a8bd71d5e 0x193229ac413011e 0x55c27c459f8846) (w 0x14d45eb8d0117a6 0x36e229ac4130cba 0x24ec498802d059a 0x226c309c9391296)) (q (w 0x20c5eb8eaf0a82 0x14d4209808f0466 0x13e450285e28a6b 0x24ca145c28b1796) (w 0x429449d4541824a 0x25d22f1c233128e 0xe1c2f180bd0516 0xe44212889b0212))) (q (q (w 0x20c5eb8eaf1a02 0x1c0429a83430cba 0x2d1a05ec08f0826 0x8142b3843d0212) (w 0x251c498893b1296 0x2f5c75782b11136 0x20541a1865d017a 0x104c11987010a6a)) (q (w 0xc3c57940bd811e 0x940138f348517 0x144c272804b001a 0x3e6427c83870d26) (w 0x55c44d85c90b2a 0x3abc25c82d117a6 0x14d41a180bd17ae 0x104c32e8083011e))))) (q (q (q (q (w 0x67c3f0815c804b 0x5c205ec65d18ee 0x20ec19f874b23ae 0x7cc3eb87e11072) (w 0x8cc22983a7017a 0x2b44024830d059a 0x3bfc436867f029e 0x24e46b18e2f001a)) (q (w 0x9c19940bd8cba 0x13e444791bd0ef6 0x2f4c0ab89270fc2 0x3405e84b905a2) (w 0x38bc0248d631dfe 0x24b417b8939061a 0x6dc0e08ad11266 0x23c041886d029e))) (q (q (w 0x940ce865d0cfe 0xca013c41317ae 0x8cc04186131ede 0x9c5eb808f0826) (w 0x2512019c9391276 0x146406e894b0206 0x104c04189390066 0xce49d80271262)) (q (w 0xefc4a585190561 0x24c4019834308a6 0x20c49d82cd004e 0x67404784130466) (w 0x2d82013cbd7004a 0x1d1c74d87d707ae 0x24e46f5830d17be 0x27da019c89b0cba)))) (q (q (q (w 0x8cc4a38e23094a 0x1c1c14240bd8cba 0x12e4116859f2576 0x483c0198343017a) (w 0x23c38080831a3e 0x70c44d8bd70cba 0x104c0128027037a 0x3cf2012cc411292)) (q (w 0x9449f40278a56 0x20e0298592804b 0x1b14841882d0f25 0x8442df86c30952) (w 0x3002001c0030b12 0x3c44598325008e 0x40088cbe808f 0x234c00180468023))) (q (q (w 0xef40168d208007 0xb422840479d02 0x9c25840bd844a 0x1ed42a840279f62) (w 0x23ec01385bf0c96 0x814101820711be 0x2dcc3e687d303fe 0x9e1d681151996)) (q (w 0x1cca078ca3f09f1 0x40e426884b0c12 0x1f5c33e8a3f1289 0x13e4446876d0fbe) (w 0x225c32e888b1072 0xfdc0128413171e 0x2ae055893c822b 0x251c250869f0a5d))))))) (q (q (q (q (q (q (w 0x1d5c3b681150b86 0x1974445888d0fc2 0x94209808f112e 0x1c2c42d411587ee) (w 0x225c3b69129183a 0x45462041578aee 0xbac26781ae822b 0x23c4d389b70046)) (q (w 0x57601288970f12 0x1284297869f1289 0x19f42e18947147e 0x1f7c3f0883909f2) (w 0x222c3ab876d0fae 0x19dc4a34171911a 0x22343b68757011e 0x225c2e689410cba))) (q (q (w 0x20e4078419f804a 0x3a7c34787d70fbe 0x23c32e83f11116 0x1b7c0128b8f112e) (w 0x135c0ab89bc81e3 0x23c378870301e2 0x197465540f1804a 0x10a44db41af912e)) (q (w 0x2d9426a41c1934e 0xc0c5b841f3a0d6 0x370406988ba8407 0x3f2069c65d112e) (w 0x251a07ec65d112e 0x197444b888d0eda 0x225c757863c845b 0x8cc228819d004a)))) (q (q (q (w 0x250408a808f0826 0x1db40ae42858b9a 0x225c6ba81af111a 0x34c0e0865d004a) (w 0x2e3c0b8415d804a 0x250432e808f112e 0x5c620985cd004a 0x10b4175822f0309)) (q (w 0x225c49d84290846 0x8cc934808f004a 0x24ea0aec15d011e 0x5c40ae865d1be6) (w 0x94142815d9282 0x2f5a0b8c4130b9a 0x26d44f482eb15de 0x223407e876d033e))) (q (q (w 0x250441f865d035e 0x225c04788150b9a 0xd040704185804a 0x9432e80e18eda) (w 0x20fc0708946835f 0x4540b8808f102a 0x173414289410cba 0x3860128413112e)) (q (w 0x108c645842d0bc1 0x251c3b68f4701c2 0xd0c40a883f030a 0x225c142894102e2) (w 0x9404785cd0826 0x2d8c04740e1822a 0x7cc4ea411581c2 0x5c41a1811507e2))))) (q (q (q (q (w 0x1bec20985cd01e2 0x9404780e10dbe 0x3c61d88d5a81c3 0x2e2449585a30641) (w 0x252a08ac3b903aa 0x2504209802501a6 0x3d1c2f040d38b9a 0x5c613088970eda)) (q (w 0x25140c2c73d10a1 0xadc49c82210c7a 0x3840128413112e 0x2140398dd48383) (w 0x8cc1dc8b8883e7 0x28f42fa81c101a6 0x225c32e808f0c7a 0x7ca0e0c0250826))) (q (q (w 0x704186892d1cbe 0x9849078229001a 0x358c1e685771c5e 0xadc49c863d0442) (w 0x34c4208025112e 0x1974070808f0596 0x307431e41c18826 0x104c15b80250382)) (q (w 0x1f3c49641c181c2 0xf3406b81f39266 0x34c01288970c7a 0x70432e80e10596) (w 0x35e04784130466 0xe1c19c8b6103ed 0x1c84725884b074e 0x12fc27c85710f72)))) (q (q (q (w 0x209c59a82a90dba 0x223438287df0fc6 0x3d1c7638171255e 0x1fcc06b876d07e2) (w 0x34c0128897056e 0x1974070808f088a 0x34e0e083430826 0x1b7c37883f1128d)) (q (w 0x23c209802501a6 0x940ae80d39882 0x251206bc4130b9a 0x20fc0c283f7033e) (w 0x2f5c49d89471bba 0x38415b80d7102a 0x250432e808f112e 0x104c2e6802501a6))) (q (q (w 0x10a40b88ddc81af 0x225c32e876d111a 0x250407082b7035e 0x104c2e6802501a6) (w 0x26d40c28ddc82bb 0x35c3788e9f0d1e 0x34c4a0865d02ba 0xadc20985cd112e)) (q (w 0x96012808f01c2 0x24fa047c3791c29 0xe9c2624025804a 0x16ac072851519b2) (w 0x34e40186291dd6 0x19f42e281091a1d 0x170a06bc0250b1a 0x163478480c90b32)))))) (q (q (q (q (q (w 0x3403784e48193 0x38848588bd51516 0x121c2c68d6d1d46 0x2f9c49840e189f2) (w 0x35c48d98f9e82bb 0x3b244ae41719c6e 0x1f5c413845e830b 0x24e408c83f7111e)) (q (w 0x387c084858d0772 0xdd4012871b0a76 0x1c6c29d8ffd1296 0xdf443a419f804a) (w 0x23720d7cac5061a 0x7063fa8cd90226 0xb8c16c84232581 0x8be44d837a8443))) (q (q (w 0x4fc0948aaf09f1 0x214a130c0251ea6 0xa164a389310c0e 0x2a2c41c86a3096d) (w 0x202c6b680e110ba 0x3bd40cf84c881c3 0x67e012858d0b86 0x3b0c230845d07b5)) (q (w 0xa5c004871d166a 0x19f444389ef0f4e 0x226c2ba8af70956 0x14ec2e2819f1276) (w 0x16342e18ef50992 0x67e1ce8943004a 0x1f5c4138aeb1d69 0x252c02483b9111e)))) (q (q (q (w 0xa5e01287f50b1a 0x2b142ba82a99276 0x250c7fe819f1ac6 0x132429d85c5073a) (w 0x942c685c31dea 0x24cc24c91c6833f 0x24c41df8ce51cd2 0x24ec23c894b1272)) (q (w 0xe0411742b1984a 0x16c417d8ffd0562 0x67c4058a87035e 0x3bd42e284c90a76) (w 0x67e012858d0b86 0x3bd42e291cf04c1 0x6be0cf80250b1a 0x6bc4a582851271))) (q (q (w 0x33c4a180c91292 0x2eea0d7c025033e 0xac7118b8b01ca 0x96a117c0251156) (w 0x98603a83dd03d6 0x984142c42b1289 0x181c117837f0442 0x1bf42478931078a)) (q (w 0x6bc56289491296 0x3247a9858d0b8a 0x940cf80cf1286 0x33c7a980c901c2) (w 0x163477a85c3033e 0x35ac17d40e1804a 0x17120cfc02501c2 0x942c681190212))))) (q (q (q (q (w 0x130c4c341af87ee 0x22f2110c3d31596 0x88441c85f301be 0x1a8401288070b1a) (w 0x886401850481bf 0xee406f87191289 0x252c4a4893b1ca2 0x3842c68bd10442)) (q (w 0x37e49c8025033e 0x1874729850d0d21 0x226c44588610fae 0x24e408c83f701be) (w 0x424070858d17a2 0x37e012819f1c3e 0x1cec27c85390019 0x2f4406f896f0b22))) (q (q (w 0x16342db819f2206 0x37e01280e11ad6 0x16b40b2c0e502c9 0xee43918e6908f2) (w 0x39444a5822f928a 0x884012873b1292 0x2f44562893b0056 0x16340cf8e1f08ae)) (q (w 0x37e01280df01c2 0x16348818bd10e91 0x38406f819f1016 0x6a42cb40df804a) (w 0x2a2c5578e0681c3 0x4fe7a986fd027e 0x25e44b18bb119c9 0x27f20cfc9a7136e)))) (q (q (q (w 0x253c1ba83b90176 0x25d20d4c95712aa 0x213417689a319ca 0xdd405d844f07ee) (w 0x88630383c50fea 0x39c7d68d5d0529 0xc0c1b58cd901d6 0x181c1108997136a)) (q (w 0x6a63fa81a9078a 0x267c4d8818512e1 0x223a0c2c19f0352 0x20e465c84350f42) (w 0x13b412b810f03c6 0xe0c545848f00ea 0x128409f8185023a 0x2e7477a85c30212))) (q (q (w 0x5c42c682fb027a 0x13420c2c02501be 0x35e06f889901ae 0xfdc5608a291271) (w 0x42470388391116 0x4f45ce91770b86 0x22646ee894301ae 0x16341ac818505e2)) (q (w 0xe7206bc02501be 0x250c01281859ad6 0x2b946df40d781ae 0x4fc6c68311033f) (w 0x170c3518a8b150e 0x163403c8d6d1dea 0x35c17d880b02e2 0x940c2802501be)))))))) (q (q (q (q (q (q (q (w 0x33cc07040d79286 0x1e48c640e192da 0x13bc06f839d004a 0x252a0d4c02501ae) (w 0x78e01280df02e2 0x35ac2eb80e11331 0x3860d481e3004a 0x6bc10b81471b49)) (q (w 0x26cc83586a111d2 0x3844cb89ab0df2 0x10fc06b86df02e2 0x940d48d6b01be) (w 0x6140d440e19286 0x99c331858f004a 0x35c07084d9172e 0x6a46b580df0eda))) (q (q (w 0x85c1f740e1804a 0x91483586a1065e 0x384012858d1016 0x37c06b81a91ad6) (w 0x1e8444540d7804a 0x340b88049052e 0x358c012858d1dea 0x51e44c85a681c3)) (q (w 0x252c0a380e11275 0x43c38681c91072 0x123c03a84ed0af6 0x170c6b1800d027e) (w 0xbec09e92cf1dea 0x9406f81710b1a 0x2a1c2f740e181ae 0x3fc43a410f9016)))) (q (q (q (w 0x22a4087811f001a 0x2034405830d06fa 0x37c01280d701c2 0xe9413b8ec281af) (w 0x188441d86010ffa 0x1dcc6788187110e 0x163442c84ab092e 0x225c0ad8e1f019e)) (q (w 0x43e1f183f081c3 0x3b0c0428071017d 0x10a430081f5038e 0x3842198ab90876) (w 0x125c255815b1c3e 0x440c6c88055112e 0x216467886210e36 0x1c6067858d021e))) (q (q (w 0x93c24e802f017d 0x2ea40e383a30ffa 0x20ec543860118a6 0x188403887ff030e) (w 0x13cc3b98cf1110e 0x12ac24b80551b22 0x56c08788590326 0x33c70f91030e36)) (q (w 0x163406f80d7112e 0x27c49c402f804a 0x3bd41158def00e3 0xddc012858d06b2) (w 0x250c0128185005e 0x94064894a810b 0x2fec359409f85f6 0xf143038b8b01ca))))) (q (q (q (q (w 0xddc92289491262 0x2e742e18ac5027e 0xbc2c6839d1ad6 0x250c04f8085004a) (w 0xddc1ac8070810b 0x35ac03c8e9f005e 0x94042802f073a 0x27e30c894480e3)) (q (w 0xe9c5c540bf9276 0xc42fa88570a36 0x3ad411a8e0701ca 0x44ac3eb88391776) (w 0x2fc44c8ddd0852 0x358c006848f1296 0x3d4c03c8ef50b86 0xddc2c68071073a))) (q (q (w 0x940428171005e 0x16644a540319286 0x942c6839d0b86 0xc44351819e80e3) (w 0x217409f8a871b1a 0x35b477a85c31516 0xe74405858d1ad6 0x9401880711082)) (q (w 0x11044a540319286 0x42449c811907ee 0x1c601280311c3e 0x24447758cfb0251) (w 0x222c34d84f90fae 0x21644d849702ce 0x183c7288fef1289 0x251c49d8bd10c32)))) (q (q (q (w 0x94018802f0b1a 0xab408c83f7010a 0x8cc0388939102a 0x4242c69103019e) (w 0x1c0c01280311c3e 0x314c3894071805e 0x24e46128387128e 0x13e4250823317a2)) (q (w 0x202c2d786111dd6 0x163438d9103150e 0xbc018870300e2 0x27dc4a34085804a) (w 0x2f4449c80851136 0x16bc775861109f2 0x1c0c038880b150e 0x1634881802f0466))) (q (q (w 0x94018871b0942 0x9401880cf127a 0x201c759894480e3 0x39444358eb51276) (w 0x251c1168bd11292 0x440c70f811f001a 0x14ec15440858b1a 0x21436088590996)) (q (w 0x3cb438d80cf005e 0x440c70f811f001a 0x1c402480310b1a 0x184c4a44085804a) (w 0x2a1c77580fd0066 0x124042880b184a 0xd0c796802f0466 0xc42c6910300e2)))))) (q (q (q (q (q (w 0x94796894b004a 0x1974152402f8062 0x2a243564031805e 0x1aec0f28b1a8067) (w 0x460c40386a11596 0x1c601286df12de 0x2165628a9b0019 0x2fe85892e90b59)) (q (w 0x3264a58f091279 0x19b433384f9004a 0x24e206bc031005e 0xee407280df99b2) (w 0x24ec573824d1bb6 0x942c6862b127a 0xbc336866709f2 0x1aa44a240e18062))) (q (q (w 0xee45ad80e51dba 0x252449e893b1262 0x942c680d701c2 0x3ef2070c02b0062) (w 0x201c2888eeb01ca 0x25bc4e180710772 0x1fd427c80251356 0x2ac425c86f680e3)) (q (w 0x1c424380fda48a 0x38436f80d71082 0x13e432e80250b1a 0xc4017866d0cce) (w 0xd8c123835c80e3 0x3edc49c83f703e2 0x170409f89311d92 0x15b439f885709c6)))) (q (q (q (w 0x24f449d813d090e 0xac03880c91266 0x199c27c8671004a 0x1c6018802f0cda) (w 0x3c5c1ee8bd509d9 0x24c4070c075050a 0x1e7421480bf010a 0x210432e83651582)) (q (w 0x35c49e84871292 0x199c27c803100e2 0x2fe012802f0cda 0x151c4a381c10d05) (w 0x2a9427283c307e6 0x4ba449c806f19b2 0x2b9c09f86eb01ca 0x252431b862b02d2))) (q (q (w 0xc406b893d090e 0xbc336866709f2 0x251205fc0bf004a 0x336438c80e51dba) (w 0x10a40708084821f 0x43c52789390f3a 0x163405f8931078a 0x252442084450cba)) (q (w 0x1c406b893d090e 0x19b433384f90062 0x3f205fc025005e 0x24f424380bf0dbe) (w 0x19b433384f9004a 0x35c4208031005e 0x51c1e280de817f 0x16b40e4893101ca))))) (q (q (q (q (w 0x138c2458077027e 0x119c03c883110ae 0x24f409e84870ada 0x210405f889905e2) (w 0x1974012807101ae 0x19b433384f90ce2 0xf7a038c031005e 0x1c449e8f0906ee)) (q (w 0x19b433384f90062 0x27a05fc025005e 0xc449e80c900f2 0xbc336866709f2) (w 0x1c449d80bf004a 0x18ac072815c813f 0x1c244a28f171f7e 0x13e4064807106ee))) (q (q (w 0x24f4017866d0cce 0x2fe4a480250062 0x24c431581690dd5 0xb2414f8939078a) (w 0x378c03c8947128a 0x1c41bb87f5017e 0x24f424380c9013e 0x19b433384f90062)) (q (w 0x252205fc025005e 0x1bc438089471bc6 0x1c404f893d017e 0xbc336866709f2) (w 0x68c4b540718062 0x3a4a04fc0bb12ae 0x4fc55781690546 0x121c49689310ade)))) (q (q (q (w 0x24cc49e81a70346 0x13e4338802500e2 0xc4017866d0cce 0x2a2c5ea826480e3) (w 0x38847518c51150e 0x35b478484871dd6 0x1634038880b127a 0x199c27c865d004a)) (q (w 0xc6018802f0cda 0x143c270824d1ce9 0x13a427185e700ea 0x121c2c684b91b4e) (w 0x1974018894280e3 0x109c36c402f805e 0x2ee2ec84f88063 0x2c8205fd13f0f29))) (q (q (w 0xb8c16c81a70a82 0x5340df846d125a 0x24ec0ce8a4f1272 0xfdc43880be81af) (w 0x37e0f586b8817f 0x3861808f570f8d 0x100c365804324a9 0x57c40a83770fea)) (q (w 0x43e149892481fb 0x3c5c27c86a301a9 0x40438f8ee91e12 0x3562c68e751e3e) (w 0x2d32080c3d30d6d 0x19bc87d413fa2fe 0x100c94785da828f 0x22740b1815a82bb))))))) (q (q (q (q (q (q (w 0x28920afcfe91352 0x124406f41638aee 0x59e5e28e6681bf 0x316c1cc839b09f1) (w 0x1d342d74169913a 0x6161e18f4082e3 0xd843f192131111 0x3ebc446418786ba)) (q (w 0x3ad495980d4833f 0x200c2c68a970b56 0x69e0da85728347 0x2b5a098c13102fd) (w 0x19ca0bfc6550cb6 0x1b5c25f800d1f06 0x86c26084c72526 0x128c32841a98d42))) (q (q (w 0x7068fa893e835f 0x4fa0e4d0f911cd 0x69c09282e305b2 0x4544049413f86fe) (w 0xec41e188da8127 0x13dc2598458834f 0x78e37e8075091e 0x16345c98ddb25d9)) (q (w 0x1fa4041836283cb 0x1d4a02ac0551cde 0xf7413086b907f2 0x7c618d85828107) (w 0x201c0f5823504b5 0x5fc0b441f5874a 0x15e404a42178c3e 0x7ac01b84ed0d72)))) (q (q (q (w 0xde1ee80750922 0xe647f28e070541 0x136c8d44095913a 0x8ae25c8bfc8443) (w 0x1dfa02ac0550331 0x3ac002422d902e 0x11c2002c30301ce 0x42c459424d8842)) (q (w 0xb8c126410b8222 0x152088cb3d036a 0xa3c11d4055824a 0x49438f424d8402) (w 0x3ec5fd40318062 0x95e5fd800c849f 0x5fa130c1410019 0x102132c65b0f36))) (q (q (w 0x3f3c26f404180ee 0x96a142c759102e 0x24c2147c253179e 0x2362149c8211b3a) (w 0x1f5c2da4295803e 0x1a844038100852f 0xa867cc8d788203 0x1a8410d83d30dad)) (q (w 0x1e4442853e8547 0x212a154c8a30aee 0xab64148a2f19ae 0x32158c21b2405) (w 0x2f8a165d1b51726 0x44659e811105b2 0x4622168c89b1109 0x562175c645026e))))) (q (q (q (q (w 0x6c404141598ef2 0x20e1ee849103d6 0x1d4a0d5c1ab225d 0x6c612d86b705c6) (w 0xbb61918b8d064d 0xbde4a6912f1271 0x2a64332842f033d 0x3c520cfc1092262)) (q (w 0x1d6440e8c5d068a 0x3d6c2f284f885f7 0xcce2b184f88637 0xd1603a806f0019) (w 0xd6673287df1df5 0x252a1bdc30319a1 0x25121c8c933187a 0x13321d1c93d00f2))) (q (q (w 0x23f21e6c4e31472 0x237c30185f720b2 0x20a41d88f130e46 0xfbe136915887b7) (w 0xfc63af863f10e5 0xd5a1fcc1250abd 0xd8431b81fd247a 0x109c694812518f2)) (q (w 0x43048ce43578eb2 0x307c07842bd857a 0x26ba1b0c7f50226 0x5dc1c944198832) (w 0xec41828d4b081e 0x2b320bbc829101e 0x16e42a4854f11d6 0x204437f8cb50492)))) (q (q (q (w 0x109642189ce8727 0x49ec765882f035d 0x1b220d7c7590806 0xd6a213c6c7041a) (w 0x10644ed44298426 0x10ae44d88648833 0x10b63fa8f8d0649 0x1634849921105bd)) (q (w 0x10ce837800c885f 0x10d6464818d1295 0x18842c690cf23b1 0x2b142bf443b8cbe) (w 0x93c498443da126 0x48c08e83c5001a 0x1634403878108be 0x93e017894d1052))) (q (q (w 0x24cc21fce631de9 0x70c6aa843b25d2 0x4b5c66c8931074e 0x2f44728802f129a) (w 0x39a221dc4350b1a 0x11e440389451cee 0x10ec07285ad0b5e 0x2f447288949086a)) (q (w 0x127221dc4750b1a 0x424c2bf8b7501a6 0x18ec4a581091eca 0x10ec49d81cb0806) (w 0x25344a3858d0606 0x3ad404240d3805e 0x24ec527814d2136 0x252a21dc9390b1a)))))) (q (q (q (q (q (w 0x10244988785085e 0x3a14499843b00ce 0x34c49c821b164a 0x2f44728802f129a) (w 0x106a21dc58d128e 0x10ec0158ac10102 0x252415284cf128e 0x106e2e889410e8a)) (q (w 0xfdc391824f1289 0x6f421a8f15071a 0x574499893b0cbe 0x25343ac86c10daa) (w 0x2b142ed424f805e 0x252c49d90930812 0x2c9449986cf086a 0x19fc3fa824f1272))) (q (q (w 0x93e4a0802f129a 0x3ad407d85f50dc1 0x16343fa880717f6 0x3ee017894d1052) (w 0x3ec4a2869f03e1 0x253421a88290fea 0x5342818ac5005e 0x93c56083650056)) (q (w 0x133c23a894917ae 0x1d14152841b0d82 0x115207dc5d11282 0x3944403817f1d6a) (w 0x16343458bd1128a 0x24c20f8c3771292 0x252c49d842f00ce 0x2c9449981f1086a)))) (q (q (q (w 0xbc4a38939129a 0x1d144a0824f01a6 0x3ec1bb85d117ae 0x133c15284751292) (w 0x131c3f385e881a7 0xdfc24f82530496 0x3ee10d83e305e2 0x200c7618167069d)) (q (w 0x57c4d4861f2126 0x34c267889d087a 0x18020b3cb250b1a 0x329473087bd106e) (w 0x187c84982171b76 0x2504401889d2122 0xca20f8c6df099e 0x348a0cbc89d032e))) (q (q (w 0x3c210bc3c30e5e 0x3c63fa8bb719ae 0x29d2125c61f02d1 0x3c2127c765082e) (w 0xec46a5900d0c9e 0x70c0ad40f18fea 0x2e44d343299146 0x15632f80548173)) (q (w 0x10d419492d71261 0x3ec49c8745054a 0x34c4a389411276 0x734666894a869f) (w 0x29404989328837 0x24b40ce806b034a 0x18bc17382f308a2 0x1074129828d1a8a))))) (q (q (q (q (w 0x7f40e68931041e 0x252c02183a70752 0x2c645298383050e 0xc0c0e5840319b2) (w 0x34c4a383e30686 0xdd4017894d088a 0xc042a0836280d7 0x12419284090127)) (q (w 0x25343fa83b90f0a 0xa92143c375005e 0xa1c4a5874502ce 0x251c03589390436) (w 0x25041a78445005e 0x9cc20d894480d7 0xdd406991050642 0x251c1a7806b076a))) (q (q (w 0x1ae4a0802f129a 0x209435e86171a2d 0xf8c47486a10e72 0x10c17041679006) (w 0x2134284900d0c9e 0x3ac1cb8a0d082a 0x24c489e81f9078a 0x228c194815b1052)) (q (w 0x175c3a282a5086a 0x1ac017894d0fea 0x24ec07d8ac11272 0x7e606989471282) (w 0x59e44f81671045 0x9d449884790241 0x28040ec8b0b0782 0x227c0b38943128a)))) (q (q (q (w 0x1fd4293894b086a 0x24e4017894d099e 0x48606980fb1582 0x9140b385271295) (w 0x3ec49c81f90242 0x251c06984cf1276 0x3944a0802f129a 0x3fa4152412180d6)) (q (w 0x1ac072894102cf 0x29b4870863083f3 0xdd440784031e72 0x10740f784f884eb) (w 0xc7c13a89390436 0x1aac35882670f92 0x29443387210e82 0x11f43b883d524e2))) (q (q (w 0x65c44e8627128a 0x24fc50088211286 0x34c1f184cf03f2 0x25343fa806b128e) (w 0x7be0908941005e 0x497c2ce80cb0b15 0x1afc19187570d4e 0x86c3998db30602)) (q (w 0x24e4284825f1266 0x30ac1fb840907fa 0x1e140e58e4b05fe 0x7bc4a588290772) (w 0x34c4a383e30f12 0x253440787f500d6 0x4841ba8941005e 0x1fd469b8f2680d7))))))))) (q (q (q (q (q (q (q (q (w 0xac20e5c3b506ea 0x7be1f189330a82 0x1e1431b8a551295 0x9ac49683230f8e) (w 0x11344988943034a 0x1024033903919ba 0xed40e5893903de 0x34c3fa806b04d2)) (q (w 0x2504017894d128e 0x1d12035c12106ea 0x65c4a1416782ce 0x251c06981f91402) (w 0x7e6267806b048a 0x101c1fe87bf1c95 0x20a41dc8c2b0f0a 0x1be43c481f91296))) (q (q (w 0x2534090806b01a6 0x65a0fcc941005e 0x1e144a1894b03e2 0x24e40f784092072) (w 0x7e413483b50396 0x2534090806b048a 0x34c2678941005e 0xa92035c5d1128e)) (q (w 0x359a090c93b086a 0x14242538a0d07d2 0xe5c0738933109a 0x220c1e292d701d6) (w 0xa9419488a31262 0x34c3fa836b0e8a 0x20a449d806b0dde 0x2504017894d0242)))) (q (q (q (w 0x359c5fc925e832f 0x348c426872d0bfe 0x23841e288290fea 0x141c32d853083df) (w 0xe2c13341f189f2 0x13cc3c3887d03de 0x7d44a2824f03e2 0x24c4237800d193a)) (q (w 0x64c4518933023e 0xc4281858d0652 0x53436c8745054a 0x21040cb8939149e) (w 0x133c49d82f10242 0x253403586c101a6 0x352018c941005e 0x3fa40af861f2126))) (q (q (w 0x34c06ac2a51006 0x252c0afc06b0d82 0x6a0c9c9410e8a 0x183c585804304ea) (w 0x1fd42018f3906ce 0x6e1dc882906ea 0x375c53f86811b3d 0x65e41490b90bee)) (q (w 0x102403380f11329 0x14242cd8b251266 0x20a472583b91856 0x20441ba802f129a) (w 0x65c3a280f19286 0x392c284801b1272 0x1f2c41483b91856 0x1e2401883750326))))) (q (q (q (q (w 0x2534035881101a6 0x4462018c941005e 0x1faa0c9c11f062a 0xa428e41ef8d3e) (w 0x25141d281eb04b6 0x1b640c9800d03de 0x149c49c8a4f029a 0x24ec17881210786)) (q (w 0x253403586ef01a6 0xc41348941005e 0x1d140af89408053 0x19a456592b480d7) (w 0xfb45a286b90cde 0xd7449882130482 0x15040ce81531b66 0x102422983a51266))) (q (q (w 0x9bc07289450602 0x1244ee85f50e42 0x348c13982171232 0x1ac4a588291856) (w 0xdd41da81cb1272 0xc41348029088a 0x1fd44a0802f129a 0xa62e880d3099e)) (q (w 0x200489991670069 0x1a843828ccd0e72 0x3fa2018c89d11d2 0x175449f861f1ffe) (w 0x34c44e8031128a 0xa94014870306ee 0x1eaa035c94b006b 0xddc4078d612286)))) (q (q (q (w 0x5fc5ce415f9052 0xca44038e5102e2 0xe520c9c0d30b1a 0xddc06983290152) (w 0x64c4a241cb8052 0xff43df41938396 0x392c30c8c2b05fe 0x64c49d83b910fe)) (q (w 0x250c3a2858d17a2 0x251c03588290bae 0x253440780d30f12 0x1ae0148377005e) (w 0x34c4a580d50e89 0x3564a0806b0d82 0x1ccc182840f0269 0x2c044268509049a))) (q (q (w 0x44f40e283c5072e 0xca40e5815b1262 0x34c3c484cf1146 0xa438183770fea) (w 0xbc4a6882900d6 0x6c078893881a7 0x1d1415280d31276 0x253403580d50bae)) (q (w 0x2502035c941005e 0x24a01ac94b006a 0xc8c1fb840903fa 0xed449c844d046e) (w 0xbc4a68ac70586 0x1c0c1bb87f51282 0x484014806b039e 0x497a01ac035128e)))))) (q (q (q (q (q (w 0x359c45682110ec6 0x36cc39888d51266 0x212c02488b907d2 0xc0418381fd1f4a) (w 0xf0c03180651272 0x80c5b889891052 0x97401a81850892 0x2504017894d00d6)) (q (w 0xa438183770fea 0x10644e940298ba2 0x1c947068790806b 0x156c16940638fea) (w 0x235c3c8879311ca 0x4a5c00640658e6e 0x15e46f4406b8e76 0x13e2049c3f300ee))) (q (q (w 0x34e337866915ce 0x3564ec802f13f1 0x78c908826109f1 0x13e2078cb0f1e12) (w 0x35ac337866900e2 0x4865ed86e680e3 0x19d40fe86371bfd 0x1aa09ac4031632)) (q (w 0x320c2c6a1257e 0x3b1485841939722 0x6161f986a1030a 0xcca0e5ca470541) (w 0x19bc0cc41cf8ade 0x7ae7e389cb0a86 0x163451a8ddb1fad 0x8421241f19006)))) (q (q (q (w 0x7d61e580350b9a 0x1d94100824916ad 0x14a20fcc6f11022 0x49ec6c288790f92) (w 0x1d8c25742038806 0x23e42138f930423 0x90646b88d111be 0x72609281b70391)) (q (w 0x271c4f380cf13a1 0x3dd44394249805e 0x282100c7650402 0x1c2050c6951812) (w 0x34c8e7424d87e6 0x93e01289d081a7 0x303a12fc3dd1dc9 0x6f405042618c06))) (q (q (w 0x9ae3cf91d88143 0x13e2137d02b0dcd 0x3c9414b83190cb2 0x2662139c6210536) (w 0x2b5213ac9ab0046 0x27345df428785e2 0x1ba478a84ff1742 0xa3641487f50eb2)) (q (w 0x13e214dc1c305a1 0xa861e68657090e 0x3942139c1b704e5 0x4f403c90971c66) (w 0xb4e012894c8563 0x369a090c4b90241 0x3a7c4b989a1024a 0x5b405642e18df6))))) (q (q (q (q (w 0x18dc0ea815f1416 0x4940f28b9d12be 0x2d447e42e7901e 0x2b446f872d1a36) (w 0x7540af818902da 0x203c1738973016b 0x2682173c2e11052 0x20a440782e7016a)) (q (w 0xa641ed40b585c2 0x2e84380880f1992 0x2e9c24a42999052 0xb8695086a10e0e) (w 0xb9e5b887cd1741 0x24c2182c02506a1 0x24ec067893f0e1e 0xa449e851f0056))) (q (q (w 0x172470d91c6860f 0x3cdc0b186151c0e 0x197c7888307036e 0xc1e014893d0aee) (w 0xc663fa81c1145d 0x24cc204837510fd 0xa449e813d060e 0xc7e017894d1292)) (q (w 0x18242fd817717f1 0x1fac6158cdd14ea 0x24fc18f869f0dc6 0x24cc2048375019e) (w 0xa449e813d060e 0xc7e017894d1292 0x1dc1d984891c7d 0x438c4964321827a)))) (q (q (q (w 0x102418f89450642 0x4f418383191266 0xa449e80cf1292 0xf3a18fc02f129a) (w 0xc8e45181c315b6 0x253418c831f1276 0x25242bb80cf005e 0x24c218cc029127a)) (q (w 0xee41e2893b0646 0xa449e85770632 0x134c0cb43199292 0x1a7c61581ef0c06) (w 0x1e40388947231a 0xe442de893f0746 0x24f44a4813d06ea 0x253441488410052))) (q (q (w 0x65e18c8943005e 0xbc4a68ae31261 0x1f54065837a863f 0x463434f8cd9008a) (w 0xe8c03c8071128e 0x2b0418185d3127e 0xc7c0a7813f1272 0x252409e880f0fea)) (q (w 0x25344148029127a 0x24ec18c8943005e 0x285c49c40cb832e 0x250c017894d01f6) (w 0x24143ee40fb9266 0x348c61b872d081e 0x3ec4a3918d03de 0x24cc32088290fea))))))) (q (q (q (q (q (q (w 0xe8c017894d1286 0x2524014893d00f2 0x32c0cb893b0632 0x32e18c89432092) (w 0x1f742b685610175 0x1d5c390872d0f6e 0x23dc1308dad1092 0x1a7c0d388e12172)) (q (w 0x24e44a3918d0566 0x203c3fa813f00e2 0xbc4a68829027a 0x24c41d883c31282) (w 0xee449d82f1078a 0xa449e80790746 0x3d409880e28177 0x344968d990132))) (q (q (w 0x105c3fd82430482 0x30dc49c80d707ee 0x251c8c6869f141a 0x24ec09e880f01f6) (w 0x24f40f180790746 0x250c49986410052 0x2ec4a0802f129a 0xec41e183a71286)) (q (w 0x41241e289310772 0xc644a189490196 0x2a8449c40999282 0x20840b48fbd22ce) (w 0x33c3fa82810cbe 0x2ee014893d113a 0x24cc204802b0899 0x32e017894d1276)))) (q (q (q (w 0xf541cd80a509f1 0x35e44e83990c4e 0x24c41db80bb0195 0x24ec15b82db01ae) (w 0x24f409e8435012a 0x24e204ac94b0052 0xbc4a691c51cae 0x41241ba8029127a)) (q (w 0x253481c89330182 0x412205dc943005e 0x40e449980bb01e2 0xa449e802f129a) (w 0x26404a89431296 0x46da05dc9411292 0xa44459800503b2 0x3ac07380451616))) (q (q (w 0x251c8c6869f19b2 0x1fd41d1807900e2 0x2504017894d101e 0xc0c014893d027a) (w 0x250c498904902ea 0x2b0449c8949012a 0x252c05d893b0122 0xa44a0802f0132)) (q (w 0x10843a0845a800b 0x44427c84732346 0x3f141f08b0f036a 0x4f44a0802f000a) (w 0x227c1788029127a 0x2644a580bb1276 0x48240b840059292 0x24f44018da72346))))) (q (q (q (q (w 0x2c0a060c58d0052 0x8241058b0b18e2 0x336493180eb01ce 0x24fc1d180c1128e) (w 0xa43fa89310ba6 0x253420a8641101e 0x49cc27c40cb805e 0x200c31685ed1a2e)) (q (w 0x447206bcfc5113e 0x31c469a8d2f03b2 0x498c0218cd91616 0x31fc4a280d7127e) (w 0x190420a80cb07c2 0x24e456080051266 0x24ec1788091113e 0x253440787f50176))) (q (q (w 0xa449e813d005e 0x26404a89431296 0x3212002c9411292 0x9540fe8da90422) (w 0x23d445980c7068a 0xbb446b88db039a 0x1a7c0228f210522 0x1fd40388947231a)) (q (w 0x4f44a0802f129a 0x25141788029127a 0x2544a190490606 0x252463f83c1075e) (w 0x2b0449c83a7127a 0x24c41db893b0122 0xbc04c894b000a 0x236a021c0291282)))) (q (q (q (w 0x82408c8f210216 0x24fc060894724c6 0x24cc32084150ba6 0x2b044a283030086) (w 0x24444f8c7f1272 0xedc1e0893b05e2 0xa449e8931075e 0x250c4a5802f129a)) (q (w 0x25044a48099012a 0x14da021c005074e 0x13e441a861b0f52 0xd1454584eb0ac2) (w 0x32440181e32422 0x24f409e85d3127e 0x2544a1894b0052 0x35c82440bb874e))) (q (q (w 0x10c05d893b05e2 0x252c04a8943000a 0x24f44a4813d0132 0x2e52002c9410052) (w 0x15ac5128bf7033a 0x24f409287ed0c46 0x9bc55840438052 0x24ea04ac02f248a)) (q (w 0x49a44a584350086 0x24fc4108cd91272 0x24c4014893d019e 0x1c603892448087) (w 0x25040178ae31299 0x5045fa800c8133 0x48242478e070cde 0x163454b85b10c2e)))))) (q (q (q (q (q (w 0x1b7c03840bb9006 0x24e484280ba80e3 0x2644a580c9238a 0x24f402189432092) (w 0x24c400289410052 0xa4038893c8087 0x1c600287891282 0x266014824d1279)) (q (w 0x148485c920906a9 0x1a7c0318373090a 0x203c401859b1e42 0x1c8428540638eb2) (w 0x97c2a986050f62 0x251403281df002e 0x232c47888f500c6 0x1d6414888b711ae))) (q (q (w 0x294c0e68099128e 0x24e4072830300e2 0x24f406491c50176 0x2504017894d0052) (w 0x10d44a1894b000a 0x10d44a190491276 0xebc1db83c11276 0x24c402183a7078a)) (q (w 0x251c9228356802f 0xd940158ac107f2 0xbc4a6880f002e 0x5e00287891282) (w 0x24c40178be91299 0x24f44a080cf127e 0x19c49d40438052 0xbc4a68043086a)))) (q (q (q (w 0x250400b89331262 0xdc78989448087 0x53430586d9010a 0xd940158ac1086a) (w 0x33c49f81050086 0xbc4a68029127a 0xde49880051282 0x251c1ee86a102a9)) (q (w 0x1e243b3828d128a 0x1634014893d000a 0xdc4a185d3127e 0xbc4a680171266) (w 0x41a021c9411262 0x3ba427285c3039e 0x482403a848f1c0e 0x68c6ed80850c2e))) (q (q (w 0x143c4814d06fe 0x163449e891d1276 0x24fc02180c91296 0x24cc01b89430ba6) (w 0x24c4017894d002e 0x24e2021c0291282 0x24cc017894d0d12 0x251c92286d480c7)) (q (w 0x10c49c80631b4e 0xa449e85d3127e 0xdc4a180050f12 0xbc4a680171266) (w 0x4943f640179282 0x2f4c25c826a806f 0xaba021c65f07e6 0x32032c139023a))))) (q (q (q (q (w 0xf741d9806501be 0xe343908723128a 0x3c440ae893b086a 0xdc49c8789012a) (w 0x197c00b81b71a02 0x24f402189470eb2 0xbc4a680050052 0x2ab497440379282)) (q (w 0x4124032c58d01a6 0x24f44a0801700cf 0xde01b89430052 0x2f6c52f87c11271) (w 0x3e646f483450b2a 0x203c1f98bd30972 0xdc499802f129a 0x1c64a08029127a))) (q (q (w 0x83418b82bf1259 0x47f4765832b0c6e 0x24ec20490bd0dca 0x1b544a584350c4e) (w 0x251c9228759051a 0x203c014893d00e2 0x1e244a0802f129a 0xdc4998017000a)) (q (w 0x21e4527809680e3 0x1f9c36d875712a6 0x190449c8a5b0436 0xdc49980711286) (w 0xfcc360802f129a 0xa449e89410972 0x25e9168fc6812b 0x498c0fe91e51a69)))) (q (q (q (w 0xfcc25c8095082a 0x250c3208029127a 0x253401b893300e2 0x412204ac941005e) (w 0x105449c809983e2 0x251c1468acd1296 0x1c44a18641012a 0xbc4a68029127a)) (q (w 0x24cc00b80051282 0x1a7c0194071806e 0x2ac41898723128e 0x2040418829128a) (w 0xbc4a687f5086a 0x143c4808500ea 0x2504015814d0db2 0x24f403883651582))) (q (q (w 0x6a418940338052 0x252a041c02f07e6 0x253449e8c430132 0x20c4a38941005e) (w 0x1d401989430c82 0x2b040a686d9010a 0x24cc03883650056 0x143c48017006e)) (q (w 0x24f44a0802f129a 0xc5408d40058052 0x3d7c6538a9c802f 0x5a019c13d068a) (w 0x13e200bc21b0092 0x26e403b8f4b10ae 0xbdc0d5819d125a 0x24e42bb886d027a)))))))) (q (q (q (q (w 0x16dc4868033002e 0xfc4a58029127a 0x44f41544037800a 0x24c407a827280e3) (w 0x5d4038893b006e 0x2434019803f027a 0x24f44a180050b6e 0x7ec2e540378052)) (q (w 0x5ac496808700ee 0x3640ce81a50112 0xee42278e51191a 0x24ec90a83630812) (w 0x8c10d8049062a 0xdc4998bff1272 0x1e401980090016 0xa449e8943121a))) (q (q (w 0xfc4a587890b6e 0x2600285cf000a 0x22141798aaf038d 0x30740198e3309f2) (w 0x3d1c44b85231f6a 0x12005c079027a 0x9400589430b9e 0x1401f8009129a)) (q (w 0x367a004c029127a 0x17fc3ee811302a6 0x3940ed40378fea 0x24c416582730072) (w 0x392c499872d006e 0x2ebc1dc82ff145e 0x16dc48680231276 0x1fd43f58029127a)))) (w 0x194c414869f1026 0x378b9a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,89791720393042949759039072392077390977545281304116114900985067876692009336836),(2,5771796520),(4,1085494507547828264),(5,631425591254550760587840266280),(8,19275915458049791562120600571586355205),(10,11953868503918762827785),(11,8523220008206662082600),(13,4686035991959009943605),(16,16980287575),(17,1013416031312281672),(18,2089172),(19,772471299481065334761207312364742306040320812667657068575),(20,598069),(21,1572921),(22,100609676443681),(23,2089175),(24,626470506182461410584700559401),(25,72846304040970489225691176),(26,963838496421363776),(27,37388249376878850919929648983021387829),(30,5963285945831437142467741565132836),(32,8560302670631463428136),(33,8523409190180961378344),(34,31435871780643096209276935),(35,55312968442330207909945385),(36,12819292285),(39,118211795296391),(40,76473450434696947499671604),(42,4665511346844704976331919615844393),(44,9335137999664482885833),(45,936859236566360199),(48,19608384825225174022158476051040509981),(49,968373986047221813),(50,968391031363199133),(51,968384431474843745),(53,571997517270545394187935727656),(55,110510113611816),(56,41875570502411518250977704912851042334),(60,132506520821961),(61,60452748093337568881442856),(62,4888632711090813229307391123071159),(63,32643210955081356404826129),(64,139103321989303),(68,86871888109601),(70,38083487868852574695555102),(71,562985690569449504),(72,9372085506265330876488),(73,8523409190180961263656),(75,571997517086023869569354358815),(77,33248928387619565296934929),(78,44863027004546143139845368848773611526),(79,864778000343506977),(80,9445746392766927610015),(81,5192853998652575074272923622055969),(82,1139543211977056444),(84,85770296074293),(85,900779306015039573),(86,19345137664825822487609374),(88,8855085734207045771305),(90,1397796834828409969360359327422829615219956702453659058204),(91,472950223541218124266982146088),(92,117659959001142),(93,76472491149955874713493652),(94,453123837479569066497545732137),(95,32071438946926878123630532403470663743),(97,563017030543646797),(98,711638568502304823),(100,968391031631347784),(103,123709488275657),(106,131949851967574),(110,127008962437172),(112,6752256010987735072819),(118,1004420928229703839),(121,86321663205428),(123,117107988783156),(124,86321663090740),(126,38385793097221177853755396),(127,117107988668468),(128,8707903660213207859240),(129,20771662175346898744802793974504210476),(133,1787959290716413956),(134,5172611206155225509463818109321268),(135,33854018585804027250221100),(138,309516445619280193678865768489),(144,76775645023141755612635319),(150,117659959279767),(151,8892344059559383654452),(153,105015642398833),(154,574474001627490926632710365237),(158,132506789158952),(160,118211392823431),(161,8080642276071874658451),(162,5755947136689090527263),(163,8449613206687674048671),(164,314474553190503136026113531969),(165,77379554359468630515884072),(166,12953575607),(171,9408924972110761763006),(172,9408884439712907468966),(173,9445818456958974992544),(175,4686036000204541780009),(176,508963389520404559),(177,72846082657524706085961887),(178,5497692743296858128437),(179,139102650531913),(180,9335137992517187502295),(182,562982392772861988),(183,990909030104014900),(187,4686035977114797482015),(191,8449622218285445210325),(192,1013430876330254481),(193,990909028358987828),(194,631419243951194848026197991464),(195,5192928280498898779468340951179414),(196,527400239652400104080341901353),(197,9335137998564702265396),(198,139103321989175),(199,9445746396615620681873),(200,72846340749789057327202344),(201,75566866754952919736434820),(205,9003002016999761223814),(207,5192928280498898865038376628051991),(214,869298644212678696),(215,3902803291962709952613572388232215281109753886),(216,2810226050486519311394213959276384946062688296),(223,58337681405931762861875240),(224,116558702551133),(228,68010194889099756365406365),(229,9408852904619508228253),(231,119860794826897),(233,1040449725516734599),(240,95118829191208),(242,7933059328928937926813),(243,90718635196456),(244,125905154768936),(245,42207857216473472451621525712408928406),(246,95118829854772),(249,9445881507352817156112),(250,1139528361791193152),(251,1026915284114505769),(252,4686031497707311718441),(256,38387748672796864155082793),(257,172883050740097146011387756813144327307308),(259,1842040971433844782),(263,30829748429675369062522886),(265,100617059360808),(266,96218475716648),(267,572025878931218477),(268,100616522227752),(269,127005875298344),(270,127004801294376),(271,4353940564784772931625),(272,5132024102819174781986969403130057),(273,2398328961401165701149),(274,4612194960923569856553),(275,819750800901324841),(276,1035923583015108649),(277,8560329705424642711685),(278,532369834232599731897033883751),(279,4868342872033093989944779377934389),(280,4169428067157797052452),(281,15099961385),(282,1098996520873697413),(286,132505446195303),(287,97317987590184),(290,15302459497),(291,101716033871912),(292,968343195560345672),(293,9335137992517187461333),(295,14228111444),(296,6789194543930004275240),(297,8560118009300832780328),(299,8449577176786780962950),(300,8560118009300832550952),(301,8560118009300698333224),(306,8449622218285310992597),(312,8302003222551595204740),(313,8301994210401518330004),(314,8301935614672255844406),(315,100066162565253),(316,846777894210412596),(317,77077876451004021784944680),(318,8892362087702929145989),(319,1080932636958695492),(320,9445872500154502996125),(322,4361188537314260469662075543421031),(323,72846562326919316090921000),(324,574473397533615127272243822645),(325,9003029041897000099892),(326,4686036006804967039007),(327,574473698252265859756737200168),(328,38387232159433359519793199),(329,7822122104324419395625),(330,27203930345656096844718117),(331,138003474981012),(332,314474553079768624536882683945),(333,9408852904619508506781),(335,527400239504812618151795007529),(336,42373848454192669013187199460074701001),(337,1071983720276615208),(338,1835081),(342,2576175539735974437966575181463580),(344,631425591254523737340808601640),(345,4685941425715099918383),(346,4686036001857030864941),(349,1031427681042202664),(350,2576168112700828887825746038693896),(354,31435871654542306642804758),(355,508942495712010257),(356,4280108551391263760425),(359,131951059410985),(360,9408852904619508506784),(361,1736830),(364,106114751782952),(366,8523265057949247488175),(367,8523364151434700537988),(368,4949479940808019851902289795522601),(369,106114751766568),(370,572025879736918045),(371,4612194955975163486249),(372,106115355779217),(373,37782326473742124616769565),(375,106114751537192),(376,132504104607784),(378,4612194982366663901220),(380,8855234388183684874281),(381,2576175538829575279709226740949047),(382,1835095),(383,38388006990243397869436975),(386,14228111447),(387,72846340934459733337677877),(389,292172589687836830055383875588),(390,12282388532),(391,12550823988),(392,12013690932),(393,4685801179857093708947682840977448),(395,8302034753246343700625),(397,76472417322445533625852039),(400,596756318240729447622268559400),(406,21103888044655015485447982483543195679),(407,1085494519158644788),(408,103916265185332),(410,16174809145),(411,846777896022474804),(412,9002857885867223318580),(413,9002857885867223187508),(414,9002839868169239298100),(415,9002857882567748780084),(416,8892402627247810994377),(418,110510717607976),(419,279253966913847318),(425,5192923329040936266926642786893864),(426,626471412470813048267707555908),(428,77380587593332633129156772),(432,7859195749650670223413),(435,4686035980413466746909),(436,67103315660577396190797865),(438,269901155030468521481835331633),(445,2352967506086147290346875735130118),(446,101717106917416),(448,106115287646248),(450,38388006967750141697253431),(451,105565532897321),(452,105565531840553),(454,4686036006805437251688),(455,557138004968402315688916795444),(457,2576173062949459783934782376108062),(460,1153060607929049303),(461,9445818456959310553295),(462,1638497),(463,125907034955959),(464,1148524020133707828),(465,132505446154312),(466,132506789388328),(484,851268844621643832),(486,70126184003807081819349188),(488,103915527053364),(489,128108608659496),(491,106115557072948),(492,106115556941876),(494,128108474212392),(495,76171181937598936929083424),(497,132506789404712),(498,1139511322648936488),(499,139100905775156),(501,3726494533608876089364),(503,508967238012215341),(504,4686022498755535446095),(505,128108608430120),(506,1080992019110461481),(509,1751935993403244575),(511,274853519207739438184538759212),(518,571990141984759834),(521,1835093),(527,633898146602546530435076145214),(528,106115691282591),(529,140200686117036),(531,19608344260406572436115039132403990568),(532,7010591510958326538280),(533,5172608729973801017589340578422824),(534,4612172440176251281428),(536,20771479603946580095619379956856193053),(537,69823657405502941157277828),(538,15101075580),(539,1031430429822074932),(543,64987511044853053224575007),(545,1144019320927789214),(549,2535603292889062637182083565887521),(561,67103316034430047641288836),(562,8560302679977648242884),(564,8560320698773867495464),(565,4686036006805437218917),(570,16107765865),(573,7859182271294428389428),(575,9002839860471584153652),(581,1135037413527888044),(589,70126147105815334437290036),(598,5111761501162993575770337231405096),(621,9335065932723656401095),(622,9445872500154033217681),(627,40545774544665063296746855206834905124),(632,224306412503116),(634,8892362092100639424552),(638,21103441779643301547947994440788197420),(639,37783433390990833404936269),(655,8892344071655152689311),(658,69827377635407),(659,572025875844210733),(670,604181237028121879175312220212),(672,118209782145054),(674,8523265061247782141992),(677,72845197092194933309243432),(680,1824010081726464031),(682,3579091739247328362513),(684,131954818285649),(692,8892371093253319286929),(704,292763116058697757),(722,33854018585813373099032620),(724,21103969164386584899639153138088656940),(726,120960574849172),(729,21104030026473698899040575318445711382),(733,8449568153646620778548),(734,563017030140862524),(739,37480722248666069948809260),(749,64985297399527713069129790),(750,7859159749997756579892),(757,8302003219252859297939),(760,77378373754336014173110312),(764,29319882571365127322697757),(777,623979813995066249294767357993),(780,7858875980883390013481),(793,8449478081103512387636),(798,1736904),(809,8322211924),(829,572019281996062790),(835,73752777026738178687090836),(852,64380760693736904388812860),(855,3837377684775725506565),(860,1062977070777794724),(870,549710361559440182909333717015),(871,21104030021522241047149958414679572511),(872,7932969250889076342836),(873,76776087835077566113988807),(882,4169256928722756739117),(883,76775645023141755612635282),(890,4612194980715517452305),(900,7858875987482875699241),(906,8781695141206379520040),(908,527400239836867544817705869365),(911,8486470664937689759878),(915,572019281996062765),(922,77380661308229890432180276),(923,37480722248663321169739820),(925,1040457422299242536),(929,9408979022454189727959),(930,1736777),(933,1013428127752904905),(935,2576175535806965506194185419735069),(941,4320673236011461069780877308756020),(942,4169432591651031146543),(948,1098998719897116820),(949,38085258954455229361668140),(955,8560329705973928763527),(960,569519521387264314457717989526),(965,532352604087808329931486060585),(967,8449437548705657290792),(972,5192928281708230571587023211667646),(977,38388006918185803831509047),(982,8560329705973458960519),(985,8302003219252859297927),(993,1040457421293019176),(994,574461306762619314506298589224),(995,69825297104947),(1006,2576175536109455283082613892792364),(1021,8892235973168259457064),(1026,16980549684),(1028,16443547700),(1029,16443416628),(1042,1085494518957334568),(1054,4611978783192244264977),(1063,68726725247036),(1065,309519165776192822588979085341),(1066,36890437915568637709773684850060238879),(1067,8892375595753301155976),(1070,8449577176790337634356),(1085,4685896368825085386774),(1087,314474553042879622397307617336),(1088,77380144799409572540940448),(1089,77380144799407923139190943),(1090,9445881507353623863456),(1108,968374534258720808),(1111,959372835784204340),(1112,25993934493262710520725508),(1115,213858904293420),(1120,3318031),(1122,2656412220204165152772),(1126,1148524020670799912),(1129,3252519),(1131,216057927548972),(1132,27203930345656096844718084),(1133,217707194990636),(1135,222105241501740),(1136,224854020571180),(1139,68010194902618253036880031),(1140,1085494519158989007),(1150,222657145061452),(1151,14647120165776485146642),(1152,217709342736460),(1158,1753300),(1163,192968183365676),(1166,4685909879623765975069),(1170,33854018585804027250196524),(1179,574473396463276047658897547284),(1192,31435871654545605244936233),(1196,1099002018432000147),(1223,77380587570808036982833302),(1226,314474552710721133830688047135),(1234,15034122324),(1236,9335137992516717682876),(1244,8302021238599640678559),(1248,9408884439712303276198),(1249,131956832010345),(1252,9445746396616157946057),(1253,76775645023141755612676297),(1254,4685900878472496381983),(1262,37783433390964441904250925),(1279,2398346976349900759069),(1281,122060220391571),(1282,828757449729155124),(1286,572025878461472799),(1289,487805201781084197268556398644),(1291,572025878662799391),(1292,4686036006804967137335),(1296,4685968426419123314710),(1297,1144036915261579422),(1303,572025879938170940),(1308,1044949476249731207),(1310,9445818456959444811977),(1311,9003096601389707141321),(1313,70125999554378543873982599),(1314,9408979012007419551796),(1316,508967237945262128),(1317,64987179143083960426365063),(1319,101709120978984),(1321,30240126828564),(1324,1040457422434017446),(1327,1040449725517078678),(1329,101709120962600),(1333,999917328266420359),(1334,572024229194113079),(1338,69827377872958),(1340,990909027083927604),(1342,1130473333377974334),(1343,3320765255823988736044),(1345,9002857885865813893172),(1346,959370087072161844),(1347,117107988676660),(1349,968384434159108228),(1352,9445872513898734166068),(1360,8560302678328783478967),(1361,1139527817807241364),(1362,1044947826982305928),(1365,9445872508949925167261),(1366,968389382095757447),(1368,16107995241),(1369,3579091739247529680913),(1372,140200551833772),(1376,12214280245),(1377,76473450493253093336817872),(1378,118209782145156),(1379,4685936901221664596009),(1381,1031444175731146949),(1382,572019281996005438),(1390,1026937826451808308),(1393,572025878662783005),(1395,959379434061930644),(1398,4685765759488022167590),(1404,33854018585810625662386222),(1406,4685765759487552258079),(1410,623995533130310267332200071364),(1411,139100905914420),(1412,4612235521360111607837),(1413,4279914871868275204132),(1417,4353710855362368151590),(1425,69827377856604),(1426,1013428127954034847),(1427,314474552415622775944287592494),(1428,8892344059559383851165),(1429,9445602264932790042685),(1430,8855464076159572877366),(1437,4686036006802416959543),(1440,9445602263833815408807),(1441,633901471333153050184327233708),(1445,563017031415865413),(1447,9335065928324669931654),(1448,9002857885867558862900),(1455,4685981958111477817375),(1456,9002857885867223064628),(1459,9002839868169843277876),(1463,120960574455877),(1473,563017031214735452),(1479,1148550411231813822),(1480,9224471039422963835027),(1484,66196547783641049131622548),(1486,122060220833942),(1487,8560320691626237272116),(1488,563017031214342189),(1495,572025877991792671),(1503,572024230469492830),(1508,117658348609669),(1512,1040455223410835663),(1513,1040455223679312073),(1515,1638485),(1516,118210788761747),(1517,118210789040275),(1518,68010194790013415992754316),(1527,69219305207690767401296032),(1529,55616048501530842670792756),(1533,1031442526463230085),(1535,572025877991710751),(1539,1753185),(1542,8449599694789078466612),(1544,122060220711091),(1547,855785096552194183),(1548,563017031214735420),(1549,4612194982366663966756),(1554,1013428127953821748),(1556,1835222),(1557,69827377725500),(1559,1044962122310688903),(1562,1736791),(1563,69827377741886),(1567,1638487),(1568,1753173),(1569,572025879736934494),(1570,117661972742198),(1572,1022420481855488052),(1576,117108525670452),(1577,77078282130749906077515828),(1581,1139543211977195725),(1583,67103315912816914783772817),(1590,828762948495392820),(1591,76473819184913245789143092),(1597,4685981960860659482665),(1600,4686036008453496381469),(1606,963857191810539654),(1607,8892371098750475092104),(1611,486444288650321940),(1615,64382863906313925882445969),(1618,1026935627428962436),(1620,9297978754048064987190),(1623,131954817966121),(1625,1159778962943551258738346680586494669800939526),(1627,4611978786491785977904),(1630,4685896363877215756310),(1646,4685765761687112384543),(1649,4169256928722756567057),(1650,292766964819157021),(1654,16913301621),(1656,1148550411231920335),(1659,4612194985665198825513),(1662,1139527817807241268),(1663,66497856775238581174181940),(1664,8302034745000006516893),(1666,1076430138118160446),(1668,968361341596360756),(1672,869299193969295412),(1677,572022030372397118),(1680,4169256927623245013024),(1681,69827377856572),(1682,4624934147632914851794180778467380),(1683,968380035038961716),(1685,7859141735599918260276),(1696,990909030103818292),(1698,571987942693019695),(1702,486445941139210276),(1703,563012082741321796),(1704,572025879736918076),(1708,37783285817029995511898167),(1710,563013731270221853),(1712,572024230804594735),(1713,122060220588179),(1714,5192893616968061177324143782051902),(1715,1837538473331490847),(1717,1040453574143418569),(1718,968391031362986036),(1729,4685981960860659916841),(1733,59380540940356),(1735,4280113054993441464356),(1743,4686035980413735206944),(1744,1153060607525888052),(1747,1040449725718405270),(1748,60480052568102),(1749,572025878662856735),(1752,122060220710935),(1753,7932955736241568268447),(1755,118203875909655),(1757,1067478469435760772),(1759,623995532539951397781544075412),(1764,4685765759487485222944),(1765,1153060607123234868),(1769,1139527816062410804),(1773,968389382095954055),(1776,463926292258414633),(1781,106115287662644),(1788,85767611654165),(1789,1824027674583752780),(1790,4685981958109330333737),(1792,81922609283100),(1795,981902929958609095),(1803,968389382498754719),(1804,70126110207819738898301060),(1805,1044949476249747589),(1806,70126110207823587592184006),(1808,117111142899764),(1811,7674750867053080666247),(1817,77078319244940828349309135),(1824,1139511871331786804),(1826,8560320698774203703348),(1832,123709890928846),(1841,1004372544281042975),(1844,1080989263283650620),(1849,9445872508950931685428),(1860,71939646596756617003720870),(1861,103912372674652),(1862,120960574447668),(1864,572025878461734974),(1865,118211795796118),(1867,1148557007496159389),(1868,1098999269787607236),(1875,77380144848956865694474416),(1878,4280153591239049781284),(1883,106115288719412),(1888,454896551404675113),(1894,8302025743298712903840),(1895,4685765759487552249873),(1896,1148524020133584948),(1903,9335178530960543547549),(1910,2398355983548215959569),(1911,572025878461554743),(1912,1031448024021835924),(1914,122060220809351),(1915,1080994217999245484),(1919,86321663098932),(1923,4645199220934945468666830402265138),(1924,1139528917520589001),(1928,1013428127148531847),(1929,572025879736918108),(1930,572025879736934462),(1931,1031445275377049801),(1934,4612194960923167006737),(1935,85771907293237),(1937,1031441426146295955),(1943,4685981958111276490793),(1947,8302034746649542385821),(1949,1135039063399170237),(1950,4169459613797343305769),(1958,8228180212511533465736),(1965,139102919499972),(1970,1139534415078768836),(1971,1148557009039925461),(1976,1013428127752880263),(1978,554003234286264358),(1981,7859249834636969386117),(1982,71637415128354257066598598),(1987,72241878047169870420320452),(1996,123709689569481),(2003,454893802491289620),(2005,35667111960142564081082390),(2010,9408924972110761763009),(2011,4611978786491785797661),(2013,623995533130310267332200112324),(2015,1031442526463664276),(2019,1071983720276877513),(2020,4686022496006085025847),(2021,604184865318429938479321612437),(2026,4686036006805034360880),(2030,7268539641978946379877),(2036,1139534415213011092),(2037,8892371100951109099721),(2041,8301940153461960220805),(2042,463926291520200745),(2045,1139527817807241237),(2050,9224471041622993944754),(2056,8892344070555641061533),(2057,995364244911054908),(2059,391843957598109715),(2060,120960574595205),(2061,14362787959),(2074,38386900045993434027507756),(2077,628941248031114869486241693846),(2084,1736801),(2085,292187098568775816061720510486),(2087,17047535735),(2089,1153060608063275196),(2092,38387896309805347112812623),(2093,120410952949910),(2103,8523395679382683246727),(2105,463901001410486280),(2106,463904850171043881),(2110,37783101318059662709833774),(2111,28715419661567709145317420),(2113,36876591452319023966363667),(2116,4685765759487552249885),(2119,38387748627738325342937126),(2120,1139534415213011140),(2121,1139534415213011077),(2122,38387232159450402621153321),(2127,37782252628212986168188974),(2129,67402300447969143364706342),(2132,34156250045217882449068076),(2139,1783461190794838047),(2142,572022031244599355),(2146,4169256928723025199145),(2154,4612194960923569881133),(2159,309513120482948917892873568300),(2163,4685981958661636603942),(2164,4353900032388126728239),(2167,563012082002665501),(2168,8449622212786611527828),(2172,123709756727446),(2175,563013732344012859),(2176,869283245211238428),(2179,8892371098751414640836),(2182,1819484489450373164),(2183,9335137994716411928752),(2186,4353900032386247680047),(2198,4058752127206894788649),(2200,86867257516055),(2202,4169450606598088564777),(2203,1153061708313116795),(2206,106113677393950),(2208,7010591510957521100935),(2214,1135037413527691436),(2221,1013398437381013534),(2226,2398355983548215975953),(2227,139103322218702),(2234,12214345785),(2239,105015642783903),(2240,1135030266232430748),(2246,15436906601),(2248,1144045712428351679),(2251,139101174472756),(2253,117107988004892),(2259,1000293939749577531904976420917),(2260,70126110248358183530209478),(2266,1013427027636887685),(2274,9335020892328396513439),(2279,8191322759758404116637),(2281,38387896309805347112812591),(2283,123709890871453),(2284,1040453574142976132),(2285,508966138500735024),(2287,1085493418036633764),(2289,1035897740867706950),(2307,8227819849765022523414),(2308,139103053717710),(2314,1085494517682479270),(2316,31435797804511218035376133),(2318,1031448024424554697),(2327,936859236700815369),(2329,572019281995980887),(2338,16108011625),(2347,633901773896676373164203933905),(2348,4685765759487082487825),(2351,69827377872990),(2353,4685896367175817945126),(2358,5192920853160968421677524556570796),(2369,936859236565573641),(2373,1022421581367271574),(2377,968375087236694163),(2384,1040457422299799716),(2393,8523364153085176357047),(2398,563017030409134125),(2399,8560329705973458854023),(2404,1148541614736023735),(2412,106115557081140),(2420,117108525670534),(2424,7674750865950549016711)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753376 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ec1dc836706f5 0xc0c5ff804500e2 0x20a484180371272 0x173432980210f12) (w 0x243411e83a30d3e 0xa449e85b71286 0xa8201bc8130fea 0xdc4a682b11c66)) (q (w 0x24342bb802100f2 0x4f400285b71286 0x244a38029127a 0x64a004c0050b9e) (w 0x487440392bf0da6 0x1a8415187c30e76 0x293c744403787e6 0x348c1c683b90eae))) (q (q (w 0xdc4a28ab10e46 0x16dc486802110da 0x173432981330686 0xfcc0048949000a) (w 0xde10d8029127a 0x56472881850511 0x16dc486821b07e6 0x8bc014893d000a)) (q (w 0x10ac0ac893b1ca2 0xfcc10d8037129a 0x16dc48680091292 0x17343298029127a) (w 0x43a42134037800a 0x201c35a83610d3a 0x1c8c4a283dd091a 0x1d645d0838d0e42)))) (q (q (q (w 0x24344a48f151052 0x194c014893d0b6e 0x49144a383430b9a 0x144098009006e) (w 0x1c8c0b286a8807f 0x3c8c1a240458772 0x24dc7cc80e509da 0x1144a2848d243a)) (q (w 0x16dc48680091292 0x17343298029127a 0x3942164071800a 0x223203ac7230d52) (w 0x12341448f870d0a 0x24c41e28075128a 0x4b24168827b1f32 0x2434038893b1136))) (q (q (w 0x4cc014893d0b6e 0x49144a485cd0ca6 0x25340028009006e 0x9ec4984077807e) (w 0x11403a893b078a 0x253403b83dd128a 0x252401b9245007e 0x24f42db890d0012)) (q (w 0x142e686530052 0x28e40358288806f 0x201c5828f990c3a 0x84350848d243a) (w 0xfcc00285b7121a 0x4ba201fc029127a 0x24cc3ab82730e2a 0xb444a68bff071a))))) (q (q (q (q (w 0xf1449d89310386 0x2ac4391871900e2 0x25241f9803f128a 0x24f42db890d0012) (w 0x142e686530052 0x13f2035c0371272 0x48cc293829109fe 0x3c5441487591886)) (q (w 0x1fd418185cd0ca6 0x17d4144894480eb 0x24c41e288530e32 0x1c449d82d10386) (w 0xa449e85b7121a 0x1d44a685cd0ca6 0x24e40358947248a 0x244a48943006e))) (q (q (w 0xa6c4984071800a 0x1c6402283c51276 0x253403883dd128a 0x1ac4a3924500ea) (w 0x173432980371272 0xa449e8943121a 0x244a480050b6e 0x194a004c0050b9e)) (q (w 0xfc55840378b9a 0x2b040118789248a 0x116004802b0052 0x86c1a280db06b5) (w 0x24f401f83130a8a 0x8c3c4804906ca 0x2401580291582 0x3f7201fc005006e)))) (q (q (q (w 0x32340c3406b8fea 0x222c2d686611e3e 0x306442788270bea 0x1e2413d804906ca) (w 0x226c03582d1037a 0xac56080230e46 0x11401f89470012 0x1401b85b7121a)) (q (w 0x35444a68029127a 0x1fd418e86ac80d7 0xfc4a3869f008a 0xa456080230e46) (w 0x1401b80090056 0xa4560802300d6 0x1401b80090056 0x34494540459286))) (q (q (w 0x13cc1a28b051e46 0x201c7cc83cd09da 0x25141ee848d243a 0x8c3c4803f008a) (w 0xa449e8943121a 0xac1b288410b6e 0xdc0048ac10092 0x1600285cf000a)) (q (w 0x261bb86fb0229 0x14242fd864f06d9 0x30ac61b8cb702ee 0x24cc2048cdd1a46) (w 0x244a28711060e 0x24fc00283770772 0x2534014893d019e 0x49644964009805e)))))) (q (q (q (q (q (w 0xa4c14084dd1266 0x24f4067800506ee 0xfe017894d0052 0x11655082a70f0d) (w 0xc488787111586 0x252c44e803f128a 0x8c2bb893b0012 0x14014893d1292)) (q (w 0x168464b4009805e 0xc600287231e26 0x251c142828d1265 0x12401889450242) (w 0x1e24014893d1052 0xbc4a680050e02 0x24b431b8316807f 0x24cc2049165065a))) (q (q (w 0x75414986270392 0x141bb87f50e02 0x252c017894d101e 0x2401f84351276) (w 0xa449e80cf127e 0x1024372873680d7 0x3cf485e85410a02 0x1d640fc822d18f6)) (q (w 0x1ac4a28121128e 0x10d449d8389059a 0x243c48701007e 0x33c49f800506ee) (w 0x203c014893d1286 0x24ea004c02f129a 0x4d48d4851717ba 0x3946fc83a71c3a)))) (q (q (q (w 0x3b0425c870b220e 0x251416489471f4e 0x33c49f80050fea 0x24f42bb802f129a) (w 0x147c499403f8052 0x2b1c83a893b082a 0x24f401f8feb128e 0xbc4a680050052)) (q (w 0x3bc07e893a807f 0xc47d3843501d2 0x16543a54031800a 0x44b2035c9cb0dce) (w 0x1d647978fab1b6e 0x25140358071928e 0xfc4a487010062 0x24fc40780091272))) (q (q (w 0x24f401780cf129a 0x250c00283770052 0x4044054829e8013 0xe8c37d86191276) (w 0x250401b800506ee 0xa449e8009121a 0x123417040319286 0x251490e8f99100e)) (q (w 0x1401889490e12 0x244868941006e 0xfe4a18029127a 0x2b415e92832229) (w 0x20a41468f150292 0x3e6417387010fea 0x25142468361243a 0x204c01889490e12))))) (q (q (q (q (w 0x141bb8941006e 0xa449e8009121a 0x1de01f89471286 0x199410f901317dd) (w 0xb9c3fa8933011a 0x1c244a2848d06c2 0x1dc4a6803f128e 0x67449d83b9044a)) (q (w 0x204c1bb894907be 0x24340108005006e 0x2504014893d1286 0x1a2041c0310012) (w 0x188411d819b0072 0x4445f88c30006 0x10141fd90b70112 0x16040bc817d034a))) (q (q (w 0x8941dc808302ea 0x1fd449d83df059a 0x201c38080210b9a 0x250c4868709128a) (w 0x204c1738029127a 0x250401b80311292 0xe00283770012 0x42a42a684a90135)) (q (w 0x14242ff855120fa 0x251c3fa884d1096 0x714496913d007e 0xb440e18931078a) (w 0x237c0018077129a 0x1c244a2848d06c2 0x250c014893d121a 0xdc018894905ce)))) (q (q (q (w 0x141bb80091282 0x1a63fa8f068023 0x1f343e8821f0021 0x70c49883c500d2) (w 0x1dc4a6800305a2 0x1c244a2848d06ee 0xdc00280311292 0x2448689411026)) (q (w 0x251c014893d1286 0x72c0544003807e 0xc0c898894d00d2 0x251c0018fab00ea) (w 0x1c244a2848d007e 0xdc01889490e02 0x244a0890d1026 0xddc014893d1286))) (q (q (w 0x2acc16b4003800a 0x238c492803d0a4a 0x57c46b88d1116e 0x497c0ea816d042e) (w 0xddc37d80030c82 0x47c0704009800a 0x8e400683eb03fa 0x121400a800f003a)) (q (w 0x211c32080091fea 0x6246ed80b50e5a 0x166c2c68619053e 0xc5718029127a) (w 0x5b40af88e111e6 0x251437d821703aa 0xbc4a6800506ee 0x2600190490686))))))) (q (q (q (q (q (q (w 0x2b9c5cc8e1709f1 0x24cc0da90490b1a 0x285c07283a71276 0x24e45298b0b0036) (w 0x24f457189310012 0x25140ea80030052 0x253400283770fea 0xc9a004c941005e)) (q (w 0x24743e389311ff6 0x24ec49984090c82 0xddc3fa8091238a 0xbc4a68003000a) (w 0x3e2c68029127a 0x2a8c09a80611261 0x251c07284b90e16 0x3c49c82c914a6))) (q (q (w 0x2524014893d0b1a 0xddc3fa86fb03aa 0xbc4a6880f000a 0x2514004894b2092) (w 0x4122004c9410006 0xa449e800900f2 0xc2e780031292 0xa4090893c8013)) (q (w 0x3e004802f0f12 0x16f449d82e91655 0x317c49f91a704c6 0x24cc8e788fd0366) (w 0x18dc31c80b109fe 0x251c5df8759051a 0xa449e8049001e 0x19fc3c48841114a)))) (q (q (q (w 0xa644a2882907e2 0x1fd44078ae31262 0x14004870106ee 0x46017894d0006) (w 0x24e450b80671265 0x24f457189310022 0xbc4a680030052 0x19e411a8f4c8023)) (q (w 0x47145ed82df1eb6 0x163440192b31ad6 0xa449e90490972 0x252c01780030cfe) (w 0x73c271401b8022 0x128405890491eb6 0x3fd433d875908f2 0x251400d894707ea))) (q (q (w 0x1e240018029127a 0x24380802f129a 0x6e008894b000a 0x2f640e78f7b0019) (w 0x12347ad831b1c0e 0x2c48248f091f7e 0x1e2400789470eb2 0x24380802f129a)) (q (w 0x444a5801b000a 0xc014893d1282 0x369c05d8062801f 0x252c014893d1e12) (w 0x412400789410022 0x140018fa701ca 0x7aa008c00f1272 0x2c4c0dc812307ee))))) (q (q (q (q (w 0x7f449d80b1044e 0x4d449987570efa 0x25c7e38a591396 0x12e400889450e0e) (w 0x1e240018029127a 0x2504017894d101e 0x14004870106ee 0x24e4038800f1272)) (q (w 0xbc4a6880f001e 0x2438083771282 0xe00185cf000a 0x2ea002c65504c9) (w 0x327c27c40099e12 0x18dc1b4400f9732 0x6e201878a8023 0x7600183e71dbd))) (q (q (w 0x2b2c13380030515 0xcbc474882509ea 0xa600188090d42 0x12343838fbb0935) (w 0xc600186a11012 0x3201fc47f0019 0x3cec0d88a85185e 0x40439d84690a2a)) (q (w 0x2024030c6a107a6 0xc1c081e900c7 0x272c628918080cf 0xc0678fbf1e2e) (w 0x12ec03784e880d3 0xc246885d07ba 0x288408485da80e3 0x3dc203ac7590806)))) (q (q (q (w 0x59c7b28a870926 0x844a0858d054a 0x2a1c3c740778006 0x1e6001837d1152) (w 0xf9c67e87e90bb9 0x1f12041c00318a2 0xdf418681e907ba 0x24ca042c0030576)) (q (w 0x1b9c0a0894716be 0x25244a180f72412 0x33c7df8f1710ba 0x1a944a6893d0746) (w 0x21e001802f1296 0x123442e86a10f59 0x1c043788caf13e2 0x10ca044c0030dbe))) (q (q (w 0x2362c68499028e 0x24f449c8ddb10b9 0x21c048c0030b1a 0x21c03b894a810f) (w 0x18b414b801c80ef 0x8403b8940803b 0x1c41ce40779296 0x25607f8bfa810f)) (q (w 0x7a444e83a506b1 0x314400e40978006 0x3edc3a7401d8006 0x250c4a38c251262) (w 0xc4a080770052 0x24c41df8b3a8133 0x2644a18949184a 0x250449d8403010e)))))) (q (q (q (q (q (w 0x1ea043c00300ee 0x94c147825b038a 0xbc4451815b173e 0x1c40f48029074a) (w 0x95a014c0030702 0x1e04091811d150e 0xfdc499913d0cbe 0x19c4a38f150d9e)) (q (w 0x250c014894908ea 0x1c43f78087073a 0x1dc420859b1282 0xe8a014c0030686) (w 0x30fa033c6a50ba2 0x252478a89472542 0x1dc49d840300ce 0x1ee001802903d2))) (q (q (w 0xf7490e8f990935 0x251a043c003091a 0x11d41c2875900c2 0x250c0338949010e) (w 0xa403d83810b9e 0x1dc420880903d2 0x7342ee40298006 0x7fc57682370602)) (q (w 0xe9c1d6810f124a 0x29d484a887f13ba 0xc3f784031052 0x1ee1df887e80c3) (w 0x250c612893106d2 0xe8c61b86370bae 0x100c03b86a50f12 0x250a04cc0031282)))) (q (q (q (w 0x24c446f8c251bf6 0x24f41df83ad0896 0x1a44ee90c508a2 0x30dc53a89470ec2) (w 0x252404482cd1f92 0x21b442089410132 0x100c03b87ef1052 0x466c03040998006)) (q (w 0x30dc43f8649077e 0x1e241d18703212a 0x26420180770d4a 0x112c49e409b8006) (w 0xc48628451164e 0x30dc53a89470ec2 0x252438082cd1f92 0x1fbc20180990136))) (q (q (w 0x1dc41488411276 0xa941d140998052 0x3944606409b8d4a 0x21544a388e91dea) (w 0x220c4998a0d0c6e 0xe8c381809b1146 0x163403b881b0d4a 0xd3204dc0031282)) (q (w 0x18dc25087d11b62 0x1d64797912d0d92 0x4a2054c81b040a 0x3a345ce8ef5011a) (w 0x2f447288e9902fe 0x251c034839d1286 0x26c4a480890152 0x210440489410b1a))))) (q (q (q (q (w 0xc436834300ee 0xe12033c06700d3 0x30fa044c7010eb2 0x252404489470062) (w 0xa404c806900ce 0xfa014c0771082 0xc44138403f950e 0x202419e8bfb1de2)) (q (w 0x3bd2033c0030b1a 0x250c0338a87000a 0x7a42c68071073a 0x13401f40058006) (w 0xbc45cf825304b6 0xc0f48809074a 0x1dc4208062807f 0x136001803f03d2))) (q (q (w 0x250c04382fb1279 0x1344a392450b9e 0x144a0803f1292 0xa41b283710056) (w 0x9c862400580ee 0x30a2013c40121aa 0xa6002894d005e 0xfe2e880871279)) (q (w 0x253401789410052 0x45c462404d800a 0x24c4250883d058a 0x17c00981cb09ca) (w 0x9c11890731266 0x405c49e87ef059a 0xbc4a08205102a 0x48bc839405f929a)))) (q (q (q (w 0x71416282cf0942 0x24ec44d82d1033e 0x49147cc820500be 0xc490e8949128e) (w 0x1a9449e83a3091a 0xbc4a080771082 0x7fc8864031929a 0x2382031c3470696)) (q (w 0x23f4031840b0822 0x17fc175406389e2 0x174401840678b0e 0xbc4a0804d0052) (w 0x301a014c005129a 0xfc4a14031805e 0xdc401789410062 0x160028029129a))) (q (q (w 0xa618880f70679 0xc6001838108f5 0xa201fc0030129 0x16a477740298006) (w 0x1364148dc91b3e 0x1a65ce90f904c9 0x1c6001889b0e69 0x21203cc0791271)) (q (w 0x1e3c49e8a870432 0x1744001893906fa 0x250203cc0791282 0x2b1403440858122) (w 0x214152803f1272 0x44d201fc0051282 0x1449c4069a0fa 0xc62890f0810b)))))))) (q (q (q (q (q (q (q (w 0x305c9788632810f 0x37ac2dd800d00b6 0x38847cc80870c26 0x124246921d1292) (w 0x173c4a1893d0746 0x1dc42086a50ba2 0x214001830d00f2 0xbf202dc03f000a)) (q (w 0x1e401f805b0466 0x18840b74005800a 0x4461b403f8006 0x428c1b440118806) (w 0xd2202dc403040a 0x1de3e68f7510de 0x3203cc0052091 0xc1ec8a8304f2))) (q (q (w 0x2140378fca810b 0xe0419b8c4904b6 0x1440483d905e2 0x21600183a503d2) (w 0x29ac043c14101d9 0x202451f8e45001a 0x1cc00640898006 0x1449f406d80da)) (q (w 0x459c2b2835280e7 0x1e44a1889d012e 0xc0f6408d8006 0x25600183388123) (w 0x281204bc0030679 0xc19d40998006 0x2a60018eb68137 0xcfa056c00307ad)))) (q (q (q (w 0xc19b40b18006 0x2ee0018c50816b 0xcc2060c00301ed 0xc07f40c78006) (w 0x34600183108197 0x2012069c00303b9 0xc40540d78006 0x36e001880881b3)) (q (w 0xc3a06fc0030619 0xc8cb40e18006 0x39600183e681c7 0x2912073c00314c5) (w 0xc5a840e98006 0x3b600183d081d7 0xe82077c00325b1 0xc5b340f18006))) (q (q (w 0x3de0018b0681eb 0x33f207dc00318d9 0xc68440fd8006 0x4060018c5281ff) (w 0x3492082c0031a21 0xc56e41078006 0x4460018d2a821f 0x2a42089c00316c1)) (q (w 0xc6a041158006 0x4660018d6c822f 0x372a08dc0031b41 0xc543411d8006) (w 0x4a60018c6e8243 0x37aa098c00317e5 0xc70041338006 0x4e60018e40826b))))) (q (q (q (q (w 0x309209fc0031ce5 0xc74641478006 0x5560018a8482a7 0x3720aec0031da1) (w 0xc50940dd8006 0x5960018a7882bf 0x374a0b3c003115d 0xc079416b8006)) (q (w 0x5b60018d2681e7 0xf620b7c0030305 0xc77f41718006 0x3e600180f882ef) (w 0x10c2097c003025d 0xc1c741798006 0x5fe0018cfe82fb 0x11a20c1c0030da1))) (q (q (w 0xc0f441858006 0x6260018380830f 0x62a0c9c003086d 0xc028418b8006) (w 0x65e00181e680a3 0xdf2016c0030059 0xc0f0419b8006 0x68e00182ba833f)) (q (w 0x17c20d3c0030f1d 0xc08641a98006 0x6ae00183e4821b 0x1d6a0c8c0030321) (w 0xc2ee41b18006 0x6e600188a88367 0x12b20d6c0030359 0xc30941c98006)))) (q (q (q (w 0xe001853c839f 0x2364a5808d1291 0x10d4119801b1275 0x1e40028943121a) (w 0x1d0c4a6408d811a 0x1406d8943121a 0x354046894b00f2 0x23603985cd011a)) (q (w 0x3cc545806f09d5 0x3560a780f9026a 0x1f9c068808902f9 0x3430a827c8113) (w 0x3fc7888163068a 0x113c0ce81a51266 0x35404480b1074e 0xc842bb91df125a))) (q (q (w 0x250c06d9175030e 0x18f2044c3a500f2 0x70464040d5800a 0x100c06a80891262) (w 0x14012894d0ff2 0x2d02044c073011a 0xa3c0e080f39d16 0x228c178808504a6)) (q (w 0x2534044893b01ce 0x61c3608005004a 0x1e40468943074a 0x250a042c0731882) (w 0x398c42a408980f2 0x18f207cc6f1103e 0x3e4499817d8a3e 0x8cc0028025129a)))))) (q (q (q (q (q (w 0x253400d893b1286 0x8cc0468005004a 0x310404280791286 0x169200dc94900e6) (w 0x30dc53a83ad077a 0x3fac31e408590fe 0x144a385cd1282 0x6e044801b00e6)) (q (w 0x2522046c10b0615 0x3fcc006401b8036 0x18547038e1a81f3 0x3c440b18d01001a) (w 0x3fc32f87110aee 0x624097410b836e 0xd1c6db8950834b 0x1de102807710ee))) (q (q (w 0x26a00dc01b1271 0x491403a41d582e2 0x6c3c4893b128e 0x7664a58089031a) (w 0x1e240ec806b17ad 0x1cc044886d0036 0x2244a5818d0056 0x1244501846283b3)) (q (w 0x1adc35c865f0fca 0xe3420a87211266 0x22400d80db14ea 0xf740c38789248a) (w 0x6c4a3875903b2 0x6fc2ac80be83b7 0x6fe1fb878902e2 0x11b405f82ef0ab1)))) (q (q (q (w 0x6fc0e08c2b074e 0x3c541fb8415227a 0x286492f893b01ce 0x144e189470eb2) (w 0x6c0ec878900f2 0x1d8486f407983b6 0x2c8c691905904d2 0x14543a986ff071a)) (q (w 0x24fc49e80e70e42 0xf4c0c281c90d6e 0x20a403c86a100d6 0x1406d81d91082) (w 0x206c436801b0f12 0x35203cc089030e 0x4dc2ef406b80d6 0x20bc32385fd0b0a))) (q (q (w 0x105478a8946817f 0x412a06ac1d90036 0x8143ac865f0d9a 0x8cc40d89471266) (w 0x22403c870101aa 0x224436806b0036 0x243200dc01b0f12 0x1ca00dc01b000a)) (q (w 0x233423b406b8b9a 0x226c0b881c30296 0x1400d82d280f3 0x28bc169401b9272) (w 0x6c0d183a7000a 0x69c0dc81350c16 0x3563fc801b0336 0x252c2a080fb01ed))))) (q (q (q (q (w 0x94015894d19ba 0x68c1d3819b000a 0x35400d802d088a 0x3560398c4100e6) (w 0x6c0d181ad1275 0xfbc2e340d581aa 0x372485e8a4918f6 0xb3401686a51a42)) (q (w 0x6c06e904f0dda 0x3541bc8005004a 0x1c4402240db8eb2 0x6c06e8059221e) (w 0x166413841e808b 0x21b44a5804517ad 0x116044894900e6 0x11409bc00505a5))) (q (q (w 0x37406d8946808b 0x11609b80450036 0x24b42f587b301f1 0x459415b84fb127a) (w 0x102457e89950baa 0x40c1df8931128e 0x367c41486a5011e 0x1cc3fc80dd1b92)) (q (w 0xde4044801b005a 0x6dc02a40db81aa 0x24c406d89330216 0x25240478103077e) (w 0x1a946cf8dc90092 0x37403987f9005a 0x20a406a83790036 0xa144a340558112)))) (q (q (q (w 0x1c0457e89330092 0x3740168055059a 0x20a406a83790036 0x1140028025129a) (w 0x8a2022c06b1282 0xd6c09381c101e6 0x10d40c98b291146 0x24ec4a4839f0152)) (q (w 0x37406f80050112 0x1600d804501aa 0x13fc39589cd21cd 0x3c54414838d03fa) (w 0x1bb43ac87f306b6 0x24cc1cf80a9086a 0x14044893b128e 0x6c06e80df1282))) (q (q (w 0x16039804501aa 0x4dc002816d1275 0x11400d806b1282 0x275c6c589d4800b) (w 0x1ea423c8dbb0eee 0x1f942c687210f4a 0x742d6901902ca 0x2ec08e80831546)) (q (w 0xb5200dc0050c5a 0x23f447285f90aaa 0x237c46b8d1b0ec6 0x9b41d582090406) (w 0x2bf43208ce524c6 0xe1c4988403054a 0xd9449c918d1266 0x205c360801b013e))))))) (q (q (q (q (q (q (w 0xd1412c401d800a 0xe9c09e81fd02aa 0x339415b805b24c6 0xdbc1ce8afd0c82) (w 0x24e449989310806 0x205c00d809f003a 0x42443d401b9276 0x6e00d894714be)) (q (w 0x252a00ec7f11901 0x19041ce8dab0036 0x24ec499840306de 0x25044a4858d1272) (w 0x3200dc93f1286 0x21c022c11914d6 0x2478480c10242 0xe7202ac39d0013))) (q (q (w 0x2c24498806580ca 0x1fc402a894b1052 0x250449f8005128a 0x6e4a1801b1276) (w 0x16bc08f903b1ac5 0x4646ed8121001a 0x163443680d9073a 0x554089800c80d7)) (q (w 0x1ac824407381b2 0x2ab40908dbe8107 0xe7482d91c503ca 0x21e2c680d9024a) (w 0x25a041c0832092 0x22606c80cb032e 0x250c4a080830035 0x35ac08492068037)))) (q (q (q (w 0xe7403a89471b4e 0x45d400287891562 0x250449f801b1272 0x1aa00dc93b1286) (w 0x269400d8943010e 0x359c536401b9282 0x6e209801a80d7 0xd74006809922fd)) (q (w 0x66c06f812501fe 0x4f44a440838372 0x6d4210846c810f 0x99c16c80c502e2) (w 0x67c04d894b01c2 0xc40b8816b1272 0x3640c481670176 0x21a444f8750811f))) (q (q (w 0x26e00280e3022a 0x38c0aa8a8b1d25 0x152a04fc1190312 0x67c12840cb8312) (w 0x26a06ac18905c6 0x2b344a3409b94fa 0x24cc3208d6b01b7 0x203c04d40dd8012)) (q (w 0xfcc06d409b81b2 0x26c904853309d6 0x32c4a480d501ba 0x190420a809f00ae) (w 0xd14545800d1266 0xe7406481190012 0x252c0718155054a 0x2d2004c9390312))))) (q (q (q (q (w 0x48404dc00d032e 0x6e4004409f82aa 0x6244a580e3013e 0x310c0438aa48013) (w 0x18dc334894709f2 0x2a2c02281d30282 0x16340aa809f068a 0x3440a140458232)) (q (w 0x364090800d1b7e 0x29c52540878b1a 0x21c0378123042a 0x23c0c4804501de) (w 0xe7408c80091082 0x6e40d68072808b 0x312039c18901be 0x1cc49c8009008a))) (q (q (w 0x5dc04d4009927e 0x26004801a808b 0x1ce06c80bb03a9 0x3f2004c0091285) (w 0x194499408f8b1a 0x24c4047894b142e 0x251c6d3839c80cb 0x32f48478109040a)) (q (w 0x203c1b88641082a 0x23c02a8932811f 0x1a7c1008cb280ab 0x74c31b89471bc2) (w 0x464043803914d6 0x203c37d858d099e 0x21246ae872f073a 0x1544a588290c0e)))) (q (q (q (w 0x1940a7808f1266 0xe600289450fe2 0x47c00681190739 0x37c0a6835d024e) (w 0x24fc01c89390266 0x104c4a180090036 0x4502004c5cf1282 0x24c200dc19b0432)) (q (w 0x760028945003a 0x251201cc0f503ed 0x244a14055800a 0x4f41108a3c8013) (w 0x14125889d0aee 0x3fa406389a880cb 0x46a4562898e810f 0x12e4385822b1efa))) (q (q (w 0x23e002889d0aee 0x58c70e84b323ad 0x142bb81b71e6e 0x29e37890948137) (w 0x8a05ac0bb04e5 0xf240ad40c58ba2 0x252444e89411352 0x359c10382ac818f)) (q (w 0x2433f8fb70c8e 0x51c4a040c9986e 0x3243a789310197 0xacc53a87630186) (w 0x1fc4004867f0dc6 0x32641484030b36 0x324065807b1261 0x15420180c71296)))))) (q (q (q (q (q (w 0x2b1407d407b8012 0x250484980871272 0x187c4a4889d027e 0x10240a240879296) (w 0x240a38b251266 0x21c49c8941018f 0x251a03dc00900f6 0x13e441289c90156)) (q (w 0x2aac09f90530e42 0x189c072818b0236 0xe644404087913a 0xb5405981c7113a) (w 0xeac05288d711ca 0x33946a283a70776 0x24c422281750446 0x1544a58949010e))) (q (q (w 0x19431e40878012 0x24fc04389330cbe 0x252c03d80091292 0xae404688da80cb) (w 0x339484483bb0756 0x107a043c80f0806 0x75c6a687c90e42 0x21c15b84830d5e)) (q (w 0x1442be89312112 0x1bec2019165125a 0x24b2043c009113a 0x13e449885691dda) (w 0xe641408c5b128e 0x2274201880f00b6 0x21c49980090cbe 0x1540328949127e)))) (q (q (q (w 0x16e4a0894b00f6 0x44c00685eb0c79 0x19606f80d7014a 0x3dc66e854101f5) (w 0x240328087874e 0x24e40cd81b9005a 0x16443140659292 0x166004889d01ae)) (q (w 0x362c49e808f128d 0x148453f84810baa 0x227449f839909f2 0x2fc1d580590e42) (w 0x1442be80a51262 0x24b415b82c3074e 0x10248b28afd19ba 0xb46e4893f0012))) (q (q (w 0x5a426d863c80a3 0x24cc2a0865f0b92 0x1944a4893900a2 0x244a5894100b6) (w 0x29fa028c07b00aa 0x14b432380850186 0x2bf453a8c371ac2 0x203c95e8d9f0812)) (q (w 0x22c202cc0551052 0x8dc57680130076 0xae40ff817b0476 0x3bbc042804d0b66) (w 0x20a495e84030022 0x203c02a86fb00a2 0x30c18489948023 0x1640bd85b30696))))) (q (q (q (q (w 0x3bbc2018829257a 0x72009c80f00aa 0x4f404d403b8382 0x18dc00989330c7a) (w 0x25244a080091dde 0x13603d80510076 0xb404180591265 0x1ec01d804d1272)) (q (w 0x2502026c94100a2 0x475a008c04d0022 0x5cc3ec87db00fa 0x34048808b0162) (w 0x99c076822902ee 0xd7409d82ab00a6 0x3fc0ca8db30332 0x24cc2a0865f036e))) (q (q (w 0x37c016804900b2 0x13401d80111272 0x1ec02889411292 0x4f414340118012) (w 0x175447f403b8aee 0xc246ac834b019a 0x30c15a87dd1202 0x191c32788290d3e)) (q (w 0x203c3f88415186e 0x2b422181a8809b 0xf8c026894680a3 0x1d5c01d8b43127a) (w 0x105421a884114ea 0x62409780511266 0x24451834305e2 0x441a029c00510da)))) (q (q (q (w 0x9148c68ea7229a 0x4bc02880530dbe 0x228c436818905e2 0xd0c00484351082) (w 0x1dc4a34053800a 0x486404640598682 0x240412e81ff1ac2 0x16e20a805515f2)) (q (w 0x183449f81471261 0x243968b230c12 0x164026893c80cb 0x193c323875700b6) (w 0x10545068a750c6e 0x1bec032880f1052 0x24ec21a894900a6 0x15400889410012))) (q (q (w 0x24cc0ad817c809b 0x250433f804d227a 0x4449d89491146 0x4840d8404d8012) (w 0x15c2ea893f0b1a 0x8c024835b020a 0x13449c813301be 0x1fc449d84351052)) (q (w 0x444a080550012 0x4a410d90048023 0x342ca811f2526 0x66c0dc81ab0226) (w 0x13600280d701be 0x215a029c121169d 0x1a1c08b40578e16 0x41bc8ec8bd10242))))))))) (q (q (q (q (q (q (q (w 0x1662c680d90cbe 0x24ea02dc4450055 0x1de004894b031a 0x32946dd91910f71) (w 0x3644368e990736 0x1ee0028009019e 0x1ec245868d1ac9 0x56c11982f10d82)) (q (w 0x1400380091146 0x874027825880f7 0x11bc03d894707c6 0xbc44518365013e) (w 0x13e0048233066a 0x43c2c6843f0019 0x1ee0028009019e 0x1ec00382770e3d))) (q (q (w 0x2406789330d82 0x251c1f1926c80f7 0x210402780ef00f6 0x14449984151052) (w 0x24451823305e2 0x13e002886d066a 0x175449e8d050075 0x24cc20a804f127e)) (q (w 0x8cc03b8829066a 0x6a201dc9390012 0x53445182f1035a 0x16c407803b066a) (w 0xee00880090466 0x441b2812f0055 0x25244a0803b0012 0x24fc05a8c3e8023)))) (q (q (q (w 0x103201dc0090b9a 0x21fc3ee804f82a2 0x741df860d089e 0x190c4ee803b1262) (w 0x1fc40098c371266 0x66c49c840300aa 0x4401b882901ce 0x12d41238c8e8027)) (q (w 0xcc0a98e51242a 0x24fc0098245231a 0x1400880090b9a 0x25a45d780b88027) (w 0xec49940518b6e 0x40d201dc037175e 0x100c777844f009e 0x20641df82ff0c1a))) (q (q (w 0x1f7400b8946809f 0x2246cf801b001a 0x24e406f802d0092 0x7430685ff009e) (w 0x4af4499803b1262 0xdc49f8829175e 0x4402a80130b9a 0x2ffc0628938802f)) (q (w 0xdc49d81a51266 0x5e0088009002e 0x1dbc90a823f0f6d 0xa407a8e510916) (w 0xcc06880c102a6 0x463442080d90aee 0x173401b893f048a 0x4c00b80050dbe))))) (q (q (q (q (w 0x252a009c0110012 0x5e2db867f03ea 0x122c3aa8a231479 0x21b42bb813d0f7a) (w 0x27a00dc0050012 0x228c3fd801b015a 0x6e1788009034a 0x182019c0370021)) (q (w 0x15437d8eef0c92 0x15c27c403b8022 0x60403689471372 0x24b40a987dd0376) (w 0x20f42fa860d0bfe 0x15dc05a8931003a 0x20a495e8009187e 0x1bec0198baf1266))) (q (q (w 0xb46cf801100aa 0x2ec01d8938803b 0x29c1df87a28077 0x4401d89391262) (w 0x24fc0098033003a 0x41a00ec0110b9a 0x5c00440338fd2 0x28201dc01d0022)) (q (w 0x13e1c3893d1146 0x1744027812f1275 0x2449c8bff1266 0x7401d80110026) (w 0x1744011893a8027 0x7400980110012 0x4e00885cd127e 0xc0d9828303ed)))) (q (q (q (w 0x1405d80d902e6 0x1401c80968007 0x4c2228334803b 0x6945ff89328047) (w 0x24e400482330056 0x4c0118009002e 0x6c49d40398022 0x6c2e882748037)) (q (w 0xe41a182330b6e 0xd9401180171082 0x30d400480110026 0x1ca008c9490022) (w 0x140b886210066 0x2406789408027 0x24b404989468037 0x1bcc163802380ea))) (q (q (w 0x244a089451272 0x11141c380050022 0x1d41f989468073 0x1c25d86f31c32) (w 0xd144a089451272 0x4e40728011008a 0x42003c0051296 0x11e41aa403b9bfa)) (q (w 0x1b431b84e514da 0x3e64496819d0d26 0x12e45e98ecf15fa 0xec4a38941128a) (w 0x1c38082cd1272 0x39431380390272 0x6c06b80110012 0x1e49880051296)))))) (q (q (q (q (q (w 0x24e43798ce30045 0x440048941128a 0x88c49c401b800a 0x1024008801b059a) (w 0x1d12003c0070342 0x2504498893d028e 0x1aa00dc0070012 0x11e424e835509f6)) (q (w 0x2430f90932122 0x238431e800501ae 0xe9c1dd83ab0582 0x25143798cdd2112) (w 0x140d080111282 0x252c003801b1272 0x44a00dc933000f 0x43141c38c11074e))) (q (q (w 0x251c02184b923b2 0x251432f86f300ea 0x4422280091282 0x100c00d894b01ae) (w 0x245c0d74023800a 0x2b343938393217a 0x100c004867f0eb2 0x18f201cc0110de6)) (q (w 0x24f401c894700b2 0x240118941128a 0x1400d8007101e 0xef483f40079272) (w 0x30dc3b0875f075a 0x2c8c1c68d2300ca 0x25044a287230de6 0x4400389390806)))) (q (q (q (w 0x21c0264007800a 0x478a00dc02d0336 0x442e484a10972 0x8e00289451282) (w 0x197c0118b9d0c79 0xb3457e85411266 0x4400489410036 0x427a00dc007005a)) (q (w 0x24fc2fd87610ebe 0x31c591838d1a46 0x251439186f300ca 0x1c00d894b1282) (w 0x1e02d80050022 0x1dc49c80811275 0x6e00380091296 0x8e45b88cb01a5))) (q (q (w 0x1d64374846b00a9 0x24ea01cc01b0022 0x4d40af403b800e 0x2f4c25c84650e2a) (w 0x70c31e893107e6 0xb943ab8931028e 0x6240048947071a 0x1bcc3918d23074e)) (q (w 0xec02a80438022 0x24ca01cc01b0072 0x13e44738d011cc6 0x70c4a38ecd17a6) (w 0x24c400d80091276 0x51c49f8bd7000e 0x2449c82e51262 0x3c4c2fa87231b06))))) (q (q (q (q (w 0x4400d803900aa 0xee021893a8073 0x5fc04c82f908d9 0x251c0c181c305ba) (w 0x1e24004814d1262 0x24ec05480df0022 0xe9c3ac82e50076 0x2c8c691838d0bea)) (q (w 0x1c02a87230de6 0x1e01c80110036 0x6e00187e9007d 0xdc003c0071281) (w 0x41078aec8073 0x363c35580230fa2 0xef43b090351696 0x348c53a8c37075a))) (q (q (w 0x1c39186f31646 0x4450c87ef1052 0x8e02a84030072 0x11441d680a300d1) (w 0x1d8431b8643218a 0xb3453a8c371faa 0x2420180230e02 0x1e2422288a7000e)) (q (w 0x21b401c88410022 0x24bc0c7800e8047 0x9cc0db89990dea 0xe9c65480bb00a2) (w 0x31145918d230bea 0x2401189a1165a 0x111445380070b6e 0xe442080110f12)))) (q (q (q (w 0x24fa007c00510da 0x272011c0eb01b2 0x121400a80010032 0x111c3cb85d10aba) (w 0x23cc48488c11d22 0x363c10388df164e 0x242e6867f1836 0x2ebc1de83ad0fde)) (q (w 0xe4391882923a6 0x4437980071032 0x40e680228003 0x2c8c6919059074e) (w 0x66c02a87230de6 0x1c2e688190022 0x3c01680391052 0x24c405d81b28003))) (q (q (w 0x234c01e81cd127e 0xeb46e4814911b6 0x11c22983a7077e 0xb40008701059a) (w 0x44007834301be 0xe43f780070b9a 0x2ec13980128003 0x24ec49989312202)) (q (w 0x24e449f82e517fe 0x242e6867f01ce 0x3e0088039000e 0xca009c00100aa) (w 0x24cc8ad8003016a 0x24fc1728bff1262 0x1c00485cd1272 0x3c4c2fa8d51074e))))))) (q (q (q (q (q (q (w 0x15400280110072 0x24c2001c0010026 0x4e172893b02ce 0xc00085cd127e) (w 0xe4003801100aa 0x3a001c05b0003 0x402a80090466 0x4c01c40018006)) (q (w 0x4402a80010006 0x6a000c007186a 0xe0b886210386 0x2532003c1ad013d) (w 0x260008941005e 0x22007c0011299 0xb4c4a580118042 0x33c413f40138002))) (q (q (w 0x18842d6894d08f2 0x1da4573894309f2 0x93c05d80d90b9e 0x15400980010b9a) (w 0x242e8893d0012 0x662008144802b 0x7c415860d11b1 0x5847568c19109e)) (q (w 0xac473489490e46 0x24cc4988665077e 0x1fdc4208019129a 0x400285d10b9a) (w 0x173c4a185d1127a 0x17341278013002a 0x24e400080550012 0x2e4200ac4450056)))) (q (q (q (w 0x66090800d0202 0xd6c10982190222 0x22406c8049129a 0x6e00080df0336) (w 0x11140098009060a 0x1400a86c10d46 0x10e421440158002 0x6200fc19b01be)) (q (w 0x2dc075401981b2 0xd6c0258ab9033e 0x44400c821906be 0x66c06f80d90112) (w 0x290c0064019803e 0x1da457391b5068a 0x24c41f980bb12b2 0x173c4a180d9128e))) (q (q (w 0x24b200fc025002a 0x39a423c80411e3a 0x173c4a1800b1292 0x252c00f83bf06de) (w 0x251c1f980250042 0x2449c8005002a 0x30fc004400b801e 0x6c012400b8016)) (q (w 0x1400086a313ea 0x86c024835a8037 0x66c06f80130036 0x2e0058445002a) (w 0x254006804b016d 0x66c06f80d90052 0x58414a8eac8027 0x108a00ac7231a9e))))) (q (q (q (q (w 0x27c0d4806f0322 0x62449e813d021a 0x4c200dc2f11132 0x2ec3f481cd09ce) (w 0x62406c80730062 0x173c004401f8de6 0x54c1a288568047 0x198432b868509f2)) (q (w 0x225c158813d110a 0x6c00589b11356 0x250401080231292 0x4127800f005e) (w 0x3c01789410ba2 0xa687781788037 0x277a015c00b1275 0x3a5c03c894b003e))) (q (q (w 0x7e0028189001e 0xd2018c0231285 0x18340144017802e 0x19c34f80150eba) (w 0x2e0c3bc9136802b 0xa62fa8e510d0a 0x56402e89c1015d 0xd14006821d097a)) (q (w 0xfcc014816f02a6 0x3649e8015128e 0x3200ac82b1705 0xb44050913d025a) (w 0x226c017893d1262 0x2402a86f30fde 0x5c49c818900e2 0x2c015801f0062)))) (q (q (q (w 0xbc00d8023049e 0x22005c001001e 0x2e005800d8ba2 0x4a00ac5ff0029) (w 0xd6c1af8ab9033e 0x66c06f80890436 0x640ae80068027 0x2c0cd80130d46)) (q (w 0x4002800f049e 0x1c2cd8024800f 0x41274007801e 0xe1c3f4801c8017) (w 0x404405d803f236a 0x7ca009c00701b2 0x8cc1df883d13fe 0xfdc3cc4017800e))) (q (q (w 0x81482583470eae 0x3ed405089472262 0x4c49880171276 0x1bec01b88971272) (w 0x250440989450466 0x1400380d9019e 0x121c713812a8027 0x7f425084f906c6)) (q (w 0x36a436386650cae 0x1d5c0a986910d3e 0x55c3cc8e51128e 0x4c06f8049171e) (w 0x250440980370df6 0x25240678577112e 0x364007893d128a 0x2c00280070062)))))) (q (q (q (q (w 0x2f24090801c8027 0x360068012802f 0x1daa009c701000d 0x28e200cd1db053a) (w 0x20cc07492571dee 0x224c30f8f6700a6 0x17a00dc00501b2 0x353c89a84790a8e)) (q (w 0x252c4a289390e46 0xfd411980130036 0x400387890d82 0x2dbc6c5401d800a) (w 0x73c39180bb0c42 0x744a58343128a 0xfd4007893d0036 0x111400687890d82))) (q (q (w 0x1400380310466 0x11340e883fe8037 0x72c49883bf05ea 0x9c87f91db1266) (w 0x251449c872319ee 0xb34009901b0012 0x44676894b0466 0x760028001000e)) (q (w 0x2514391801919ed 0x114c02383ad017a 0x444a5801d005a 0x8cc00682cd0026) (w 0x6c018867f0492 0x140038001001e 0x242e8800b127a 0x1c001893a8013)))) (q (q (q (w 0x7441e3807e8007 0x476c3cb855700c6 0x44c400a82cf125a 0x226c050913d038a) (w 0xc498893b05a2 0x252c3918789127a 0x8cc33f824f0042 0xbc4a088130062)) (q (w 0x25140068013001e 0x400280070012 0x3c01789410ba2 0x5740de80168007) (w 0x24ec168813301e2 0x24e406f800f01b2 0xc61f80070012 0x3c01789410062))) (q (w 0xe2cd8001049e 0x1800105a5 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h44 h60 h64 h76 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753376 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z2977 121),(R u1 Z3 1),(R u1 Z3 1)⟩,Z943,Z1559,Z2341⟩,⟨⟨Z262,Z3252,Z262,Z262⟩,(R u85 Z1107 85),Z1729,Z2439⟩,⟨⟨(R Z506 u76 76),Z3665,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1235,(R u37 Z1908 37),(R u60 Z2665 60)⟩,⟨⟨Z751,Z4026,Z751,Z751⟩,Z1431,Z2061,(R Z2853 u117 117)⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u57 Z3015 57),(R Z61 u130 130),(R Z61 u130 130)⟩,Z980,Z1582,Z2368⟩,⟨⟨Z334,Z3306,Z334,Z334⟩,(R u85 Z1156 85),Z1765,(R u121 Z2516 121)⟩,⟨⟨Z555,Z3823,Z555,Z555⟩,(R Z1309 u154 154),Z1958,Z2753⟩,⟨⟨Z780,Z4057,Z780,Z780⟩,(R u85 Z1490 85),(R u44 Z2130 44),Z2893⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3158,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1017,Z1603,Z2392⟩,⟨⟨Z403,Z3388,Z403,Z403⟩,Z1191,Z1809,Z2594⟩,⟨⟨Z654,(R (R Z3930 u12 12) u76 76),Z654,Z654⟩,Z1340,(R u101 Z1999 101),Z2794⟩,⟨⟨Z818,Z4106,Z818,Z818⟩,Z1517,Z2214,(R u57 Z2918 57)⟩⟩,⟨⟨⟨Z147,Z3205,Z147,Z147⟩,(R u85 Z1060 85),Z1640,Z2416⟩,⟨⟨(R u65 Z450 65),Z3525,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1218,Z1857,Z2648⟩,⟨⟨Z707,Z3954,Z707,Z707⟩,(R Z1392 u123 123),Z2043,Z2815⟩,⟨⟨Z920,Z4134,Z920,Z920⟩,Z1542,(R u101 Z2304 101),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2981 121),(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,Z1563,Z2346⟩,⟨⟨Z288,(R Z3259 u123 123),Z288,Z288⟩,(R u85 Z1112 85),Z1750,Z2471⟩,⟨⟨Z512,Z3696,Z512,Z512⟩,(R u57 Z1248 57),(R u37 Z1913 37),Z2677⟩,⟨⟨Z757,Z4033,Z757,Z757⟩,(R (R Z1446 u76 76) u124 124),(R u57 Z2080 57),Z2859⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z3106 57),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z985 u81 81),Z1586,Z2372⟩,⟨⟨(R Z347 u69 69),(R Z3315 u124 124),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1166 85),Z1782,Z2560⟩,⟨⟨(R Z559 u76 76),Z3866,(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1314 u154 154),(R u37 Z1969 37),Z2767⟩,⟨⟨Z787,Z4064,Z787,Z787⟩,Z1501,Z2161,Z2899⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3179 u64 64) u190 190),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1024,Z1609,Z2399⟩,⟨⟨(R u1 Z408 1),Z3473,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1197,(R Z1814 u97 97),(R Z2616 u179 179)⟩,⟨⟨(R Z668 u69 69),(R (R Z3936 u12 12) u76 76),(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1363 u155 155),Z2017,Z2798⟩,⟨⟨(R Z825 u76 76),Z4114,(R Z825 u76 76),(R Z825 u76 76)⟩,Z1525,(R (R Z2221 u108 108) u123 123),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3209,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1076,Z1646,Z2421⟩,⟨⟨Z469,Z3602,Z469,Z469⟩,Z1222,(R Z1868 u108 108),(R u60 Z2652 60)⟩,⟨⟨Z718,Z3965,Z718,Z718⟩,Z1396,Z2047,(R Z2830 u53 53)⟩,⟨⟨Z924,Z4141,Z924,Z924⟩,Z1546,(R u101 Z2313 101),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u60 (R u57 Z3001 57) 60),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z962 u17 17),Z1570,Z2356⟩,⟨⟨(R Z295 u69 69),Z3292,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1131 21),Z1754,(R Z2482 u108 108)⟩,⟨⟨Z529,Z3747,Z529,Z529⟩,(R u121 Z1271 121),(R u101 Z1934 101),Z2685⟩,⟨⟨Z768,Z4041,Z768,Z768⟩,(R u21 Z1462 21),(R u121 Z2100 121),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z3118 57),(R u65 Z69 65),(R u65 Z69 65)⟩,Z990,Z1591,Z2377⟩,⟨⟨(R Z352 u69 69),Z3319,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1170 85),(R Z1788 u33 33),(R Z2567 u178 178)⟩,⟨⟨Z618,(R (R Z3918 u12 12) u76 76),Z618,Z618⟩,Z1326,(R u101 Z1985 101),Z2773⟩,⟨⟨(R Z799 u12 12),Z4070,(R Z799 u12 12),(R Z799 u12 12)⟩,Z1507,(R Z2167 u108 108),Z2905⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3183 u190 190),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1036,(R (R Z1631 u64 64) u160 160),Z2404⟩,⟨⟨(R u65 Z434 65),Z3500,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1202,(R u44 Z1836 44),Z2630⟩,⟨⟨Z675,Z3943,Z675,Z675⟩,Z1372,Z2024,(R Z2802 u117 117)⟩,⟨⟨Z896,Z4123,Z896,Z896⟩,Z1532,(R u60 (R u44 Z2231 44) 60),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z179,Z3231,Z179,Z179⟩,(R u21 Z1081 21),Z1655,Z2427⟩,⟨⟨(R Z481 u12 12),Z3632,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1226,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u60 Z2656 60)⟩,⟨⟨Z722,Z3972,Z722,Z722⟩,(R u60 Z1403 60),Z2051,Z2839⟩,⟨⟨Z928,Z4150,Z928,Z928⟩,Z1550,(R u101 Z2322 101),(R u60 (R u57 Z2948 57) 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u57 Z3011 57),(R u1 Z42 1),(R u1 Z42 1)⟩,Z970,Z1574,Z2362⟩,⟨⟨Z305,Z3299,Z305,Z305⟩,(R u21 Z1142 21),Z1758,(R Z2486 u108 108)⟩,⟨⟨(R Z534 u12 12),Z3756,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1288,(R u101 Z1939 101),(R Z2695 u124 124)⟩,⟨⟨Z775,Z4053,Z775,Z775⟩,(R u85 Z1481 85),(R Z2112 u97 97),Z2886⟩⟩,⟨⟨⟨Z88,(R u121 Z3143 121),Z88,Z88⟩,(R Z1013 u148 148),Z1597,Z2385⟩,⟨⟨Z395,Z3325,Z395,Z395⟩,Z1187,Z1799,Z2590⟩,⟨⟨Z645,(R (R Z3924 u12 12) u76 76),Z645,Z645⟩,Z1336,(R u101 Z1995 101),Z2790⟩,⟨⟨Z811,Z4078,Z811,Z811⟩,Z1513,(R u44 Z2175 44),Z2909⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3194,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1040,Z1636,Z2412⟩,⟨⟨(R u65 Z443 65),Z3519,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1213,Z1848,(R Z2644 u123 123)⟩,⟨⟨(R Z697 u142 142),Z3949,(R Z697 u142 142),(R Z697 u142 142)⟩,Z1384,Z2030,Z2811⟩,⟨⟨Z901,Z4129,Z901,Z901⟩,Z1538,Z2276,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z3235 u64 64) u191 191),(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1103 85),Z1712,Z2432⟩,⟨⟨Z502,Z3649,Z502,Z502⟩,Z1231,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u60 Z2661 60)⟩,⟨⟨Z730,Z3979,Z730,Z730⟩,(R u60 Z1412 60),Z2055,Z2849⟩,⟨⟨(R Z933 u81 81),Z4164,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1554,Z2333,(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z2978 121),(R u1 Z9 1),(R u1 Z9 1)⟩,Z944,Z1560,Z2343⟩,⟨⟨Z284,Z3253,Z284,Z284⟩,(R u85 Z1108 85),Z1732,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z507 u76 76),Z3668,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u57 Z1239 57),(R u37 Z1909 37),(R u60 Z2667 60)⟩,⟨⟨Z754,Z4027,Z754,Z754⟩,(R (R Z1443 u76 76) u124 124),Z2064,(R Z2855 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u60 (R u44 Z3062 44) 60),(R u65 Z62 65),(R u65 Z62 65)⟩,Z981,Z1583,Z2369⟩,⟨⟨Z335,Z3310,Z335,Z335⟩,(R u85 Z1157 85),Z1771,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨Z556,Z3824,Z556,Z556⟩,(R Z1310 u154 154),(R u37 Z1959 37),Z2764⟩,⟨⟨Z781,Z4058,Z781,Z781⟩,(R u85 Z1493 85),Z2135,Z2895⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3166,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1020,Z1605,Z2394⟩,⟨⟨Z404,Z3412,Z404,Z404⟩,Z1193,Z1810,Z2610⟩,⟨⟨Z657,(R (R Z3931 u12 12) u76 76),Z657,Z657⟩,Z1341,(R u101 Z2000 101),Z2795⟩,⟨⟨Z819,Z4107,Z819,Z819⟩,Z1518,(R (R Z2217 u108 108) u123 123),(R u57 Z2919 57)⟩⟩,⟨⟨⟨Z151,Z3206,Z151,Z151⟩,(R u85 Z1062 85),Z1641,Z2417⟩,⟨⟨Z455,Z3545,Z455,Z455⟩,Z1219,(R Z1865 u108 108),(R u60 Z2649 60)⟩,⟨⟨Z709,Z3959,Z709,Z709⟩,(R Z1393 u123 123),Z2044,Z2823⟩,⟨⟨Z921,Z4137,Z921,Z921⟩,Z1543,(R u101 Z2307 101),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2982 121),(R u65 Z25 65),(R u65 Z25 65)⟩,Z956,Z1565,Z2348⟩,⟨⟨Z290,(R Z3260 u123 123),Z290,Z290⟩,Z1128,Z1751,Z2475⟩,⟨⟨Z524,Z3701,Z524,Z524⟩,(R u57 Z1251 57),(R Z1931 u166 166),Z2679⟩,⟨⟨Z761,Z4035,Z761,Z761⟩,Z1447,(R Z2086 u33 33),Z2862⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 Z3111 57),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z986 u81 81),Z1587,Z2373⟩,⟨⟨(R Z348 u69 69),(R Z3316 u124 124),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1167 85),Z1783,(R Z2562 u178 178)⟩,⟨⟨(R Z560 u76 76),Z3868,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1317,(R u37 Z1970 37),Z2768⟩,⟨⟨Z791,Z4067,Z791,Z791⟩,Z1503,(R Z2164 u108 108),Z2900⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3180 u64 64) u190 190),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1029,Z1620,Z2400⟩,⟨⟨(R u1 Z415 1),Z3488,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1199,(R Z1815 u97 97),(R Z2618 u179 179)⟩,⟨⟨(R Z669 u69 69),(R (R Z3938 u12 12) u76 76),(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1364 u155 155),Z2019,Z2799⟩,⟨⟨(R Z826 u76 76),Z4115,(R Z826 u76 76),(R Z826 u76 76)⟩,Z1527,(R Z2222 u123 123),(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z173,Z3210,Z173,Z173⟩,(R u21 Z1077 21),Z1649,Z2424⟩,⟨⟨Z476,Z3608,Z476,Z476⟩,Z1223,(R Z1869 u108 108),Z2653⟩,⟨⟨Z719,Z3966,Z719,Z719⟩,(R u60 Z1398 60),Z2048,(R Z2832 u53 53)⟩,⟨⟨Z925,Z4144,Z925,Z925⟩,Z1547,(R u101 Z2316 101),(R (R u121 Z2945 121) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u60 (R u57 Z3002 57) 60),(R u1 Z38 1),(R u1 Z38 1)⟩,Z967,Z1571,Z2358⟩,⟨⟨(R Z296 u69 69),Z3293,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1133 21),Z1755,(R Z2483 u108 108)⟩,⟨⟨Z530,Z3749,Z530,Z530⟩,(R u121 Z1274 121),(R u101 Z1936 101),Z2686⟩,⟨⟨Z772,Z4042,Z772,Z772⟩,(R Z1470 u157 157),(R u121 Z2102 121),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 Z3132 121),(R u65 Z70 65),(R u65 Z70 65)⟩,Z991,Z1592,Z2379⟩,⟨⟨Z353,Z3321,Z353,Z353⟩,(R u85 Z1171 85),Z1796,Z2579⟩,⟨⟨Z619,(R (R Z3919 u12 12) u76 76),Z619,Z619⟩,Z1328,(R u101 Z1986 101),(R Z2776 u53 53)⟩,⟨⟨Z805,Z4071,Z805,Z805⟩,Z1510,Z2168,Z2906⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3184 u64 64) u190 190),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1037,(R (R Z1632 u64 64) u160 160),Z2406⟩,⟨⟨(R u65 Z437 65),Z3501,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1203,(R Z1841 u164 164),Z2639⟩,⟨⟨Z684,Z3944,Z684,Z684⟩,Z1373,Z2025,(R Z2803 u117 117)⟩,⟨⟨Z897,Z4124,Z897,Z897⟩,Z1533,(R u60 (R u44 Z2235 44) 60),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z180,(R (R Z3232 u64 64) u191 191),Z180,Z180⟩,(R u21 Z1083 21),Z1656,Z2428⟩,⟨⟨Z491,Z3641,Z491,Z491⟩,Z1227,(R u101 Z1889 101),(R u60 Z2658 60)⟩,⟨⟨Z723,Z3973,Z723,Z723⟩,Z1405,Z2052,Z2840⟩,⟨⟨Z929,Z4152,Z929,Z929⟩,Z1551,Z2325,(R u60 (R u57 Z2949 57) 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u57 Z3012 57),(R u1 Z43 1),(R u1 Z43 1)⟩,Z971,Z1577,Z2365⟩,⟨⟨Z309,Z3300,Z309,Z309⟩,(R u21 Z1143 21),(R Z1760 u97 97),(R Z2487 u108 108)⟩,⟨⟨Z550,Z3816,Z550,Z550⟩,Z1290,(R u101 Z1940 101),(R Z2697 u124 124)⟩,⟨⟨Z776,Z4054,Z776,Z776⟩,(R u85 Z1482 85),Z2117,Z2887⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u121 Z3144 121),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1014 u148 148),Z1598,Z2388⟩,⟨⟨Z400,Z3327,Z400,Z400⟩,Z1188,Z1800,Z2591⟩,⟨⟨Z647,(R (R Z3925 u12 12) u76 76),Z647,Z647⟩,Z1337,(R u101 Z1996 101),Z2791⟩,⟨⟨Z812,Z4103,Z812,Z812⟩,Z1514,(R u44 Z2177 44),Z2910⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3199,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1041,Z1637,Z2413⟩,⟨⟨(R u65 Z446 65),Z3521,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1215,Z1850,(R Z2645 u123 123)⟩,⟨⟨Z698,Z3950,Z698,Z698⟩,(R Z1389 u123 123),Z2031,Z2812⟩,⟨⟨Z903,Z4131,Z903,Z903⟩,Z1539,(R u37 Z2278 37),(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z3236 u64 64) u191 191),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u85 Z1104 85),Z1724,Z2433⟩,⟨⟨Z503,Z3651,Z503,Z503⟩,Z1232,Z1905,(R u60 Z2662 60)⟩,⟨⟨Z731,Z3980,Z731,Z731⟩,Z1421,Z2056,Z2850⟩,⟨⟨(R Z934 u81 81),Z4167,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1556,Z2335,(R u57 Z2953 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 Z2979 121),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z945,Z1561,Z2344⟩,⟨⟨Z285,Z3257,Z285,Z285⟩,(R u85 Z1109 85),(R Z1734 u33 33),Z2465⟩,⟨⟨(R Z508 u76 76),Z3670,(R Z508 u76 76),(R Z508 u76 76)⟩,(R u57 Z1242 57),(R u37 Z1910 37),Z2674⟩,⟨⟨Z755,Z4030,Z755,Z755⟩,(R (R Z1444 u76 76) u124 124),(R u57 Z2070 57),(R Z2856 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u60 (R u44 Z3072 44) 60),(R u65 Z63 65),(R u65 Z63 65)⟩,Z982,Z1584,Z2370⟩,⟨⟨Z336,(R Z3311 u124 124),Z336,Z336⟩,(R u85 Z1158 85),Z1773,Z2541⟩,⟨⟨Z557,Z3825,Z557,Z557⟩,(R Z1311 u154 154),(R u37 Z1960 37),Z2765⟩,⟨⟨Z785,Z4061,Z785,Z785⟩,Z1496,(R Z2142 u170 170),Z2896⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3175,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1021,Z1606,Z2395⟩,⟨⟨Z405,Z3424,Z405,Z405⟩,Z1194,Z1811,Z2613⟩,⟨⟨(R Z665 u69 69),(R (R Z3932 u12 12) u76 76),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1346,Z2009,Z2796⟩,⟨⟨Z823,Z4110,Z823,Z823⟩,Z1519,(R (R Z2219 u108 108) u123 123),(R u57 Z2921 57)⟩⟩,⟨⟨⟨Z157,Z3207,Z157,Z157⟩,(R u85 Z1066 85),Z1642,Z2418⟩,⟨⟨Z459,Z3546,Z459,Z459⟩,Z1220,(R Z1866 u108 108),Z2650⟩,⟨⟨Z710,Z3960,Z710,Z710⟩,Z1394,Z2045,Z2824⟩,⟨⟨Z922,Z4139,Z922,Z922⟩,Z1544,(R u101 Z2310 101),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z2998 u124 124),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z957 u17 17),Z1566,Z2349⟩,⟨⟨Z291,(R Z3262 u123 123),Z291,Z291⟩,Z1129,Z1752,Z2476⟩,⟨⟨Z525,Z3703,Z525,Z525⟩,(R u121 Z1265 121),(R u101 Z1932 101),Z2680⟩,⟨⟨Z762,Z4039,Z762,Z762⟩,(R u21 Z1449 21),(R u121 Z2093 121),Z2863⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z3112 57),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z988 u81 81),Z1588,Z2374⟩,⟨⟨(R Z349 u69 69),Z3317,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1168 85),Z1785,(R Z2563 u178 178)⟩,⟨⟨(R Z561 u76 76),(R (R Z3895 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,Z1320,(R u37 Z1972 37),Z2770⟩,⟨⟨Z793,Z4068,Z793,Z793⟩,Z1504,(R Z2165 u108 108),Z2901⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3181 u64 64) u190 190),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1032,(R (R Z1628 u64 64) u160 160),Z2401⟩,⟨⟨(R u1 Z421 1),Z3491,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1200,(R Z1817 u97 97),(R Z2619 u179 179)⟩,⟨⟨(R Z670 u69 69),(R (R Z3939 u12 12) u76 76),(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1365 u155 155),Z2021,(R Z2800 u117 117)⟩,⟨⟨Z883,Z4117,Z883,Z883⟩,Z1529,(R u60 (R u44 Z2226 44) 60),(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z174,Z3211,Z174,Z174⟩,(R u21 Z1078 21),Z1653,Z2425⟩,⟨⟨Z478,Z3610,Z478,Z478⟩,Z1224,(R Z1870 u108 108),Z2654⟩,⟨⟨Z720,Z3969,Z720,Z720⟩,Z1399,Z2049,Z2837⟩,⟨⟨Z926,Z4146,Z926,Z926⟩,Z1548,(R u101 Z2317 101),Z2946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u60 (R u57 Z3003 57) 60),(R u1 Z39 1),(R u1 Z39 1)⟩,Z968,Z1572,Z2359⟩,⟨⟨(R Z297 u69 69),Z3294,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1140 21),Z1756,(R Z2484 u108 108)⟩,⟨⟨Z531,Z3752,Z531,Z531⟩,(R u121 Z1277 121),(R u101 Z1937 101),Z2689⟩,⟨⟨Z773,Z4046,Z773,Z773⟩,(R u85 Z1475 85),(R u121 Z2106 121),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 Z3137 121),(R u65 Z71 65),(R u65 Z71 65)⟩,Z995,Z1595,Z2380⟩,⟨⟨(R Z374 u136 136),Z3322,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1180,Z1797,Z2588⟩,⟨⟨Z621,(R (R Z3922 u12 12) u76 76),Z621,Z621⟩,Z1331,(R u101 Z1987 101),(R Z2777 u53 53)⟩,⟨⟨Z806,Z4072,Z806,Z806⟩,Z1511,(R Z2169 u108 108),Z2907⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3192,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1038,Z1634,Z2409⟩,⟨⟨(R u65 Z440 65),Z3505,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1205,Z1845,(R Z2641 u123 123)⟩,⟨⟨Z690,Z3945,Z690,Z690⟩,Z1375,Z2026,(R Z2804 u117 117)⟩,⟨⟨Z898,Z4125,Z898,Z898⟩,Z1536,(R u60 (R u44 Z2237 44) 60),(R (R u57 Z2929 57) u185 185)⟩⟩,⟨⟨⟨Z183,(R (R Z3233 u64 64) u191 191),Z183,Z183⟩,(R u21 Z1085 21),Z1657,Z2430⟩,⟨⟨Z492,Z3644,Z492,Z492⟩,Z1228,(R u101 Z1891 101),Z2659⟩,⟨⟨Z724,Z3974,Z724,Z724⟩,(R u60 Z1407 60),Z2053,Z2841⟩,⟨⟨(R Z930 u81 81),Z4153,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1552,Z2329,(R u60 (R u57 Z2950 57) 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u57 Z3013 57),(R u1 Z44 1),(R u1 Z44 1)⟩,Z972,Z1579,Z2366⟩,⟨⟨(R Z326 u5 5),Z3304,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1144 21),(R Z1761 u97 97),Z2488⟩,⟨⟨Z551,Z3817,Z551,Z551⟩,Z1299,(R u101 Z1941 101),(R Z2698 u124 124)⟩,⟨⟨Z777,Z4055,Z777,Z777⟩,(R u85 Z1487 85),Z2124,Z2888⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u121 Z3150 121),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1015 u148 148),Z1599,Z2389⟩,⟨⟨Z401,Z3328,Z401,Z401⟩,Z1189,Z1801,Z2592⟩,⟨⟨Z648,(R (R Z3928 u12 12) u76 76),Z648,Z648⟩,Z1338,(R u101 Z1997 101),Z2792⟩,⟨⟨Z813,Z4104,Z813,Z813⟩,Z1515,Z2188,Z2911⟩⟩,⟨⟨⟨Z139,Z3200,Z139,Z139⟩,(R u21 Z1044 21),Z1638,Z2414⟩,⟨⟨(R u65 Z447 65),Z3522,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1216,Z1851,(R Z2646 u123 123)⟩,⟨⟨Z700,Z3952,Z700,Z700⟩,(R Z1390 u123 123),Z2033,Z2813⟩,⟨⟨(R Z904 u17 17),Z4132,(R Z904 u17 17),(R Z904 u17 17)⟩,Z1540,(R u37 Z2287 37),(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3246,(R Z191 u76 76),(R Z191 u76 76)⟩,(R u85 Z1105 85),Z1726,Z2434⟩,⟨⟨Z504,Z3661,Z504,Z504⟩,Z1233,(R u37 Z1906 37),Z2663⟩,⟨⟨Z734,Z4022,Z734,Z734⟩,Z1422,Z2057,Z2851⟩,⟨Z936,Z1557,Z2336,(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z2980 121),(R u65 Z19 65),(R u65 Z19 65)⟩,Z946,Z1562,Z2345⟩,⟨⟨Z287,(R Z3258 u123 123),Z287,Z287⟩,(R u85 Z1111 85),Z1749,Z2470⟩,⟨⟨(R Z511 u76 76),Z3690,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u57 Z1245 57),(R u37 Z1911 37),Z2676⟩,⟨⟨Z756,Z4032,Z756,Z756⟩,(R (R Z1445 u76 76) u124 124),(R u57 Z2076 57),(R Z2858 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3105,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z983 u81 81),Z1585,Z2371⟩,⟨⟨Z343,(R Z3312 u124 124),Z343,Z343⟩,(R u85 Z1159 85),Z1775,Z2548⟩,⟨⟨Z558,Z3854,Z558,Z558⟩,(R Z1312 u154 154),(R u37 Z1961 37),Z2766⟩,⟨⟨Z786,Z4063,Z786,Z786⟩,Z1500,Z2152,Z2897⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3178,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1023,Z1608,Z2398⟩,⟨⟨Z406,Z3427,Z406,Z406⟩,Z1195,(R Z1813 u97 97),(R Z2615 u179 179)⟩,⟨⟨(R Z666 u69 69),(R (R Z3933 u12 12) u76 76),(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1362 u155 155),Z2011,Z2797⟩,⟨⟨(R Z824 u76 76),Z4113,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1520,(R (R Z2220 u108 108) u123 123),(R u57 Z2922 57)⟩⟩,⟨⟨⟨Z160,Z3208,Z160,Z160⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1644,Z2420⟩,⟨⟨Z465,Z3551,Z465,Z465⟩,Z1221,Z1867,Z2651⟩,⟨⟨Z712,Z3963,Z712,Z712⟩,Z1395,Z2046,(R Z2829 u53 53)⟩,⟨⟨Z923,Z4140,Z923,Z923⟩,Z1545,(R u101 Z2311 101),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u60 (R u57 Z3000 57) 60),Z35,Z35⟩,(R Z959 u17 17),Z1569,Z2351⟩,⟨⟨Z293,(R Z3263 u123 123),Z293,Z293⟩,(R u21 Z1130 21),Z1753,Z2477⟩,⟨⟨Z528,Z3742,Z528,Z528⟩,(R u121 Z1268 121),(R u101 Z1933 101),Z2683⟩,⟨⟨Z763,Z4040,Z763,Z763⟩,(R u21 Z1452 21),(R u121 Z2096 121),Z2875⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z3117 57),(R u65 Z68 65),(R u65 Z68 65)⟩,Z989,Z1589,Z2375⟩,⟨⟨(R Z350 u69 69),Z3318,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1169 85),(R Z1787 u33 33),(R Z2565 u178 178)⟩,⟨⟨(R Z563 u76 76),Z3902,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1325,(R Z1983 u167 167),Z2771⟩,⟨⟨Z797,Z4069,Z797,Z797⟩,Z1506,(R Z2166 u108 108),Z2903⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3182 u64 64) u190 190),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1035,(R (R Z1629 u64 64) u160 160),Z2402⟩,⟨⟨(R Z429 u137 137),Z3495,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1201,Z1818,Z2627⟩,⟨⟨Z671,Z3940,Z671,Z671⟩,(R Z1366 u155 155),Z2023,(R Z2801 u117 117)⟩,⟨⟨Z894,Z4122,Z894,Z894⟩,Z1530,(R u60 (R u44 Z2229 44) 60),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z177,Z3226,Z177,Z177⟩,(R u21 Z1080 21),Z1654,Z2426⟩,⟨⟨Z479,Z3613,Z479,Z479⟩,Z1225,(R u37 Z1879 37),(R u60 Z2655 60)⟩,⟨⟨Z721,Z3971,Z721,Z721⟩,(R u60 Z1401 60),Z2050,Z2838⟩,⟨⟨Z927,Z4147,Z927,Z927⟩,Z1549,(R u101 Z2320 101),(R u60 (R u57 Z2947 57) 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u57 Z3010 57),(R u1 Z41 1),(R u1 Z41 1)⟩,Z969,Z1573,Z2361⟩,⟨⟨(R Z298 u69 69),Z3298,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1141 21),Z1757,Z2485⟩,⟨⟨Z532,Z3754,Z532,Z532⟩,(R Z1282 u81 81),(R u101 Z1938 101),Z2692⟩,⟨⟨Z774,Z4050,Z774,Z774⟩,(R u85 Z1478 85),(R u121 Z2109 121),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨Z87,(R u121 Z3138 121),Z87,Z87⟩,(R Z1011 u148 148),Z1596,Z2382⟩,⟨⟨Z385,Z3323,Z385,Z385⟩,Z1182,Z1798,Z2589⟩,⟨⟨Z622,(R (R Z3923 u12 12) u76 76),Z622,Z622⟩,Z1335,(R u101 Z1988 101),(R Z2778 u53 53)⟩,⟨⟨Z807,Z4077,Z807,Z807⟩,Z1512,Z2170,Z2908⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3193,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1039,Z1635,Z2411⟩,⟨⟨(R u65 Z441 65),Z3517,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1206,Z1847,(R Z2642 u123 123)⟩,⟨⟨(R Z694 u142 142),Z3946,(R Z694 u142 142),(R Z694 u142 142)⟩,Z1381,Z2027,Z2806⟩,⟨⟨Z899,Z4126,Z899,Z899⟩,Z1537,(R u60 (R u44 Z2240 44) 60),(R u121 Z2931 121)⟩⟩,⟨⟨⟨Z186,(R (R Z3234 u64 64) u191 191),Z186,Z186⟩,(R Z1102 u150 150),Z1658,Z2431⟩,⟨⟨Z495,Z3645,Z495,Z495⟩,Z1230,(R u101 Z1895 101),Z2660⟩,⟨⟨Z728,Z3977,Z728,Z728⟩,(R u60 Z1409 60),Z2054,Z2842⟩,⟨⟨(R Z932 u81 81),Z4163,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1553,Z2332,(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u57 Z3014 57),(R u1 Z45 1),(R u1 Z45 1)⟩,Z979,Z1580,Z2367⟩,⟨⟨Z331,Z3305,Z331,Z331⟩,(R Z1154 u151 151),(R Z1763 u97 97),(R u57 Z2490 57)⟩,⟨⟨Z554,Z3820,Z554,Z554⟩,Z1305,Z1957,(R Z2699 u124 124)⟩,⟨⟨Z779,Z4056,Z779,Z779⟩,(R u85 Z1488 85),(R u44 Z2128 44),Z2889⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3155 u117 117),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1016,Z1600,Z2390⟩,⟨⟨Z402,Z3351,Z402,Z402⟩,Z1190,Z1808,Z2593⟩,⟨⟨Z651,(R (R Z3929 u12 12) u76 76),Z651,Z651⟩,Z1339,(R u101 Z1998 101),Z2793⟩,⟨⟨Z817,Z4105,Z817,Z817⟩,Z1516,(R Z2196 u171 171),(R u57 Z2915 57)⟩⟩,⟨⟨⟨Z141,Z3204,Z141,Z141⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1639,Z2415⟩,⟨⟨(R u65 Z449 65),Z3524,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1217,Z1854,Z2647⟩,⟨⟨Z701,Z3953,Z701,Z701⟩,(R Z1391 u123 123),Z2042,Z2814⟩,⟨⟨(R Z906 u17 17),Z4133,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1541,(R Z2299 u173 173),(R u121 Z2939 121)⟩⟩,⟨⟨⟨Z261,Z3251,Z261,Z261⟩,(R u85 Z1106 85),Z1727,Z2435⟩,⟨⟨Z505,Z3663,Z505,Z505⟩,Z1234,(R u37 Z1907 37),(R u60 Z2664 60)⟩,⟨⟨(R Z746 u143 143),Z4025,(R Z746 u143 143),(R Z746 u143 143)⟩,Z1425,Z2060,Z2852⟩,⟨Z941,Z1558,Z2339,(R u57 Z2955 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
