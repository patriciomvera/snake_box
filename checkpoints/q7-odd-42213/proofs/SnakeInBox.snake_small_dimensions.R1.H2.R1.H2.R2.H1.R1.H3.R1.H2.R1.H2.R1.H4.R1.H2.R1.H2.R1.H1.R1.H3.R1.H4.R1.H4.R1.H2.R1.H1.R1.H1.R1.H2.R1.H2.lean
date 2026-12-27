import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1955338 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677910173) (lf 55530505183301) (lf 123710025113761)) (node (node (lf 7379454313395251101828) (lf 85772107743256) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104447402149) (lf 1794253) (lf 1941739)) (node (node (lf 117108257235091) (lf 11274838056) (lf 117108257235091) (lf 117108257235091)) (lf 132504104607889) (lf 8855446076609906966672) (lf 2056403)) (node (node (lf 972865490711134356) (lf 16107044931) (lf 972865490711134356) (lf 972865490711134356)) (lf 33538661785629) (lf 6376087579) (lf 925761))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (lf 123708011454609) (lf 7822338331541218279556) (lf 13134604257418382426180)) (node (node (lf 17043571204103) (lf 15771828248) (lf 17043571204103) (lf 17043571204103)) (lf 1925293) (lf 14832738501) (lf 8855504637150434525356)) (node (node (lf 7822230220957885309074) (lf 116560312827956) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 93091568025196665124454420) (lf 12544308438262509879316) (lf 16443416757)) (node (node (lf 981871590655615122) (lf 123159664394326) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564735) (lf 15101305051) (lf 3358995))) (node (node (node (lf 10134610055) (lf 3342701) (lf 10134610055) (lf 10134610055)) (lf 125906229469349) (lf 127008023109831) (lf 1612349146651181094)) (node (node (lf 6493974569610265067656) (lf 131951865233436) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906349229) (lf 16040730831) (lf 9372026984762365821102)) (node (node (lf 100615582834835) (lf 125356540198966) (lf 100615582834835) (lf 100615582834835)) (lf 135801968320663) (lf 52232641372183) (lf 16846266589)) (node (node (lf 8117414157133615939732) (lf 131956831289446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015642808479) (lf 69825498701855) (lf 3309863))) (node (node (node (lf 92918464454791) (lf 3416479) (lf 92918464454791) (lf 92918464454791)) (lf 127005338443943) (lf 110514274869385) (lf 128108608659625)) (node (node (lf 14161207443) (lf 11274616867) (lf 14161207443) (lf 14161207443)) (lf 62125695688721) (lf 123709085573321) (lf 1085498367919390896)) (node (node (lf 7895918115861830975622) (lf 131954281152576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 532521) (lf 119311441764553) (lf 8523604031)) (node (lf 7010483411371519295630) (lf 106115624304816) (lf 140202699612375) (lf 3457353)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (lf 123705863954585) (lf 55531042086981) (lf 1013431976714764496)) (node (node (lf 15944059559941) (lf 98966247473176) (lf 15944059559941) (lf 15944059559941)) (lf 128104984289417) (lf 1794243) (lf 1941613)) (node (node (lf 86321931657349) (lf 117659019165736) (lf 86321931657349) (lf 86321931657349)) (lf 1466419) (lf 5704933395) (lf 1728691)) (node (node (lf 17044376608787) (lf 116561655005256) (lf 17044376608787) (lf 17044376608787)) (lf 12685107381) (lf 14832853147) (lf 3162371))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (lf 303139) (lf 1630279) (lf 130307766132933)) (node (node (lf 113809185431687) (lf 10469269532) (lf 113809185431687) (lf 113809185431687)) (lf 128655344124076) (lf 14832738445) (lf 110621361578709332567638062)) (node (node (lf 1237015) (lf 126455917625396) (lf 1237015) (lf 1237015)) (lf 1098981675319574692) (lf 117112149942421) (lf 16577781975)) (node (node (lf 1286173) (lf 139652339056726) (lf 1286173) (lf 1286173)) (lf 106115691405495) (lf 15101305045) (lf 3375385))) (node (node (node (lf 13355901063) (lf 3285391) (lf 13355901063) (lf 13355901063)) (lf 125906229436549) (lf 7896134315035445444742) (lf 131407277777095)) (node (node (lf 7674638256168252850312) (lf 100066161770526) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449468967) (lf 13893165199) (lf 7584194641)) (node (node (lf 118208171548823) (lf 131953610063926) (lf 118208171548823) (lf 118208171548823)) (lf 1107986125593821334) (lf 1540282755446259734) (lf 15906611389)) (node (node (lf 86440483642843358226989070) (lf 17046683755) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 7084410014100092207262) (lf 52232641437727) (lf 3309867))) (node (node (node (lf 110512261111943) (lf 3178881) (lf 110512261111943) (lf 110512261111943)) (lf 100617059360903) (lf 128106595131529) (lf 132506789388489)) (node (node (lf 1220629) (lf 1597475) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 132505178595473) (lf 811059)) (node (node (lf 1253401) (lf 14227767363) (lf 1253401) (lf 1253401)) (lf 4228341787) (lf 119311441666201) (lf 140203773386943)) (node (lf 8191210140627843072142) (lf 106115489988768) (lf 140202699514015) (lf 3244363)))) (node (node (node (node (lf 1089541) (lf 3277149) (lf 1089541) (lf 1089541)) (lf 106113677893785) (lf 125907840344261) (lf 1013431976446263456)) (node (node (lf 112710479093893) (lf 13087473688) (lf 112710479093893) (lf 112710479093893)) (lf 1044928033423917192) (lf 5436448837) (lf 132507057823949)) (node (node (lf 117108257235077) (lf 15771959336) (lf 117108257235077) (lf 117108257235077)) (lf 12550840499) (lf 14295916691) (lf 958517)) (node (node (lf 87421711769747) (lf 131954818023496) (lf 87421711769747) (lf 87421711769747)) (lf 12953559221) (lf 16846119067) (lf 3252619))) (node (node (node (lf 4764852231) (lf 3539301) (lf 4764852231) (lf 4764852231)) (lf 1351717) (lf 47833655336967) (lf 9003074085041039229124)) (node (node (lf 783713206245908614) (lf 105563585773596) (lf 783713206245908614) (lf 783713206245908614)) (lf 11879686309) (lf 5436465223) (lf 140203907735759)) (node (node (lf 47832447000599) (lf 139650057355316) (lf 47832447000599) (lf 47832447000599)) (lf 1098981675319459988) (lf 134704470204565) (lf 8523833435)) (node (node (lf 85837127663781805736230924) (lf 15772418144) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115691372703) (lf 14832804045) (lf 3440925))) (node (node (node (lf 13745036271623) (lf 3482023) (lf 13745036271623) (lf 13745036271623)) (lf 1026919682362613892) (lf 1646665) (lf 9076870068535266394310)) (node (node (lf 1812111379) (lf 117658348077086) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 8781650092566125265038) (lf 132507192107185)) (node (node (lf 100615985488019) (lf 109964048269376) (lf 100615985488019) (lf 100615985488019)) (lf 3691421721) (lf 135804653068439) (lf 137454792966332)) (node (lf 88521357615255) (lf 532543) (lf 140202833862875) (lf 3506487))) (node (node (node (lf 110511187370117) (lf 85771570872336) (lf 110511187370117) (lf 110511187370117)) (lf 1035923583082487942) (lf 8560226109437932765320) (lf 1080992019110461640)) (node (node (lf 46731190542357) (lf 15033172003) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766697) (lf 123709085556881) (lf 2007267)) (node (node (lf 119307280507029) (lf 15033172035) (lf 119307280507029) (lf 119307280507029)) (lf 16845873339) (lf 123709622395033) (lf 1148555359906676926)) (node (lf 35736342749213) (lf 680003) (lf 9371954918370892693662) (lf 3457357)))) (node (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (lf 123708011454621) (lf 125908377247941) (lf 106993846205060452603936802)) (node (node (lf 918828891648401540) (lf 123155503644696) (lf 918828891648401540) (lf 918828891648401540)) (lf 483373) (lf 100344827939109294114897932) (lf 132507057627309)) (node (node (lf 117110136348821) (lf 105565196386356) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 8043744303020015894674) (lf 2007253)) (node (node (lf 120407194820755) (lf 125358553464916) (lf 120407194820755) (lf 120407194820755)) (lf 12685058221) (lf 53332555767837) (lf 3416479))) (node (node (node (lf 9597689991) (lf 3457383) (lf 9597689991) (lf 9597689991)) (lf 99517413531813) (lf 113812943986823) (lf 9003074083391570215076)) (node (node (lf 927837191354310790) (lf 123155772080156) (lf 927837191354310790) (lf 927837191354310790)) (lf 12684992677) (lf 7449862223) (lf 140203773452463)) (node (node (lf 47832447049751) (lf 109963377180726) (lf 47832447049751) (lf 47832447049751)) (lf 3691307031) (lf 9002984002601856041108) (lf 2056379)) (node (node (lf 103914654638229) (lf 131956697071716) (lf 103914654638229) (lf 103914654638229)) (lf 140200686117023) (lf 8265136760400524181660) (lf 3522847))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (lf 56628540137479) (lf 1477224663142154248) (lf 9076870068535266164902)) (node (node (lf 10403094675) (lf 10604077086) (lf 10403094675) (lf 10403094675)) (lf 12819226767) (lf 62127843418129) (lf 132507057660081)) (node (node (lf 118208171532423) (lf 125357211287616) (lf 118208171532423) (lf 118208171532423)) (lf 450585) (lf 9076770979996205891734) (lf 8523833455)) (node (lf 105014166282391) (lf 106115691421857) (lf 123710025162911) (lf 3547567))) (node (node (node (lf 110512261177481) (lf 105562780467216) (lf 110512261177481) (lf 110512261177481)) (lf 3288670247) (lf 745551) (lf 893035)) (node (node (lf 46732801122309) (lf 17046683683) (lf 46732801122309) (lf 46732801122309)) (lf 132503030833297) (lf 132505178546321) (lf 2023651)) (node (node (lf 119307817394325) (lf 15436636262) (lf 119307817394325) (lf 119307817394325)) (lf 12550824091) (lf 1008925627771322520) (lf 1040481)) (node (lf 18143888220177) (lf 1728707) (lf 12986944728738600452128) (lf 3424597))))) (node (node (node (node (node (lf 1106053) (lf 3408215) (lf 1106053) (lf 1106053)) (lf 123705863954589) (lf 55531042054213) (lf 123709890961617)) (node (node (lf 7379454317793767399558) (lf 86871619387416) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 128104984289447) (lf 1695939) (lf 1958123)) (node (node (lf 99516339626131) (lf 13087604776) (lf 99516339626131) (lf 99516339626131)) (lf 8855301943827497320616) (lf 1728595) (lf 2056371)) (node (node (lf 972861642219094152) (lf 16107724912) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115557187765) (lf 104576584825608357357961242) (lf 794689))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (lf 7084274890716363292816) (lf 8412634141899923931268) (lf 13134604257418382426148)) (node (node (lf 25840603766799) (lf 131951596797976) (lf 25840603766799) (lf 25840603766799)) (lf 1532079) (lf 15906480325) (lf 1957999)) (node (node (lf 7822230218758660702340) (lf 117659824472116) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 103915996881045) (lf 12544308434414017740820) (lf 17114783975)) (node (node (lf 981886983952629915) (lf 14362173526) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823350956063) (lf 14832853205) (lf 3522835))) (node (node (node (lf 11208351879) (lf 3162479) (lf 11208351879) (lf 11208351879)) (lf 125905424130181) (lf 118211393151111) (lf 1612345298024710182)) (node (node (lf 7674566190327676371080) (lf 139648446742556) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218125) (lf 14027448463) (lf 9372022478413690945710)) (node (node (lf 118207768879251) (lf 126456051843126) (lf 118207768879251) (lf 118207768879251)) (lf 855784546461073558) (lf 1540282755446358086) (lf 16846266557)) (node (node (lf 8117414157133615890572) (lf 139653412798566) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 140200551833775) (lf 69825364451415) (lf 3375401))) (node (node (node (lf 110510650499207) (lf 3383707) (lf 110510650499207) (lf 110510650499207)) (lf 100616656707719) (lf 119311039013063) (lf 132506789404873)) (node (node (lf 12013756563) (lf 12080021539) (lf 12013756563) (lf 12013756563)) (lf 26941055115281) (lf 132505178595529) (lf 1085498367650955440)) (node (node (lf 7896026205551489900690) (lf 139650862661696) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 532505) (lf 119311441764505) (lf 14093884496544365527102)) (node (lf 8191075032088930599054) (lf 106115624304800) (lf 140202699612319) (lf 3490121)))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 1597575) (lf 1597575)) (lf 123705863954577) (lf 55531042021381) (lf 8302034753247350751392)) (node (node (lf 24740957921293) (lf 100065759117336) (lf 24740957921293) (lf 24740957921293)) (lf 792726454291169416) (lf 1925339) (lf 62129722662989)) (node (node (lf 99516339658901) (lf 123156577386536) (lf 99516339658901) (lf 99516339658901)) (lf 3691421747) (lf 6107619411) (lf 9224480056518695862450)) (node (node (lf 32437673631771) (lf 117661166649416) (lf 32437673631771) (lf 32437673631771)) (lf 12685107357) (lf 16846151899) (lf 3187075))) (node (node (node (lf 1006706695) (lf 3424613) (lf 1006706695) (lf 1006706695)) (lf 319523) (lf 47834058006599) (lf 130307766132901)) (node (node (lf 96217938927759) (lf 92369446043676) (lf 96217938927759) (lf 96217938927759)) (lf 1417261) (lf 15906480269) (lf 140203907735783)) (node (node (lf 47830433718291) (lf 12080472116) (lf 47830433718291) (lf 47830433718291)) (lf 1098981675319574676) (lf 121510599237781) (lf 16577781943)) (node (node (lf 51129237069845) (lf 125359358771296) (lf 51129237069845) (lf 51129237069845)) (lf 106115691405471) (lf 123709890928797) (lf 3408153))) (node (node (node (lf 13356032135) (lf 3309935) (lf 13356032135) (lf 13356032135)) (lf 810742502202318980) (lf 8486430125394151096454) (lf 131407277777063)) (node (node (lf 7674638256168252833928) (lf 105563719991326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91277957943850287122137102) (lf 16040845519) (lf 13577312605488510795824)) (node (node (lf 100615582834823) (lf 139650191573046) (lf 100615582834823) (lf 100615582834823)) (lf 1107989974220062870) (lf 122610110881943) (lf 137455329968348)) (node (node (lf 86441664234464075638292494) (lf 17047576702) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 9371810785588751483038) (lf 69825364418591) (lf 3375405))) (node (node (node (lf 84122371432581) (lf 3244417) (lf 84122371432581) (lf 84122371432581)) (lf 127005875364007) (lf 119311039013001) (lf 132506789388457)) (node (node (lf 29139004465171) (lf 13422362659) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783057) (lf 123709085556937) (lf 13651140117477859147826)) (node (node (lf 10330320810210796666888) (lf 14228676692) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819341499) (lf 123709622493385) (lf 1148555360443678942)) (node (lf 1318945) (lf 1597507) (lf 8265145767599913156766) (lf 3260747)))) (node (node (node (node (lf 9463472261) (lf 3342685) (lf 9463472261) (lf 9463472261)) (lf 123705863938201) (lf 125908377215173) (lf 1013430876934635680)) (node (node (lf 112711552835717) (lf 109961363914776) (lf 112711552835717) (lf 112711552835717)) (lf 1044931881915957384) (lf 6241787981) (lf 132507057823917)) (node (node (lf 117110136316053) (lf 131952670539816) (lf 117110136316053) (lf 117110136316053)) (lf 12148170899) (lf 14698602707) (lf 7852564565)) (node (node (lf 102815008792731) (lf 139651399532616) (lf 102815008792731) (lf 102815008792731)) (lf 106115557073053) (lf 9224371956933029675162) (lf 3293443))) (node (node (node (lf 2617434119) (lf 3359079) (lf 2617434119) (lf 2617434119)) (lf 55528894308389) (lf 56630687948871) (lf 9003074085041039229092)) (node (node (lf 927828394321764486) (lf 10469531676) (lf 927828394321764486) (lf 927828394321764486)) (lf 12685025453) (lf 6376005711) (lf 140203907735727)) (node (node (lf 47830836371475) (lf 105565330604086) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 9003002018649834406084) (lf 13946306040904549089338)) (node (node (lf 88521223397525) (lf 131956428636256) (lf 88521223397525) (lf 88521223397525)) (lf 140200686117047) (lf 121510330736797) (lf 3522845))) (node (node (node (lf 40133315338247) (lf 3359091) (lf 40133315338247) (lf 40133315338247)) (lf 1026919682631049348) (lf 44535120453701) (lf 9076870068535266394278)) (node (node (lf 1812127763) (lf 123155906297886) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 1712209) (lf 132507192074449)) (node (node (lf 118208171532435) (lf 116561118134336) (lf 118208171532435) (lf 118208171532435)) (lf 450613) (lf 9076798002144061571270) (lf 1126034063100707004)) (node (lf 88521357615247) (lf 532541) (lf 123710025195679) (lf 3522871))) (node (node (node (lf 110512261111941) (lf 86871082516496) (lf 110512261111941) (lf 110512261111941)) (lf 1035927981531652230) (lf 8560262138234951729288) (lf 1080992019110461608)) (node (node (lf 46732801155093) (lf 15301640227) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833321) (lf 132505178579089) (lf 2007251)) (node (node (lf 88520954929289) (lf 15033983072) (lf 88520954929289) (lf 88520954929289)) (lf 12819325107) (lf 1008925627905638600) (lf 1148553160883421374)) (node (lf 53328528793629) (lf 811075) (lf 9371950412022486253726) (lf 3342673)))) (node (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (lf 106113677861009) (lf 125907840311429) (lf 15504023779)) (node (node (lf 918828892453732493) (lf 125354526933016) (lf 918828892453732493) (lf 918828892453732493)) (lf 10994736881380318609442) (lf 14027432133) (lf 15906676941)) (node (node (lf 117110136283269) (lf 12080144436) (lf 117110136283269) (lf 117110136283269)) (lf 3557187605) (lf 1744981) (lf 2007221)) (node (node (lf 120409073901723) (lf 15772319828) (lf 120409073901723) (lf 120409073901723)) (lf 12685058205) (lf 51132995575837) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3506535) (lf 10134560903) (lf 10134560903)) (lf 95119098552453) (lf 127008023060679) (lf 9003074085041038983332)) (node (node (lf 1187857) (lf 125354795368476) (lf 1187857) (lf 1187857)) (lf 11611185293) (lf 7449731087) (lf 140203773255855)) (node (node (lf 47832446984199) (lf 116560447045686) (lf 47832446984199) (lf 47832446984199)) (lf 11437260579116744491030) (lf 9003002017000365523092) (lf 17114816731)) (node (node (lf 121506840682645) (lf 139653278580836) (lf 121506840682645) (lf 121506840682645)) (lf 105015911309471) (lf 1826911) (lf 3326241))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 40134926016521) (lf 40134926016521)) (lf 88858040197222780681601030) (lf 1477224663142137864) (lf 9076870067985174806694)) (node (node (lf 12013707411) (lf 15771877406) (lf 12013707411) (lf 12013707411)) (lf 16040583343) (lf 53331750363153) (lf 1085498367919587536)) (node (node (lf 118209782210711) (lf 126456722931776) (lf 118209782210711) (lf 118209782210711)) (lf 532533) (lf 9076798002144061472918) (lf 8523833439)) (node (lf 122606352326807) (lf 106115691323553) (lf 140202833862863) (lf 3178821))) (node (node (node (lf 110512261243017) (lf 9664225296) (lf 110512261243017) (lf 110512261243017)) (lf 10920688686960707141640) (lf 12175328519692063703106) (lf 909419)) (node (node (lf 83417800140907063963435012) (lf 98967321215016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751733905) (lf 132506252353681) (lf 2023635)) (node (node (lf 119307280490633) (lf 1925187) (lf 119307280490633) (lf 119307280490633)) (lf 16845856923) (lf 6376104027) (lf 1040449)) (node (lf 53328528777233) (lf 1859779) (lf 123710025212121) (lf 3473749))))) (node (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (lf 88521357598865) (lf 46734143692805) (lf 123709890961569)) (node (node (lf 7379454317793767399556) (lf 10200834072) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 128104984289445) (lf 1794255) (lf 1925347)) (node (node (lf 117108525670547) (lf 109962437656616) (lf 117108525670547) (lf 117108525670547)) (lf 8855234388183685070992) (lf 5839167571) (lf 1859795)) (node (node (lf 972865490711134344) (lf 17046683715) (lf 972865490711134344) (lf 972865490711134344)) (lf 106115557187741) (lf 14967087323) (lf 7584096321))) (node (node (node (lf 13221798021) (lf 3342691) (lf 13221798021) (lf 13221798021)) (lf 8264866511433774596240) (lf 8412670170696942895236) (lf 13134604253569890156580)) (node (node (lf 43432789811215) (lf 139648178307096) (lf 43432789811215) (lf 43432789811215)) (lf 1925295) (lf 13758931085) (lf 62129856897103)) (node (node (lf 7822230220957683957892) (lf 123157382692916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 134702322458773) (lf 102762974726246480931749908) (lf 17114783959)) (node (node (lf 981886983818403986) (lf 15772336214) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823216705567) (lf 14832853149) (lf 3178773))) (node (node (node (lf 13355835527) (lf 3211631) (lf 13355835527) (lf 13355835527)) (lf 99517413499013) (lf 127007486173319) (lf 1612349146650951718)) (node (node (lf 7674638247921714299016) (lf 92369580261406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8707709976289488437388) (lf 14966972615) (lf 1974385)) (node (node (lf 87421443301511) (lf 12214689846) (lf 87421443301511) (lf 87421443301511)) (lf 1107989974220161190) (lf 1540282755446358038) (lf 16846135485)) (node (node (lf 1302559) (lf 16107044971) (lf 1302559) (lf 1302559)) (lf 140200551833759) (lf 52232909938719) (lf 3195179))) (node (node (node (lf 92919001325703) (lf 3441023) (lf 92919001325703) (lf 92919001325703)) (lf 127005875314855) (lf 128107132035271) (lf 132506789404841)) (node (node (lf 14161240211) (lf 12214255651) (lf 14161240211) (lf 14161240211)) (lf 106114751783081) (lf 132506252353743) (lf 1085497268139327664)) (node (node (lf 7896026205551489900678) (lf 13422362691) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 335897) (lf 123709622509769) (lf 140204578824383)) (node (lf 8191210140627843104918) (lf 869299194305052832) (lf 140202699579599) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (lf 123708011454623) (lf 97926681079912863791333380) (lf 1013431976714764448)) (node (node (lf 42333143965709) (lf 105563317338136) (lf 42333143965709) (lf 42333143965709)) (lf 1044931881915957412) (lf 1053962173398220994) (lf 13429734148749316948012)) (node (node (lf 117108525703317) (lf 125355600674856) (lf 117108525703317) (lf 117108525703317)) (lf 3557187603) (lf 14430150867) (lf 958565)) (node (node (lf 50029859676187) (lf 123158724870216) (lf 50029859676187) (lf 50029859676187)) (lf 106115557138605) (lf 14967070875) (lf 3195139))) (node (node (node (lf 4764803079) (lf 3457381) (lf 4764803079) (lf 4764803079)) (lf 417827) (lf 56630151028807) (lf 128108474179749)) (node (node (lf 113810124955783) (lf 98966515908636) (lf 113810124955783) (lf 113810124955783)) (lf 7315234853) (lf 8707854109071898083468) (lf 132507192058063)) (node (node (lf 47830836387863) (lf 15772057652) (lf 47830836387863) (lf 47830836387863)) (lf 1098977826827436180) (lf 134704738771141) (lf 16577650871)) (node (node (lf 51129505521685) (lf 126458870415456) (lf 51129505521685) (lf 51129505521685)) (lf 140200686117051) (lf 15101305037) (lf 3522841))) (node (node (node (lf 7305658333200028598407) (lf 3342703) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1026919682631073957) (lf 8486466154191170060422) (lf 128108608413863)) (node (node (lf 1204243) (lf 10603749406) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 14966972559) (lf 132507192107241)) (node (node (lf 118207768879239) (lf 12885450816) (lf 118207768879239) (lf 118207768879239)) (lf 9076653868811560468630) (lf 119311441649815) (lf 137455329968316)) (node (node (lf 86441664369572614550798358) (lf 139654083887216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9371806279240076607646) (lf 105785658228184424664121374) (lf 3522863))) (node (node (node (lf 92918464454789) (lf 3309953) (lf 92918464454789) (lf 92918464454789)) (lf 127005875298439) (lf 8560262142083443769540) (lf 128108474212521)) (node (node (lf 46731190509587) (lf 14227767331) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607919) (lf 132505178579145) (lf 2023669)) (node (node (lf 88520954929301) (lf 14362001475) (lf 88520954929301) (lf 88520954929301)) (lf 12685107379) (lf 123709622493337) (lf 1148555360443678910)) (node (lf 18144022470681) (lf 565315) (lf 9371954918371161194654) (lf 3293515)))) (node (node (node (node (lf 10000343173) (lf 3211615) (lf 10000343173) (lf 10000343173)) (lf 106113677893777) (lf 117111478853765) (lf 1859683)) (node (node (lf 774704907479523460) (lf 116558433779736) (lf 774704907479523460) (lf 774704907479523460)) (lf 1044931881915941000) (lf 6241755205) (lf 16175177933)) (node (node (lf 99516339626117) (lf 139649252048936) (lf 99516339626117) (lf 99516339626117)) (lf 12550856883) (lf 14430134419) (lf 7852433461)) (node (node (lf 120407060603027) (lf 117661971955796) (lf 120407060603027) (lf 120407060603027)) (lf 12953559213) (lf 1810525) (lf 3326211))) (node (node (node (lf 4764917767) (lf 3408231) (lf 4764917767) (lf 4764917767)) (lf 55528894341157) (lf 56630687883271) (lf 8707908163813707907236)) (node (node (lf 927837190414786694) (lf 13087506460) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686285) (lf 7449747535) (lf 132507191861423)) (node (node (lf 47832446984211) (lf 12214362166) (lf 47832446984211) (lf 47832446984211)) (lf 3691405351) (lf 8117540287063797563540) (lf 2089211)) (node (node (lf 103914654638235) (lf 139653010145376) (lf 103914654638235) (lf 103914654638235)) (lf 106115691307167) (lf 14832803997) (lf 3408159))) (node (node (node (lf 13745036271621) (lf 3391859) (lf 13745036271621) (lf 13745036271621)) (lf 1368103) (lf 1477224663142154308) (lf 8781695141208057757862)) (node (node (lf 82814444134824463330082835) (lf 125354929586206) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11745419407) (lf 44535523123217) (lf 132507191877809)) (node (node (lf 118209782145171) (lf 117660629778496) (lf 118209782145171) (lf 118209782145171)) (lf 532535) (lf 8191327264458147414166) (lf 134156258083004)) (node (lf 105014166282395) (lf 532513) (lf 123710025162959) (lf 3211577))) (node (node (node (lf 92919001391241) (lf 98965710602256) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 8560262142083443769480) (lf 1049465172316979368)) (node (node (lf 46731190509573) (lf 1925155) (lf 46731190509573) (lf 46731190509573)) (lf 106114751766673) (lf 132506252353737) (lf 2007219)) (node (node (lf 119307817394327) (lf 15301640259) (lf 119307817394327) (lf 119307817394327)) (lf 12819325083) (lf 1008925627905638552) (lf 9408965512754617893054)) (node (lf 18144022437905) (lf 1614019) (lf 1843297) (lf 3375445)))) (node (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (lf 123705863905425) (lf 125908377182341) (lf 1053968771944571074)) (node (node (lf 918828892453707908) (lf 126454038577176) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433773) (lf 14832771277) (lf 15906676909)) (node (node (lf 6641530511650192507012) (lf 13087703092) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4094074917) (lf 51132995510293) (lf 16443547861)) (node (node (lf 120409073868947) (lf 131955623329876) (lf 120409073868947) (lf 120409073868947)) (lf 12684992669) (lf 12839366271999406604316) (lf 3383707))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (lf 125905692598437) (lf 118210990497927) (lf 1892455)) (node (node (lf 44531361898505) (lf 126454307012636) (lf 44531361898505) (lf 44531361898505)) (lf 15906218149) (lf 14027448519) (lf 9372026984762366017742)) (node (node (lf 84022336846697872777953286) (lf 117659958689846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015642841239) (lf 9003002018649834291348) (lf 17114816699)) (node (node (lf 121506572181645) (lf 15435915366) (lf 121506572181645) (lf 121506572181645)) (lf 140200551866551) (lf 69825498701911) (lf 3211559))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 100617059377319) (lf 114912455614661) (lf 132506789404901)) (node (node (lf 14161191059) (lf 131951999451166) (lf 14161191059) (lf 14161191059)) (lf 16040452239) (lf 62127843385361) (lf 1085498367919587504)) (node (node (lf 118209782145159) (lf 12885778496) (lf 118209782145159) (lf 118209782145159)) (lf 434217) (lf 9076798001593970114710) (lf 8523735135)) (node (lf 122608365609119) (lf 106115557105825) (lf 123710025097375) (lf 3375433))) (node (node (node (lf 6198790635083801870468) (lf 123154966773776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 97318121824421) (lf 1695949) (lf 876643)) (node (node (lf 86321931657363) (lf 100066832859176) (lf 86321931657363) (lf 86321931657363)) (lf 132504104607913) (lf 8265082710607389065360) (lf 2023603)) (node (node (lf 119307817394313) (lf 1597547) (lf 119307817394313) (lf 119307817394313)) (lf 9224227824150620029082) (lf 8255152219) (lf 8523751521)) (node (lf 87046201075363972785569808) (lf 1613893) (lf 123710025212065) (lf 3490133))))) (node (node (node (node (node (lf 1597573) (lf 3473751) (lf 1597573) (lf 1597573)) (lf 106113677910169) (lf 55530236715013) (lf 123709890896033)) (node (node (lf 1155085) (lf 92369177608216) (lf 1155085) (lf 1155085)) (lf 128104447385737) (lf 1925327) (lf 2056427)) (node (node (lf 117110136283283) (lf 116559507521576) (lf 117110136283283) (lf 117110136283283)) (lf 8855301943827497320592) (lf 6107603027) (lf 1859763)) (node (node (lf 972865490711117960) (lf 17047249022) (lf 972865490711117960) (lf 972865490711117960)) (lf 12953559227) (lf 16846135515) (lf 1729451533659799616))) (node (node (node (lf 7231862348606289805445) (lf 3375461) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8265006124671624773776) (lf 8412670172895966150788) (lf 13134604257418382180388)) (node (node (lf 96216999387271) (lf 86871887822876) (lf 96216999387271) (lf 96216999387271)) (lf 1925307) (lf 15906611405) (lf 110620845065368920025317422)) (node (node (lf 7822230220957885309060) (lf 125356405981236) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 846776247694688404) (lf 12544308438262509764628) (lf 17114783927)) (node (node (lf 981886983952621714) (lf 131955757547606) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216672799) (lf 123709890928845) (lf 3211543))) (node (node (node (lf 11208417415) (lf 3244399) (lf 11208417415) (lf 11208417415)) (lf 125906229502117) (lf 127008023044231) (lf 128108608643271)) (node (node (lf 7674638256168252850316) (lf 98966650126366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1433647) (lf 16040714439) (lf 7584211053)) (node (node (lf 100615985504407) (lf 15772074038) (lf 100615985504407) (lf 100615985504407)) (lf 1107989974220161174) (lf 1540278906820018198) (lf 16443613405)) (node (node (lf 52228882915351) (lf 16108052592) (lf 52228882915351) (lf 52228882915351)) (lf 140200551768223) (lf 69825364418639) (lf 3244331))) (node (node (node (lf 110511187370119) (lf 3506559) (lf 110511187370119) (lf 110511187370119)) (lf 127004935774343) (lf 114912455614601) (lf 128108608430249)) (node (node (lf 7748434236364146507923) (lf 12885426211) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524493969) (lf 123709085573265) (lf 811091)) (node (node (lf 7896026205551422750854) (lf 13423370312) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11511056562061215858712) (lf 123709622509721) (lf 140204310388927)) (node (lf 8191210140627843104910) (lf 106115624206496) (lf 140202699579551) (lf 3195211)))) (node (node (node (node (lf 106662426886276) (lf 3178845) (lf 106662426886276) (lf 106662426886276)) (lf 88521223381137) (lf 117111747322053) (lf 1013431976714698912)) (node (node (lf 95118293082253) (lf 10201096216) (lf 95118293082253) (lf 95118293082253)) (lf 8560081976655523119240) (lf 1679437) (lf 16175177957)) (node (node (lf 99516071190661) (lf 11275165736) (lf 99516071190661) (lf 99516071190661)) (lf 12282405043) (lf 14698586323) (lf 958549)) (node (node (lf 10404369013426366930962) (lf 15772221512) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115557138589) (lf 14698569883) (lf 3227907))) (node (node (node (lf 2617368583) (lf 3506533) (lf 2617368583) (lf 2617368583)) (lf 811043) (lf 56630687899719) (lf 130307497435301)) (node (node (lf 113811198828687) (lf 100066027552796) (lf 113811198828687) (lf 113811198828687)) (lf 90673421238059478307602444) (lf 1695823) (lf 132507192058031)) (node (node (lf 47830433718279) (lf 131953475846196) (lf 47830433718279) (lf 47830433718279)) (lf 9002857884217955877012) (lf 121510330671253) (lf 2056315)) (node (node (lf 85837127663781805736280084) (lf 15033262176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115691372719) (lf 15101304989) (lf 3162395))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (lf 1026915284316102788) (lf 8486466157489704943750) (lf 131407143297191)) (node (node (lf 1543675923) (lf 109961766567966) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 16040714383) (lf 132507192107217)) (node (node (lf 118209782161559) (lf 13087801408) (lf 118209782161559) (lf 118209782161559)) (lf 3691421737) (lf 122609976533143) (lf 137455329837244)) (node (lf 86441664369572614550765582) (lf 1581121) (lf 123710025195735) (lf 3522869))) (node (node (node (lf 92919001325701) (lf 83572547584016) (lf 92919001325701) (lf 92919001325701)) (lf 819750800968704134) (lf 7969930299079227113608) (lf 132506789159081)) (node (node (lf 46732801122323) (lf 14362001443) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849681) (lf 132506252353741) (lf 2056437)) (node (node (lf 84122774184073) (lf 14362894422) (lf 84122774184073) (lf 84122774184073)) (lf 12685107355) (lf 119311307448473) (lf 1148555360443547838)) (node (lf 18144022470673) (lf 581699) (lf 9371954918371161129118) (lf 3342667)))) (node (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (lf 123705863938193) (lf 125907571875973) (lf 6913040483)) (node (node (lf 918820095555379332) (lf 117657945423896) (lf 918820095555379332) (lf 918820095555379332)) (lf 385069) (lf 7315628109) (lf 16175177901)) (node (node (lf 117108525670533) (lf 100067638165556) (lf 117108525670533) (lf 117108525670533)) (lf 12282388627) (lf 14698569875) (lf 2007269)) (node (node (lf 120409073885339) (lf 123159530176596) (lf 120409073885339) (lf 120409073885339)) (lf 12953559197) (lf 51133398294557) (lf 3350935))) (node (node (node (lf 4765048839) (lf 3424615) (lf 4765048839) (lf 4765048839)) (lf 55528894275589) (lf 118211393167559) (lf 9003056068993060733092)) (node (node (lf 927837191354318991) (lf 109961632350236) (lf 927837191354318991) (lf 927837191354318991)) (lf 15906250925) (lf 6375989319) (lf 140203773452495)) (node (node (lf 47830836371463) (lf 13087719478) (lf 47830836371463) (lf 47830836371463)) (lf 4228309031) (lf 9003002018649834406036) (lf 2056411)) (node (node (lf 121508719730843) (lf 15772450916) (lf 121508719730843) (lf 121508719730843)) (lf 140200686117039) (lf 14832738461) (lf 3440927))) (node (node (node (lf 40133315338245) (lf 3252619) (lf 40133315338245) (lf 40133315338245)) (lf 56627600613383) (lf 1477220814650114056) (lf 9076843046387410583718)) (node (node (lf 10134659219) (lf 126454441230366) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 53331750395921) (lf 132507057856721)) (node (node (lf 100615985488007) (lf 123158187999296) (lf 100615985488007) (lf 100615985488007)) (lf 450601) (lf 9076798002144061571222) (lf 2089087)) (node (lf 88521357582479) (lf 106115691421873) (lf 140202833862871) (lf 3350935))) (node (node (node (lf 110511187435657) (lf 100065222246416) (lf 110511187435657) (lf 110511187435657)) (lf 2751782949) (lf 8560262142083443753096) (lf 1080992019110232232)) (node (node (lf 46732801187861) (lf 16107044899) (lf 46732801187861) (lf 46732801187861)) (lf 132504104607917) (lf 123709085524113) (lf 2056439)) (node (node (lf 88520954912905) (lf 15435874371) (lf 88520954912905) (lf 88520954912905)) (lf 16845889723) (lf 977398781112287384) (lf 1040497)) (node (lf 53328528793617) (lf 1630403) (lf 6510338141) (lf 3391829)))) (node (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (lf 123708011454617) (lf 8412670172896167502018) (lf 1876069)) (node (node (lf 1171471) (lf 10201423896) (lf 1171471) (lf 1171471)) (lf 1532077) (lf 15906513101) (lf 15906480301)) (node (node (lf 7822122132367603810436) (lf 109963242962996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557072917) (lf 12544308438262509879364) (lf 16443547829)) (node (node (lf 837756402579759250) (lf 139652204838996) (lf 837756402579759250) (lf 837756402579759250)) (lf 7084401006900703232156) (lf 123709890978005) (lf 3211529))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (lf 99517145063557) (lf 127007083520135) (lf 1612349146651181126)) (node (node (lf 44532435656713) (lf 15771861020) (lf 44532435656713) (lf 44532435656713)) (lf 12684992653) (lf 14966989007) (lf 8855513644349823500462)) (node (node (lf 87421443301523) (lf 123157516910646) (lf 87421443301523) (lf 87421443301523)) (lf 105015642742935) (lf 1761367) (lf 16846119099)) (node (node (lf 8117288054694580748428) (lf 15772467302) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 140200551866527) (lf 53332690001951) (lf 3227943))) (node (node (node (lf 84122371432583) (lf 3309947) (lf 84122371432583) (lf 84122371432583)) (lf 96218610196615) (lf 119310502125765) (lf 128108608659657)) (node (node (lf 10403111059) (lf 139648580960286) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715618958) (lf 101553901350691461298487312) (lf 8892402629997261095088)) (node (node (lf 6715326495144419672198) (lf 15772155968) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 434201) (lf 123709622509781) (lf 8523735103)) (node (lf 122608365592719) (lf 869299194305052832) (lf 140202833862815) (lf 3408201))) (node (node (node (lf 7379382255801213173892) (lf 139647641436176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 92919941079177) (lf 1679555) (lf 1007723)) (node (node (lf 99516071190675) (lf 105564391079976) (lf 99516071190675) (lf 99516071190675)) (lf 132503030800529) (lf 8855378520966094717072) (lf 2056419)) (node (node (lf 720660063086346376) (lf 1925315) (lf 720660063086346376) (lf 720660063086346376)) (lf 1548349) (lf 6241869851) (lf 925793)) (node (lf 88521357631641) (lf 46734412161093) (lf 123710025179297) (lf 3539285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f233fc67f0e65 0x150a399c36106aa 0x1ac00749cf885e 0x1bf41a5406b80be) (w 0x1bd419843438686 0xc3c1a34327864e 0x45411f83268697 0x274e282854493a3)) (q (w 0x27561d683b70551 0x275e0338071001d 0x1d42414c8611051 0xcaa3a8c7550dde) (w 0x17942a94755871e 0x218c40049d98e4a 0xd324eec7dd13b7 0xaa41e1876d05ae))) (q (q (w 0x277e3a8838b073a 0x18d631a86f10c75 0x194a31dc2dd0169 0x3124f0c6fd0e0e) (w 0x278e246809d0152 0x279637d87010ed5 0x14dc34780230845 0x1c6439b874b0a66)) (q (w 0x3640cf49e78a1e 0x69a4f5c1b313d3 0x27b60df81c306de 0x14d23d4c9db0f51) (w 0x14da29ac53d0de6 0x14f638c874b0e02 0x27be38c87350e95 0x155a4f8c5050a41)))) (q (q (q (w 0x43c00749f38e4a 0x4e42a349f581fe 0x156a4fcc50513ef 0x10dc2aac5550df6) (w 0x1bb4195455b8baa 0x46c20a853893f7 0x24bc347892693fb 0x280637b874a93ff)) (q (w 0xeae1d583b50551 0x18fa1dac2070309 0x15bc4904a038c2e 0x1cd43a74a05923e) (w 0x28260898536940f 0x282e40088630fe9 0x283610f820711a5 0x15b44854a0f830a))) (q (q (w 0x1c6c5034a11920e 0x148a50ac3911427 0x1c3c2a18a179416 0x214c3754a198a0a) (w 0x177c306479d8f3a 0x1cd41cc874e90a7 0x28761e382a89437 0x287e4c6856f132d)) (q (w 0x287c2b8856d1311 0x26342b489a0943f 0x159c2b8898a9443 0x283c4ab4a219442) (w 0x87c10488ca941f 0x132507c185141e 0x21444034a23887a 0x1db2513c839144b))))) (q (q (q (q (w 0x28a639a83b30d56 0xd1a515c3c50685 0x1fda516c727078a 0x28c640d8a2f90c2) (w 0x23fc4a8866d12b1 0x28d634786309467 0x28de4a8856f12a5 0xd1a40fc821103d)) (q (w 0x28b44994a398e5a 0x10ec2ac4a3b92c6 0x1ec442c87f8947b 0x14960d885250f63) (w 0x17e23fcc5d90aad 0x28c638785271462 0x103c2994a3f8b32 0x25442b889569483))) (q (q (w 0x264c2b889b49487 0x291e39a874c948b 0xaa2504c7211411 0x292611c8241136e) (w 0x24ea525c43d0aa9 0x292a526c9390ade 0x1ce41be4a4f8bae 0x294e10888a694a3)) (q (w 0xaa209ec7a70279 0x103c29a47a785e2 0x295e17e83e894ab 0x184a52cc1ff03c5) (w 0x1a3c3a84a5b89ea 0x1bd4381874c94bb 0x298638c892094bf 0x298e4988113133d)))) (q (q (q (w 0x2672530c71b14c1 0x1fb2532c92f0226 0xa6c23d87c9102e 0x1a0c35982a88f93) (w 0xd22533c387072a 0xc4c1954a6984c6 0xbf41f04a6b820e 0x29be21e800e94db)) (q (w 0x1c6c538c3910e9d 0x149e387852694e7 0x29d610383b907cd 0x29de108810b1231) (w 0x14da53cc6f30ab1 0x28544614a7b8a1a 0x29dc45888ad14fb 0x29fe393834694ef))) (q (q (w 0xd0a540c04b0521 0x2a161d88a8384c6 0xf82543c3b903d1 0x2a261c8823913aa) (w 0x1d3a545c2630099 0xaa2546c39b0e36 0x1c6429b4a8f8e72 0x126c23a4a918b6a)) (q (w 0xac41544a9388e6 0x2a5e34a8750952b 0x21443fd4a998b6e 0x18942918a9b905a) (w 0x2a7e39a8a8c953b 0x3a550c58d0bdd 0xe6c1954aa3862e 0x2a9e12e8342954b)))))) (q (q (q (q (q (w 0x1ff2554c3bd0551 0x87c48c47fd9042 0xfdc5374aab924a 0x265c10f895294df) (w 0x268410f8954955b 0x2ac617e8294955f 0x255a559c7090ab1 0x234a55ac2130422)) (q (w 0x1d4255bc21303fe 0x173c5254ab98d12 0x2af615b82a89577 0x20ca55fc5d90aa9) (w 0x1a3c36d483390c6 0x1bec38483489583 0x2b1639b85929587 0xd22563c5ad0c11))) (q (q (w 0x177c3084ac98e4e 0x16bc5464acb8412 0x2b3e26386c2959b 0xd22568c2b1060d) (w 0x994395843f1546 0x1614250848c9547 0x2b4e3088613098a 0xa4c14883c315a1)) (q (w 0x1bd43a54ad18686 0x164a4efc9df15ab 0x228a0cac517032a 0x8e414a4ad78f02) (w 0xbcc3724ad985e2 0x177c5434adb8d2e 0x1bdc3a74a87841a 0x2b7e396834895bb)))) (q (q (q (w 0x19bc14a82bd0db9 0xc3c38d8aa495c3 0x52c0a0800e954b 0x19bc17e829295c7) (w 0x261c571894a95cb 0x8441cb83e895cf 0x2bae084818695d3 0x3a39fc73f0e15)) (q (w 0x1cd43b54aed81ae 0x2bc642b878e95df 0xaa2579c0010f8e 0x1fa257ac3890732) (w 0x2bc623d800115e2 0x150a57bc2450659 0x21843ef4af98b7a 0x2bf622a8afb8fee))) (q (q (w 0x18c2036c06d0529 0xe741544aff8d36 0x1e5c3ca438b8716 0x1e5e18980e68f2b) (w 0xaa2580c6e70c41 0xcb419583bb0572 0x2022581c30f0696 0x1f463e88b059042)) (q (w 0xaa2081c1031549 0x4545524b07862a 0x2c2e39b870a9613 0x1c542cc80f70a41) (w 0x2c3e1d483e2961b 0x2c464ac840312a1 0xaa2589c5050a85 0x20843f14b158e7a))))) (q (q (q (q (w 0x1eb63cd87ac8fc7 0x22b258bc4030a3d 0x1e3c0004b1981e2 0xb341f0478f8f22) (w 0x144c39f479185a6 0x247c20189269637 0x25042018938963b 0x9ac5838346963f)) (q (w 0x2c8e01284249643 0x1c2a592c30f0651 0x1e6c3e94b2786ee 0x2ca613082a88fa7) (w 0xa6a3cdc79b0f9d 0x1f7c22a47cf95e6 0x2cae1238b2495e7 0x11ea3e3c7c70535))) (q (q (w 0xe0c15447e98fd2 0x213e428884e965b 0x1152597c8290fbd 0xae41954b318fc6) (w 0x2cd642887e09667 0x149a58cc0f31631 0x18ca3ccc7990fee 0x28bc3d54b378d3a)) (q (w 0x1e2c3c480009673 0x1e2e1d9876c8f13 0x148258ac6871629 0xc541be4b399672) (w 0x40c584800e9677 0x2cfe39a876c967b 0x3a5a0c41d0c6d 0x216c3d74b43804a)))) (q (q (q (w 0x2d1620e85348f5f 0x2d1e28883170e15 0x23fa5a4c3bf0ee9 0x14da5a5c93304ca) (w 0x2a6c2904b4d8b6a 0x14342ab4b4f8c46 0xdec1bc870a96a3 0x2d2639e8b4896a7)) (q (w 0x61a5aac2d50169 0x4a42a34b5780f6 0xcec3e8854696b3 0x2d6e3ee84548fa3) (w 0x1462596c38d1659 0x143429c4b5d81c2 0x2d8628a870a96bf 0x1b725b1c863104d))) (q (q (w 0x93a5b2c6e3093e 0xfa408a8b678562 0x8641c7832b0652 0xf8410683cc822b) (w 0xac414e829f07d2 0x2da61958021049e 0x35c1238115023d 0xaa41958b250042)) (q (w 0x1c2a5b5c30f165a 0x122c342897f16ba 0x172c2a44b5d8d0e 0x1b9c31f4b6d885e) (w 0x1a744ea4b6f8a8e 0x1cd41c8874d07c6 0x1c0c158832896e3 0x5aa5b9c2b70e9a))))))) (q (q (q (q (q (q (w 0x27ea3d4cb6d0f52 0x1bb41878b250042 0x62c0c687c896eb 0x11cc27a867296ef) (w 0x2de62b2867388de 0xf2a432c85910c9 0x5825bdc29d053e 0x116a5bec0050006)) (q (w 0x17542a94afb95f6 0x144c2e7855296ff 0x55428a85589703 0x192c3724b838e5a) (w 0x175c3b74b858dc2 0x15625c3c72d0766 0xf8a5c4c55d0bfe 0x282c2904b8b841a))) (q (q (w 0xe4c1544b8d93a6 0x177c3b74b8f870a 0x2e4e3d6816a9723 0x148a59ccb3902d5) (w 0x25645888b958e26 0x2e6651d88ca972f 0x2e6e3228a270a8d 0x2e66094812d1731)) (q (w 0xa7c188824f0651 0x2da65b48328973b 0x1f863f08a250a8d 0xd22512c8611069) (w 0x1b025cfc0490096 0x2cbc22b4ba1898e 0x190c13b86229747 0x2e96373864284ef)))) (q (q (q (w 0x115a3f0c7e108ad 0x2c443f049dd93ba 0x194a3f0c4510a0a 0xb4c1384ba78c36) (w 0x2eae01e81849753 0xd241a38b9f1751 0x4925d4c14f0ab2 0xf40c281830426)) (q (w 0xb4c13880090006 0x151a5d6c349068e 0x141421789f11416 0x61c00b832c975f) (w 0x20ec3214bb1821e 0x2ece40486e91042 0x1f425dac6a30f15 0x184a3e8c5471766))) (q (q (w 0x160a5d9c5ad09d6 0x21644154583831a 0x2ede344874c9057 0x20de3b18865106d) (w 0xf8c1f482f70755 0x20e6428883890cb 0x148a3fbca250fed 0x28962288505163a)) (q (w 0x18425dcc5d90c21 0x2dda5ddc4e50baa 0x28c3e74bbd8146 0x73c0c581890142) (w 0xd223e7c1ef039a 0x2025dfc2550252 0x6041a4803d002a 0x21444164bc1830a))))) (q (q (q (q (w 0x61400a8180905b 0x60407f806a9787 0xf9a035c21d030a 0x1c0c1954bc5859a) (w 0x1654074874f178f 0x189a5e4c51f0a46 0xcac1188703176e 0xadc1f44bb78662)) (q (w 0x1d3c25386050d42 0xbdc1544bcb8e9a 0xf8c1f483a9075e 0x2f3e1358344979b) (w 0x14dc29a80e11685 0xd741c888889687 0x8642d4811e97a3 0x27ec06b83e30e9e))) (q (q (w 0xd0c37686f716ea 0xc3c1d78791068a 0xd7444483571116 0x16a42d7811e97a7) (w 0x2f5600180090e9e 0xcaa5ebc3a90551 0xc3c37686f717aa 0xd7444483571116)) (q (w 0x1d442d48b6a97b3 0x222413a8b25057a 0xaa41ab888b06ba 0xea438d8bd31142) (w 0xc3c5ec83450692 0xd7444483571116 0x1c9c1d9834496d7 0x2dd457689fa97b3)))) (q (q (q (w 0x2bb618783450686 0x2c945bac2bd0e99 0x2f7637686f717b7 0x58438d80d70655) (w 0x1c6c5924bdf8a7e 0x225c0aa800f048a 0xaa45ee834917be 0x2dac57683b10752)) (q (w 0x222c18788a11122 0x2f4c1ae888906ae 0x2dae302855695db 0x228a5eec55f16a1) (w 0x9c45c28bdf8eee 0x16a4303811f0012 0x9143a8811507d2 0xcac12382b1057a))) (q (q (w 0xaa41878275164a 0xea438d88a51142 0x22241ab888b0766 0x2f445768bd306ba) (w 0x5400b8326822b 0xd7438d8888970b 0x1cac06b834a97c3 0x2f96138800f17c7)) (q (w 0x11c1a586f717a9 0x2c94195802117ca 0x2f4c576811517c2 0x2224445830f17a2) (w 0x2244446835d06ae 0xf8a08ac36504ea 0x9ba576c391043e 0x2f46169833f008e)))))) (q (q (q (q (q (w 0x2dc439a82f71795 0x1d325e9c3e913aa 0xddc5ce8be18d1e 0x1ddc4a48865079a) (w 0xf40c28bd31296 0x251c1378b2d0006 0x9d45e882d3043e 0x2f96340874c97a3)) (q (w 0xfa415882a90d0e 0xea410f8391164a 0xb4c1ab8bd117cf 0xebc5f34aed95da) (w 0x2d8e5b1880097a3 0x100c2a38be78c4a 0xcaa5f4c617085e 0xd0c0b88beb8722))) (q (q (w 0x2bb6576830f17a2 0x30a5f6c357128d 0x274182848d0152 0x1a6c34785a10c06) (w 0x1d3c087817b13ea 0xddc1958b690e9a 0xb3c5b982a90622 0x87c1c883e917a6)) (q (w 0xb3c54a4b69926e 0xcc418883e9152b 0xe3c08583318656 0x87c13a835716d2) (w 0x2f4e1c883e296d3 0x2bb45f6821f16d2 0x2da6089853895db 0x2f4610f8bd117a5)))) (q (q (q (w 0x1a3c18284e70185 0x93c246809d0082 0xb3c15b816f13ea 0xcc419485ad0b42) (w 0x1d3c3a683e907c6 0x2f4e10f8391159a 0x1d34347806b0609 0xc441bb8b9d17a6)) (q (w 0x43c1678b730552 0xe441f1833107d2 0x9d41ab821f126e 0xca2576cbed15da) (w 0xcb25e9c6f10e0e 0x2da25f7c6f10e0e 0x184a5f8c7210a1a 0x1e540004bf3893e))) (q (q (w 0x6c40458b768f2b 0x15520f7c1ef035e 0xb6c3704bf58b9e 0x2fe62eb855497ef) (w 0x2cb25fdc05b08b5 0x1c6c5764bfd85da 0x2ffe1d48a9495db 0x2bb638d8bd115d9)) (q (w 0x2cb25e8c26d0691 0x30061f483e7075e 0xf2a601c42f0fa1 0x1aac13843cb86d6) (w 0x1c9c3b683450d66 0x2aa61e18aa8980b 0x301e38f82490659 0x147c604c1ab0399))))) (q (q (q (q (w 0x21643fa87b70a46 0x1514400880510c6 0x302e38985050806 0xd125a1c5a91685) (w 0xf0c3b68c0d85ae 0xd22607c7270e6a 0x3046187834b05a6 0x3c01f803909a1)) (q (w 0x68c24680e70d6a 0x16b42d086070bfa 0x9da01cc68f0e96 0x218c41088271076) (w 0x9de30b88011012 0x1a5c1a586f70e99 0x30441544c1396f6 0x305e37b8739182b))) (q (q (w 0x304c127868f0e9a 0x19ca609c30f0652 0x185c4a886430852 0x9ac13d895b00b6) (w 0x16e4ac827504aa 0xabc27a86890dc1 0x1f3c605808b12a2 0x257c1d08a9505b6)) (q (w 0x8c44ae894d11ce 0x3b42c18af08117 0x12bc29082570eb2 0x113c2ca86430c7e) (w 0x13d4237874b0852 0x188c4a884090d12 0x256c30b8be90c4a 0x22c1a286f70e56)))) (q (q (q (w 0x1edc406883b00b6 0x1f0c3e587f5104e 0x258443188591042 0x1ddc40088051012) (w 0xaa44a9850513a6 0x8c401283891686 0xdfc38d832d15ee 0x2534473895f129e)) (q (w 0x1c34008812912ba 0x7ac1878c0712b2 0x16e4aa85cb1162 0x16c045c71b0655) (w 0x303c154405b861e 0x257c38d8af70712 0xd841ab8933061e 0xd5c499830f0116))) (q (q (w 0x185c320425786c2 0xabe3958bce84f7 0xe843af827b12b6 0x20843db883b0f9e) (w 0x274c402880910b2 0xe245a182a912a6 0x253c38d832d15ee 0x25744a688e712be)) (q (w 0x301c4ac80110252 0x22c2e588b1061e 0x258c02d827905c6 0x8740b9887904ae) (w 0x25540a388cb0426 0x52c4fa8ae3029e 0xd5c499830f129e 0x2ec202dc36115da)))))))) (q (q (q (q (q (q (q (w 0x253c571805b0e36 0xd841ab8933061e 0x1cac1a5405b95da 0xd2c60883ca84af) (w 0xb8e3bb896084f3 0x304437b86fb0072 0x257c4a783890552 0x5c12782130412)) (q (w 0xcb415c82750306 0x256201cc30f0656 0x9de344868f04ee 0x16543bb874b12c2) (w 0x200443187f50a42 0x141402684290a86 0x256c4aa82d90b96 0x1bdc395872d0686))) (q (q (w 0xd5c4998c1104d2 0xb8a1e5c70f06c2 0x9d41e58af51826 0x232c1ab893312be) (w 0x27d44a9875706c2 0x3a4087811302ee 0xd5c499894f0072 0x2bb41b0820900b6)) (q (w 0x2ccc19640398e36 0x19ce15e8a468b07 0x2aa418783990652 0x1d664af87270696) (w 0x1d623e1c5d713e5 0x24cc01c89630e36 0x16c576836106ae 0x18e434786768073)))) (q (q (q (w 0x28641fe8b110c6e 0x2bd41e088cb0b96 0x10bc074895f0646 0xb8a33bc95112b6) (w 0x1d3415e824f0d1e 0x19de18786770652 0x1cac396896312aa 0x1bb437b86f90e4e)) (q (w 0x254c01e8bc10686 0x3fc08989f513ae 0xe40c081851786 0x24cc187805b00d6) (w 0x9d41b08357129e 0xc0b3403995da 0xd5c499405b800a 0xe841a2406b86c2))) (q (q (w 0x256c605872b04d6 0x2e5c28f8be9035a 0x22c43fa823115ea 0x2cf4431832d0656) (w 0x2c442a288010e36 0x232c60385cb12b2 0x51c0a5817115c6 0x257c4a7830f0252)) (q (w 0x7a23acc5050e1e 0x1f2e1e0834305aa 0x16ec2e588cb0412 0x200616683428f9f) (w 0x123435a86e1152a 0x1d2c2d685a10c06 0x150c3bb896104ee 0x1cac4ad842f0f9e))))) (q (q (q (q (w 0x2bd41c48c110dee 0xc3c38d832d0656 0x1414387895f129e 0x254c2b389550eb2) (w 0x1ac2fa8a430ada 0x9de57680390ae2 0x7141e58af51825 0xf2e38d875704ea)) (q (w 0x1d4433a86030dc9 0xaa41948697048e 0x30441dd826d15ea 0x1c6c187834b0692) (w 0x2bd45b982a88f9f 0xd2c60887cf0776 0x17ec3a747cf8e36 0x9a40218af503d2))) (q (q (w 0x1be439586770686 0xf2c46587cf0dee 0x257c13a877712c2 0x254c2b389550eb2) (w 0x1ac2fa8a430ada 0x43c0bc80e90ae2 0x9dc4fa803902f6 0x9de38d8aed129e)) (q (w 0xaf41e5caa90695 0xcac1948a4702e2 0xc3c38d8c0f15ea 0x185c32146778e4e) (w 0x258a3e7c42f0eb3 0x1ac4af82770cee 0x9e201ccaed0072 0xc3c1958c111606)))) (q (q (q (w 0xf2e39383ca84ef 0xd2a01cc3610071 0x452402c3b30e4e 0x303c57a40398072) (w 0x2c543b64115861e 0x14e4209824e9013 0x240b1480d865a 0xeac1f3416382ca)) (q (w 0x11c1a24165841a 0xe242cc1611043 0x16a429b403986c2 0x27d63bb893093af) (w 0x1c9c4fa4ae3967e 0xbb4168892f15c6 0xe1c15483af07ce 0x17d45558919072a))) (q (q (w 0xe41ae892d06c2 0xe541c382a895c7 0x2bde4fa892e95db 0x24641f18bcd0766) (w 0x24b41b085f51556 0x2b8e571803906ba 0x2c0e57682d1167d 0xf9a599c7030ed9)) (q (w 0x2e32400c3af1002 0x6429c4b3d8a0a 0x2e361d883429687 0x245a3dcc7d90f71) (w 0x2b8c5e0c35d06ae 0xd944444ae38072 0xe45718bcf86ba 0x1dbc3598b148073)))))) (q (q (q (q (q (w 0x1e044e64ae38ee6 0x51c5164c138ef6 0x28745714c19861e 0x287639186ab1692) (w 0x2d266008bfd1799 0x1d2c5fec6ff0c71 0xaa41df876e9837 0x1c0c5f24c1d962a)) (q (w 0xf8c195833117cb 0x1bdc3b943318722 0x2a3c3a747718ee2 0xc4c0b3477396e6) (w 0xaec1274167861e 0x133c31d42bb803a 0x10e0218b548c77 0x1af2361c6830d85))) (q (q (w 0xfdc22746bd8d06 0x1afe34186be889f 0x1872225c3f70895 0xfdc224461d87f6) (w 0x107e1fa841e8893 0x109a28cc3f90a31 0xfd4210442787ea 0x108e1fa84228843)) (q (w 0x156a212c3f50849 0xfdc226455b8aca 0x1b0634186c0889b 0x2b3a350c6810d41) (w 0xfd45914acf8d06 0x2fc62b18bf09647 0x1d525d0c6831741 0x19e434647558216)))) (q (q (q (w 0x27ee37e89fa8d1b 0x1032115c22b04b5 0x19ec354425b87da 0x1a9e33d86a6881b) (w 0x286a30cc67d0c31 0x159452746a98e36 0x293e0ab8a849437 0x2d02542c717166d)) (q (w 0x1c845b44b378e3a 0x2da60968b6c9683 0x2dca5b6c7171835 0xbcc5704b738732) (w 0x2b4e1fa8ad295c3 0x2e62590c72b1641 0x12244f34b998262 0x2a8e1fb8aa293cf))) (q (q (w 0x277a5b8c71716e1 0x2c4f149df8e6a 0x2f2638d8bc893c7 0x25dbc71b176d) (w 0x1e3400047938f26 0x1e363d080d48003 0xa6a06ac7a301a9 0x1f34165429b8f8a)) (q (w 0x1e863f2847a8597 0x11ea3d1c7e708f5 0x1fb423d47c58fd6 0x11ee3f7847a8f9b) (w 0x186224cc7f10931 0x21543754619904a 0x19fe42f867e8dd7 0x1baa3c6c8630f19))))) (q (q (q (q (w 0x214424c46eb90c2 0x1ece3ec87b28933 0xb2a06ac7d901a9 0x216c42142cb8fb2) (w 0x1e8642d87a08fb3 0xa6a000c85d0001 0x21743d1429b90ba 0x1efe42b87be8f47)) (q (w 0x1e4a3e2c8490f89 0x205c3e64793902e 0x1eee3eb87ba8f9b 0x3a3ebc97f001d) (w 0xfe400744838906 0xfd61fa800e87f3 0x3a3f2c8e9001d 0xfac00747e792fa))) (q (q (w 0xfde1fb800e87d7 0x3a1fdc3fb001d 0x1224007447f88fe 0x1fae481800e8913) (w 0x3a3f6c967001d 0x253c00747ef92d6 0x205e4c3800e8fe3 0x3a412c983001d)) (q (w 0x24dc007484392de 0x21464bc800e9093 0x3a42ac891001d 0x2474007485792e6) (w 0x3e45a800e90b7 0x1232006c00d0919 0x2c2464007800e 0x123611786188017)))) (q (q (q (w 0xd0a30cc71b16e5 0x12044f3485d9642 0x21861eb8b0290bf 0x277a431c72d1751) (w 0xc4f148918e4e 0x2c00383f8916b 0x14444f286b111d3 0x52c0a087f09207)) (q (w 0x240c2ed88e8923b 0x144428786810d2a 0x1c642d485370a7a 0x160c00b824e91d3) (w 0x5041fa4903865a 0x1cac32b49378296 0x60a4b3c265129f 0x176c005496b80b6))) (q (q (w 0xb043a7496f8ba2 0x1c044bcc6a112e7 0x1c6429b85350946 0xc1a4bec5a90a7a) (w 0x2aa453f497f859e 0x30140a58a7e9307 0x11d24c3c6ef0dea 0x26624efc4f50cde)) (q (w 0x245a4ccc70f0e1a 0x24a24f1c35506b6 0x1b724f3c91f085e 0xf22581c6650d56) (w 0x1cd4577876f05b6 0x17242e287cc9643 0x26ec201899296e7 0x306e11f832c9753))))))) (q (q (q (q (q (q (w 0xfe260fc71b061e 0x1d2a610cac304c6 0x1394304497992f2 0x249a612c5db1847) (w 0x25e2613c70d0e22 0x1cd4614c5330946 0x30ae2d4871913de 0x1c4c20580890a49)) (q (w 0xc340c4878c8a4b 0xd141de8a948f1b 0x19944f082930522 0x30b613287270d56) (w 0x30be355866513c1 0x2940e68bbd039d 0x5043f54bbd839e 0x50442d4c318296))) (q (q (w 0x9943294c338296 0x30de1db83e6986b 0x2f5a430caed10c2 0xfa41f182eb05ea) (w 0x30ee1d783e69873 0x30f661c8aed05d6 0x302430c86107c5 0xca261fc2cf05b2)) (q (w 0x2e741888c418042 0x186416782a9173b 0x310e19883e907c6 0xaee19382bb0385) (w 0x141e284850715e1 0x1892284c0f10a4d 0x3a437383270462 0x2bc638985270a3e)))) (q (q (q (w 0x2bc2622c2bd0d41 0x3112578ca2f1052 0x1d3c1948c45894e 0x311e37b86fd0e9a) (w 0x2a3a624c5bb0ab9 0x2a3e3a8874f056e 0x310a625c7350edd 0x93a621c3910e36)) (q (w 0xca41958021057a 0x31363a8874f0e06 0x2e761888b9d0655 0xbae17a82eb0551) (w 0x1daa17ac7010ab1 0x312a627c6a30b76 0x1a245234c518e4a 0xfcc4ba89850c42))) (q (q (w 0xee44644c5387da 0xecc46f4c559296 0x1a8262acc550762 0x1ce43a74c57894e) (w 0x179c1dc8c5098b3 0x3176252809c98b7 0x276262fc4a70e9d 0x16c45204c61886e)) (q (w 0x2c00687f098c7 0x2c40b4c65800e 0xf7a633c9cb000e 0x57440b4c698762) (w 0x292e0ac8a4a98d7 0x147a4fec72113f9 0x291a636c3f107da 0x20f43464c6f8d2e))))) (q (q (q (q (w 0xcaa3d0c6790f42 0x1aac577483d861e 0x31ce1e28c4a98e3 0x31d634182d715e9) (w 0x141a63bc0350c85 0x31b429085270812 0x31ee1c8832698f3 0x31f638d83911079)) (q (w 0x1dba63bc03318ed 0x1cd41e287250bce 0x31fe46589631266 0x1882640c6ab0dc5) (w 0xe446294c838c2e 0x291a629c94d0e36 0x2c92642c71b0722 0x25da643c71b0722))) (q (q (w 0x26044a689851452 0x32261d983e09453 0x322e24a84970c4d 0x32364ae8a151391) (w 0x2612647c4970c41 0x324e4a68c91942a 0x31da64ac43b0ca1 0x143429d4c778c2e)) (q (w 0x326601283f4992f 0xd3264dc4db08b5 0x1a5c1274c9d84d6 0x32863bc89ba993f) (w 0x258a651c72d0695 0x1de44c94ca58ef2 0x32a63bc899e994f 0x2732655c2ed0551)))) (q (q (q (w 0xda40c74cad8ef2 0x15720c7c1cb039e 0x31921b4c34d0096 0x19f43104c6592be) (w 0x1ac457746798cf2 0x1c6c1cc8c6e995f 0x32ce2538a469963 0xfda65acb9d0551)) (q (w 0x9ac3294cb7801a 0x2c4214cb98d5e 0x32ee4d2800d000e 0xf8265ec3af07c1) (w 0x160c4064cbf8762 0x27f43908313020e 0x10f40ae8558901b 0x2aa43b74cc18e5a))) (q (q (w 0x32d2661c7351962 0x27545714cb595ea 0xbb44ea8808998b 0x10ec23a480985ee) (w 0x14e42508422998f 0x140838cc98a6e 0x333639c874c9997 0x314457782db1839)) (q (w 0x1abc32c4ccf9962 0x334e34b874c99a3 0x57a66ac2a915ea 0x326266bc5530092) (w 0x1c2114cd98016 0x272c0068c6699b7 0x207640e85f898cf 0x32aa66ec5b10015)))))) (q (q (q (q (q (w 0x1dac4e54cab85ee 0x275266fc6830d0e 0x6ec08f4ce19962 0x339665583e099c7) (w 0x32da673c30107d1 0x209265bc437087a 0x33a64e3800d0016 0x11ca675c10707ed)) (q (w 0x1872549ca93084e 0x64236461d8d0a 0x31041954ced88ea 0x33be16d86be9883) (w 0x11ba678cc5115de 0x335c4f94cf38076 0x10f40ae855499af 0x33de28a83f899eb))) (q (q (w 0x27ba67cc6b30ed9 0x1db267dc6950b62 0x339267ec6b3078e 0x327c1944ce5973a) (w 0x1bdc37e874d1882 0x326e02c8c9a993f 0x108a67fcc6d12d1 0x12c431f4d018946)) (q (w 0x211420644b1896a 0xfb422a8964896b 0x9741a2484587de 0x34162f085529a07) (w 0x112a683c70f1679 0x1462324c649098e 0x42c1954d0981c2 0x343627086109a17)))) (q (q (q (w 0x133416c80410171 0x12a40de809c9a1f 0x30c06482b50036 0x61c0c28d0f0037) (w 0x13dc03b86110c26 0x1ddc48940c38ae2 0x2bb448a8bcd037b 0xd4c47e83af0766)) (q (w 0x343e4888c4311f6 0x61407f80670fd5 0x2ec46188d118302 0x1ccc47d830f0e36) (w 0xddc3a64d1386b6 0x186418282a90d1e 0x24441c883e9059e 0x30c45d64d158e2e))) (q (q (w 0x18cc31c865f082e 0x16a437b86ff0e06 0x1a741588a8f0e9a 0xea457682a907d2) (w 0x23ec1a988fd075e 0x343c06187171a2a 0x15c44888d1311fe 0x1c408781868187)) (q (w 0xcc2687cd11175b 0x1c9c59f43318e36 0x23f43bb89151a23 0xb4447d891306a6) (w 0xe1c57683911956 0x344c47f83e307ce 0x30e2b889110186 0xd0c0f284cd16a9))))) (q (q (q (q (w 0x36447f83b103c2 0x1dc47d87eb06b6 0x6040c28d0f00ce 0x1faa03bc1471786) (w 0x2eb4687813f028a 0x1dc47e835311f6 0x245203bc5710186 0x244408a80c38ef6)) (q (w 0x23fc38d830f0656 0x1d3a0f0c16d043e 0x1dec47f4b558bfa 0x4545ed4d0f843e) (w 0x343c48a89830e6a 0x786187871b03c2 0x23fc399835b11f6 0x1de4888077043e))) (q (q (w 0x2c9418786731305 0x24440f046738e36 0x30e430c830483c3 0xe445a48c011002) (w 0x4543394bdb9222 0x24445ed88ff0186 0x172c60540c383c2 0x23fc48a81f10746)) (q (w 0x19dc50888ab121a 0x2c24603890918fa 0x53c462810f1762 0x30c09481471862) (w 0x2444187871b03c2 0x1de03b89050bea 0x1d2a061c5a90a69 0x2404041e18d1e)))) (q (q (q (w 0xf8a1d1c185024a 0x51c1d8880115da 0xecc39388608ce7 0x19dc0de89148cef) (w 0x32ac61d41bd9222 0x21865e6838715da 0xd6c47f821f037a 0x1de488807711f6)) (q (w 0x17c05484e70035 0xf8c3f58d150016 0xe4462180ff021e 0x16b42d089110662) (w 0x6c1a988fa8037 0x1dca00dc07711fa 0xe441f183e9059e 0x6c1a988fb0e36))) (q (q (w 0x6e03b88fd1222 0x6c054c73311fd 0x87c054401b80ee 0x2f4200dc0770036) (w 0xd4c47e40778e56 0x1c8c35588088153 0x1cce2018456837b 0x15642ea803f0895)) (q (w 0x5243fc48098aae 0x1a4437247f98ace 0x1b9c19c8642921b 0x276c41985430a92) (w 0x2c263bc89149423 0x60a5d8c35b11fd 0x155a5e8c349007a 0x1b445234bdb829e))))))))) (q (q (q (q (q (q (q (q (w 0x2cfc3598aed07c2 0x244c39389871863 0x24443bc877f122a 0x2c224c3c01b1216) (w 0x6c48589870766 0x53c5618558930f 0x261e4c38bb09613 0x2a25d8c06707f1)) (q (w 0x1e0c48540a9930e 0x131422549878036 0x291c3478ce49873 0x244c38d839119c2) (w 0x1de43bf8d0f922a 0x4e44e94d139222 0x261c68988fe9a2b 0x6c48580a911f6))) (q (q (w 0x261e64f8c468153 0x327e0c0803b030d 0x23fa689cbef0c6d 0x1e0c3bc877f1a1e) (w 0x1f6c12d4d0f9222 0x18ec3ba425b8f12 0x345e2c1824e8fb7 0xf8a05ac0b503d1)) (q (w 0x1f6a68cc3970422 0x2e944e747db8e06 0x1a4c1238632974b 0x34761dc83e29a37) (w 0x20a4291831f0c49 0x2c5a68fc713145e 0x273c5058b178e26 0x348e30d86329a43)))) (q (q (q (w 0x1562606c2db1819 0xd7c47d4d258a1a 0x2a44438d0f1a4f 0x34a66708c309a1f) (w 0x1422695c4d30dc1 0x10bc2a445098806 0x34be1ac88fc9a5b 0x9ac35c8b3317b1)) (q (w 0x34c602382709667 0x34ce1cb85b5140d 0xd1406b80470fd5 0xadc1f04d35868e) (w 0x1524513863e9a6f 0x34ee28685329a73 0x2c5269ec36311fd 0x2aa43b8876f181a))) (q (q (w 0x35062018a9c9a7f 0xc3c6208d351079 0x15ac20985329a6b 0x276c4198b6e9a87) (w 0xecc3938d3496df 0x1c6c05488871a5e 0xaf460a4d458722 0x1d3c3a886f70e72)) (q (w 0x23f43028d47964a 0xe44054888706b2 0x343c48589110e36 0x4b42e58b3c9a93) (w 0x35c6a44d4b9212 0x343c4858219023e 0x23f441e830f1882 0x1c6c054888706b2))))) (q (q (q (q (w 0x2ffc6004d498722 0x2c944888d4907c6 0x2a4443835911fa 0x352a600c71b0722) (w 0x261c2ca85fd0aae 0x47c06b80dd0ea2 0xfa412382bd0432 0xea454a82a9118a)) (q (w 0x2c9448883af0762 0x20f4074830f1882 0x2a444383910e36 0x343c48589070e1e) (w 0x30066a289151802 0x35c1a182cd04e1 0x1cac10c811f0012 0x300469a83e307c2))) (q (q (w 0x2a4187883d1882 0xe4438d8d0f1216 0x9c605488871a5e 0x221a5ffcbff1649) (w 0x1d42600c0a91a5e 0x13d43724d2f8b52 0xaa415e8d2e9a8b 0x300459283af0752)) (q (w 0x9c41c8871b1222 0x2b72600cd0f1216 0xd6447e8d350b52 0x242c05488871802) (w 0x9c41c8871b1a1e 0x2b761108c3c84e3 0x2a444382711a4d 0x30060ae8d2484e3)))) (q (q (q (w 0x34f2580cb010a45 0x2a4138c88704e2 0x30f620185268153 0x1822687c6170c45) (w 0x1842693c5d509c2 0x34f62b28d3589ea 0x2f5a098c1310a8d 0x2a525ebc3e1197a)) (q (w 0x35261f483e306ea 0x352e29980230a6d 0x3262575c06f15d5 0x3536193832b0626) (w 0x4c26a7c0d907d5 0x1dc2098c3f107de 0x26041db8d518d66 0x354e3bc877f130a))) (q (q (w 0x35563b882dd03d1 0x2bb26a7c1111a9d 0x16443a7897b1aa6 0xfaa6a9c5890b1a) (w 0xd4c48d4d57821e 0x354e6a9871b1ab3 0xfac06c80df0301 0x13ec35f4d5b975a)) (q (w 0x1dc439182dd0c76 0x261454383b91722 0x27e43ad8129119a 0x276c3ce8b130a8e) (w 0x2d6c1f983f107de 0x25a44b2860f09a6 0x159c2b6857112da 0xfbc18587110c1a)))))) (q (q (q (q (q (w 0x87c2c8848507da 0x16342c48d5312e2 0xfbc22a430b926a 0x3a4198475b87da) (w 0x1d6c3ef8a2f0a46 0x15c44b489650e1e 0x183c30684d30ada 0x16242c683ed07e2)) (q (w 0x15b450449f9843e 0xc2c4fc891a950f 0xc2e49a8d5312e2 0x27e627a85650c11) (w 0xc2c589c359111d 0x105429a430b926a 0x13ec3074b5b822e 0x35761aa894c9aa7))) (q (q (w 0xd5449a4d5f926a 0xc2e1858d5e9ac3 0x27de1f883ef13ed 0xc9a6b1c62512e9) (w 0x1aac3b54d658482 0x1e0c4a64d678e46 0x35ae3c189709ad3 0x682048c09113d9)) (q (w 0x32524f6c2130412 0x176c3b84c958e52 0x341ba86b11adb 0x16bc2d681a10346) (w 0x27dc5058c6c9adf 0x1c1f54a0b8e1e 0x35ce2728d71801a 0x35626bac41708dd)))) (q (q (q (w 0x35de06c83eb021e 0xdbc6bcc37507c5 0xc9a6bdc21f034a 0x6dc10f8d499a92) (w 0x35fe2ea8d0c9afb 0x25ec6bd8d7d1ab1 0x2cd422b4d7b9aee 0x15c463689650ff6)) (q (w 0x37c0bf8181009e 0xfbc10f8d771af6 0x25a4387859507da 0x5fc02784569aef) (w 0x1d6c26d887b0436 0xcc23adc3ed07de 0x165450588cd040e 0xcaa43dc0d912d2))) (q (q (w 0x81c0d1871b070e 0x25b42b48d5b0422 0x2cd43ad896510f6 0x35dc4b88c6d0ff6) (w 0x3644b4870f0b2a 0x1d6e6ac80e301be 0x21ee1b7838f0349 0xc9c11882491ac5)) (q (w 0xd4c48d810f10f6 0x1fec416875b07d6 0xfb44b4870f18da 0x24023adc59507e6) (w 0xc9c11f8d5b86ae 0x21ee6a783eb10f6 0x1c8443d80e317d5 0x1a3c523487b9a9e))))) (q (q (q (q (w 0x84410381a097d7 0x358e39485589a9f 0xfcc1f682330c49 0x21ec6ac42338e22) (w 0x357c49a830b0eb6 0x1d6e1cb87508617 0x22cc43dc2fd15d1 0xbf453a4d779302)) (q (w 0x35f610381809af7 0x33fa6c0c07b0305 0x8444b888b30b32 0x28f26c1c969043e) (w 0xe5c3a74a3d8e52 0x16643bf8d769b0b 0x35ce2778d729aef 0x355a648c7791921))) (q (q (w 0x87c1984d5781b2 0x355c64889711b0f 0x357c49a83531236 0x104c29c430b8616) (w 0x357e3bc89709aaf 0xc2e49a830b1625 0x362635885e90ee1 0x1cd46c5c3950e99)) (q (w 0x275a6c6c69d0e2e 0x26c0134d8f8e32 0x364e39a8cfc9b23 0x1562273c4e70c21) (w 0x2af26cac557098a 0x25ec1f183e9059e 0xfc41f78546957b 0x156426285ee9b2f)))) (q (q (q (w 0x1d40bf4d998aae 0x128429c4205840a 0xbfc0654d9b8a6e 0x35ce4bd8d728197) (w 0xdee1bd83750edd 0x36762a980490aad 0x15526cfc4a30d41 0x2c0ac8da18886)) (q (w 0x242d785ad0342 0x369634786329b47 0x108a6d3c0470ab1 0x7a26d4c68f0d2a) (w 0x36ae00489ed028a 0x33be3b58cef0edd 0x355a6d6c0650525 0x1c646314d578e3a))) (q (q (w 0x36be286856118c7 0x36c639c85910349 0x2d3638c810d1699 0x34a26d9c3ab07bd) (w 0xd4c48d8d298e36 0x29744ba4db592f6 0x22cc48d8233072e 0x35dc2cc8c911202)) (q (w 0x28bc4148c6d0b2a 0x31b63bf89810e1e 0x1c943bf8db51301 0x32443bc89849923) (w 0x3562648c9351ad2 0x1e0c4a68d778722 0x150c2dd8cc49b6b 0x1a5c50388030dda))))))) (q (q (q (q (q (q (w 0x25344c0898518da 0xfbc3c1877f0ef2 0x36d43a883f112f6 0x25346a78d1c98db) (w 0x6dc0d24d1d86aa 0x2be44c28d1d06de 0x33fc46687f513b6 0x31b42ca85891416)) (q (w 0x146c00483f107de 0x5fa0dbc96d0e1e 0x246c03282070226 0xd541a98901129a) (w 0x282e4b4814506ae 0x6841b78589140d 0x261438c8d33033e 0x282c3c1894d0ef2))) (q (q (w 0x2464881b712d2 0x24d458989350616 0x25345388d58836f 0x24d42d487191ac2) (w 0x246d881b712e2 0x285c0984a0b8616 0x4c61f683f101e2 0x211250bc71703c1)) (q (w 0x183c30684d30ae2 0x2b46d54a71843e 0x16b40d2800b06ea 0x27dc4668a710b12) (w 0x1fec2dd89db166a 0xfbc2918a190fea 0x241f683f112f6 0x22cc3878131111e)))) (q (q (q (w 0x246c1c88d4893ef 0x87c4fb80e901ee 0x1c3c098888f12f6 0x282c4b48d5d1166) (w 0x6dc4b889350616 0x1d446bc8abc8263 0x16bc6b0894d072e 0x6dc4b881310426)) (q (w 0x682098c9351626 0x333a4fbc58d0bb2 0x2c4c49a4a0b8e4a 0x1bdc3808d9c94e3) (w 0x2fce5f98750957b 0x69c00585af06de 0x17642ea89f713da 0x159c004897b0b1a))) (q (q (w 0x27b46d1860c834f 0x27b62b3800912f6 0x25324fbc21f0c19 0x26144fb8c6d8ef6) (w 0x27b42c785890f86 0x29c42b3814d034e 0x25c4185813112da 0x17645254131836e)) (q (w 0x5346cb896c834f 0x104423741b78252 0xd6449a430b89d6 0x292e17e86e493db) (w 0xe4439a8b711795 0x1ddc48d89850e36 0x32464bd898106a6 0x246c667c39114ad))))) (q (q (q (q (w 0x87c1ab83530036 0x183a648c21f1922 0x32446ae4cff8412 0x324649a89ed111e) (w 0x347649a821f1ab9 0x29c20f0c73503c1 0x2c6b94a719a3a 0x1cdc27784e51a3b)) (q (w 0x25ec347874b0c26 0xc4c28a80e69a93 0x2a6aec14301fe 0x223a55dc55b1576) (w 0xd541ac894d043e 0x35c60058d709ac3 0x35ce14682d307cd 0x34726bcc68f1999))) (q (q (w 0x347624e84e512f6 0xd544a68ccf1ab5 0x35c2538c93514e2 0xb3c3704ccf92f6) (w 0x365e0a68da09ae3 0x53421e830b1575 0x19b46ad430b80ce 0x61402382909577)) (q (w 0xd5c00d8d610482 0x11da00dc0671576 0x24d26d0c4e11576 0x16842c94abb9576) (w 0xfac12486370dfe 0x4c46ae85130b9e 0x6c6d08ccf0e3e 0x368e55d89351922)))) (q (q (q (w 0x1c2c39187771309 0x1cdc1f583130a2e 0x113c30d86370492 0x333c55d84731b46) (w 0x260400d8da10e3e 0x2aee49a8c9114e2 0x9c25484ab16d9 0x35741f5810f0492)) (q (w 0x11bc23b865f089e 0x4c46d08abb09d6 0x4c664889350036 0x356a55dc7811299) (w 0x3fc189832d0482 0x1c7c098841707d6 0x6e49a8c910036 0x356a098c5111aad))) (q (q (w 0x6e49a801b00f6 0x2db63c087771925 0x6e49a801b1625 0x2c4a649c5cf1589) (w 0x324449a897d0226 0x314a6adca710036 0x1fec1aa8777105a 0x1c341f683f10a46)) (q (w 0x356c4b480e912ea 0x24d400d8a711302 0x2aee10f8aba8037 0x2aec3c083311299) (w 0x6c55dca711302 0x2db200dc9351626 0x2aec4474b138b52 0x35840c249ed93da)))))) (q (q (q (q (q (w 0xfac0db8457009e 0x43c07f89db166a 0x148c44787f50ff6 0x2c4c4b4870f06b2) (w 0x6c4b289ed01d2 0xfc41f78a711302 0x6e648893507da 0x24d20dbc71717c1)) (q (w 0x6e00d891b06a6 0x164a4b2c7191a65 0x1dc24f6c5d10e76 0xfda538c4bf0982) (w 0x1c043a54abb9b3a 0x126c24f85331627 0x87c4a64b6d8e32 0x17ca5f0c77b0c26))) (q (q (w 0x144c6ce4c538412 0x34ce08083ea9923 0x34ca51ec5151479 0x1ec4814d338222) (w 0x356e39a81b69207 0x11b26b0c4e30dc5 0x10dc27186690826 0x368e35a86dc9b43)) (q (w 0x1b6a6d5c2750ce9 0x12fc2374db18d62 0x36d60a6855500ce 0x1b826dbc44b0aa5) (w 0x33846ac4db994e2 0xd5c48082fd07c2 0x1e0c4a6893512f6 0x1de44c2877f1302)))) (q (q (q (w 0x25346bb801b12e2 0x6c4b889350f06 0x44c2b18a7a8037 0x29ee2098d3a926b) (w 0x18c269dc5130aad 0x1c5c6184d598e0a 0x25344c089850766 0x25ec3c1877f0ef2)) (q (w 0x36ee39a8b869aef 0xd226bbcd770035 0x13d423b4dbd862e 0x35dc39389849b7f) (w 0x25c46bbc01b0ef2 0x370e10f86769b83 0x1e043bb894d130a 0x21826e2c01b12f6))) (q (q (w 0x333a6e3c01b12f6 0x16b42d08d1d1b62 0x261438b868f1a92 0x26046e3894d0ef6) (w 0x17f469f4d1d9b8a 0x18c43a582b90e0e 0x1cd434781b70c6a 0x1dec4c287270e2e)) (q (w 0x260468e821f129a 0x347600d897b1b8a 0x612098c1010261 0x36c60a58d4980ce) (w 0x2f4268ecd1d1b81 0xe44b84bd18296 0x1dfc6e289709b83 0x37026e4c9811b8b))))) (q (q (q (q (w 0x372e4808dc19aee 0x34746e289810cd6 0x3736396834c9a3b 0x21826e7c35b1235) (w 0x1dec4b8894d043e 0x25ec3bb89811aee 0x371c6e44dd18036 0x333a6e9c21f1b8f)) (q (w 0x16b42d0876b0d62 0x1cd4347874b0bf6 0x25343c089810e2e 0x1c9c6bb89711ba6) (w 0x1c5c0f04ccf8036 0x3744667898483c3 0x1de45144ccf9a3a 0x6c4bb872b0f06))) (q (q (w 0x95451588cc92ef 0x1d644c285bf0252 0x20cc57c85430a8e 0x6c1f883ef13b6) (w 0x1c643938c30919b 0x26141d98dc71b06 0x1fd43c18779129a 0x25ec3868977119a)) (q (w 0x1dfc466c9810036 0x28ae66789751453 0x2ed257cc3b30685 0x25344c2863f0e6a) (w 0x1e0c3bf877912ee 0xfcc1f787f51066 0x35a25dac01b0e5a 0x148c07481811b06)))) (q (q (q (w 0x53c1f683f1176a 0x2ed64b4870d0036 0x1de44c283b31299 0x2612667c01b0f06) (w 0x1de44a689811862 0xd1c37a87830efe 0x53c396897b199e 0x28ae515896d0036)) (q (w 0x34761ad8dd31299 0x360e5158d6992e2 0x371e2d487190a65 0xdf26e8c5a913dd) (w 0x2aa450985d11ade 0x32c408a8cc319aa 0x1c9c39a8c19181e 0x26043bd871b130a))) (q (q (w 0x25ec6e98dc5129a 0x246c1878a2b12e2 0xd22515c01b1b06 0x1c841964d6f84ca) (w 0x31b44c24d838226 0x6041e5821f18db 0x360c2c18025126e 0x28ac4bd81130e42)) (q (w 0x2e0a6eac01b061e 0x2f440c18c9908c2 0x2dea230c14f0e5a 0x98c6d8824f043e) (w 0x32641858a1b034e 0x25ec012846101fe 0x1cb41a4834b1456 0xc2e00d814f061e)))))))) (q (q (q (q (q (q (q (w 0x1bcc10f82790651 0x330450d81a71b62 0x9e60a7872d061e 0x118600c80230305) (w 0x2c2250dc36b0ea1 0x2c26396803d007e 0x2d425e8c4810bdd 0x23344b64b518e5a)) (q (w 0x375e2b6856312e2 0x2b8a6b5c56d1ad5 0x128c34b896f1552 0x16a4474874b1a66) (w 0x25c44c087270e6a 0x1dec3c18781130a 0x1c64515801b12f6 0x44c63e4d6b9ad6))) (q (q (w 0x25346e98d5e9bb3 0x34dc5234d5f9ad6 0xb5c57682a91a6f 0x2cfc1a38343062a) (w 0x357c4c287270766 0x6c4bd8d6b129a 0x373c4a64d5f8e32 0x61c4b8821f1baa)) (q (w 0x21143648dd7119a 0x201c4148b350c42 0xfbc38685471006 0x4a41f983ed07e2) (w 0x52c699814f12da 0x105420e89750032 0x28ac00d8d5f126e 0xc3c38f832c8d93)))) (q (q (q (w 0x90407f832c908b 0x1ec0c248cd8e3e 0x25326afc5711a67 0x35dc6b44d6b86b6) (w 0x6c18b88cd1236 0x35aa6b4cdc11202 0x35a41f54d6b843e 0x347668e891a9ad3)) (q (w 0x6c0118025108a 0x35de6bb89711456 0x2a5455483a918d9 0xd0c1488293047a) (w 0x24dc6b4826300ca 0x25ec6e089011aee 0x3722636ca2b0036 0x31b66e58c6d0cd6))) (q (q (w 0x25d436485691769 0x28a44b64bb598da 0x28a66368975176a 0x2ed6187871b0659) (w 0x148c07b8d699236 0x200c1098a2f1166 0x640118547030e 0x50449b896d1932)) (q (w 0xfbc094814f0296 0x28ac00d83ed07e2 0x15c436489690e1e 0x60a00cca2912e2) (w 0x16ec30448b39206 0xfb41f78a191207 0x25b418582789aef 0x3a407f83eb1aee))))) (q (q (q (q (w 0x12844b4871b1166 0x6423084270936 0x1b2451489710ae2 0x6c1878a2b18da) (w 0x15c46b5818084f3 0x246c00c8a2912e2 0x1da453f430b84f2 0x19bc36d8985062e)) (q (w 0x18244c08be1024a 0x1ec0c28dc50426 0x1fec41682331202 0x246c18580e90a46) (w 0x1284251849b04f2 0x15c400c8461084e 0xfb41f88a2912e2 0x25a43878a2b0036))) (q (q (w 0x6663689750d92 0x8c5918bb50035 0x1b246368019084a 0x2cfa119cd1d1456) (w 0x20d431f87270d46 0x333c68f8977130a 0xfc41f78dc50ef2 0x25a400d83f307da)) (q (w 0x25c43648c6d12ea 0x2c8c0118d690466 0x6c6368019084a 0x1daa00cc6c91456) (w 0x176c65742338bae 0xc2e120884484f3 0x11b467684a3084d 0x1b741768aec87d7)))) (q (q (q (w 0x1fba230c68f036e 0x266c0058007001a 0x155c2238cf68d93 0xca23f7c7290aaa) (w 0x1e9a422c2410622 0xba436e47a785ca 0x24063a8838b0d5e 0x25a613082e90525)) (q (w 0x113a4b6c72b0689 0x11b423b84c7007e 0x8c297842692eb 0x2606391865092ef) (w 0x8aa514c39b1161 0xb2631f86430592 0x1e52515c61b12cd 0x21525f0c0ef01f2))) (q (q (w 0x2284003800b001a 0x1444083879698db 0x16842898c928f2f 0x32be1ba81a49927) (w 0x333e27084eb0015 0xaa267bcaa91a21 0x1d2c1608d1186d6 0x1c6744d1d8e9e)) (q (w 0x4c1454ce9938e 0x541454013803a 0x1c7453d401d8042 0x1c942898d0494f7) (w 0x78e65781e29a0b 0x32be03d856f030d 0x15526b4c10f0b05 0x28aa6b5c14f0ace)))))) (q (q (q (q (q (w 0xe5c3a646618cc2 0x2902515c6f10dfe 0x133c35f4a418b4e 0x1f3433f4d7785ba) (w 0x1f362828be88cff 0x10bc3e78a270a91 0x2fa60878c06944f 0x15626e0c3af1a05)) (q (w 0x46c60d4dc5829e 0x5745344dc98e42 0xa0455483449b97 0xc3c47a832d0b06) (w 0xd944424dcf8e4e 0x37562eb8d6a9ba7 0x8bc11484030c49 0x376e1b288e09baf))) (q (q (w 0x2f5a6eec77911f1 0xe446438239050a 0x52c1a4428591ea 0x3fc08787e504c6) (w 0x1c6c18787271b9e 0x377e3c188e69b9f 0x6dc65a4de1850a 0x23d408a8c0f1962)) (q (w 0x32d639a871b061e 0x32d46f1c77f11ed 0x23826f0cddd1bc2 0x378447882850072) (w 0x37963bd88f8850b 0x37926f3c10f183d 0x5043f24dcf9b9e 0x373c4704de98296)))) (q (q (q (w 0x239c1b18039110a 0xa166f088f1050a 0x2ffc6e7c77b11cd 0xd0c14982910646) (w 0x43c3f2826300ca 0x1bb414288f501fe 0x239a6f0c72711f2 0x37843bd8deb98fa)) (q (w 0x306a6f0c72711f2 0x1bb46f08de9021e 0x379c6f44c1b861e 0xa541598d109bc3) (w 0x23d411f806f064e 0x9dc37980e69bdb 0xf2c15483a906ea 0x37b43f28bb50472))) (q (q (w 0xd2c608828511ea 0xc3c6f0834904c6 0x43c3f24bb59836 0x98c5da8ded81fe) (w 0xc3c60d8de10692 0xaa430e8b26976b 0x23d419282390482 0xdac38d8328964f)) (q (w 0xe641944c1b861e 0x306c154871b1bc3 0x304447a80dd164e 0xc3c1a482650696) (w 0x37be38d8c40964f 0xa5460d82a90566 0x2c9c3f2823f002a 0xd24608834b04c6))))) (q (q (q (q (w 0x2c9e142830f11ea 0x306e11f80150521 0x2ffc5548de511cd 0xa4c19283230472) (w 0x306c3f2803b0522 0x35c14288f5067e 0xd8c64388e6864b 0xd1402387e5047e)) (q (w 0xc3c59380d7064a 0x23da192cbb5110a 0x1dec47382fd0eee 0x306c3f2803b0526) (w 0x23e414280d70682 0x2f5a142c3250e4e 0x8e43bb88f705fa 0x1c9c47c88f50646))) (q (q (w 0xebc5534341864a 0xd041948b2d164f 0xc94376830f11ea 0x13c14a4285850a) (w 0x23e41428dce8683 0x582142c3250e4e 0x2212192c26301be 0xa146f58bb506c6)) (q (w 0x2ed62b789fc850b 0x238463e836111cd 0x9ac5d34bd7850a 0x22141428dda974f) (w 0xebc6f483429837 0xd8444288e7021e 0x2f5c14288e106ca 0x9a46f68dd29bb7)))) (q (q (q (w 0xa144708bd71bb6 0x2f5e2fe818084d3 0x9a613488f515e9 0xaf447883cb1bb9) (w 0x1e74397874d0072 0x14142ca85210fea 0x37a44768d470e1e 0xca462080e90226)) (q (w 0x23d4116871b0656 0xa14470830f045e 0x32d447b422f84d2 0xa143bc877f11f2) (w 0x23841178dd28f3b 0x1c3f2422f850a 0x16842ed896f001a 0x1c9c5098cc30b5a))) (q (q (w 0x1e0447c88f111ee 0x9a447a877b0f06 0x159c584818484d3 0x23c40a7821f1bda) (w 0x23bc3ce8c1b18fa 0x8be13488e7045e 0x9a638d85a91269 0xa1639285d71895)) (q (w 0x8bc472835711c1 0x306e350874c8f3b 0xddc4228cb58b5a 0x186417287a70ee6) (w 0x87c1f483e314ae 0x1e741aa88e70722 0x1c6c11788e511ea 0x2c00687e48ee7))))))) (q (q (q (q (q (q (w 0xd64472479d800e 0x8be3b98885045e 0xf8a3b9c2471509 0x15846ab4d47840e) (w 0x1c8c59f4dd38a1a 0xbf46724ddb8d56 0x23d41c883e1036e 0x1cd447a8ce10e36)) (q (w 0x8bc47888f91bbe 0x339611788f10ef2 0x378a6efc39107c1 0x8be11788f119ca) (w 0x3342672c4a30841 0x44c6574cd184c2 0x14444064caf843e 0x36ce1038db2901b))) (q (q (w 0x379638f83831089 0x37a60a5806502fd 0x15ac2d582190c25 0x1ac46b04deb89ea) (w 0x1bc11d82949ac3 0x9743d387e50552 0xd0c18b831504c6 0x37b61d988f514fe)) (q (w 0x22126f8c3150689 0xd7c4714df386be 0x2c3c3d34df5845e 0x2c3e47a8ae90422) (w 0x19dc47b877711f1 0xd4c47288f510c2 0x8bc471835b11ce 0x23c458688a89bef)))) (q (q (q (w 0x239c6fb821f0422 0x37e611788e306b6 0x37e252dc57114b5 0x37e66fa88850a0a) (w 0x23944738397161d 0xd741a9835b11c2 0x1a82587c22f11c6 0x2d5a255c4ab0586)) (q (w 0xdfc1f04b578ae2 0x23dc19083b305fa 0x1de43bf80f711f2 0x87c10888f11152) (w 0x238447288e7110a 0xd4c1ad835f1bee 0x1c54114822d06ba 0x8a63cd822f11c6))) (q (q (w 0x1d3a116cdf90ffe 0x82442947158b5e 0x37de3598aec90a7 0x23dc39a8461036e) (w 0x23d43bc877f11f2 0x1c9c1d98c3088c3 0x1dfc47c88f71bf3 0x23d43c188e70ef2)) (q (w 0x37f625f86129bf7 0x25e26ffc21f13ee 0x17cc28787371a86 0x21845b684bf09fe) (w 0x27dc33986130cee 0x1c6447a821f15ba 0x184a339c5a90ada 0x2e9a700c4f50ad6))))) (q (q (q (q (w 0xecc59f4ba78e56 0x1f92702c7271c07 0x36b403781731b7a 0x199439582650526) (w 0x37ec47847e585fa 0x239447388850ce6 0x1c641a9835b06be 0x8bc471822d11da)) (q (w 0xadc350422d8a7e 0x36f603781868ce7 0x375a3cec8f50f39 0x375e11788e30e22) (w 0x28f2703c77f11e1 0x13043ce4a3d8286 0x1dac30885a10b5a 0x1cd42eb821f13ee))) (q (q (w 0x1e0447c88e70e4a 0x23bc3bf88f10eee 0x1b0a704c8f7045a 0x382e36e86e50982) (w 0xebc1d482a90d2e 0x9745764e0d91ea 0x3834707c3e10686 0x21846f682fd0fca)) (q (w 0x238447288e7029e 0x23d41ae835306b6 0x8b4477822f11c6 0x8a441847e59c12) (w 0x239c23088f31bae 0x23b42b388f10f06 0x1f942b488eb0ac6 0x1082114c22d11de)))) (q (q (q (w 0x13bc3724461804a 0x8a46f947e58d2a 0x312a114c22f11c6 0x16b45f94ded8742) (w 0x20043ce8aed17e7 0x159c2ea821f0b9e 0x239c47a8de311e2 0xd4c472814f06b6)) (q (w 0x37d4442822f11c6 0x30826f1c22d11de 0x87c2ab8bc30a2a 0x23bc0a7872d0ace) (w 0x378c7038e09845a 0xd6c47088e511ce 0x37d4442835d06a6 0x23de11788e311ee))) (q (q (w 0x53c2ab86f31bf5 0x23c411688ef0e5a 0x378c1a988e49bc7 0x30f26f1c22f11c6) (w 0x16644798dd71536 0x2384454866b01ee 0x23b4475835d161e 0x23c46f185630ad2)) (q (w 0x8b4477822f11c6 0x239a114c8f70452 0xd6c47088e51c12 0x8bc471835d06a6) (w 0x87427d86109153 0x8a6454822891d7 0x143438c855f13ad 0x238c1148df29153)))))) (q (q (q (q (q (w 0xe5c54c4229845e 0x383c1d98ddc91db 0x239447382fd029e 0xd741a9835b11c2) (w 0x23bc11788e311ea 0x37d444288f7045a 0x184c10f8dce845f 0x23e43ce85ad09de)) (q (w 0x159c2eb85d50b9e 0x37d4442822f11e2 0x8b447788f70452 0x6600c888e8453) (w 0x25da116c3f30919 0x15940d3422f8942 0xfce2b08a7a834f 0x24d2098c56f0261))) (q (q (w 0x15a451e448d8e42 0x221638e8d428f3b 0x35e2447c49d16d9 0x1cb460048e18e2e) (w 0x23963968dca91c7 0x3682473c66512d1 0x1c7c42248ef8ac2 0x23c63328cd0908b)) (q (w 0x1e3242fc5a310bd 0x1c8466540eb81d6 0x23ce2b28d268f1b 0x330a47ac6ed188d) (w 0x1c9467848f78e4e 0x24d6376898691f3 0x35ca4b4c71b1899 0x1cac599497785ca)))) (q (q (q (w 0x149607a8524930f 0x34fa4ebc71b19a9 0x19944804a3d8e4e 0x20c00180849203) (w 0x48400281268107 0x17b424285f0810b 0x195437c86588243 0x17b61b080a8824f)) (q (w 0x1e322f8c3131199 0x1c4c3e646558a22 0x1e361e189868cb3 0x33623e6c239190d) (w 0x2f1c54648cd801a 0x1c642da81190736 0x18fc62785428233 0x200c37786ed085e))) (q (q (w 0x12ac0e14987906a 0x1daa53dc7510957 0x1bbc37686b70bb6 0x100c57d851e961f) (w 0x8a412d4afb8a0a 0x1a5c17c86e484b7 0x2db62d788b09667 0x2a3639b85a51519)) (q (w 0x1182600c4a30ea1 0x13d42bb4c478942 0x31ca626c60d0c1e 0x43c48e4c4f8e4e) (w 0x94316842298e7 0x1c845a0862d9b36 0x10bc31f4cc38226 0x26aa668c6171997))))) (q (q (q (q (w 0x1c9c3854ca19942 0x1d4266cc73519ab 0x1822678c6970732 0xa4269fc4f50ad6) (w 0x310a6a1c06504c6 0x2bca6b9c39114ae 0x264c5d484db15e2 0x26ec2aa8429087a)) (q (w 0x330c605899e95e7 0x1945728dad1326 0x7ac4dd824f102e 0x26d42df82111186) (w 0x330e10388df043e 0x4e4661801712d5 0x252c10388df1352 0x330e1ab894a92d7))) (q (q (w 0x8fc0c18915029e 0x205a6bcc327002e 0xf826d0c14d0286 0xa7c6e5c2b1079a) (w 0x2c24032824f053a 0x155c2628aa09b9f 0x145419586ed0ab2 0x373c40b83131aba)) (q (w 0x87c6bc8da10306 0x372a550c327040e 0x1941278d79853a 0xc4c1878311102e) (w 0x372e19382070116 0x25ac6e7c77f1399 0x93c3d383e10742 0x59c02d80471af2)))) (w 0x272c384830f0622 0x87c4da8aa1064e 0x22c1898183040e 0xb7)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(3,1053962173398220933),(5,1053962173398220935),(6,1053962173398220947),(7,702641815212294172),(9,792726454290980997),(12,548888),(13,1491011),(14,792726454291046533),(28,1843241),(33,113260906021007),(45,345764772171031725051283296416528480665726),(53,12886392873),(54,8560081976655388745861),(59,1040432131183132807),(65,900812294652559497),(66,954862087519273109),(72,4462669916623847844076646281920645),(84,1376296),(90,4503205020737253030085446568378502),(97,1013428677709955220),(101,72845455238512378637287560),(106,130869245464505973024653331),(117,124824616379946375282081811),(129,100617461932179),(138,1148546560525000885),(140,14295670941),(144,1144037465621446814),(147,1071984270166769830),(152,1031441426146336915),(158,118476722705714804257079302),(177,963870386419859607),(178,8634089642526913167519),(179,7896021713497137275014),(199,47525620721578901624694724067850338318),(202,9224371956933029240979),(211,1013428127148531847),(219,137455128584380),(222,9408924973760431792305),(240,140203907653852),(241,4503234731599910820776388678795406),(247,25942836127355921462632720756362311845709443399697),(258,6235715653377287422097),(276,35),(277,10846928735012546469894),(278,224307217989731),(279,125359158239381),(281,9408965512754617917655),(299,1040435979809628310),(301,247610980104290664207699984388),(308,1013428127954018457),(312,11275534376),(315,5152341179579961632288473840009364),(316,1148553161084772559),(317,1612349146651205670),(322,140202833797310),(333,14499618255385133416482),(343,1040435979809603759),(349,564567155771003225575670390932),(356,886453927976544622506294968326),(357,130870278536229392593764366),(369,131954281275456),(373,1053948428160475281),(378,9261373529272213880982),(389,1031424932129874068),(402,529893651406141811864989008023),(403,103366241058964),(408,106115020095636),(416,1044931881915940873),(417,104465886920854),(421,1107989974220185750),(436,4990022472863264925714901640593543),(445,1148553159809392795),(453,128655545450653),(465,2408769074122807399450644627130253941163556996),(469,1053948428495978655),(474,7969862721992052097160),(485,9408893420522138075286),(501,586853704731496090487578239174),(505,1031445275377049801),(506,108311694327940),(507,109411205955716),(508,116008275722372),(509,124804368744580),(518,13503584177088541343790),(527,1026937276964864197),(528,954875284611965060),(529,1026932878649892996),(530,1026937276696404100),(531,1026937276964839556),(548,963883583378350214),(549,1035941177416278150),(550,1035945575462789254),(551,1035945575865442438),(560,954875284611965093),(573,15053020595190753755202),(575,112709740839044),(577,113809252466820),(580,120406322233476),(582,990910129817165977),(588,128452353245149422426816524),(597,594282856124500891624589729940),(600,1612345298024800335),(602,14462814868921438027822),(627,8302034751047723122833),(643,2150145892881844370974053398265860),(644,102762421323924269040902169),(652,981902380739747986),(658,2048751176628746425861783922286597),(659,1531274456545656852),(666,990910679573102740),(670,1062970472835752084),(682,999917878962077846),(685,1013428127551529110),(705,1098977826827509908),(758,1376321),(760,1031423831812808851),(780,12148154541),(782,15436906723),(790,4949484888639168088682494141178004),(794,1062977070777794724),(797,131401304367238),(804,1076488417469587590),(810,8412688192242479177875),(812,31133566489239492302766102),(816,1040457421293019305),(825,1080994217999302833),(827,1148546560793436320),(828,1603345246199783492),(831,311998068279984089600644104250),(838,1639371844329504812),(848,1080994217999302828),(851,13503521126143398363182),(852,140202497974445),(862,1144046262788341966),(863,1080995317645164718),(864,1144046262788145326),(865,1144045712428351662),(868,981901280825409620),(885,15385134060406556999730),(906,1126034062362247325),(921,12101519022649973981192),(927,74357940935341590908985522),(936,15839494332),(938,9002880402216092672153),(940,1612345298226036774),(941,129757137608861),(952,140203706269886),(953,1044961022799421613),(964,14351864145614343290884),(965,9408965512754617655479),(966,1148544911525994671),(967,14647012050793696116740),(968,106115489980583),(969,14942159955973048942596),(970,15089733908562725355524),(971,959366236768223379),(972,1878051627853185044),(973,3547445),(974,1040449724912705683),(976,33853944744784538091667500),(977,14499618272979467206722),(979,1053948428160475305),(980,21103583736698346516996984514950627336),(982,3547417),(983,3186971),(984,2793757),(985,3547421),(988,3547423),(989,3350817),(991,3252519),(993,9408852906269715611798),(994,14794766178158820032578),(995,14610298719827390726178),(996,2150158270771006118241827568320546),(997,8191178623676855869590),(998,869295345544569001),(999,13208332683068834390054),(1000,255041945254946268964603609110),(1001,3547447),(1003,129202415255684),(1004,3187055),(1005,631423777164660390964994629766),(1008,4624864784904939294597509730713608),(1009,3514697),(1010,1085495068646285488),(1011,80273342496875),(1012,14610298737421724516418),(1013,756685010740740136),(1014,900800198816596040),(1015,8523395679932774531204),(1016,864771401797632064),(1019,2941269),(1020,9076811512392851906713),(1022,3514709),(1024,869295345141809302),(1026,1148524020133961878),(1028,4990042282926429514369593045598345),(1030,7969952817076222886035),(1035,1143994578694602878),(1038,15643275875352775884832),(1039,3514721),(1040,9076653868811560345735),(1042,1080944183911415920),(1044,3416421),(1045,3449189),(1046,3481957),(1049,3383655),(1051,13245334269153726152766),(1052,3481959),(1054,1098981675453816980),(1057,963850593599782998),(1058,1031427681311695017),(1060,819735405523927094),(1063,3481969),(1064,1035908187637710950),(1065,9408852908468805558425),(1066,684627416702812184),(1067,1008886589873487968),(1068,4990002658265853808802149428289682),(1069,810728206269186100),(1070,8634116662475879710870),(1071,1085487921216790728),(1072,1085496166010249376),(1073,569517707998579924663146971289),(1074,8892384591956298432671),(1085,1085473624411054233),(1090,8449622216635707965641),(1095,118761551700173),(1096,77077728917598672161841302),(1108,123709488275604),(1113,4949472509238332382405489346134164),(1114,38884340957047103400135936313234882695),(1126,8634058124478226407589),(1136,132506520617147),(1137,7969961830873688367239),(1138,968374537145360519),(1139,1085494515534733448),(1140,9408924968811622998164),(1141,8892344075504449691793),(1142,132504910045341),(1143,8892362086054467592393),(1144,9076883578782177681577),(1145,1013430876867518665),(1146,1112521064658206901),(1147,9408924973759827730613),(1148,9408920467961177366734),(1152,72846488548953519847448733),(1153,1013430876934635615),(1158,8892375604549595537584),(1166,7084373967159050666048),(1178,1112514464904028328),(1179,887309742174822532),(1191,8560329705973257527462),(1202,140202028310685),(1203,8560329705973257527465),(1204,1026941673937477800),(1206,1040435979809603750),(1207,9408893443614701092999),(1209,1126034063167815853),(1210,591805464962424588981524570308),(1211,8560158541147924627616),(1212,9224471047120552165580),(1214,8855464099805180633236),(1215,8855301951524280041616),(1216,9408911461862038323398),(1217,9408893420521936748694),(1219,1030043190745805342087167230025),(1228,15302557813),(1255,12618036868861838114889),(1256,846776247090651269),(1257,1540282755446382614),(1258,1148546560793501868),(1259,9224457533020316278958),(1260,9408812373322977894598),(1261,3383639),(1262,1544774809060671496),(1263,72846082639502610793832584),(1264,1071984270166614182),(1265,12215287873),(1266,140203706269907),(1267,8486403092793753395252),(1268,837756402579759253),(1269,837758051981418645),(1270,9408852908469007302810),(1271,140203572035797),(1272,12544308438262644121620),(1273,9408839395470833500310),(1274,139650057248820),(1275,8302034753247350628505),(1276,8892344075504718635209),(1277,135802303979668),(1278,7969952822025367494789),(1279,1067452075250319412),(1280,135806062526684),(1281,1612349146651205702),(1282,8006697660041149349940),(1283,140204108906684),(1284,8117540287063797440665),(1285,77077913385040510916665503),(1286,869283249036984350),(1287,65287639638491247896166430),(1288,15237474527328594346039),(1289,140202498031797),(1290,140202498072757),(1291,137455128584412),(1292,3468379745758919294996),(1293,129757137592507),(1294,77077913385045459188678815),(1295,977365238222061640),(1296,977365238222078024),(1297,64987179143083960426365063),(1298,6896583820305423996690734640431124),(1299,31133566520765789206003734),(1300,864795044451188764),(1301,129757607370909),(1302,1148518522240098454),(1303,3416405),(1304,240188780772708476631948460052),(1305,8597047484457519939624),(1306,9003096603039176081604),(1307,8006751703236677795904),(1308,968378385771675798),(1309,58035007098547253566505014),(1310,9408893441962749083820),(1311,240188780514431535002392174612),(1312,73752777004220180550230217),(1313,8006751703237483102272),(1314,9371923354684687646792),(1315,140204109037756),(1316,6863004042621361627236),(1317,8892393620597372362921),(1318,8006706667240404090934),(1319,869295344739147911),(1320,855787295844221082),(1321,7121168378863580069916),(1322,8117540287063462060180),(1323,1085473625686220960),(1324,67101249760377172994998414),(1325,8892344074403931488409),(1326,132506520879292),(1327,15839232179),(1328,16442359860),(1329,9371635122109512581172),(1330,8855126288044705611828),(1331,1148550412171223229),(1332,9076622340864785694855),(1333,1098995419684708499),(1334,1085473625820594345),(1335,968384434159108228),(1336,140201759989950),(1337,137453719003317),(1338,1148524019664019609),(1339,544742282195181601953025523740),(1340,9076901584935490994326),(1341,72543961883070644891132052),(1342,8117436686676557545500),(1343,1148522370866495638),(1344,8560185559446818193543),(1345,855784545856962695),(1346,1044961022799356068),(1347,8302025742199402438809),(1348,77077654945953351655039141),(1349,59848580340445931772117127),(1350,14698324125),(1351,9003065071241962856622),(1352,972894631594533012),(1353,574473094970082794893887996036),(1354,1053947328648847525),(1355,132505916776636),(1356,132504910004381),(1357,2924885),(1358,287232618107098182663197196308),(1359,140202497974429),(1361,69822882570179408582328452),(1362,100617461932180),(1363,855784546259771542),(1364,1148546560659218604),(1365,6641553030194527731764),(1366,7822144650911939199040),(1367,7895931627206777421888),(1368,8892375584755768656008),(1369,9076770979995400429718),(1370,725165861937872960),(1371,725165861937872926),(1372,14765490285),(1373,609133602681357536394053042308),(1374,1130525566757953671),(1375,8302007728899599098006),(1376,1085498367651127504),(1377,116010759012502),(1378,999920078253867162),(1379,1013431976446263501),(1380,1148518522240155798),(1381,9408852906269245431961),(1382,137454054449309),(1383,1144045712428294318),(1384,42374010718411283269738077724578283656),(1385,70730462455180858096132256),(1386,137454792966323),(1387,131951596412952),(1388,8560158544446727987336),(1389,1085495067505172649),(1390,1053966020816330897),(1391,968374537145335958),(1392,8892402610751847866504),(1393,9408947495606255337644),(1394,8892235973167320187016),(1395,9371635123209427206198),(1396,106114684526745),(1397,7969754636151019479173),(1398,128655814009006),(1399,140204243271902),(1400,126037453485803870320500804),(1401,190086193805617984801871995081584984159165710212964369),(1402,128655545508014),(1403,139654084329524),(1404,1148524020133838998),(1405,287232617885746262628010369032),(1406,1535771458297970756),(1407,9003056068993060806852),(1408,881516070945989068599440474132),(1409,9408924974859943280809),(1410,3514711),(1411,1053942930132549804),(1412,7969961814377993674887),(1413,9076897086833690296498),(1414,12544222866021097578525),(1415,1148552610657870031),(1416,8412616123095850721344),(1417,134156258083027),(1418,140204578291884),(1419,12544240884268099321929),(1420,810733700538114069),(1421,74357940935341591244529842),(1422,8412616116498780954676),(1423,8412616117598292582454),(1424,77078097798421557863170206),(1425,1026937276696404133),(1426,1098981675453816996),(1427,869295345141883030),(1428,8634116660276118233255),(1429,9003042535651304448173),(1430,1053948428361834670),(1431,2924873),(1432,1932088225506574404),(1433,1085495067505172625),(1434,3481929),(1435,8560320698775009263749),(1436,2352987320683521356116354364768264),(1437,9224227824150620070042),(1438,35062317171089103640510484),(1439,140204243271870),(1440,7969952822025031950489),(1441,73752444949314401467441285),(1442,8449599696438547349637),(1443,75566940623001156706558099),(1444,8892384591955963060384),(1445,8523260544995784310824),(1446,972894631594533017),(1447,2353026939601072332802993558945812),(1448,8191327264458348617878),(1449,9076897086833086128283),(1450,9224471038873879150753),(1451,8301940149613870915732),(1452,1540314091527749702),(1453,8117540287063193264261),(1454,74357940975871238910394519),(1455,9002984003701568995476),(1456,75566940623001156840734867),(1457,2924887),(1458,1085498367650930864),(1459,1026918033095172228),(1460,103367843513964111937658905),(1461,609134509597110200597730304150),(1462,1013431425078657052),(1463,15237506057473788264470),(1464,9408893445811710894240),(1465,122407650373614628820762655),(1466,1126034059879096485),(1467,17613853160286055090968586459025743899),(1468,4665518777507808689520197888180360),(1469,1144019871287582878),(1470,963857191877664901),(1471,74357239914028594649227462),(1472,9076811514592278274246),(1473,972895730301067411),(1474,103366240837765),(1475,9408965501208202059959),(1476,74357239909522245437104278),(1477,1013416031782666399),(1478,869295344537821334),(1479,1053948428361777309),(1480,9408965512753745215647),(1481,15975024496765919461384),(1482,12544240880419607183380),(1483,841868142865338988141386137620),(1484,58035006949893827085934615),(1485,33249260460539738727956502),(1486,9003038032051945513128),(1487,1107994922022486151),(1488,1144046262788087982),(1489,1607825203843858440),(1490,886468435086361993005006110758),(1491,8781695141208258961583),(1492,9371972920119111884869),(1493,7969745628951496278151),(1494,7969898762884168753285),(1495,287233222348656069942127542292),(1496,7785431306752970793092),(1497,1013428677173125280),(1498,7859258841835083341957),(1499,107601334736706615540228164),(1500,8302007728900270194847),(1501,8892344072205848141984),(1502,26125523834744210752942738446213621525698821931025),(1503,1107986125592780823),(1504,12215287849),(1505,972865490711134341),(1506,869299193432563872),(1507,1130537659506532500),(1508,102765631458230504574828612),(1509,5071206588196272151609634809454780),(1510,8892384591956298621088),(1511,12080840745),(1512,9371954918370355814558),(1513,124807187701924),(1514,75566866750435574133465223),(1515,68010305596594040710807700),(1516,1148524020133937318),(1517,74357129233564152391721113),(1518,9076811516241478590614),(1519,131951596920856),(1520,123615801299355078483943430),(1521,8523251546600475107475),(1522,134156190711987),(1523,12654988907653441814564),(1524,1031423832416788613),(1525,1148552061573177532),(1526,15772074025),(1527,124806717800596),(1528,968391031027835033),(1529,1013428677173018784),(1530,8302021240249378193558),(1531,8892393607402091839663),(1532,9408852906269715513494),(1533,12101424440460393652241),(1534,9261364533069014925476),(1535,604185468453016533304583037105),(1536,120960037986492),(1537,255041945254959779763485720598),(1538,631424986791456282596437459078),(1539,1031423832416747653),(1540,5801001907481576239178095651897365),(1541,16783410208714565355257269412828520470),(1542,1108016912255041711),(1543,140200014921903),(1544,1107986125795221654),(1545,17047617601),(1546,74357571820296338467553430),(1547,9261319467932461662358),(1548,1148518522441425049),(1549,75566866818011562266558636),(1550,77078097852481245260644511),(1551,824258248953725061),(1552,7785350250756039655556),(1553,8892344075504718643407),(1554,9408924968811891458255),(1555,15302295669),(1556,5071206588196382832071328220750034),(1557,77077876464532415068152018),(1558,77077913385045456571408520),(1559,9408924972107674493094),(1560,77078097897527690921517246),(1561,6752319063033396625460),(1562,74357719601440902302064809),(1563,1148524019664150688),(1564,1035950523265114246),(1565,869295345209041056),(1566,12544240884268099248148),(1567,7047444454062500708488),(1568,1098981675319574661),(1569,8634103153326130790560),(1570,1080994217999442085),(1571,995412079304810661),(1572,9076766473646993752159),(1573,140204243140798),(1574,596755109204251893699490087064),(1575,140202632208543),(1576,140202632470718),(1577,628941550262556261794629034137),(1578,869299739899117598),(1579,1080994217999442092),(1580,134155184079035),(1581,140202162528415),(1582,887303695062114436),(1583,1126034063167692988),(1584,9408812373322977894601),(1585,972894631594926281),(1586,981897982156210240),(1587,1144034165945630846),(1588,7121289989798958989471),(1589,76774722469722402436710526),(1590,981897982155882520),(1591,1148552061572841645),(1592,1148553161084821726),(1593,58035191665068833410031680),(1594,131404324577447),(1595,1612345298225651719),(1596,462803294968600701273789431991982708801540),(1597,106115020128404),(1598,106115154485396),(1599,7932964712097090289694),(1600,9408924972660920287408),(1601,13134604257418516668484),(1602,140203571814581),(1603,106115154485412),(1604,1148524020469522608),(1605,13134604253569554685988),(1606,990891432280416320),(1607,107598678045244541840760900),(1608,9076798003793396162695),(1609,123709756727450),(1610,8781695141208057897161),(1611,9003002018100078477460),(1612,108312969494662),(1613,12101501001654058819601),(1614,74357461157846294518423702),(1615,972865490711117959),(1616,139653279383652),(1617,968378385771700374),(1618,139650862424128),(1619,139651399295048),(1620,139652204601428),(1621,1085496166010273969),(1622,139654083772513),(1623,68009936571627931467849881),(1624,140203907260589),(1625,1148552060230803644),(1626,619043772973150729634735161516),(1627,70730204196258027646017668),(1628,74357830281905344559374511),(1629,981902380337037398),(1630,869298094457880751),(1631,869298094457880735),(1632,7969961829224622252167),(1633,139650191573033),(1634,77078097884013042943402156),(1635,70126220906306276918108296),(1636,604183655912936430039030988932),(1637,13208364209366475923529),(1638,134156257820859),(1639,8634089656273023344775),(1640,13208364209366677250121),(1641,1126034063435989165),(1642,77078245471472032650027186),(1643,42374132388117359129746980783915204754),(1644,9408938480159858024626),(1645,70730573144651400432124101),(1646,8634071641874782339207),(1647,135255702618238),(1648,9408924973757881639093),(1649,66800973678358627643179140),(1650,1067469673342738564),(1651,1085473625686147217),(1652,1080983771162443888),(1653,7859209291241918349444),(1654,8560262142083443769477),(1655,77078245480486929828659406),(1656,132505916580013),(1657,65289669010057028514799751),(1658,8191327264457543311495),(1659,1148548762568155308),(1660,9408965512754818957487),(1661,140203907522765),(1662,9408965512754818834591),(1663,8302034753246813479065),(1664,1067478469435760772),(1665,9076653868811560542377),(1666,1148538315999994054),(1667,3468402264857574031380),(1668,981902380739747991),(1669,9002857884217955819673),(1670,8302034751047723458720),(1671,13134604257418516668452),(1672,1053947328850149548),(1673,73753035317174659844440212),(1674,12617996332616766644255),(1675,604183654621506695800311414916),(1676,106115624050841),(1677,73753367372096930460377261),(1678,9224471043821480173742),(1679,126034243378527479022518325),(1680,255046176938135870873455444041),(1681,9003074085041173471396),(1682,9076770979996407218326),(1683,8302025743849005637833),(1684,9408947495607060668597),(1685,1085498367919128657),(1686,12618036868861838041110),(1687,129757473317052),(1688,1035923583082487959),(1689,7969898756287098986646),(1690,8892344075504450085024),(1691,9408938462016574029997),(1692,33249260510085932839911446),(1693,9076798003793396162710),(1694,8892344075504382976160),(1695,8892344075504718618825),(1696,287232618107098182663532740628),(1697,8560113501852780404871),(1698,8892393620598513279152),(1699,869299194304913561),(1700,7969898751338826875015),(1701,9003002018649834406021),(1702,9002898420463094104198),(1703,8043649699386536173714),(1704,1148550411030347951),(1705,8892344075504718184593),(1706,77077212210581484134981782),(1707,8449581680390569533588),(1708,9003074085041039106244),(1709,140203907653820),(1710,968373436022988947),(1711,8301940149613870915734),(1712,9408924972659309617328),(1713,8523368657784919343254),(1714,1031427680908943508),(1715,1148555360108077278),(1716,9002826357370961207429),(1717,8302034750497363517593),(1718,1148548761964372158),(1719,9076838516396282683542),(1720,8892402629995650343087),(1721,8892384611198087635104),(1722,69218973103236599478550661),(1723,131957436235919),(1725,9408924951216282394777),(1726,7969862721992052097172),(1727,8302007728900203421856),(1728,7969898756286629200020),(1729,959366238378950809),(1730,1126034062026743965),(1731,1013416031178399892),(1732,1148550410023714975),(1733,1126034063100485805),(1734,140203102052525),(1735,1013428677710069908),(1736,4138096883630202113681146359382149),(1737,1148553161084362911),(1738,9076770979996205965462),(1739,8191327264457945718919),(1740,5152341173534742346508954449985686),(1741,9002984002601856114836),(1742,9076798002144061571207),(1743,1080994217999245484),(1744,9371914347487110922366),(1745,8892393620597305114799),(1746,9003096603039176081572),(1747,74356907868128918665224327),(1748,1085497815747567748),(1749,1049465172316979241),(1750,8560081976655523029127),(1751,118211795853513),(1752,7969898763983680381063),(1753,70729281737441757120159897),(1754,534855084371945943980223701127),(1755,4990042282019735149658621567631494),(1756,77077913403062605470744752),(1757,1148541614467588279),(1758,7969754636150751002757),(1759,72846340934460285912645768),(1760,9076667379610442653865),(1761,9408893443612687655065),(1762,74356907868128918665355417),(1763,1013428677710069956),(1764,959366238378991749),(1765,345764771704523922650543932742896735780990),(1766,7932955736241568268438),(1767,139654083887201),(1768,140203572076757),(1769,1031442526463664276),(1770,9408852905718818726041),(1772,959372835784401049),(1773,140203907670206),(1775,106115624247472),(1776,1098977826827509924),(1778,1031430430090764457),(1779,824258248953766021),(1780,6752269527285920596103),(1781,8892344070555641061533),(1782,140204243140671),(1783,103366241173637),(1784,1107989974488637606),(1787,9408924976509412188349),(1788,9408938488407805927607),(1790,8302039256846978113696),(1791,8302025743848468652185),(1792,8892344074404737130656),(1793,1148553160883183799),(1794,140203706032311),(1797,76775681939149551442460846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1955338,get4 s1955338 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1955338 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e02d8b851b95 0x91c24e8bf70551 0x32ac19485b907c2 0x1a3c47087030e6e) (w 0xe4438d8a5d036e 0x16fc57989a88117 0x28c40b681790b76 0x205c0458ba91ae6)) (q (w 0x3fc087811314c6 0x27342fa89cb01d2 0x258c1c883190efe 0x2ea44cf408b8f06) (w 0x10a44d484550ac6 0x205c2fc804d0b7e 0x20bc11f87e3103e 0xb641ab8623122a))) (q (q (w 0xf8430b817d02ea 0x1a244dd805b0f22 0x1d340db89d71956 0x252c38183130622) (w 0xcc463e832b0462 0x27344e5808b064e 0xe4438d84510efe 0x252a02dc78312c6)) (q (w 0x8945a4808b86b2 0x17d44e5805b114a 0x1dfc4e6878312c6 0x270c26d80bb038a) (w 0x86c108866510fe 0x7ac3bf89cd1b5a 0x2ee1ac88a480b7 0xfa41d588df00b6)))) (q (q (q (w 0xaa412f87a707c2 0x205c4e583110472 0xc3c4a58313047e 0x24001812480b7) (w 0x1e8c40a85cc903f 0x1e8e21785468b9b 0x14da40ac11b19d5 0x117e40a853b08be)) (q (w 0x25ae39285130ab9 0x8a43c487a501f5 0x50c07f818081f7 0x1c8468b8d828f13) (w 0x4a451347a58226 0x2bce11f8c7a9543 0x108c29d4bf78226 0x17042df89a899d7))) (q (q (w 0x23442de88de8b83 0x1dfc4e345c18b82 0x29cc2d18cdc91a3 0x19c432d83f7088a) (w 0xfa416d817d0526 0xa943c882e507c2 0x1c0c37e8d650ade 0x1c8419583130e0e)) (q (w 0x23441544cdd8226 0xcac1888bf719ba 0xe4419382390e42 0x2f9419548d18226) (w 0x2f9639081130722 0x32844c9870d00b5 0x275453985950ef2 0x234417e8be507c2))))) (q (q (q (q (w 0xcac19387030472 0x44c39083911aca 0x185c4d6405b8ade 0x1a8441488e70c46) (w 0x1d342d888030d12 0x172c214854914e6 0x275416c89b5009a 0x26ac38689b10e42)) (q (w 0xf841f4817504be 0x1946d988d30272 0x8e442b87a70552 0xc4c188893f0462) (w 0xcac41e83270e06 0x2fdc08987211aca 0x16c2b189a11362 0x234612f828a80b7))) (q (q (w 0xd0a02dc39100b5 0xebc12e8be582ea 0x345e3bb89b299bb 0x59a6b9c11318f5) (w 0xe441958d4d17e2 0x61c0c18207008e 0x16c089872104fe 0x2b9460d4d799ae6)) (q (w 0x14e41fa842300ca 0x1c0c38483131b36 0x2fdc08987210656 0x35cc11c824100b6) (w 0x229a02dc3911af2 0x21c2439c87303f6 0x21c643981f303ee 0x21ce37a86ed1add)))) (q (q (q (w 0x371a5fbcdfd0c19 0x176c3074c1b8abe 0x9945ec4d7389c2 0xb6415f8d109af3) (w 0x79452c81bf0382 0x11c0258554837f 0xec01f85548383 0x1ca421d8b8094b3)) (q (w 0xe469980a89a23 0x1a743a54d838ae2 0x2dda6d6c9791b37 0x8a40f74b778452) (w 0x6114800083df 0x1e52283c2290a0d 0x8a43c747958452 0x1e4e11487928f1f))) (q (q (w 0x1f1a5dec2291779 0x8a414d47c78452 0x31e61148c788537 0x2f823e4c2290f91) (w 0x16142f542298452 0x36ce2c285ee97c3 0x34606780d10399 0xaa2423c78f108d)) (q (w 0x1c0c39c834904ba 0x1efc1154dcb8dee 0x347c41a422b8f8e 0x1efe30b8cd10806) (w 0x1bac63c857d0cfd 0x185c6a0457d945e 0x1c00588568cff 0x1b6a3e3c9b1001a)))))) (q (q (q (q (q (w 0x11ea63cc69509da 0xc4c42a4d418f2a 0x221a6ebc329170a 0x132c636488794da) (w 0x331459f8ddd8b0a 0x1c6c5238a15094e 0x32c44508ce10722 0x33844438275126a)) (q (w 0x312a443c3911142 0x28542538b3f1bba 0x37761c8871b148e 0x221a6f1c77f1145) (w 0x221e1c88735036e 0x31b42d08de31131 0x37941824df3894e 0x377c15b88f50552))) (q (q (w 0xf8c1c888a10442 0xc161c88de31132 0xc126fac77f1131 0x1c6c5238df30d76) (w 0x37744438a150722 0x31b42ed8df4860b 0x129c18287710b0a 0xe4438d8a47142a)) (q (w 0x378a182c8871146 0x176c6364ddd910e 0x226447a85a115de 0x291c50a84a71bba) (w 0x363444383910e36 0x378e450830513aa 0x2ebc6eb846f1125 0x2f2c074822f17aa)))) (q (q (q (w 0xe4438d88a1064e 0x22642d488950b2a 0x130444e870d1bba 0x1cd463686b7098e) (w 0xaf44438a15094e 0x226c1c8871b148e 0x378c45089d51b1a 0x220c1d9888b0272)) (q (w 0x22625eac3050772 0x28545ea85a11bba 0x335c5e58df497ab 0x1cd419487090626) (w 0x1d9c3b48bd5112e 0x1c6c52382bd1bc6 0x228c1d983b90722 0xc144ea8d8d110e))) (q (q (w 0x5542ab43059142 0x1b923b3c5150e5a 0x226427a88878d1e 0x2f2e3bb87791146) (w 0x16e25eac4a11801 0x30063a687510e6e 0x11ba66bcdf7167d 0x5c1464dd7893a)) (q (w 0x1c0c56a40178526 0x2cfc376874a95ab 0x2f3c0544ddd8e6a 0x87c2b38612979f) (w 0xb0c16081c29bc7 0x37d659481269be7 0x288a5d1cba30c41 0x7060a681c114b2))))) (q (q (q (q (w 0x1552511c14f16a1 0xf925a8c7ef0896 0x8b26fbc2c1056e 0x37ee21784310452) (w 0xe7a09ec0010279 0x2c1a6fec29d0546 0x2c1e1a1898304ba 0x35ba3bacaa90ee9)) (q (w 0x15bc29a4d6f8e56 0x196a703c4150222 0xd4c4a34e0984ca 0x383e1ae89109c1b) (w 0x1a0434184f50db5 0x272c3918cde9c23 0x384e01f844899bf 0x1f5a61ac72b1869))) (q (q (w 0x53c1a44e1581ba 0x1a1c38d874c9c2f 0x386e1eb8e198d02 0xecc70ec7771395) (w 0xbf44e38353128e 0x61a70fce1b125a 0x383a710c18501ae 0x383e70d892d1c3e)) (q (w 0x386e0a0814b0fad 0x157270fc77f0f8d 0xd7c4964e238de6 0x1db43938bec9c4b) (w 0x1a1c3418e0f1222 0x2fb43bc89ca97db 0x2fb401c89b097db 0x34c41a349119222)))) (q (q (q (w 0x34c41a24bed868a 0x1e92698c30f0696 0x1c9c3b64bb5976a 0x1a0c7078353128e) (w 0xe4470c4e0f8d0e 0x3874707892d1c33 0x244648882fd138e 0x1db2657ccaf00b5)) (q (w 0x8c2104e0f8e46 0x389e18b87d69c3b 0x1f5e07f810f0fad 0xfda714c0390151) (w 0x11c5d54e2b8202 0x198c33383029757 0xa8648882a50542 0x60a181c77b1395))) (q (q (w 0xc0a716c1430202 0x3641fb4e2f8e46 0x1e0c4d84e318046 0x38d63c1895e9c67) (w 0xc3c3d24e379222 0x24442f6895e8f4b 0xf242ef89b09c73 0x1a1c38c874a9c77)) (q (w 0x29243194e3d8d02 0x1a0415382a5136e 0x1a0c61a4a498d0a 0x1dec66f4c358d0a) (w 0x306a66fc91112be 0x14346a54c1b8a1a 0x155a71fc5a90e32 0x1e044e34ac39586))))))) (q (q (q (q (q (q (w 0x38e4488895f0cca 0x390471786529c83 0x257c34286830096 0x175c7194e2f9222) (w 0xc0c488895f19be 0x38bc224891112be 0x1cac7044e2f890e 0x49a704c6850d06)) (q (w 0xc0a719c6831c82 0x1a0c71982831302 0x38e4488895f0d0a 0x1e0c71d8e0e8d0b) (w 0x1a0c343877b1396 0x24444af82a7054a 0x38bc1508c3519be 0xd0a150ce390d0a))) (q (q (w 0x1c7c52442a5828e 0x1c9411942a7936e 0xd22119c6830d0e 0xc3c6f387271c36) (w 0xd8c4a3892d1142 0xa42342c35506b6 0xd12524c06f047e 0x36746db4c358dea)) (q (w 0x36de3bd895e99bf 0x10bc5d24e0f9222 0x38be3408dd0974b 0x24444af86851c51) (w 0xd0a342ce371362 0x1bf41944e33829e 0x1a141814e378dda 0x369a181c91112be)))) (q (q (q (w 0x38bc4d846858096 0x272c488895f0f06 0x20cc5d24da79c1e 0x1c9c3b54ba593b6) (w 0x38e6025844a9c5f 0x15c44d2842f131d 0x53c5fc4e3b8ace 0x165426989029c83)) (q (w 0x2c1458b84550a86 0x20d441d8a2f0fc6 0x26943e78505085e 0x263c71c84031c82) (w 0x369c4cd8255090e 0xd544a38e0f1396 0xa0c1ad892d054e 0x24444af85ed0606))) (q (q (w 0x271a481c2a1137e 0xa0c48187811c22 0x24444af85ed0606 0x12cc3c087a09207) (w 0x150c2bd8497055a 0x2c5c312862108aa 0x28bc41487e3160a 0x141420188351076)) (q (w 0x38ec4d2898f0eb2 0x185c48185670ae2 0xd6c141892d054e 0x24444af897b0bda) (w 0xa844df830304aa 0xa866d3899b0e1e 0x26c415083631141 0x257c3c1891112be))))) (q (q (q (q (w 0x8c414642a19222 0x2cbc22a42a78c46 0x17ec3a542ad8c42 0x1a1c393878a8607) (w 0x386471244978d06 0xa4a2fdc8a112be 0x157c305478b809e 0x17ea305c5ab0bb2)) (q (w 0x1e522fdc8a106c6 0x38f2095c12b025e 0x35bc225412f8b52 0x1a0c3438e2e9143) (w 0x244670489be9207 0x36da4bdc3b107cd 0x385440449bf9c32 0x6145e181811612))) (q (q (w 0x17ec0a7872d0ace 0x1d6e2d7875a9013 0x1d2a08bc1171689 0x26dc4f887170b2a) (w 0x28644018403145e 0x141434086870a86 0x10a471d891093e3 0x172c4f849118bf6)) (q (w 0x25ec45f88db01ee 0x1c4415086810eb6 0x266c2b8898f043e 0x244648885fb0ada) (w 0x24b24f8c2550c89 0x2bec4db49119222 0x1b744c7804f0cd6 0x4a44e38d83030a)))) (q (q (q (w 0x16542698b3d0eee 0x3dc2e589f70c22 0x22fc4cd88db0be6 0x1a0c3ad812f12f6) (w 0xa84340848b090e 0x17ec10f87110eae 0xd4c4a389110a7e 0x26fc496835b12be)) (q (w 0x389c6b742a19c52 0x2f0c0c288091612 0x26942b3814f1b06 0x257c4a3821f0542) (w 0x26fc496835b06a6 0xa864d885fb1c52 0x1a1c38d830315dd 0x2f5a181c6810d06))) (q (q (w 0xc3c393890316ba 0x1a0438d874b0bf6 0xc0a097c12f0d0e 0x1f5c09743038e4e) (w 0xc3c2fd834904c6 0x379c70d412f8e4e 0xd544a38303025e 0x26c42fd895f1c52)) (q (w 0x386429f82a11396 0x24b41ad895e825f 0x125c7064303825e 0x24b415089cb0606) (w 0x8cc4d2412f825e 0x26c415089cb025e 0x272a119ce35025f 0x4be0978779092e)))))) (q (q (q (q (q (w 0x8ca150c5691b01 0x4bc70643039c32 0x4be181892d0466 0x1572119c5691a65) (w 0x22842ae43038e12 0x122e2ef8c4e890f 0x4ac3ca84350a8d 0x17ee1cd8714892f)) (q (w 0x1a062048c8f0a3d 0x1a0e3e288110b39 0x11cc23884f50ae9 0x252424588dc8aeb) (w 0x1a1e3c08c131366 0x28a238ac5dd18c9 0x201445847c58722 0x258a3ebc8c3115e))) (q (q (w 0x255c49988cb0916 0x321c010811e9013 0x1724404481198fa 0xe444b448a18b8e) (w 0x16bc6268a7a917f 0xd9405448db8432 0x221e33488869207 0x2522488c39107d1)) (q (w 0x864469492d8eee 0x1dfc4b042018402 0x257e09788f6928f 0x25024c7ca151295) (w 0x28b4498499b98fa 0x122c49849a5918e 0x26c648b88c7124a 0x24ba4dbc00d10b5)))) (q (q (q (w 0x1ddc4ff49bf8eee 0x236e1cb88da938f 0x138427b80070131 0xb0c34d87370aee) (w 0x1d3c30781c30c1a 0x16bc3ad83970e2e 0x26da04cc12f0432 0x25820e1c0070016)) (q (w 0x24624dbc77714b6 0x1aa41e549cb8ef6 0x28a6097893312c6 0x11b2584c12f0795) (w 0x232a597c66309ea 0x214e521896310a6 0x2d1613680ff10ad 0x2d125aec781125d))) (q (q (w 0x20f439583491882 0xe3c15d4b45861e 0x42c55242bb8216 0x249c0f0892e97af) (w 0x10ac6a04c8f9262 0x2f5c4994d81880a 0x2f5c4a54da79162 0x1e0c48c4db79186)) (q (w 0x222418288a49c13 0xaee10882ba9c1b 0x29f2707c3b3068d 0xc3c3aa42bb8576) (w 0x29f61e787d7131e 0x263245fc595117d 0x1a5c33f8c011bae 0x5e40bb824f135a))))) (q (q (q (q (w 0x31045a28231045e 0x321c63e89691886 0x26cc38d8bd70722 0x150c4da84290eee) (w 0x1fd409489db100a 0x187c45f85211a0e 0x2264282870f0a36 0x22fe097830f1206)) (q (w 0x2d163bb8a5d1365 0x16541c88a15136a 0x91c37b8c1497af 0xe4464381b711c2) (w 0x20144da87771366 0x26ac5eb8d070252 0x24944ab893f117e 0x369c44648bf825e))) (q (q (w 0xd5c3bc88be97af 0x383260ac0390bda 0x346215dcbd70576 0x22b45e08d198766) (w 0xaec5e789191262 0x240c2ca8599182a 0xe42f68357117e 0x32c41e54c158c3e)) (q (w 0x4bc035896312c2 0x5e40bb846e8797 0x369e4028c7d1326 0x4bc4a58d291291) (w 0x8bc26d8da69baf 0x375c4028c7d10fe 0x7ac10d85f909a6 0x4bc4b489351886)))) (q (q (q (w 0x369e1e58e0d0722 0xecc70786f51861 0x375e5e0892f0e4e 0x10a46d389191262) (w 0x4a44ed881b0a86 0x1de43bf87f5145e 0x187c60a85211a0e 0x22fc48185050e1e)) (q (w 0x4bc01c85ed06ae 0x305e0978c16982b 0x3a708c26d0cad 0x1d5462080ff0296) (w 0x1c7c187883d14fa 0x1de415d8e0d131e 0x16544818bd70722 0x17b41ab88bf0b32))) (q (q (w 0xebc154400f8072 0xaee09783470752 0x281c3aac7791261 0x249c4568717072e) (w 0x16542cc800f1232 0xe42f68357117e 0x305c0db400f982a 0x2c944028247139a)) (q (w 0x252253ec3910e36 0xe4453e894b17d6 0x29f61e58da70e36 0x2fae49787171bf1) (w 0x24644938bc11262 0x206c2a1842914fa 0x1fd4517812913b6 0x148468387790efe)))))))) (q (q (q (q (q (q (q (w 0xd5c45f8c15001e 0x141438780390bda 0x3502007c12f1206 0x22fe07a85970b36) (w 0x1834269845b1485 0x22ba53ec9570c1e 0x305639a893f159a 0x22926d3c30f1591)) (q (w 0x1ddc3534df99b6e 0x1a9e23c87310ec6 0x31f44458d87127d 0x17b41ab89570ec7) (w 0xc6400780e90072 0x1abc32d4d879206 0x1bdc37f895b04d6 0x297450b842f0716))) (q (q (w 0x26dc4b089511622 0x4bc2d784290eee 0x25045e689b8936f 0x1c0c15d4bcd825e) (w 0x1a743a789490dee 0x87c5e6871714ba 0xec41f14bcd8ea2 0x250443089b89c2b)) (q (w 0x1bdc15d4e19825e 0x23043478a1715aa 0x2f341cb8395115e 0x18e25e6c21f1c32) (w 0xd744924e1b8d3a 0x24626c3cd870072 0x31f44454bd797ae 0x1de46c34e259112)))) (q (q (q (w 0x2c7c0f089489c4f 0x1c9c7074e2f9296 0x22bc1cb89329c6b 0x38f610f86129c77) (w 0x2aa267bc12f19ed 0x38d44ac4e41825e 0x2db44ab4e439282 0x24646d3893296db)) (q (w 0x255c429888c9b4f 0x2c5c33c88be90a7 0x285449246798806 0x32344954e45936a) (w 0x14142158678991b 0x25640f089608cf3 0x386670c89589c8f 0x356a3ebc7d71159))) (q (q (w 0x258c4ac8961022a 0x3926097806b1232 0x4bc5e08beb124d 0xe440db894897d7) (w 0x1cd45f5899b18fa 0x24c463e894a9337 0x266e724899b1c97 0x3a43c183570efe)) (q (w 0x361c713835d001e 0xf2e1e589189c9b 0x34a26ebc12f1bad 0xe44727c949126a) (w 0xf2c7258dd7100a 0x4546f743cb825e 0x258c446891d061e 0x375e097806b1232))))) (q (q (q (q (w 0x1cd461886f51809 0x24bc39383b30296 0x393a602c12f1782 0x3014097839118fa) (w 0xf2c6eb8e0d1c96 0x389c481877f0c3e 0x3c0748e4d1b0e 0x3e1ab85ed06ba)) (q (w 0x1a743938aa91895 0x1cd450b874b1292 0x36021e5c12f0e2e 0x34d21ffc3ff0862) (w 0x1cdc6334aa98ae2 0x34d610488a6980b 0x229c6c0c39714b9 0x2f326c3c8cb11aa))) (q (q (w 0x1cdc71d8c65028e 0x285c52e84ef09ca 0x2f361048e190c1e 0x26ac4ab8d811171) (w 0x220404c889a9b03 0x361c6c08bcd111a 0x1c9c1d98c4a8133 0x36064a08959179b)) (q (w 0x27244ae8dc31289 0x361e097889f135e 0x370e4998c4f1195 0x375e39383b30edd) (w 0x313644c8c4d1145 0x24fc4ab8c871249 0x389e0a588569bdf 0x305c3bb81b71365)))) (q (q (q (w 0x215c51e814b136a 0x2fa41c8824701fe 0x255c4928def18fa 0x4bc44c893f1356) (w 0xd7400785bb1206 0x2722726c5ed0072 0x252a47bc9c511ee 0xf2c6788a17182e)) (q (w 0x24921e5c6870f02 0xe4726893f061e 0x2fac4984e4d86ba 0x170440288c897d7) (w 0xe441f1820702da 0x266c7068c5517d6 0x16f42f6877f1c92 0x240c29f8e4d0b7e))) (q (q (w 0x70a4cdc35d001e 0x24bc2d085ad04f2 0x4bc4928931191e 0x25125f5c7810387) (w 0x246247bc12f11ee 0x39264988917179a 0x22fa726c6ff0c61 0x306446548bf81da)) (q (w 0x2bba60cc88d12c6 0x2bd4727c7230d72 0x394e32e86309ca3 0x28545038e5112b5) (w 0x92a728c12f0e36 0xd5c4cd424b8d3a 0x1aac35b8ce89337 0x394a72ac72315de)))))) (q (q (q (q (q (w 0x4bc4ea4e538c36 0xaa609782a893ab 0x22d2448c12f1121 0x4bc56948b5825e) (w 0xeae09783aa95a7 0x2172544c12f1511 0x4bc1c5485d825e 0x2cb60978b2c8717)) (q (w 0x2dc25c7c12f171d 0x4bc4324b71825e 0x28760978a1c90cb 0x2a525a4c12f1691) (w 0x4bc0b24a95825e 0x2bb60978aec82cb 0x307257ac12f15e9 0x4bc13b4c1d825e))) (q (q (w 0x456097811484ef 0x30b24c1c12f1305 0x4bc0034c2d825e 0x310e0978c42800f) (w 0xbaa547c12f151d 0x4bc00542eb825e 0x36097800c8017 0x282a4b7c12f12dd)) (q (w 0x4bc4eb4a0b825e 0x33160978cc493af 0x34a266dc12f19b5 0x4bc6184d29825e) (w 0x32ae0978caa9863 0x6f2670c12f19c1 0x4bc43041bd825e 0x19de097867690c3)))) (q (q (q (w 0x28f265bc12f196d 0x4bc56e4a3d825e 0x2ffe0978bfe95bb 0x1e9a68ec12f1a39) (w 0x4bc48047a7825e 0x333e0978cce9203 0x23320dfc12f037d 0x4bc3ba48cd825e)) (q (w 0x37d60978df48eeb 0x335a594c12f1651 0x4bc5834cd7825e 0x4be0978dca960f) (w 0x28ee465830f1475 0x4f26e5c1411c4d 0xc9a067c019019e 0x354c43a4e57965a))) (q (q (w 0x1ae60c806a9aa7 0x220a60ccc191265 0x39665068899041a 0x396e108821f1171) (w 0x60402784591485 0x1c42d4e5d82fe 0x39860ab83429cbf 0x25224cdc2751335)) (q (w 0x1d8c4924e639552 0x81c62585c09ccb 0x38341c883e3126a 0x16f4724806b18aa) (w 0x16ec13a853f0b7e 0x20142e589b480d7 0x3994621816d141a 0x24fc4ab8899124a))))) (q (q (q (q (w 0x3c481803900d6 0x266c30f827506ba 0x39144ab400f86ae 0x266e07f87f080d7) (w 0x148a722caed07c5 0x13ac3504e65917e 0x1aa4304874b09ea 0x2122733c71b0e6a)) (q (w 0x2b5a734c007001a 0x303457a4e6b92be 0x1cd42c1832b0eea 0x24fc4da830f0e4e) (w 0x17b400747758e36 0x39043b7400f84ea 0x1cd43548e6d8e4e 0x39c63c089b29cdf))) (q (q (w 0x2bba739c5711ccd 0x319a73ac7230d6e 0x214273bc4eb09c2 0x39e6003800d0016) (w 0x39ee2d085ad1caa 0x25ea138c00f04e1 0xe0c3d34e7d85fa 0xe343778b249cff)) (q (w 0xc3c51e8dd70472 0x3560c480d49d03 0x2464741c35f1119 0x3a1e1af88a49d0b) (w 0xb945c74e899262 0x8641d983e707c6 0x2c6448b89251d17 0x39fc6a34e8d81e6)))) (q (q (q (w 0x39fe46e83b914ea 0x35ee4638d7b125d 0x23744a487271839 0xf9c17282fd05e2) (w 0x2a46bd835318aa 0x12cc22a4e8f801e 0x3c05444b3896e 0xfa41c689d49d23)) (q (w 0x27541f14e9387ce 0x3a4c17282f1165a 0x36fa74ac21f1d27 0xff474bc07b0cde) (w 0x2c5c28f89511486 0x10a45ac4e9992ae 0x15c403d89df0306 0x36fc117860896b3))) (q (q (w 0x369a6dfc66f09ea 0x24cc0a5893304c6 0x19ac38f8d129b4f 0x8344534d138482) (w 0x397a453c2011172 0x275272fc00d0016 0x3a6e1f183e905e2 0x19ac11e86930c65)) (q (w 0x2aac07b8e5a9d3b 0x8f434986349d3f 0xd6449946938cd6 0x51c1e28b069d43) (w 0x1c9c7208ae29d47 0x8143ed81e89d4b 0x37a40a383c5145a 0xd4c44547db8e4e))))))) (q (q (q (q (q (q (w 0x25241c88a6c945b 0x38341ac8e4918aa 0x28b2753c7351bae 0x1dfc7538ea986be) (w 0x1cd46eb82710b7e 0x30547464ea78b76 0xd6407887351bae 0x3a3613885bb1c1a)) (q (w 0x3dc44c88db1101 0x146c0748e8d01e6 0x3a3630f85bb0a7e 0x11bc1fe822f176d) (w 0x10a402780591272 0x232409685471672 0x884106860710ee 0xe4474d81eb0c0a))) (q (q (w 0xd64724893f131e 0x375c30f82711c1a 0x20b43fa89db0e6a 0x141438785210ff6) (w 0x375c7538e8d1d52 0xf7a746c5bb0e6a 0xbf465f43df8f4e 0x1dfc1ac89cd1296)) (q (w 0x230a753c53f0b82 0x146c07480f111b6 0x31545c548db914a 0x39dc3074b8b91be) (w 0x3aae2d78219151a 0x1a2c26c808d0931 0x21ac3f487870812 0x204446180cd0f1e)))) (q (q (q (w 0x15402c89931d56 0x7d459c8547005a 0x2e2c2e485c5025a 0xd644a58add10fe) (w 0x14843fa87fb13b6 0xe4475389b511b6 0x3a3445289851d12 0x141429f851b0c3e)) (q (w 0xb613885bb0e1e 0x312a02aca2d1c19 0x363412089d51c6e 0xd6472489410722) (w 0x1cd46eb805506be 0x15601682710b76 0x9040facc870115 0x15445289bb1d12))) (q (q (w 0x1e9a016c271005a 0xc9c1958a890622 0x1e9a02ac71b0722 0x29d474d8499870e) (w 0x29b226cc8c7040e 0xe4473f886b99c2 0xd4c10388c891b7 0x2a446d8d7b1d1e)) (q (w 0xb400785bf0efe 0x29d62dd87351bae 0x2a26003800d0fd5 0x27545c5c7a707cd) (w 0x3a6c1ca83871cff 0x21ae1c8886a9d1b 0x2b6435f864b0515 0x1dac14e82f10472))))) (q (q (q (q (w 0x121443588f50d42 0x129c10f81770b72 0x154523810b1d36 0x1cd438d8391142a) (w 0x3a3e5558e8c8c97 0x24fc753c21f1d19 0x294a755ce8f06a6 0x3ab67468a53840e)) (q (w 0x36343d389d507c1 0x192e1c8864b1bca 0x375c53a8e911d56 0xb42dd851b0e6a) (w 0x1dfc52b89cc94eb 0x81c00789150722 0xd4c430894a9d57 0x3aac498877f139a))) (q (q (w 0x3abe29f85c1040e 0x2a3c6f287391969 0x295c17286190f4e 0x32d638d83911222) (w 0xfa41f183a90f4d 0x2bb43d38c3a9d63 0x252c61dceb1070e 0x32d44988eb386a6)) (q (w 0x245475789b5043e 0xb6007802d14ea 0x45459282391479 0x1c6c1ac8933061e) (w 0x23fc2dd888d1d0a 0x29d60168963001e 0x354267eccfd1839 0x3abe57a8d51878e)))) (q (q (q (w 0x32c467e86fd0656 0x251c75ac71b0e6a 0xd4c499494792c6 0x22c40ff87db1d6f) (w 0x3a44a3891901ee 0x251e4b1800f11fe 0x1a241188d0f12b1 0x1cd45238e37036e)) (q (w 0x33f44ad8eaf0e36 0xd4c48c8cb1143a 0x1dfc4168dc312c2 0x14144a385210ff6) (w 0x232c4b187350e1e 0xb42dd85bf128f 0x45441e4a1d94ea 0xc445904cfd8e36))) (q (q (w 0x1a046a04eb98dfa 0x1f44517882904b2 0x1dc42a383a11006 0x109c23786bb0852) (w 0x16842d6860718ca 0x2544521807b1cce 0x1c8c4ad86170cb2 0xe2457a89591642)) (q (w 0xcac1188241047e 0x171409c8eb9065a 0x146c10488cb0b92 0x25342dd870f0a0a) (w 0x33f4499871b12ae 0x3072340c00f11fe 0x129c35087d19b26 0x1d3c37e8eb90472)))))) (q (q (q (q (q (w 0x35941958327148e 0x364e67e871b0e6a 0x4a475dc65912b1 0x256c0f482310482) (w 0x1bf439182dd065a 0x1c6c1e38c4b0ee2 0x90475d895a9d7b 0x4e419687230462)) (q (w 0x3af44658eb91642 0x25446c9838915ea 0x33f4499868116ae 0x2b3445880f501da) (w 0x3c47f85bb0e36 0x1a0607489570e6a 0x1c5c57786cf14f5 0x1cd43a787510dda))) (q (q (w 0x39b475b4a7b8c1e 0x2db455a8a7b073a 0x1a0448c80f71162 0x255c39a85bb01d2) (w 0x11bc58886268d03 0x9042148959045e 0x4e419485470462 0x5e430388cb1d72)) (q (w 0x1d3c38785050412 0x1c6c52386890e6a 0x1fc46d3833300ca 0xc646c9810f01fe) (w 0x7a275dc00f11fe 0x2b60a280ad03c6 0x1a843138aa91621 0x8c4120823912b2)))) (q (q (q (w 0x3aec0568eb90652 0x31943f88da70666 0x16b407f810f0d12 0x1d3c6c98a470b42) (w 0xc6400788ff0e1e 0x2b639a8acd0e36 0x232c04685c903dd 0x87410481b110f2)) (q (w 0x214a0f1c94d03d6 0x4fc5d781a50b42 0x256c0f481e70252 0x312c3b8872305ba) (w 0x5a44b181c5078e 0x168400541a592ae 0x184430687f109c2 0x1ec5d98bad1c42))) (q (q (w 0x256c21789511486 0x2c8409c87230a8e 0xb1c0f181a51196 0xe2408a8af51266) (w 0x2b3445880ad06fe 0x1cd400788ff0b76 0x276c3ff87b312ae 0x14843fd882d0fea)) (q (w 0x258c53a8a1d0d02 0x2b6282870f005a 0x254412a807b0515 0x1adc4ad87bf04f6) (w 0xaf415b8c6512b2 0x291c2d085ad0d3a 0x3c47f85051a3a 0x69616d86a30e6a))))) (q (q (q (q (w 0x1ec0c1833f0515 0x78a0f3c9511486 0x189c365831d05c2 0x25840f3840309ba) (w 0x1a2434b82bd056e 0x87443c8ab51162 0x1a2c6a046cb92ae 0xff421386210022)) (q (w 0x10d403d846f01d6 0x280c30b89510a82 0x131c4ad89610f7e 0x181c6328b0f04f2) (w 0x146c2d085ad0c0a 0x23fc4a6870f0a0a 0x1a8c2e28833001e 0x1c5c4ac85bb15de))) (q (q (w 0x19c427086be8d17 0x5e414a8d6f0c12 0xadc365817702da 0x1a2c3a88697057a) (w 0x3c47f8ab51162 0x213c41687ff0f66 0xb6c35188a10ff6 0x69438b89590dea)) (q (w 0x2bbc39a876f1c82 0x16ec1a989330e4e 0x1a0429087f51066 0x1a2e4ab85050e1e) (w 0x1d4401385ad083d 0x8ec14582b7056a 0x2d2c6b7891d00de 0x2d5c4a887bf12b6)))) (q (q (q (w 0x3c47f85050a36 0x1afa15ac9591266 0x130436781711ade 0x1b2e307860d0ea2) (w 0x256c30887bf1485 0x16b46328b0f0982 0x1a2c15a86cb0b42 0x69437a871712b2)) (q (w 0x1fd4419800f11fe 0x255c57782db0d46 0x1cd4393876f1c82 0x14841a989330b76) (w 0x69638785050d02 0x1e1c01b82e10595 0x2dcc23d886d0f2a 0x624044808d0a8e))) (q (q (w 0x6c443c80a3038e 0x7ac10e81e3035e 0x17143d98957129a 0x13c5a5828a806f) (w 0x25643df8afb12b6 0x183c3a584d30e2e 0x3c47f870f0a0a 0x4a426e8e5c838f)) (q (w 0x31c5d7842f10f2 0x1adc267896112b6 0x16b463282790982 0x23fc0f381c70b42) (w 0x1dbc3fd8b35001e 0x1c9c57786a30e6a 0x141429083531266 0x290a063c9570e1e))))))))) (q (q (q (q (q (q (q (q (w 0x71e4ab860d038e 0x5ec21789f10515 0x1adc308895b1486 0x16842d68c650982) (w 0x22c401b80c7038e 0xacc16082bf0572 0x39040d2837f073a 0x2bbc3b786a30742)) (q (w 0x202445089330e4e 0x20cc056891906a6 0x14843ff87f513b6 0x16ec38785050d02) (w 0x258c39a800f11fe 0xb450e895714ea 0xd140e88324805b 0x2c1c154831506fa))) (q (q (w 0x1e0c01640378e4e 0x15c403d89de815b 0x6961aa888a818f 0x71e0168363005a) (w 0x78e335868f0c69 0x71c1b18e6b1149 0x151a0e3c02d0b76 0x1e044a441e78862)) (q (w 0x181c23b866f056b 0x15c403d8b571cce 0xff43ba894b163e 0xb2e2b88e96857f) (w 0xd5449f8b1f1292 0xb41fe8e910f02 0xb8630f80ad038e 0x250c192c6170c49)))) (q (q (q (w 0x2c8419687230462 0x2edc75a83891d72 0x15c46df45c58e36 0x17340c4878e8d03) (w 0x32a2c0c5810fd2 0x1602065c21d09f6 0x32c43b8525011a 0x19434089390966)) (q (w 0x6c442480870052 0x3a407f810f035e 0x24fc4a48c150b8a 0xf4c1ea87811296) (w 0x2cd441685ed06aa 0x147c3ff87fb0f66 0x1c3c282861f05c2 0x6401683cf0b76))) (q (q (w 0x2b605681c702d2 0x1bf475c83c71895 0x1c6c6b2832d15ea 0x97c14842e18482) (w 0x25240db866b15ea 0x43c424878100ca 0x1cd412085f105c2 0x3c4a588fd1282)) (q (w 0xf1c6aa4525879e 0x2b41aa8524878f 0x2b60e3802d0b76 0x2a2a292c95f1365) (w 0x1940a58b9f1aee 0x395466c83fb12be 0x39bc2d085ad0a32 0x3fc3c08aef0a4a))))) (q (q (q (q (w 0x14fc28d872719fa 0x3a446f3830f0e36 0x2ea452288b28a4b 0x1a2e4dd851f162e) (w 0x18945d48b591825 0x1fd43fd89db105a 0x8c44dd86170d16 0x1c3c282832d0616)) (q (w 0xc3c6b789c3136a 0x151c069813c8d17 0x2342c084b70b92 0x21c065887f0112) (w 0xf4c1ea81af0362 0xa403287b313b6 0x205c3ff87f51826 0x1a2c07480ff0a42))) (q (q (w 0x14946db89b515ce 0xccc3c18e911bce 0x71c0b48019015a 0x16ec38785050e36) (w 0x3dc4444089805a 0x22e2056cb191102 0xb2065cab71a6a 0x1d42069c08913c6)) (q (w 0xd8c444413d8716 0x33421e9c35b038f 0x2c7448f851f0fee 0x160630f870f0a0a) (w 0x16043bac66f1a89 0x1aac34b82f31252 0x24940e1892f1c82 0x1a8c393800f11f6)))) (q (q (q (w 0x244c5ab89908b03 0x312c1ad8580909f 0x34c3c1872715de 0x34e2dd802d0112) (w 0x34a2c0c38b14f5 0x24c2069c02d0f02 0x224069885386b6 0x2a7c458402d805a)) (q (w 0xd8c0d24089942a 0x6967578a1281a7 0x1a1a436c5f70059 0x34c4994687834a) (w 0x22ce0168595142a 0x22e61ac80d31119 0xb42ca8a151166 0x263c34388089167))) (q (q (w 0xb42ca85bb1192 0xd54044468790da 0x1a1c01689f18b2a 0x234c0d28e70943b) (w 0x232a53ac5bb00d6 0x29ee10f820906aa 0x2562545ca1511fd 0x285472882e11406)) (q (w 0x3c54588071072 0x232c1e38af49517 0x1cd438d8a150e9e 0x141454585470252) (w 0x2bd40a283c69517 0x28543a788cb0fe2 0x3fc08787350e36 0x29d453d83551516)))))) (q (q (q (q (q (w 0x166c2e684b70972 0x16542dd8687143a 0x6c436802d0af6 0x19bc14946879166) (w 0xd540354a1d85fe 0x21b40168595127e 0x1964739893894eb 0xb8419689410462)) (q (w 0xb3c5384a7b8e36 0x127c145800b1517 0x182454fc9ed04be 0x5e419189eb1092) (w 0x2aa607f810f02ee 0x4dc30b88bf1539 0x29ec4a082bf0462 0x1c3c28282e1065a))) (q (q (w 0x3c47e85c90036 0x250c75c8933182a 0x281c1c48b210e46 0x71401685950e36) (w 0x19454f4a7b8b76 0x2aa4424819f0c1e 0x29ec07f810f0646 0xe2457a8b210df6)) (q (w 0x305450381a90e96 0x23f44c787350e36 0xb42ca85bb001e 0x1a1c0e288b310da) (w 0x290c7334a7b94ea 0x2564118865912a2 0x1c6c72882e1065a 0x3194545828a8cb3)))) (q (q (q (w 0x27b412f849f1517 0x5e44f587f10c12 0x3fc087832302ee 0x2bd459086fb0cb2) (w 0x281c75c874b0712 0x2a7e10f87350e36 0xb42ca85bb06aa 0x2aa67488139038a)) (q (w 0x1fc44f6825f1515 0xc8c0bd86fb033e 0x196459080ff021e 0x183424f838915ea) (w 0x1d2c5038eb90c1e 0xd5474987350e36 0x3a4455489f10352 0x71453a8a7b0272))) (q (q (w 0x16542dd88b30d0e 0x2c220bdc86d005a 0x196611c823f1b96 0x281a343c2631591) (w 0x60a459c71b022a 0x5ea4f8c07b0ae2 0xb42ca85bb1cde 0x29d61ac888882f7)) (q (w 0xe4c73f4a7b82f6 0x24921c2ce9b070a 0xe4e0bd802d0bee 0x24622fbc57113bd) (w 0x17d41aa8a8b9d1e 0x3c47d8a7b0726 0xd8c48c439382f6 0x4dc05081c894f7))))) (q (q (q (q (w 0x1eda554c8bf0356 0x147455486211056 0x20ae51789868f6f 0x185c3878505144a) (w 0x1dd448f4987924e 0x24a430b87b7130e 0x1a3434b82f31ace 0x23ec48d870f125e)) (q (w 0x249c1558735001e 0x1e043dbc59b0e2e 0x21d42cd8b73107e 0x7ac109821d115a) (w 0x261e2e4891b0b76 0x2bbc1c586cb0b01 0x1dbc1e18d1d0dea 0x354a2c0c7270e6a))) (q (q (w 0x20fc3c0892f0f6e 0x22b42cd81f116e6 0x34740e389870b02 0x1dbc1d083c31c82) (w 0x39244d887350b92 0x245c393886d124a 0x5ec48d88fb0726 0xb42ca85bb001e)) (q (w 0x7c61af889882f7 0xaa21c9c14b1505 0x232a365c2e905e6 0x232a0ffca5303fe) (w 0x7fc33b88ff0fb6 0x1fc41e283928f6f 0x42433b88ff1196 0x3f63db81ff01fa)))) (q (q (q (w 0x3f44558ead1161 0x255c55a867681fb 0x1f6e1ad89568f6f 0x5ec2dd893f179a) (w 0x20fe0bd835310da 0x22044458e8b1119 0x261e10688c89237 0x17d439a88091bae)) (q (w 0x222c5e6888c94a7 0x16ec1af835b1507 0xe144994ab782f6 0x23fa1c2c8fd115e) (w 0xe12455c8ab1a32 0x2b362fa88af156a 0x2c3e10f82131161 0x2d665218d3312a1))) (q (q (w 0x2c3c5e685811161 0x16ec0078acd1156 0x2adc41f802d0b2a 0x79e09b81e6975f) (w 0x2ebe0bd835b175d 0x21cc2c98141033d 0x138427586bf18ca 0x290c4a8860909ea)) (q (w 0x1bcc104821f0bea 0x3ac008878e976f 0x21cc09480eb923a 0x20cc0f38cd112b6) (w 0x11445cb87f513b6 0x347438b8d81176e 0x1fa435183c3077a 0x2284393876b0ede))))))) (q (q (q (q (q (q (w 0x294c47f89330e6a 0x16542dd800f0a0a 0x5a400c85f50af6 0x166c0bd80f70352) (w 0x20fc10f802d175e 0x22860bd835b156e 0x294e47e848b1189 0x202268cce8d1265)) (q (w 0x17d45298d190cee 0x23f45e688fe9013 0x1504075887294a7 0x1efc0f3845512b6) (w 0x1fd43fd89db166a 0x1c5c6c08b11172e 0x15c452184d31a3a 0x183430786a30786))) (q (q (w 0x1cd45e68aef1896 0x1fa45298d190e4e 0x3c28288090b92 0x17d42bd85950b76) (w 0x2adc0b48019107e 0x2ebc2cd817b01ee 0x5ec1ad88a1005a 0x2c92075c17b06a6)) (q (w 0xaa20bdc71f0482 0xb222a0c3c10776 0x19844e142c98c2e 0x4cc2a387a30852) (w 0x26142028ba90f1e 0x101628281e708a2 0x205a2a3c3531261 0x166452788c30206)))) (q (q (q (w 0xc3c1c88c410b82 0x35c40841038e36 0x29cc65a812f0432 0x392c3e68103136a) (w 0x258c2ca851b1262 0xe5c75841039296 0x12644bd47a38432 0x14fc1af81028f7f)) (q (w 0x22940078915005a 0x3ac452836301d6 0x64e0c983de8207 0x51c46181e5072e) (w 0x17042cc8c55040e 0x252c2dd853f0b7e 0x202610f8c3a87bf 0x252c4b183df136a))) (q (q (w 0x27c40f3899287bf 0x261428280e9117e 0x1ec34089f083cf 0x332c3fb85228d03) (w 0x103434089931752 0x2bd44dd82c70c2e 0x33c4097874f142e 0x14140f387811826)) (q (w 0xf7c2ca85bb0e1e 0x2b9c6b789c30e36 0x3c48a830f1bce 0x2dcc42585c91296) (w 0x21b44da820911be 0xb40818db70b36 0x2ea23fbc0eb130a 0x4bc2918a170d02))))) (q (q (q (q (w 0x304c1e88cf11552 0x202c40187b9145e 0x237c43f85c90fee 0x14140f58209043a) (w 0x26142ca85bb0e1e 0x21b44da802d07be 0x252c6f38ae71b6e 0x3ac081800f122a)) (q (w 0x134c57e85228d03 0x264c307842f080a 0x1fa42e681e71b06 0x16542dd870f0a0a) (w 0x21b44da89850af6 0x270c0168db70b36 0x40c6f38ae71ade 0x252c0078915061e))) (q (q (w 0x2bd20f3c68101d6 0x9540bd82a50782 0x101650186451376 0xf2c4c98ba90965) (w 0x101441d87e31b06 0x12dc25c85c911be 0x35bc4e189b50b76 0x24541878de715ce)) (q (w 0x2ea21e5c94b001e 0x134c0978455142e 0x264c3078cf1085e 0x201c59a8d831826) (w 0x270c34083cb03ce 0xc3c6f38ae71ade 0xf7c4a585950b76 0xb400789150206)))) (q (q (q (w 0x214c075886d136a 0x2454016810307be 0x2ea016c0eb001e 0x258a081c02d01d6) (w 0x40c016821f06aa 0x40e075886d136a 0x258a0f3c7030bf5 0xd541e5c9b5196a)) (q (w 0xb4075800f122a 0xb42a3810310da 0x20f4499402d81d6 0x1f5a075c71b00aa) (w 0x341c094874f0376 0x1c6c3e280eb01d2 0x4a468341038e6a 0x1016706888c87bf))) (q (q (w 0x12ce402886b1291 0x4a42598a3b1265 0x40c0788d070efe 0x1afa081c40504e2) (w 0xa7425bc2651862 0xd1c5838b8d0dea 0x1c9c1d981db167e 0x245c74288c70bd2)) (q (w 0x40e13881031c92 0x29b225cc7c501d5 0x2c6449783b3072e 0x3c425c89171d0a) (w 0x4b4683877f01d2 0x1e0c13884050206 0x3a345cc8d068207 0xc3c3e280eb01d2)))))) (q (q (q (q (q (w 0x20145cc40eb9a32 0x3c468381290a8f 0x3ae68c830f01d6 0x10140758e8d1d09) (w 0x3ae3c1810304e2 0x1664081c5950111 0xbf46bc86be8af7 0xf8426586f505ca)) (q (w 0xecc1cb8b3f140e 0x245c48c88ad0e4e 0x1654138857b1c92 0xb43c180eb0b32) (w 0xb94178803681d7 0x2c1a01bc3b307c2 0xe5c1ca80ad07be 0x222c1d98735006e))) (q (q (w 0x3a141af8e8d0a7e 0xda1efc31904e2 0x220439a8677072e 0x14fc1af888b111a) (w 0x3ac1ef859904e2 0x3e406740eb805a 0x3ae3c180ea819f 0x1e0c1ac83530809)) (q (w 0x21ec45640eb81d6 0x5a45eb84b9125e 0x236c60c43df8efe 0x136448c44b982d2) (w 0x335c1f044b98972 0x136639383b305fa 0x1dfc02a8917125e 0x24cc67e89188af7)))) (q (q (q (w 0x341c074857b0b93 0x36c70745cd9d22 0x12cc48b81250e4e 0x1722259c77f0af6) (w 0x15ee6d389191336 0x15ec74682110965 0xd9c3ea80010022 0x1dfc25c81370266)) (q (w 0x6428d85cd0252 0xd9e7488169001e 0x2f5c1ef8a771d19 0xd9c2ca859902d2) (w 0x136446043679d22 0x84474643df915e 0xf7e3bf83df0967 0x412d87bd0591))) (q (q (w 0x73c2628dec84b7 0x96c01480a1089e 0x30b4238895b0852 0x136c4a8807b0cde) (w 0x17e443c84d30922 0x640f581ff041e 0x1c9c45883fd02d2 0xe7454c41ff9266)) (q (w 0x178c2f48ea318ca 0x22c449980fd1196 0x1ec337847081fb 0xff4214845312a2) (w 0x2bac48e420f89a6 0x131c3b5425b8302 0x124622784c508a7 0x13e42fc81f710f1))))) (q (q (q (q (w 0x30b4248847109a6 0x96c2b9807b0cde 0x1c9c0ff8de901fa 0x24cc45889610e6a) (w 0x206428f83fd07be 0x3bc3dc8a2f1072 0x276c07480f701f2 0x1dfc4058803100e)) (q (w 0x146c4e98d070152 0x17d438785050a7e 0x18bc21340fd801e 0xa5437284a3004a) (w 0x7fe03d866f08e2 0x21dc17e84db1272 0x12da12dc4d31292 0xd0c37a84cb05ae))) (q (q (w 0xecc5e68e0f167e 0x17e412d84b78e4e 0x3a343bf81eb0436 0x276c40d85430852) (w 0xf7c58687f5145e 0x17aa12dc5050a36 0x12e66258b3f0996 0x25422bdce41160d)) (q (w 0x19ac33789591a42 0x169463245cd8a0a 0x254444884ed0bf7 0x276c58689cf1162) (w 0x141440d8819145e 0x224454c85fa8d03 0x31923dec697073a 0x370c43c85e309e6)))) (q (q (q (w 0x22c40f981fb1196 0x130434085f90f7a 0x173456d86dd09a6 0xbcc34b8b0312b6) (w 0x96c49989610af6 0x3f40948e910efe 0x96e45588fc81fb 0x22421efc00f07be)) (q (w 0x1a064b085cd8d2e 0x2c443dec66f08e5 0x124430b8d1f07fa 0x5d40b98c2d12b6) (w 0x1c9c282853f0296 0x1a042bd47d58c3e 0x1b3c359813c8d03 0x4f45708cf6827b))) (q (q (w 0x19bc68f83fd08e2 0x200c3ea8aeb0ae6 0x1244282851b13a6 0x14fc39a87270296) (w 0x1bc616895b0c2e 0x25843408129123a 0x24cc458877f1c8e 0x16542cc825b07be)) (q (w 0x17d4007836701fa 0x12c327844e81fb 0x2b94238813d8dc6 0x247c03d866f1ac2) (w 0x17e443a84d309b6 0x3a3417e81eb0436 0x147c1fe8055125e 0x276c0748a2f1032)))))))) (q (q (q (q (q (q (w 0x274c68383531006 0x1dfc38785050a7e 0x236c1a98d7a86cf 0xd9e3bf83670272) (w 0xd4c50a84b31159 0x3f41b385950b32 0xf7e748802d01d6 0xc4463286cb1ac1)) (q (w 0x1f145468d0b1532 0x15ce337871b1162 0x256c63c86a31405 0x17a42f18ddb18ca) (w 0x4f20eeceb503ba 0x89c17f8a1d1ac2 0x134c107847103ba 0x25642fa81eb0bf2))) (q (q (w 0x19bc03d83fd1a26 0xc9a09ec5730352 0x8fc5248c7918ea 0x5142f187f118ca) (w 0x19bc75a85e9027e 0x1b2c35986e283bb 0x59c195838915ea 0x17e426984710092)) (q (w 0x5fc0ee88cb03e6 0x1ec3378573027a 0x147c1fe8d131622 0x28bc41c88190e36) (w 0x201c4ed80e91232 0x274c68383531006 0x258438785050a7e 0x17a4632413d8efe)))) (q (q (q (w 0x232c4a381678bc6 0xb407e813d0272 0x4f60758e9107be 0x2bd436586b30dc1) (w 0x1d2c3a6849d0712 0x77638d87350d2a 0x3a443bf8961027a 0xd4c48c413d87be)) (q (w 0x3f41ef813d041f 0x83a09ec02d01d6 0x4f42ca85990112 0x3ac01680fd07be) (w 0x4f615c875081d7 0x19bc1798697052a 0x3ae3c180ea844f 0x24fc49982190709))) (q (q (w 0x3a2c48c43858352 0x3a2c552892487bf 0x1540564471870a 0x341c07485c908e2) (w 0x9c4075802d001e 0x4a4187854688e3 0xf7e1ef89248a8f 0x245c749812d130d)) (q (w 0x15ce49f888b1266 0x4a440285471119 0x231c3818b908a8f 0x249409683b3134a) (w 0x1c9c2a388891232 0x11c42a3c1290ae6 0x40a238c27101d6 0x3c1c283df0352))))) (q (q (q (q (w 0x263c48b410384e2 0x22ca1c2c5951266 0x12424843df8b2a 0x247c3c6857b08de) (w 0x13c02c8aed072a 0xdc43a86010bfe 0x1cd456e8e8d02d6 0x26c472483fd03da)) (q (w 0x2b445689250a46 0x1c9c1ef88891232 0x1eb45178103070a 0x14fc4e9880b1006) (w 0x151c138870f0a0a 0x9c4075802d08e2 0x40c1ac84048207 0x24cc74a89168207))) (q (q (w 0x196472b4385927e 0x2f64749825d043e 0x3a42e483df861e 0x11c674883851a0e) (w 0x254430b882b0a3d 0x27c42c18e431622 0x390438785050616 0x35bc4ad87270696)) (q (w 0x1fc22a3c805061e 0x255c2a380ff021e 0x4a4564880504c6 0x3a441c2830f08e2) (w 0x151e5458e9088e3 0x20141ef816d1d25 0x17246398a2887bf 0x11c42ca838507be)))) (q (q (q (w 0x25621c2ce910a8e 0x147c1fe8d131d32 0x1c6c5aa8d9287bf 0x124333844e88e3) (w 0x176c300846f08ee 0x18fc3638d0e8a8f 0x11bc30b82310852 0x3ae4303895b065a)) (q (w 0x15c42a38a9f1c9e 0x2564588807b13e2 0x1c6c1fe870f0a7e 0x15ce02a89570412) (w 0x174431c869b18c9 0x9041708bef0bb6 0x15cc57a45c98e36 0x17245888b5708e2))) (q (q (w 0x255c39a83df12c2 0x20e428f83fd00aa 0x201c0748a2f1052 0x14144e98d071006) (w 0x283474944718e1e 0x137475a89608d03 0x1fc42f8895915f6 0x13c037806510f2)) (q (w 0x177c387817f040a 0x186414542058412 0x1c8c1338c1d0472 0x276c2a1842f12b6) (w 0x14843f887f500ca 0x81407480ff021e 0x177c1048b59078e 0x4e434089571196)))))) (q (q (q (q (w 0x1c3c28284710252 0x165450a42058666 0x1c8c35c8b3e88e3 0x7344ad83a109bb) (w 0x148c31081ab0c2e 0x15f414c8bbc8d03 0x1d643528335066e 0xa44ad8a030c2e)) (q (w 0x11bc3f886670852 0x1ec07f810f08ee 0x14742058b110ae6 0x1a6c4b089590d02) (w 0x2bd434484a30d2a 0x17fc5aa874b18ca 0x1c6c2ed85d10c02 0x232c2cd8a9f0e6a))) (q (q (w 0x8741048b0f10f2 0x64387850503d6 0x255c2ca833302d2 0x1ee4075820508e2) (w 0x200c4148a2f1016 0xb44e988071072 0xff42e48b108533 0x232c2ef8e50866b)) (q (w 0x1a2431086810c2e 0x1c6c3a78af50e96 0x148c0d685950e6a 0x15f62e88c648ae7) (w 0xb842e4c69b0bb6 0x1d2c19a857312b2 0x2d5c04487350e36 0x255c2ca870f0a0a)))) (q (q (w 0x28bc40587b908e2 0x2264e988031052 0x1a6c30985711621 0xb443b8896f093e) (w 0xa2c17482e712fe 0x1d3c57a832304be 0x1cd438d86a90e96 0x43c29187f100ca)) (q (w 0xa6404480e901fe 0x14144e98803145e 0x255c2ca83330e1e 0xb4075820508e2) (w 0x113 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,5839167529),(9,792726454290980997),(11,1044931881915957381),(12,548888),(13,1491011),(14,792726454291046533),(22,567511833541009493),(27,5172633483635471287616457976062104),(28,1843241),(33,113260906021007),(42,1148524019999645844),(45,8265100717857529208985),(53,8265132206215576158260),(54,8560081976655388745861),(59,1040432131183132807),(65,900812294652559497),(66,954862087519273109),(68,347118091470867937208494595690693566849046),(69,139650191573017),(72,4462669916623847844076646281920645),(76,180357890822126027932975986149641758095864728257789976),(84,1376296),(86,810733705034899477),(90,4503205020737253030085446568378502),(93,139648178307127),(97,1013428677709955220),(99,8892344063958369771673),(101,725163659088871452),(103,210466129132569437224426446854),(104,86441664369572614550757395),(105,12215058497),(106,1072080858845255452864521863187),(117,9408406989425546551381),(125,163423802254450952530827460612),(126,5172393296667939694067986299617334),(129,631395363865746232076961054772),(138,140200417616053),(139,8449599696438547423365),(140,14295670941),(144,1144037465621446814),(147,1071984270166769830),(149,15089828501747556081668),(151,1130504123328045206),(152,1031441426146336915),(158,129757137445029),(177,963870386419859607),(178,1013416030843011231),(179,9408843892471847182400),(189,1031427681043259561),(199,47525620721578901624694724067850338318),(201,477902286077325449020279333019),(202,9224371956933029240979),(210,9408924967162623729823),(211,1013428127148531847),(219,137455128584380),(222,1148550411634352305),(223,4503239673990855957787666187206804),(224,67103352950436192794558599),(225,74355579301681362094522420),(227,98966247579700),(238,1148550409889423529),(240,140203907653852),(241,1085493417432391844),(243,1099002016284696733),(247,3166850113202627131669033295454382120826470417),(248,123155503644725),(250,9371815283689343926297),(255,596751179678743734899375939737),(256,869283249305419806),(258,347118091470867928141108249242304785154103),(263,105565196386359),(275,8892321545958555197576),(276,15089819494550180372486),(277,262460819745340580137078677510),(278,224307217989731),(279,125359158239381),(281,7933005268139679883414),(293,8744788114220317450372),(299,1040435979809628310),(301,77075219795527307280842780),(308,1013428127954018457),(312,92369177993301),(315,628947897897755379059177734292),(316,1148553161084772559),(317,1612349146651205670),(322,140202833797310),(333,1769972931565568044),(336,7933005268139210096788),(338,855784545655709849),(339,7221112276277194897574689233477730),(340,12483674284),(342,287234733838021518402490253380),(343,1040435979809603759),(346,131953609678902),(349,9076667379610442629270),(351,20828873962438043813525131857954425494647276576822),(356,886453927976558133305177079814),(357,8892344063958235553945),(369,131954281275456),(373,106115355779217),(378,9261373529272213880982),(385,9076798001593164652694),(386,1148524019999506456),(389,1031424932129874068),(402,13134604254669603110948),(403,103366241058964),(408,106115020095636),(416,1044931881915940873),(417,104465886920854),(421,1107989974220185750),(435,42373057289167676491351203595770568759),(436,4990022472863264925714901640593543),(445,1148553159809392795),(450,42372245886303459742350040109171523636),(453,12685000861),(457,855784545856987271),(465,2408769074122807399450644627130253941163556996),(469,106115691282591),(474,7969862721992052097160),(483,9408839372927153725590),(485,76773468028079941863866432),(489,12080840769),(495,31059597294445044958708308814458046211319013195840),(501,586853704731496090487578239174),(505,1031445275377049801),(506,108311694327940),(507,109411205955716),(508,116008275722372),(509,124804368744580),(511,2150158273491421285300415744196626),(514,684616416888258584),(518,13503584177088541343790),(527,1026937276964864197),(528,954875284611965060),(529,1026932878649892996),(530,1026937276696404100),(531,1026937276964839556),(548,963883583378350214),(549,1035941177416278150),(550,1035945575462789254),(551,1035945575865442438),(553,9408965512753544028359),(559,604181237950603220591672991878),(560,954875284611965093),(568,140200686035037),(573,15053020595190753755202),(575,112709740839044),(577,113809252466820),(579,334874739488324541332101927262385362616454),(580,120406322233476),(581,140202833535135),(582,990910129817165977),(584,77078245480481431196590214),(587,8296352310013454361379438493581316),(588,106115557105833),(597,594282856124500891624589729940),(600,1612345298024800335),(601,1148524019194241177),(602,14462814868921438027822),(603,1148524020133863574),(604,77078097807443052648186014),(620,1148550409084133545),(622,140203236245679),(627,8302034751047723122833),(643,262468981064678267941168398340),(644,102762421323924269040902169),(652,981902380739747986),(658,5172564149623653324776097274568769),(659,1531274456545656852),(666,990910679573102740),(670,1062970472835752084),(672,105015642783903),(675,347125403320250879887809131271706008281224),(682,999917878962077846),(685,1013428127551529110),(698,4888635183343634662821144357437576),(701,1148518521837527190),(702,77077323039681759478808640),(704,5172571589052354759486256362791065),(705,1098977826827509908),(736,1144031963700273247),(738,3969879773400206819802679725458735127245389878),(740,77077765788571572907802688),(742,77077913321968672837968022),(758,1376321),(760,1031423831812808851),(763,72846082571946965169545352),(765,8154388734265932357696),(773,68010010412655666762342557),(780,12148154541),(782,15436906723),(790,4949484888639168088682494141178004),(794,1062977070777794724),(797,131401304367238),(804,1076488417469587590),(805,77077212309670572951150745),(810,8412688192242479177875),(812,631417126633765934862393614432),(816,1040457421293019305),(825,1080994217999302833),(827,140200686051488),(828,32522202715204141655508387599834660230389647425542),(831,287233222680688454420377403412),(833,262472305979671133941301526556),(834,9076770979996205637767),(835,9408663734191557623943),(837,190087654872343137158303179269305013238884695781580865),(838,1639371844329504812),(841,1085493417432424617),(848,1080994217999302828),(851,945896811412457682159788343342),(852,140202497974445),(862,1144046262788341966),(863,1080995317645164718),(864,1144046262788145326),(865,1144045712428351662),(868,981901280825409620),(869,132503634845865),(885,15385134060406556999730),(906,68010305583076647376248896),(921,12101519022649973981192),(927,74357940935341590908985522),(936,15839494332),(938,139650057117748),(940,1612345298226036774),(941,129757473153181),(945,7121258445354744332312),(947,999917878961954963),(952,140203706269886),(953,1044961022799421613),(954,8892393616748611764393),(964,7969961813278951940243),(965,1044931881915957257),(967,1787965337157812228),(968,106115489980583),(969,1823994134176776196),(970,1842008532686258180),(971,959366236768223379),(972,1878051627853185044),(973,3547445),(974,1040449724912705683),(976,33853944744784538091667500),(977,1013416031312748701),(978,68916630855267512113897604),(979,106115355779241),(980,21103583736698346516996984514950627336),(982,3547417),(983,3186971),(984,2793757),(985,3547421),(987,77077285966022685506666560),(988,3547423),(989,3350817),(990,72845750530553640209686664),(991,7121294493398116597919),(993,9408852906269715611798),(994,103915996053532),(995,1008926177124515936),(996,262470492037476332793191841836),(997,8191178623676855869590),(998,869295345544569001),(999,13208332683068834390054),(1000,9408947495606255190175),(1001,3547447),(1004,3187055),(1005,123158187999285),(1008,4624864784904939294597509730713608),(1009,3514697),(1010,1085495068646285488),(1011,80273342496875),(1012,14610298737421724516418),(1013,756685010740740136),(1014,900800198816596040),(1015,8523395679932774531204),(1016,864771401797632064),(1020,9076811512392851906713),(1022,3514709),(1024,869295345141809302),(1026,1148524020133961878),(1028,1013416031312748697),(1030,7969952817076222886035),(1032,64080189707046046227693714),(1034,959376134184804486),(1035,1143994578694602878),(1038,15643275875352775884832),(1039,954862087519248519),(1040,9076653868811560345735),(1042,1080944183911415920),(1044,3416421),(1046,3481957),(1049,3383655),(1051,13245334269153726152766),(1052,3481959),(1054,1098981675453816980),(1057,963850593599782998),(1058,1031427681311695017),(1059,1652857348336697348),(1060,819735405523927094),(1063,594279226837983090544078290984),(1064,1035908187637710950),(1065,139650057355329),(1066,684627416702812184),(1067,1008886589873487968),(1068,4990002658265853808802149428289682),(1069,810728206269186100),(1070,1040435979809554582),(1071,1085487921216790728),(1072,132504104657056),(1073,569517707998579924663146971289),(1074,1085473625686147231),(1077,1148550409084117161),(1080,711654512695975969),(1081,1103508914581086358),(1085,1085473624411054233),(1090,8449622216635707965641),(1091,1085493418237960368),(1095,118761551700173),(1096,9408902448062492024982),(1107,869283245211238428),(1108,123709488275604),(1113,140202497990837),(1114,4422080338314117699579800034803847),(1116,105565331324983),(1119,262471398990104467994314973190),(1126,981897982156251301),(1128,6494042136800291520647),(1136,132506520617147),(1137,7969961830873688367239),(1138,968374537145360519),(1139,1085494515534733448),(1140,9408924968811622998164),(1141,8892344075504449691793),(1142,132504910045341),(1143,8892362086054467592393),(1144,9076883578782177681577),(1145,1013430876867518665),(1146,1112521064658206901),(1147,8191169589536344596534),(1148,9408920467961177366734),(1152,8892393620048421658781),(1153,1376281),(1158,8892375604549595537584),(1160,106115020226720),(1165,631417428348581342334815535128),(1166,7084373967159050666048),(1174,131953610186806),(1178,1112514464904028328),(1179,887309742174822532),(1191,8560329705973257527462),(1199,1148550411030290613),(1202,140202028310685),(1203,8560329705973257527465),(1204,1026941673937477800),(1205,9408839397120100843670),(1206,1040435979809603750),(1207,1148541615004549255),(1209,1126034063167815853),(1210,591805464962424588981524570308),(1211,8560158541147924627616),(1212,9224471047120552165580),(1214,8855464099805180633236),(1216,9408911461862038323398),(1217,1148518522240204950),(1219,8301904127963743830046),(1228,15302557813),(1240,6641395372868669702174),(1243,2509095202101826362038661471388386839602176064),(1247,131953475969076),(1251,1067452076256952372),(1253,105565196902452),(1255,12618036868861838114889),(1256,846776247090651269),(1257,1540282755446382614),(1258,140200686117036),(1259,1126032410477502638),(1260,9408812373322977894598),(1261,3383639),(1262,1544774809060671496),(1263,72846082639502610793832584),(1264,1071984270166614182),(1265,12215287873),(1266,140203706269907),(1267,8486403092793753395252),(1268,837756402579759253),(1269,837758051981418645),(1270,9408852908469007302810),(1271,140203572035797),(1272,8301940149613401129108),(1273,9408839395470833500310),(1274,139650057248820),(1275,8302034753247350628505),(1276,8892344075504718635209),(1277,135802303979668),(1278,7969952822025367494789),(1279,1067452075250319412),(1280,135806062526684),(1281,1612349146651205702),(1282,8006697660041149349940),(1283,140204108906684),(1284,8117540287063797440665),(1285,9408924967162288185503),(1286,869283249036984350),(1287,65287639638491247896166430),(1288,15237474527328594346039),(1289,140202498031797),(1290,140202498072757),(1291,137455128584412),(1292,3468379745758919294996),(1293,129757137592507),(1294,8892235959972979155080),(1295,977365238222061640),(1296,977365238222078024),(1297,8191327264458348617881),(1298,6896583820305423996690734640431124),(1299,31133566520765789206003734),(1301,129757607370909),(1302,100065759109144),(1303,3416405),(1304,240188780772708476631948460052),(1305,8597047484457519939624),(1306,9003096603039176081604),(1307,8006751703236677795904),(1308,968378385771675798),(1310,1148539963052540076),(1311,240188780514431535002392174612),(1312,73752777004220180550230217),(1314,9371923354684687646792),(1315,140204109037756),(1317,8892393620597372362921),(1318,8006706667240404090934),(1319,869295344739147911),(1320,855787295844221082),(1322,8117540287063462060180),(1323,1085473625686220960),(1324,999917878961578119),(1325,8892344074403931488409),(1326,132506520879292),(1327,15839232179),(1328,16442359860),(1329,9371635122109512581172),(1330,8855126288044705611828),(1331,1148550412171223229),(1332,9076622340864785694855),(1333,1098995419684708499),(1334,1085473625820594345),(1335,968384434159108228),(1336,140201759989950),(1337,137453719003317),(1338,98966247497780),(1340,9076901584935490994326),(1341,105565196288025),(1342,54502851066865213088446236028446441480),(1343,1148522370866495638),(1344,8560185559446818193543),(1345,9408839360276326694936),(1346,1044961022799356068),(1347,8302025742199402438809),(1348,8043708269822064246824),(1349,77075662589491601434214452),(1351,1098999267975372974),(1352,972894631594533012),(1353,574473094970082794893887996036),(1354,105015844151461),(1355,132505916776636),(1356,132504910004381),(1357,2924885),(1358,287232618107098182663197196308),(1360,45640750174646680762785830),(1361,69822882570179408582328452),(1362,100617461932180),(1363,855784546259771542),(1365,6641553030194527731764),(1366,7822144650911939199040),(1367,7895931627206777421888),(1368,8892375584755768656008),(1369,9076770979995400429718),(1370,725165861937872960),(1372,14765490285),(1373,609133602681357536394053042308),(1374,1130525566757953671),(1375,8302007728899599098006),(1376,1085498367651127504),(1377,74357129233564150579642518),(1378,999920078253867162),(1379,1013431976446263501),(1381,9408852906269245431961),(1382,631417428828201191850891345948),(1383,1144045712428294318),(1384,42374010718411283269738077724578283656),(1385,8302007725051375820960),(1386,15839494323),(1387,131951596412952),(1388,8560158544446727987336),(1389,1085495067505172649),(1390,123708011634833),(1391,968374537145335958),(1392,8892402610751847866504),(1393,9408947495606255337644),(1394,8892235973167320187016),(1395,9371635123209427206198),(1396,106114684526745),(1398,12953559214),(1399,140204243271902),(1400,126037453485803870320500804),(1401,869294245227430021),(1402,12685058222),(1403,139654084329524),(1404,1148524020133838998),(1405,287232617885746262628010369032),(1407,9003056068993060806852),(1408,881516070945989068599440474132),(1409,9408924974859943280809),(1410,3514711),(1412,1148518522441531542),(1413,9076897086833690296498),(1414,12544222866021097578525),(1415,1013398437112578076),(1416,8412616123095850721344),(1417,134156258083027),(1418,140204578291884),(1419,12544240884268099321929),(1420,810733700538114069),(1421,74357940935341591244529842),(1422,8412616116498780954676),(1423,8412616117598292582454),(1424,77078097798421557863170206),(1425,1026937276696404133),(1426,1098981675453816996),(1427,869295345141883030),(1428,1040433780048076967),(1429,9003042535651304448173),(1430,106115557138606),(1431,72846304040972138493558980),(1432,1932088225506574404),(1433,1085495067505172625),(1434,3481929),(1435,8560320698775009263749),(1436,2352987320683521356116354364768264),(1437,9224227824150620070042),(1438,35062317171089103640510484),(1439,140204243271870),(1440,7969952822025031950489),(1441,73752444949314401467441285),(1442,8449617713034402193504),(1443,75566940623001156706558099),(1444,1085473625350774944),(1445,8523260544995784310824),(1446,972894631594533017),(1447,2353026939601072332802993558945812),(1448,549710667369995835210221011076),(1449,9076897086833086128283),(1450,9224471038873879150753),(1451,8301940149613870915732),(1452,475420058105111980443754364992),(1453,8117540287063193264261),(1454,131953475461172),(1455,9002984003701568995476),(1456,75566940623001156840734867),(1457,2924887),(1458,1085498367650930864),(1459,1026918033095172228),(1460,103367843513964111937658905),(1461,609134509597110200597730304150),(1462,995401077208121372),(1463,15237506057473788264470),(1464,1148543812014350496),(1466,1126034059879096485),(1467,2150128559605231334346751075393563),(1468,4665518777507808689520197888180360),(1469,1144019871287582878),(1470,963857191877664901),(1471,74357239914028594649227462),(1472,9076811514592278274246),(1473,972895730301067411),(1474,103366240837765),(1475,9408965501208202059959),(1476,74357239909522245437104278),(1477,869299194170777760),(1478,869295344537821334),(1479,106115557081245),(1481,15975024496765919461384),(1482,12544240880419607183380),(1483,841868142865338988141386137620),(1485,33249260460539738727956502),(1486,9003038032051945513128),(1487,1107994922022486151),(1488,1144046262788087982),(1489,287234733838021514553998213128),(1490,15237474527328594370598),(1491,8781695141208258961583),(1492,9371972920119111884869),(1493,972869339471618183),(1494,7969898762884168753285),(1496,7785431306752970793092),(1497,1013428677173125280),(1498,564565040962565718358415966361),(1499,1532678893464965490492902901805455741245407336106518184000),(1500,8302007728900270194847),(1501,8892344072205848141984),(1503,1107986125592780823),(1504,12215287849),(1505,972865490711134341),(1506,869299193432563872),(1507,1130537659506532500),(1508,102765631458230504574828612),(1509,70126147051754543433900056),(1510,140202632290487),(1511,12080971928),(1512,9371954918370355814558),(1513,124807187701924),(1514,13758931132),(1516,1148524020133937318),(1517,74357129233564152391721113),(1518,9076811516241478590614),(1519,131951596920856),(1520,8265145769249180598430),(1521,8523251546600475107475),(1522,8006742712535601127577),(1523,12654988907653441814564),(1524,1031423832416788613),(1525,74355579301674764756066356),(1526,74357424264358147099312296),(1528,968391031027835033),(1529,1013428677173018784),(1530,8302021240249378193558),(1531,1013430876934627488),(1532,9408852906269715513494),(1533,12101424440460393652241),(1534,9261364533069014925476),(1535,73751596299995726747181233),(1536,73753182868618049020723356),(1537,255041945254959779763485720598),(1538,1144052307887489150),(1539,1031423832416747653),(1540,5801001907481576239178095651897365),(1541,16783410208714565355257269412828520470),(1542,1108016912255041711),(1543,140200014921903),(1544,1107986125795221654),(1545,17047617601),(1546,9408659232236297961500),(1547,1130504123932049558),(1549,123709488275652),(1551,824258248953725061),(1552,7785350250756039655556),(1553,8892344075504718643407),(1554,9408924968811891458255),(1555,15302295669),(1556,5071206588196382832071328220750034),(1557,77077876464532415068152018),(1558,9408924972107942928520),(1559,9408924972107674493094),(1560,9408947497256797872318),(1561,6752319063033396625460),(1562,1108020211259728038),(1563,1148524019664150688),(1564,1035950523265114246),(1565,106115154387104),(1566,12544240884268099248148),(1567,7047444454062500708488),(1568,1098981675319574661),(1569,1026926830060634272),(1570,1080994217999442085),(1571,995412079304810661),(1572,9076766473646993752159),(1573,140204243140798),(1574,4503239690313309890966669876789272),(1575,140202632208543),(1576,140202632470718),(1577,628941550262556261794629034137),(1578,869299739899117598),(1579,1080994217999442092),(1580,134155184079035),(1581,140202162528415),(1582,887303695062114436),(1583,1126034063167692988),(1584,9408812373322977894601),(1585,972894631594926281),(1586,981897982156210240),(1587,1144034165945630846),(1588,7121289989798958989471),(1589,76774722469722402436710526),(1590,981897982155882520),(1591,1148552061572841645),(1592,1148553161084821726),(1595,1612345298225651719),(1597,106115020128404),(1598,106115154485396),(1599,7932964712097090289694),(1600,9408924972660920287408),(1601,13134604257418516668484),(1602,140203571814581),(1603,106115154485412),(1604,1148524020469522608),(1605,13134604253569554685988),(1606,990861194435231796),(1607,8117378109641878962228),(1608,9076798003793396162695),(1609,123709756727450),(1610,8781695141208057897161),(1611,9003002018100078477460),(1612,108312969494662),(1613,12101501001654058819601),(1614,74357461157846294518423702),(1615,972865490711117959),(1616,139653279383652),(1617,968378385771700374),(1618,139650862424128),(1619,139651399295048),(1620,139652204601428),(1621,132504104681649),(1622,139654083772513),(1623,7859218305040390627481),(1624,140203907260589),(1625,1148552060230803644),(1626,1013416031178530976),(1627,8043748802220925706372),(1628,74357830281905344559374511),(1629,981902380337037398),(1630,869298094457880751),(1631,869298094457880735),(1632,7969961829224622252167),(1633,139650191573033),(1634,9408947495606255362220),(1635,70126220906306276918108296),(1636,604183655912936430039030988932),(1638,134156257820859),(1639,1013429776953188487),(1640,13208364209366677250121),(1641,1126034063435989165),(1642,77078245471472032650027186),(1643,9408947495604309180605),(1644,9408938480159858024626),(1645,8412697195593711812805),(1646,65591346981561035033682073),(1647,609136020754362200886062203080),(1648,1148550409084199093),(1649,66800973678358627643179140),(1650,1067469673342738564),(1651,1085473625686147217),(1652,1080983771162443888),(1653,4949472510447701054496573549084804),(1654,8560262142083443769477),(1655,77078245480486929828659406),(1656,132505916580013),(1657,65289669010057028514799751),(1658,8191327264457543311495),(1659,140203705950380),(1660,9408965512754818957487),(1661,140203907522765),(1662,140200014946452),(1663,8302034753246813479065),(1664,1067478469435760772),(1665,9076653868811560542377),(1666,1148538315999994054),(1667,3468402264857574031380),(1668,981902380739747991),(1670,8302034751047723458720),(1672,8523409192380991725769),(1673,8892362075606959333524),(1674,12617996332616766644255),(1675,131956428759136),(1676,9408659225643523244086),(1677,73753367372096930460377261),(1678,1126034062026727598),(1681,9003074085041173471396),(1682,9076770979996407218326),(1683,8302025743849005637833),(1684,1148553161084510389),(1685,1085498367919128657),(1686,12618036868861838041110),(1687,129757473317052),(1688,74357424264358147300638888),(1691,9408938462016574029997),(1692,33249260510085932839911446),(1693,9076798003793396162710),(1694,8892344075504382976160),(1695,8892344075504718618825),(1696,262470492037476332790507159556),(1697,8560113501852780404871),(1698,8892393620598513279152),(1699,869299194304913561),(1700,7969898751338826875015),(1701,9003002018649834406021),(1702,9002898420463094104198),(1703,8043649699386536173714),(1704,1148550411030225055),(1707,8449581680390569533588),(1708,9003074085041039106244),(1709,140203907653820),(1710,968373436022988947),(1711,8301940149613870915734),(1713,8523368657784919343254),(1714,1031427680908943508),(1715,1148555360108077278),(1716,9002826357370961207429),(1717,8302034750497363517593),(1718,1148548761964372158),(1719,1040432131183288470),(1720,8892402629995650343087),(1721,9408852908468201922720),(1722,69218973103236599478550661),(1726,7969862721992052097172),(1727,8302007728900203421856),(1728,9408866420359413891126),(1730,1126034062026743965),(1731,4649061444515789193240),(1732,1148550410023714975),(1733,1126034063100485805),(1734,140203102052525),(1735,1013428677710069908),(1736,4138096883630202113681146359382149),(1738,9076770979996205965462),(1739,8191327264457945718919),(1740,5152341173534742346508954449985686),(1741,1126034062630944941),(1742,9076798002144061571207),(1743,1080994217999245484),(1744,9371914347487110922366),(1745,8892393620597305114799),(1746,9003096603039176081572),(1748,1085497815747567748),(1749,1049465172316979241),(1750,9224471047120015163565),(1751,118211795853513),(1752,7969898763983680381063),(1753,9371954918371362455710),(1754,534855084371945943980223701127),(1755,9371761225098101964828),(1756,77077913403062605470744752),(1757,1148541614467588279),(1758,7969754636150751002757),(1760,9076667379610442653865),(1761,9408839382266559250462),(1762,74356907868128918665355417),(1763,1013428677710069956),(1764,959366238378991749),(1766,7932955736241568268438),(1767,139654083887201),(1768,140203572076757),(1769,1031442526463664276),(1770,9408852905718818726041),(1771,1148555358832697527),(1772,959372835784401049),(1773,140203907670206),(1774,1148548762702676158),(1775,106115624247472),(1776,1098977826827509924),(1777,8302025743298779947161),(1778,1031430430090764457),(1779,824258248953766021),(1780,6752269527285920596103),(1781,8892344070555641061533),(1783,8264879988141621428276),(1784,1107989974488637606),(1785,8744747577974843482260),(1786,71939646596761015184359593),(1787,1067459227310989472),(1788,9371761210249862938648),(1789,2028486098790218399601680219283477),(1790,864795044384989340),(1791,8302025743848468652185),(1792,8892344074404737130656),(1793,1148553160883183799),(1794,140203706032311),(1795,990909029500002437),(1796,105565196656692),(1797,76775681939149551442460846),(1798,869278299422359576),(1800,74357498236005667501957255),(1801,963883583378350217),(1802,869298094457749663),(1803,9076766458802244731033),(1804,8412435935131297382454),(1805,9003042556542897725604),(1806,954875284611965077),(1807,1008926177124515953),(1809,9076901588234025877654),(1810,7121127840962731999256),(1811,67706598095883977393995872),(1812,1843368),(1813,7859209275848755560580),(1814,7969961830870668173448),(1815,544754070291730410376031412278),(1816,896324638145159302),(1817,968378385771577497),(1818,1148524020133937302),(1819,135802303979684),(1820,1035941177416278183),(1821,851280389426561052),(1822,8302025743848535761049),(1823,1013428677844312197),(1824,140200551833772),(1826,106115624190112),(1827,9408830375070526111808),(1828,8191165085933495566388),(1829,9371815265544851341364),(1830,9261364533069216522436),(1833,9003096605238333579460),(1836,869283245211238424),(1837,869283249036984348),(1839,981897982156111924),(1840,855784545655709831),(1841,557140120477820596358422069302),(1842,462803294968580892117430001136235794636806),(1844,8043708269823003770934),(1846,1148555358832615596),(1847,1148539965535609013),(1850,140203236507855),(1851,9371959419221405409406),(1852,1035947774888738918),(1853,77077323035186406322208870),(1854,8892199938872743035039),(1856,9408839382824302059689),(1857,105563317338165),(1858,105565197107264),(1859,139648178307125),(1860,139650057568382),(1862,140200685936800),(1864,11275001941),(1869,1148524020469407904),(1870,9003096601389706879145),(1871,477899262766580139683649945621),(1872,105565330604057),(1874,1148550411030290604),(1875,1148541612990996633),(1876,12215058485),(1877,5152209938892448535766141411975253),(1880,869298094457823392),(1881,9371815277092005724213),(1883,105565330604085),(1884,77077212219592533089869982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1955338 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19e44588191037d 0x20a44ed8b970a86 0x29f43ef87dd145e 0x1fc42f889591622) (w 0x5fc027806f00ca 0x5a400c870f0a0a 0x255c1048b5908a2 0x1c6c57a874e8323)) (q (w 0x8241e38735037f 0x4a409c88cb0bbe 0x165423889570112 0x40c1c28e91040a) (w 0x3a44545802d01d6 0x2262044c0eb0206 0x3a467e410386c6 0x15ea14ccd0701a6))) (q (q (w 0xd8c06988a31962 0x9c43c082990252 0x34a14cc02d0112 0x22414c85951166) (w 0x1a1a0e3c089038e 0x33f449f4299861e 0xb86683835501d2 0xc3c58486591bc1)) (q (w 0xd5449f42e78e36 0xb8409482e7066b 0xafa170c00f1216 0x25246898b1f0a8e) (w 0x5cc0ba83fd0a7e 0x344c58f42bf99fa 0x33f41c2c3fd1292 0x2d5c15f89f0878f)))) (q (q (q (w 0x3a4517851f078e 0x17b41aa87811006 0x1c3c28289d31a0e 0x3fc00587ea857f) (w 0x35a42ed85d10b5a 0x1c6c29286a90b06 0x3c47e830f1612 0x17444b78e6888e3)) (q (w 0x1c8c6b382790a4b 0x1cd421781dd1286 0x33f42b9c9391292 0x147c3fa89db0a86) (w 0x1c3c2828781078e 0x15ca340c12913e2 0x15ce2148949018e 0xd241318cb11049))) (q (q (w 0x15cc393830f1612 0x1fd43c089db0a86 0x3a407f810f0a42 0x1c3c28284710d02) (w 0xb841aa82bf0252 0xb40758089038e 0x2c741fe82ca857f 0x70c517861f0a3e)) (q (w 0x274c3c08803125e 0x3c47d870f0a0a 0x2c5c5f541c3924a 0x24ba170c91f0a0a) (w 0x1e046b78265185e 0x1fd44ed854313ce 0x23ec393850505c2 0x10a44ef42e1801e))))) (q (q (q (q (w 0x1e044ed892f0a86 0x15c407485210fea 0x4a4170807b13e2 0x141448b87270386) (w 0x249400788fb0e1e 0x2240e382bf06aa 0x389a0e1c02d01d6 0xb9c6f3832d01ae)) (q (w 0xcd438d830f0cb2 0xb86007890b057f 0xb9e27a866f0dc5 0xcd62e285df1191) (w 0xb9c49c83851816 0x1b2c3598a171282 0xe2457a8c151292 0x1cd438d8a0719fa))) (q (q (w 0x200c4148e910e1e 0x1b5c14a438593a6 0xe241918ce90d96 0x1c6c3a58a07093e) (w 0x183430985d10e6a 0x5b40b8816f17ee 0x25020b8ce91070a 0x6ac50b81cd066a)) (q (w 0x1cd467e8c151292 0x14144f883c70a46 0x202c3dc8e910e1e 0x274c4018829145e) (w 0xb9a0d5c59502e2 0x252471786cb0d66 0x281c2bd838915ea 0x3a4291871b0d52)))) (q (q (q (w 0x200c51781710356 0x274c1e883d50f02 0x3a441e7870f0a0a 0x2c142a141718b2a) (w 0x176c29241ab9076 0x200c4a088290b8a 0x25242a181dd142e 0x1c3c28283c70ae6)) (q (w 0x1e047488cfd0e6a 0x165474883cf13e2 0x70c17081710252 0x71c01680eb0112) (w 0xa2c17482b482e3 0x2bd4424806504be 0x1c6c50381150646 0x3a440b880ff021e))) (q (q (w 0x2240e381c30b2a 0x3ea0b8c08906aa 0x289451380d1005e 0x12442fb891f1816) (w 0x440378c2d1252 0x1c3c29f8c330296 0x28bc39381690032 0x202c3dc81cf1006)) (q (w 0x1ec11340d193a6 0x22b4605891f01f7 0x285c068857b0b9a 0x1e044d8892f191e) (w 0xd544f183d107aa 0x249439a800f11f6 0x10ac1ff8e6481a3 0x7762cb870f0a0a)))))) (q (q (q (q (q (w 0x247c4f381ab0f9d 0xd2412a80fb1252 0xbcc6478ad51606 0x15ec5ae86c50d2e) (w 0x23ec28289170e4e 0x5c40688129001e 0x2240e381c30b2a 0x2241aa802d01d6)) (q (w 0x34607581f10113 0x11cc237866f0a01 0x35618680d481f7 0x199c6ed850108ed) (w 0x364207dc0fb089e 0x100c4d58d8d0486 0x148c1fe80fb131a 0x5d40b684850902))) (q (q (w 0x1edc25c8e9f0436 0x50442b806f0cee 0x1c9c0a383b30726 0xd4c401893f145e) (w 0x141429f812913a6 0x242c4ab83190e1e 0x12dc4ab40fb801e 0x3ee07d800f1216)) (q (w 0x3ec0b8c353127d 0x3ac01680d106b6 0xec14540d18112 0x2df40b0869b04a6) (w 0x303c2bd831715aa 0x2bb41ca83dd04ba 0x1cd47468c6d006e 0x16542ef85db0ba2)))) (q (q (q (w 0x222c07b8d071506 0x14fc1af888d1236 0x222a07dc2710632 0x4a41af888d096e) (w 0x344044802d01f6 0xd6c044835304e2 0xc5c6b740fb8112 0x70e3f8895b0357)) (q (w 0x2460a080911239 0x2444488df30af5 0x16042ed85d118ca 0x19dc2458b6d1162) (w 0x246587825b159a 0x3c07480f706a6 0x3ec068808901d6 0xecc17883e6838f))) (q (q (w 0x224434f857a844f 0x176c2e8891d18ca 0x2db445885810212 0x2b34048825b0cee) (w 0x87c33b4091961e 0x3472084c8ff11fa 0x2bbc1e183bd176e 0x87c4a885470ede)) (q (w 0x5cc0ba87350e4e 0x1a6c34e809a84b7 0x1c5c121874b004e 0xff412d8451172e) (w 0x200c2ca8a2f0a46 0x24740b689d31a0e 0x141429f812902e6 0x1cd410e821f0e1e))))) (q (q (q (q (w 0x180435f8aee8487 0x11cc237866709c2 0x9ec363862084b7 0x181c3a542e18c2e) (w 0x256423a87170d3a 0x256c12a82e11466 0x20cc4168d6f0692 0x4943fa87fb01b6)) (q (w 0x96c1fe80230a46 0x1c3c28d85f712c2 0x15ec14e87350e4e 0x27c403d8451043e) (w 0x199c568425b8ae2 0x96c2488b4b185a 0x146c03d89f1103e 0x87400785050a7e))) (q (q (w 0x1cd410f89330e4e 0x165438b8d9a84b7 0x3192170c521172e 0x196c2d085ad0d6e) (w 0x21cc1a187071a3a 0x10bc4ad8b4b1ade 0x1fd44ed85430852 0x96c4a8830d85c2)) (q (w 0x1cd4121857b053a 0x141410f89330e4e 0x90e00781090e1e 0x183212dc6771a31) (w 0x15c46b98bb30afa 0x312c2e4874a866b 0xb845cb8e410e2e 0x28bc12d8735066a)))) (q (q (q (w 0x274c68388030b2a 0x3464393870f0a0a 0xc3212dc00f0212 0x89c5ac873508a2) (w 0x96c094857b053a 0x4241218d190e4e 0x1c3c28280910352 0xb40e38353001e)) (q (w 0x344044831901d6 0xbcc36e409181f6 0x2a22068c6650d56 0x2c73440eb8016) (w 0x2241ad809081f7 0x2461d482a88113 0xbf4084c3e1197a 0x27340e3c7cd0722))) (q (q (w 0xd64113c94b0efe 0x24c2121c00f122a 0x90c744425b86be 0x90e04488a5136a) (w 0x35c2ca812f14e5 0x1e8c07488110a42 0x200c5178e4b0f9a 0x1c3c282851b13a6)) (q (w 0x245445283591296 0x31a2170c931001e 0x1bb4596832904fa 0x2e34106834b04ba) (w 0x4a409688df18aa 0x252c498830f05c2 0x3c48a88a506b2 0xb4452824306be))))))) (q (q (q (q (q (q (w 0x3502121c08912c6 0x6340c480f509ae 0x341c2fc80a50142 0xe842cc81cf039a) (w 0xf84461887f11be 0x7ac108821b040e 0x20641c88a5705fa 0x202c4ed89cd0f72)) (q (w 0x261401689d30efe 0x258c00789150486 0x89c48a40f58112 0x237a113c931001e) (w 0x3d411381391d56 0x24c44b18243136a 0x87c1e540f58112 0x90c49880f50bea))) (q (q (w 0x2244b1800f122a 0x136c0ff899281eb 0x17e417e842909a6 0x276c40d89cd0a86) (w 0x2c343fa8a2f0efe 0x86c461887f0b32 0x141428d81eb0422 0x7fe007891512c6)) (q (w 0x373a113c40b1a81 0x3d44da81ff10c2 0x90c0448963005a 0xb861a9894a83ff) (w 0x7fe07a808903fe 0x258c0078eb31229 0x3ac44008aec861b 0x7fc10f830c866b)))) (q (q (q (w 0x2244b1824301ea 0x7fe1b188a481eb 0x35ba121c0f50112 0xd5407a430d861e) (w 0x3d43c1868a870b 0x379c573871b01d2 0x90c00789151296 0x264a1e3c089070a)) (q (w 0x209c4f889db139e 0x14742cc8625136a 0xc344e18617078e 0xcb44dd8ae70462) (w 0x37e4187830b1bce 0x3a438d83851296 0x5a4016870f0a0a 0x3c04489150486))) (q (q (w 0x10a40638992878f 0x276c4e18543085e 0x4a43fa8c13061a 0x1e0c6838521136a) (w 0x3d4016870f0a0a 0xf1c00789150486 0xf2e04483851296 0x3c48a8de715cd)) (q (w 0x16646db43d19296 0x10a40638c1287ab 0x3d44c985050a86 0xf544da800f122a) (w 0x2240168243070a 0xb2c60943ff8796 0x200c517852307fa 0x1c3c282899307fe))))) (q (q (q (q (w 0xf1c07a800f122a 0xe141e583d5136a 0x304a1e5c0890486 0xff45d4824103c6) (w 0xf2c228842f1432 0x252c1e8830d1386 0x245401683c7070a 0x90c07a800f0112)) (q (w 0x35bc3838966805b 0x214a1c2c6670487 0xb604480f5005a 0x22c2044ce251119) (w 0xb207ac933154a 0x199c4b343c78ef2 0x229c19843cb90a2 0x3c472c833087a3))) (q (q (w 0xcaa1e8c0e907a2 0x1c6c3e288b103ce 0xf444ab888d01e2 0x261c49f41e781d2) (w 0x396463e83d186b2 0xffe65a889887ab 0xcc2238cc7d127d 0x97415443d587aa)) (q (w 0x122e1d58b8d06fa 0xbf4337897505cd 0x181c302822f119e 0x235c539867f11ea) (w 0x4bc24588d311aa 0x35c06c830d0576 0x1f34408817b0462 0x14fc28d830f190e)))) (q (q (q (w 0xe44100870f0a0a 0x2942100ce5907a2 0x8fc42b87a701b2 0xec418789110722) (w 0x234c49f8def149e 0xf461ea8201196a 0xf1c01685cb03ce 0x8041ff83591d22)) (q (w 0xf1c2e581e707aa 0x1fc2100c02d1d22 0xd0c0ab83d582a2 0x20f457a825d0782) (w 0x2e4a0abc71b183e 0x125c3ca880b00a2 0x1024205847b0256 0xc344ad8617153a))) (q (q (w 0x8c408f80cd01ae 0x5ec5928c4112b2 0x170c38785050a36 0x24cc187802d0b8e) (w 0x1464a6888d06b2 0x74066c2e905c5 0xf041a180d7023e 0x144095caf504ba)) (q (w 0x7ac101820b10f2 0x24cc0ab871b0a36 0x172c465888d06b2 0x98c7304051805a) (w 0x35c06c81e48783 0x8e42a083c10fe2 0x10261878b251882 0x144204839b0255)))))) (q (q (q (q (q (w 0x1c6c1ac893302ae 0x8044ab888d1196 0xf1c748851b03ce 0x14601685cb0b76) (w 0x245c095c7bf1d61 0x2224463820d06b2 0x3a4402889251232 0x14601685cb078e)) (q (w 0x32d20f3cc7d115d 0x11c407881e70432 0x2b920f3c0e90112 0x224c451879100d2) (w 0x302c3bb82a910aa 0xc4c44d8239047e 0xe9c09c88810622 0x8641958d65064e))) (q (q (w 0x1c6c1c881eb1cb2 0x79c1ac889907fe 0x1441e3802d01d2 0xf1c1e841e79d22) (w 0x29ca100c1e71d22 0xe6e38d8391178e 0xf4612e8265159d 0x4b459e85950735)) (q (w 0x2d3a044c70f0112 0x1d3430b85950d12 0xc34097889d14e6 0x5ec11880d71136) (w 0x1e8c64387cd1022 0x2264445871b0722 0xb4c57244098a36 0xf8458f82a9009e)))) (q (q (q (w 0x2974678873902d6 0xe4453981eb05fa 0x122e49f8cb51292 0x1ce415487a71979) (w 0x12461c887cd14e6 0x1eb451785230916 0x1ddc40588030b2a 0x102409689d3167a)) (q (w 0x1c3c28282010112 0x79c1e38e91005a 0x89c44d408980a2 0x62405280a10403) (w 0x7340e7852314ba 0x16542cd85971146 0x2cf43bb87b9145e 0xe9c09c880b1006))) (q (q (w 0x396443788811a2a 0x88410c839103d6 0xd6400d889907fe 0x14140f380890666) (w 0xf1c748802d0e1e 0x3c407a401b80a2 0x4ba044c35901d2 0x31043a787f101ae)) (q (w 0xf52050c71b061e 0x9741748343003a 0x15041e080a115ea 0x1ddc2ca896119e2) (w 0x3c60ab870f167a 0x3640f3c37d0551 0xf041a187f104ba 0x310411c8541025e))))) (q (q (q (q (w 0x55c38d830f164a 0x2bd42a08aa687ab 0x3c409483d50732 0x974174878a81e3) (w 0x7b457a866f02d6 0xc2c07a883d172e 0xa4a07ac71b1266 0x98c034866f0d96)) (q (w 0x1d3c0508b970e72 0x286678871b02f6 0xba40b5804f0515 0x2bd419181ed04ba) (w 0x28bc07a80a10f8a 0x200c2ca89610f5a 0x274c59e87771016 0x22407888cb025a))) (q (q (w 0x6c44683591266 0x3a44016870f0a0a 0x1e8c056401b80a2 0x22241ac89171232) (w 0x286106812a8113 0xb9c57283d10ae9 0x1641fe891f0cde 0xbf40b58523009e)) (q (w 0x200c49787ad145e 0x4b44e987771016 0x22b40fc80a1118e 0x22456e87a310ea) (w 0x24644448359122e 0xf1c028801b124a 0x1c3c282853f0a36 0x6e748802d0eae)))) (q (q (q (w 0x379433687a70529 0x219468b40518482 0x16f42e58a0d11a6 0x283465a4089805a) (w 0x3c601685bd0b96 0x3a4407883910111 0x5140bf40898036 0xc4c3f840f180ca)) (q (w 0x3d6193832b047e 0x20b437286890c4d 0xf7c57d87fb09a6 0x1f82095c70f0a0a) (w 0x4ac45f813b0862 0xcb402782870462 0xc4c0bf89591622 0x5a400c813f0be2))) (q (q (w 0x25841748b5712a2 0x55c49987c50eee 0x3c407a8af50b8e 0x232c2de89570412) (w 0x7e638d802d0b96 0x4a44ad82551805 0x8fc0bf88e70516 0x29f21ccc2e900de)) (q (w 0x1fec0958b350b2a 0x2e5c02782870462 0x5fc4ac8b11065a 0x4fc2f8831303f2) (w 0x258417483990fe2 0x3d457a87610eee 0x3c40ab89511266 0x8242dd850516ae)))))))) (q (q (q (q (q (q (q (w 0x16f44ab85cb1196 0x78a0abc71b005a 0x7e61fe8b110482 0x239c3a687390551) (w 0x3344313895b0d12 0x8c411c824112b2 0x1b2c46843d18e36 0xca4381831113ae)) (q (w 0xa2a1e8c71b07a2 0x2bd4191825f05d2 0x1fec419882d07a2 0x25840fc85230fea) (w 0x2d6422887770eba 0x43c3f88065028a 0x8240ab80e901fe 0x141404489571196))) (q (q (w 0x16f400d8e910e1e 0xeaa044c02d0b96 0x5166a383e905e2 0xe541c387a702c9) (w 0x24644638157828a 0x172c04489251556 0x6c748802d0b7a 0x9540328ae48113)) (q (w 0x302c19d8857131a 0xc2418989b30fa6 0x1ddc405823f1356 0xe9c1938d650656) (w 0x1c6c1c881391a2a 0x1de472d8a0d08e2 0x2420b2c21f03d6 0x1f341c98091875e)))) (q (q (q (w 0x2940c482268677 0x29740e781cd1356 0x165c3dc8a2f1792 0x200c4d985950b36) (w 0xe9c3bb8d071016 0xcec49f81391a2a 0x21f442b80290722 0x43c3bc8e5b141a)) (q (w 0x86c0b280e901fe 0x1c3c28281eb043e 0x5a400c8e91005a 0x26ca014c0890036) (w 0xf1c016877714ae 0x19414540a5996a 0xe44052416584be 0x255a014ce910052))) (q (q (w 0x16541ef40a58ef2 0x200c4b08a2f0e9e 0x8244658d150eee 0x24cc38180a50bea) (w 0x1c3c282883d0656 0x302c4a842278e36 0x2a9c4ac89f10742 0xcee6f3830b123a)) (q (w 0x7e61fe82cb03f1 0xe9c1ef8c090a45 0x200c49987b9145e 0x14144e9833b1016) (w 0xcee4ab81f90e1e 0x10bc30b8be70a85 0xcb44ac895b0462 0x2544187830b061a))))) (q (q (q (q (w 0x4a409c89f11266 0x1ddc4b081f90676 0x1de44ab82091196 0x141411387c515ea) (w 0x1c6c0f5802d0e1e 0x10bc186895a844f 0x31c68a89511266 0x28643fa842913b6)) (q (w 0x1ddc4b081f91792 0xa2a1d3c70f0a0a 0xc8c57a825f019a 0x1de44ab8a0f074e) (w 0x5e40bb816d0fe2 0x89c07480ff021e 0x22400d8e91005a 0x28bc5e440cd8052))) (q (q (w 0x24cc4658d151006 0x3d441e8b1101e2 0x1c6c38785051aca 0x185c3448ba281eb) (w 0xa1c4ad86dd085e 0x5fc18682db009e 0xcb448e89590686 0xc3c6f3830b04ba)) (q (w 0x10bc5cd42278e36 0x239c3af833712b6 0x19e2185c06f0732 0x256402787e10862) (w 0x1fc409f85f102fe 0xcec46580f10616 0xf7c29180ed035a 0x274c4018a2f1052)))) (q (q (q (w 0x5a400c870f0a0a 0x1c52076c77712c2 0x1f942ca81910ba6 0xcb411882870256) (w 0x1fc42f8831312b2 0x232c027806f00ca 0x4e409d813502fe 0x89c49980ed0252)) (q (w 0x1ddc4b081f90d96 0x3d41c487c515ea 0x1c3c5ab89510e36 0xa405285f5019a) (w 0xb4748801b0112 0x1b2c3688ccc819b 0x19940938af50526 0x10bc4ad826711ce))) (q (q (w 0x286421480c712a2 0x1c6c3bb896103f2 0x3fc08787f100ca 0xa405280cd01d2) (w 0x22400d8e91005a 0x2963bc8aaa8053 0x245a066c7791249 0x94a076c3350272)) (q (w 0x3c614582930cd6 0x249c4ff866b0db9 0x6b451240f5925e 0x3d430f8b171816) (w 0x4e468a8803145e 0x22b457683a105b6 0x2ba41f483e7122e 0x55c17e8861118e)))))) (q (q (q (q (q (w 0x2d5c48f8777125e 0x24643878505019a 0x6c0448029014a 0xb2095c02d1d22) (w 0x3b209ac029019a 0x100c07a40ed8252 0xf9c48f8aed05b6 0xbf452d852307d2)) (q (w 0x200c4978595145e 0x3b44e987771a0e 0x3a409a8157118e 0xa448c80a50256) (w 0x1414748801b0112 0x36c200dc02d0e1e 0xf2c3f640298ae2 0x31dc164408987f6))) (q (q (w 0xa92052c89b113a 0x1dec00d40ed8a82 0x2834430401b805a 0x4ae46588dd01eb) (w 0x1ba43d083810641 0x1ffc3cd8a9d0c4e 0x4d629187fb105a 0x347209dc0a112b5)) (q (w 0x21cc6b782a50e06 0x8243e5813b04ca 0x26ca09fc1470ef6 0x33a07ac95701ea) (w 0x2dbc29186450066 0x1f7c3ee8a2f1066 0x183c21784d308aa 0x4ac07a8209027e)))) (q (q (q (w 0x5a43bd87770eba 0x16ec00d870f0a0a 0x165401685cb0b7a 0x223472c8c4c8067) (w 0x146c3bd877706be 0x16f42dd801b0a7e 0x33e2ca802d0b96 0x8243bd81571265)) (q (w 0xcc0c8c8c9127e 0xb42e585bd019e 0x258433289668067 0x9946b78b8d0e0e) (w 0x33e214842f0276 0x15044b0866515b5 0x1ddc13282a5171a 0x19ac56d41ad828e))) (q (q (w 0x2e341dd89610552 0x191470c8255054a 0x134c0d6813b19a2 0x8243e580cf08aa) (w 0x16ec09580f5028e 0x1d743bb85cb0b7a 0x22640508882835b 0x16f418c81ad1d0a)) (q (w 0x1fd4419835f0b96 0x6c1ad87fb166a 0x1c3c28280330a3e 0x8240ab4033805a) (w 0x232449f888b1266 0x6c1af835b0066 0xce01685cb0b7a 0x8240abc0a116b1))))) (q (q (q (q (w 0xd6c3bb812b028e 0xcc2e585bd0036 0x32c0bf41ad805a 0x3d2065c0e901ee) (w 0x6b41ad80f58eee 0xb42e585bd0036 0x2d6473e8990835b 0x89e050888c83f3)) (q (w 0x28474242c99106 0x7c41af888306b6 0x16f400d8319035a 0x398a0d6c02d0b96) (w 0x24fc2dd82090eee 0xd7c445430b9272 0x6b4464830b0677 0x172c2de801b0066))) (q (q (w 0x13943074033805a 0x3c01980a8835b 0x2e3c0c981e48067 0x1f2c4b088c10762) (w 0x7963bd802c8327 0x5fc40f85410169 0x139427d8459009e 0x1f2c349860f09a6)) (q (w 0x258205ac209028e 0x386405a830b8142 0x2d60a38209019e 0x10a421786610275) (w 0xe660508b108703 0xeec4b086930551 0x191412a82a5171a 0x1f74419875d027e)))) (q (q (q (w 0x8240a387cb016a 0xe643bb83810b76 0x100c34181a903ca 0x16f400d83190a36) (w 0x170c24a859507fa 0xcc1f6802d0b8e 0x2d610481471abe 0x51c05a81e502ad)) (q (w 0x2d601685bd0412 0x79409fc7770255 0x2d401685cb0b7a 0x55e2d78cfe816b) (w 0x1a4c0f1827f01d9 0xff40ab88bb1182 0x55c301809882af 0x3dc06581810326))) (q (q (w 0x6c29f851b01d2 0x172c3bd877702d2 0x100c01685bb0b7a 0x2660198209028e) (w 0x217412a86450275 0x51c349854101da 0x14843fa88330616 0x1d741cc80cf0132)) (q (w 0x1c3c282877b0eee 0x8240a38d5f07fa 0xce0168033016a 0xcc3bd877703f1) (w 0x16f410481471abe 0x1dec09f4033805a 0x172c2de80330133 0x1dec07a4033805a))))))) (q (q (q (q (q (q (w 0xb42e585bd0066 0xb42e585bd0322 0x2d61af801a8067 0x2262065c2271131) (w 0x16f40f280b50592 0xcec019802d0b96 0x3912019c01b0066 0x82447f87cb0762)) (q (w 0x23140f288fd028e 0x172c01982711216 0xb400785bb0b7a 0x22f43d1895a8067) (w 0x150a076c265016b 0x4ee06780f593ba 0x22dc4a883971c29 0x51c0bf804f0276))) (q (q (w 0x258209dcb0f16ae 0x1dec458895b1202 0x12641f3413f8eee 0x1a9c1d0813f07c6) (w 0x189c344868d052e 0x213439886eb045a 0x10bc11486831082 0x1c3c28284310856)) (q (w 0x3dc01687770b2a 0x20a400d831b063e 0x274c58288671006 0x2fc05e81ca827f) (w 0x1e7c2ce805d0afe 0x6411480011026 0x607c80f701de 0x1ebc3dd81fd031d)))) (q (q (q (w 0x1762ce880f1026 0x72c3f987bb03f9 0x17423c857f09be 0x115400080530056) (w 0x64007813f08ae 0x3bc01687770ef6 0x202c3dc801b01ee 0x64e98807166a)) (q (w 0x19843978a171381 0x3864214842f0dd6 0x124c64584551bf6 0x165438785050002) (w 0xb43bb877b0032 0x20a400d831b063e 0x274c4038b351006 0x1e8c4a840018066))) (q (q (w 0x5a40948001116e 0x4ec0958b0f16ae 0xcc074801b01ee 0xb43bb877b0a0a) (w 0xcd40e140018bea 0x17621780f48057 0xac02e833512a1 0x40bf804f00de)) (q (w 0x3dc5878de916ae 0xcc00d850501d2 0x3472000c02d0ef6 0x4bc395887311e2) (w 0x1d5c4b0895b16f6 0xcd4015c7770ef6 0x1dec58780ed0686 0xac1c981c280bb))))) (q (q (q (q (w 0x1994121402b8ef6 0x3b610f8334817f 0x1fa43c780110056 0x4cc02e859b0b2e) (w 0x33c215842f0256 0x17d40b480190b2a 0x4a421487770ef6 0xcd45ac402b806a)) (q (w 0x31c4b0405d8bea 0x17410f80ef92a2 0xae094802b01eb 0x1fd421489db13a6) (w 0x1ddc00085231432 0xb438785050ef6 0x2d1465040018066 0x9741188aed026a))) (q (q (w 0x1ec3378ae5052a 0x26b42178433131a 0x276c4e98129017e 0x166c2cb87f50852) (w 0x3a7c72d85231432 0x255c4d9886105fa 0x43bd87770ef2 0xb43ab870f0a0a)) (q (w 0x1654019801b0632 0x49a000c1690032 0x10a421789430cca 0xb4c07b82db1432) (w 0xf9c49c88af15da 0xbf452d8ae907d2 0x1ddc4998949043e 0xcc00d802d0ef6)))) (q (q (q (w 0x24fa07cc0010b2a 0x407c812b8ef2 0x1e8c4464001805a 0x3ce18c80f3015a) (w 0x2f2c44d82370269 0x224c3f4866f0f1e 0x10bc219859b0b2e 0x220c44e88810266)) (q (w 0x89c05f87a305fa 0x4a401a888d1146 0x10a44ed89d306be 0x148c50c87f507de) (w 0x14143bd877701e6 0xcc00d802d0e1e 0xf1c0f8833b0002 0x2d2000c01b0002))) (q (q (w 0x2d65878e190cc2 0x35404c8147019d 0x10c421780b503ba 0x14741f685050806) (w 0x10a43bb877b0bea 0x2c3c4db88b0816b 0x1e8c46040cf8ef6 0x2c3c06780f990c2)) (q (w 0x25da067c7770ef6 0x270457680210cce 0x2184758884f1322 0x2092044c21f0112) (w 0x1e3c00887ed018e 0x22421a84330fd2 0x51c0a5809901aa 0x3bc10f805d0282)))))) (q (q (q (q (q (w 0x202c4018a2f016a 0x14741f6850513a6 0x1ddc3bd85f5092a 0xac06785970852) (w 0x463bb877b0852 0x19ac34787171c99 0x25845cb802b942e 0x114440487770ef6)) (q (w 0xb2c4b0405d87fa 0x28bc02e880912a2 0x1ddc00885431006 0xb400785050ef6) (w 0xff42ca80330036 0x802008c0010a3a 0x2274099868f0866 0x2fc33788831a8a))) (q (q (w 0x228c44980cb05fa 0x10a409485f507da 0x1e8c4404035806a 0x228c015889a80bb) (w 0x6c201835f0113 0xb43bb83fd0b2a 0x99413d889c8133 0x94c14640b584aa)) (q (w 0x1a8c05a80cf802e 0x13d4173861f15b6 0x22441c82fd0cde 0x201c4518893111a) (w 0x35618c89d306be 0xe12077ce830035 0x2d405280171546 0x150c3e088071072)))) (q (q (q (w 0x4dc01a87930d46 0x187c20582e70266 0xbf433788830b2e 0x224c065805d0112) (w 0xfb400785051146 0x3bc09485f5092a 0x6c2ca83fd01aa 0xb43bd87770132)) (q (w 0xd7c01980010022 0x21ec45b40118036 0xaa201ac9511322 0xf843a883a9057a) (w 0x2b9414a825d15da 0x100c4c6807b0cde 0x26cc17e802b1942 0x1dec3bb877912ae))) (q (q (w 0xff42ca802d0eae 0x2262044c0110002 0x2241af80998ef2 0x4600d802d0022) (w 0x2c7c3bb802b1291 0xff42ca802d08a2 0x24b2044c0110002 0x41fe802d0596)) (q (w 0x600880891272 0x226499887b1291 0x4401680010255 0x600d80110676) (w 0x464b080bf12b5 0x10bc07a40a581da 0x10a41ad8777014a 0x276c4e985430252))))) (q (q (q (q (w 0x6c01685050fea 0xac4b040a58066 0x100c70c80f916da 0x1ddc5878b57006a) (w 0xff407480f70ef6 0x17d4052851f0a42 0x6c000802d0e1e 0x138c36140358a0a)) (q (w 0xaa456d8ae1014b 0x97457683e10752 0x263403d866f0526 0x10a405f89ad085e) (w 0x1fd409489db0a86 0x218474f85211a0e 0x1de44ab89b305fa 0x141401a877b0eee))) (q (q (w 0xc6401687570e1e 0xd600080330036 0x1a2405a8617054d 0x2f2c6a286a31136) (w 0x10bc449866f05ce 0x150c21480bf113a 0x4a44ed8833105a 0x148468387f50ff6)) (q (w 0x228c44c82fd01e6 0x1dec3bb87791d0a 0xc64016870f006a 0x6c000835f0066) (w 0x19946fa40358a0a 0x150c21784291286 0x1fd417389db1272 0xe1c576852105b6)))) (q (q (q (w 0xfa41f380f7072a 0x24fc10f82fd115e 0x1de449989490112 0xd4445877b0eee) (w 0x1c3c282800106be 0x6019801b005a 0x242c019c21f10c1 0x1ddc3bc88ff1226)) (q (w 0x413888fd0ef6 0x6c1a9802d001e 0x25740e389c48003 0x227a00dc77b0eee) (w 0x32d410f802d86b2 0x1dec3bc895d135e 0xd60078001121e 0x243c01a801b1289))) (q (q (w 0x6e000892b001e 0x95413286411379 0x23da01ac67d0cf6 0x2724740895d0f02) (w 0x3c48785bb128a 0x226000892b0036 0x2d63c08cb11389 0x2f641a2895d1c82)) (q (w 0x2572065c30f0e4e 0x4a44028b09016a 0xd441d8b0513a6 0x243c4a280890196) (w 0x6c4e4892b001e 0x2261aa80358002 0x2244ae864b0059 0x24ac007890f0a36))))))))) (q (q (q (q (q (q (q (q (w 0xd4000801b1392 0xd9c102402d8b76 0x2244ae8c8d0b2a 0xd40168359113e) (w 0x243c495801b1392 0xd6c00dc00f0002 0x26bc05088d8805b 0x257201ac5bd0b96)) (q (w 0x27241a98945179a 0x16ec016895d006a 0xd4c4a2800f121e 0x227a01ac0010036) (w 0x26bc430821f06be 0x2263bb8779138a 0x2574044835f1b0d 0x6c1a98945005a))) (q (q (w 0x335c01b40b58002 0x1dfc4e287351d1a 0x1c9c1d980b501fa 0xb44ae80891392) (w 0x3c487853f006a 0x400d8353128a 0x160c15d82768003 0x3704596400f861e)) (q (w 0x185c5d1401b861e 0xd67098292805b 0x2872044c23d1509 0x1abc32940b580f2) (w 0x19bc17482948197 0x3b627d861281ab 0xca2077c5dd0359 0x1ad437040f384fa)))) (q (q (q (w 0x1a3c335863281eb 0x3f654282a881f3 0x2a02095c4a10841 0x4be03d80c70cde) (w 0x3f209ac21f1969 0xb3457a884517a6 0x182207ec291052a 0x120424f861318a6)) (q (w 0x4de4bc874b08fa 0xab207ec24101f9 0x8c672413b885e 0xaa209fc6370c66) (w 0xcac19383110472 0x1bc03283fa82af 0x17c433580fd01f2 0x16142dc40f98482))) (q (q (w 0x38da0c7c4a701fb 0x5e474d41918482 0x397a0c9c39100aa 0xd20e1c5a10b5a) (w 0xc544f084c70d96 0xd61328d6f017e 0x2fe37686f90c6d 0xb2a0e5cb9f07ed)) (q (w 0x77627a80c715a6 0x1b920f1c4ef0c25 0x5041a441e589da 0x5040a587ec83f3) (w 0x8445c783e883fb 0xe1c1d58b8a8403 0x5161038145072a 0x8162d7838b140d))))) (q (q (q (q (w 0x2ba41cb82e5151d 0xbf434b81088453 0x178c2f480fa8213 0x8de1c5874e845b) (w 0x2752121c5b70bf5 0x9fe3b782719b1a 0x1cd43b684cb1895 0xd143c88bec852f)) (q (w 0xa9e5b18622854b 0x291c1f182b713a9 0xb261cb821115d2 0x2752185c2d70d7d) (w 0x1a5c1d5431b8d2e 0x291a18fc74d07c2 0x1b8a19acddb0636 0x92c31b43678d5a))) (q (q (w 0x18da125c7170c62 0xf921c0c4170492 0x138c372438595da 0x1cdc6558411119a) (w 0x2bb21ccc6330c62 0xd7405443a78d5e 0xf1e38b8da48777 0xa4c03d81730069)) (q (w 0xc544b6403584ca 0xf463d382928797 0x6dc47086ff0731 0x12e21ccc68f0e2e) (w 0x9c45038c4b0b0a 0x87c1eac7170e46 0xa4a1efc1451d1a 0xb4435f43ed80f6)))) (q (q (q (w 0x81c0a3880087df 0x6c404681ee828f 0x7be39c8b3a811b 0x2bb41ca89d509b9) (w 0xe66334839887ff 0x1c9c1d98c0f1a61 0x1f340484409861e 0x10ae27a88868817)) (q (w 0x1fb203fc03b00fd 0x10c600680070016 0x1b72067c25d019d 0x238465543a7874e) (w 0x10d62d68c648867 0xdac4b644718b42 0x34223cc6cb06da 0x104457f40d18d2e))) (q (q (w 0xd9e27183668917 0xaa224ac6950dc9 0x32e43a884978d2e 0x12663a786ff0e72) (w 0x319a25bc2cd0db9 0x1acc67b44d78d2a 0x1b6a1cec38b073a 0xb5c25b44dd8d6a)) (q (w 0x1a2421482ac896f 0x32e415442ad89a6 0x20ea26fc6ff0e72 0x197469145019662) (w 0x147635f8b3e8a0b 0x147e27085dd0c11 0x313c2f185e919d1 0x1a6c2db874a8a47)))))) (q (q (q (q (q (w 0x150e24f89788a4b 0xe7a28ec2970a39 0x150c3a5457386d6 0x3942c785188a87) (w 0x7e00f8c5c81cb 0x25aa28cc5651a21 0xc3c6e445758bc2 0x15fe2b18a228afb)) (q (w 0x38fa2c0c30f17d1 0x15a40e0458f8abe 0x16762b18e2c8383 0xe022dec2030c15) (w 0x1cac65c43818e3e 0x149638b85248b87 0x282a1f8c3f10a0d 0xf5c5ff45078bce))) (q (q (w 0x17163968ac287af 0x117a0eec57103b9 0xc3c75c445f8e42 0xde01b8eb08b8f) (w 0x2e5207cc71701f1 0x168430445c98806 0x1e6441a45cd8ba6 0x1d4439c84968be3)) (q (w 0x1ad437144978e9e 0x168409b45f789c6 0x19cc1f445fb8e6e 0x19a451a46018e9a) (w 0x177e2ef81a48c17 0x612312cc5f148d 0x18e42348417126e 0x1a743a686ff150a)))) (q (q (q (w 0xf8c1d48091152a 0x343220bc71707d2 0x3dc45744698bb6 0x14741b583c88c8b) (w 0x87c621464b9bfa 0x198634f80068cb3 0x1082339caf502ad 0xd1a33cc45d0936)) (q (w 0x390233dc6f90e0e 0x24c2068cddb01a2 0x1c6c339467d8ef6 0x2bd462c82a88ce7) (w 0x384c6fa467f8e36 0x1a0615186af11ce 0x2c006800707f5 0x1bfc378874e8d07))) (q (q (w 0x1e043c189b28d0f 0x1a3603283f48d17 0x3aa349c73712f1 0x2a42352c5a30b62) (w 0xa5a353c1050a22 0xffc50346a98766 0x1cd44b989ee8d8f 0x16b436446d18e32)) (q (w 0xaf412946e98b42 0xaa2375c28d002e 0x42437246f1859e 0xfdc4b346f985fa) (w 0x30a456a471587f6 0x108a398c7030e12 0x2ecc63647618936 0x1c642da82368f17))))) (q (q (q (q (w 0x2b5436b89e0846f 0x2c00683f48f1b 0x14ea3c7c41d0832 0x1c66d800d07f2) (w 0xe7454c47938016 0x11f424085ea8f33 0x168c2d88e5e8f3f 0x1ebe1b7839e8f5b)) (q (w 0x1320d5c1410355 0x1ede222865b099e 0x27dc4b185cb1195 0x44442b47bb8b76) (w 0x29c06047bf8202 0x2c0038714814f 0x184c5fb885f09de 0x19942b685a903ba))) (q (q (w 0x11e401a47c18356 0x199413287c10932 0x11e639585a90e32 0x341fc83f51b8d) (w 0x217c277800b000e 0x16a452d861317ee 0xbf401a44998ada 0x24442e40358cca)) (q (w 0x1f162118dc68f83 0x30c23e5c7170a09 0x2bb23e9c7270766 0x1f561f383e905a6) (w 0x2bb43a483dd01e9 0x1b9434b80908faf 0x1c9c35447e187c2 0x1bec37e8bb48d53)))) (q (q (q (w 0x19a46ac8d568fd3 0x1fae38c868f0826 0x228c3c2877d0809 0x1e161a989488efb) (w 0x1e7c25c85a312f1 0x1c643938bcd0766 0x14ca3cfc7850e6a 0x1fce38c85a30a1e)) (q (w 0x14723fbc7791b9d 0x352c49b480785ae 0x168c28787f3154e 0x1c9c1d984b90a3a) (w 0x17d438c853f0f0a 0xf7c3cf4809828a 0x14fc0a2880907fe 0x1dfc4b083bb0bea))) (q (q (w 0x228a1efc7830fee 0xf7c3bf880986be 0xcd61ff833487bf 0xf82407c4bf0dc1) (w 0x1dc218dca470636 0x1a942f18a0714ce 0x362467d871901d6 0x66c1cf40eb8772)) (q (w 0x168c2c986d10e9e 0x36243b78c650df6 0x59c6a882370e32 0xc6a11bc73519f6) (w 0x33dc44546a585fa 0xe54576835f0d66 0x204e38c83bb0d4a 0x16543a48d2b0bf1))))))) (q (q (q (q (q (q (w 0x1d246dc85ea9057 0x3522f5c7710b46 0x14dc680825302ee 0x7844f785331a96) (w 0x335c35986fb0bd6 0xc6c1ec839515da 0x35638c82fd1d1a 0x17d429f88130776)) (q (w 0x8b241cc3530632 0x2bb466b8d510e4e 0x1f4c07d422d8772 0x1c641168a070b46) (w 0x20e41dc8d8919f6 0x24dc2bd483986a6 0x143c3f986d11a96 0x203a41fc7190b46))) (q (q (w 0x390457787490566 0x319425c86b11a3a 0x23fa420c7270e6a 0x291a41fc83f06ba) (w 0x39041e186971082 0xd7c446883f0972 0x33ec2fa87190a7e 0xd4c41c89330e4e)) (q (w 0x20fc1e28236907f 0xc641a988391266 0x2b9211bc3df0f06 0x27a429b43c580f6) (w 0x1c6439b850f0b26 0x3c4080868c9073 0x1a362998d4b0a6e 0x14e437d87090689)))) (q (q (q (w 0x5cc0b6828b1932 0x9741c98aa70282 0xd4c4a58c3b0122 0xe54576835f114a) (w 0x264a1c9c2fd0e32 0x134c26d87e10cde 0x12d432047e185fa 0x62c373822b0536)) (q (w 0x15242a280310146 0xc60f981cf039a 0x28e33784e30df1 0xd2412a8ba51326) (w 0x276c41980310252 0x17e441188190f72 0x1c0c63384af0fc2 0x16542d185b10dee))) (q (q (w 0x2443a8874d0556 0x21fc1a9894b0212 0x29b41d083e90436 0x1c640f9835f114a) (w 0x14fc2e089c90d8a 0xc617e827511be 0x230c2da82291d0d 0xeec38c83930062)) (q (w 0x1baa0c5c7791386 0x199459486dd0d1e 0x32ac35783bb0457 0xc641ca838715da) (w 0xd4170429b8316 0x14fc1af88a507d2 0xa6c1dd82ab85fa 0x3a1a0c5c7790316))))) (q (q (q (q (w 0x62c14dc3bb028a 0x62e11b83df0ef2 0x62c1c9c7831949 0x1e4149418b846e) (w 0x204a03cc25d044a 0x4ea11bc80906a6 0x21dc526861709b6 0xff41a989431282)) (q (w 0x37740f0853b0d12 0x30c435986fb0bd6 0x17d438c80010a7e 0x1e9c4ea8aed0e22) (w 0x15ec0bc821b070e 0x1e141ca8e8d02ea 0xe5474681750af6 0x1aa43c2413b846e))) (q (q (w 0x168c2d886a519d2 0xeec38c813b140e 0xffc1ea879e8277 0x1c6429f813b066a) (w 0xd4c116413b8bea 0x168c1a980fa845b 0x5141168a07006e 0x33ec39a87190a7e)) (q (w 0xde1dd83b91b12 0xdc40481450775 0xde0c5877f0276 0x30ec12e809117c9) (w 0xe5457683531296 0xbf457488c30062 0xa6c4e183bb1d0e 0xdc3bc87f70316)))) (q (q (q (w 0x2bb4357822a8063 0xbf41558395070e 0x1de43fb83190776 0x30ea018c031006e) (w 0xdb466c403799ba 0x784368861d073e 0x37f442085a30a1e 0x14fc1a98933073a)) (q (w 0x4ee67d83190e32 0xeec09d80d11d6d 0x3ada068c9610bea 0x168c63286b119ee) (w 0x344523874f0d2e 0x258467d87350e32 0x59c1a98dc281a3 0x258467d80d1038a))) (q (q (w 0xc41c987830efe 0x34620388468063 0x1ee404f8337039d 0x152412a880b05be) (w 0x4ee09c842f144e 0x323c09d8a0514e9 0x1acc39385eb122e 0xaa42df81f319ae)) (q (w 0x22b449489d51956 0xe441ca8387118e 0xcd44b285f50002 0x23ea0c5c53f0e32) (w 0x141278c7b06ae 0x12e437e837d0342 0xc6c4ea82fd1956 0x1a5c39a81b70a7e)))))) (q (q (q (q (q (w 0x245a116c5f5148e 0x12e4393822d13f6 0x168c295869713aa 0x17d40c58a07148e) (w 0x62e29f871912ca 0x23ec1ac80d51c19 0x1acc67b891706ae 0xe441ca83870552)) (q (w 0xd5c35288fa845b 0x14fc38c85f5045a 0xa6e4358934846f 0x6dc4ea84b9046e) (w 0x1a5c50385a30e6a 0x14fc2fa822d148e 0xa6c48b42378e32 0xa6e39a81b70e4e))) (q (q (w 0x8dc14d89d50971 0x281c52385a30d2e 0x1c6429f818b045a 0xd5c489418b8bea) (w 0x31f402a8949045b 0x252211bc77f125e 0x44c3be83590d52 0x168c2d88ce9046e)) (q (w 0xc40c5892f142a 0x2ea0c5c77f0ef2 0x245211bc5f500b6 0x24c411b829b86ae) (w 0x102c1b28914846f 0x894452830107c2 0x8dc4a58b491bb2 0x24c43fb81190722)))) (q (q (q (w 0x1de401885f50316 0x8de1ac888c8317 0x282411b42ab946e 0x17ac09d86fb0556) (w 0x1acc000853f167e 0x232c1ab88ff05d2 0x344310423795ea 0x12ec0c48689081a)) (q (w 0x20ac0e781cd13de 0x202c40c88270f72 0x152469c8a1104b2 0x7cc2df842f144e) (w 0xfb2068c6170272 0x101406889510cde 0x8dc1d082d306b2 0x1c341ab88ff05d2))) (q (q (w 0x7cc2df894d0bea 0xb1c46581191162 0x258448c8af50d66 0xba41ab88fe81a3) (w 0x8de359853f0bd6 0x19a44ed8d2d12a1 0xb3c41586dd1032 0x2564723868f046e)) (q (w 0x7cc2df85f501a2 0x232c09c81191162 0x258448c8af50d66 0x1a0403d840481a3) (w 0x37d4262835911ce 0x359c1ab88ff0cca 0x2bd435980d112b6 0x2584658853f0712))))) (q (q (q (q (w 0x1012068c9190e6a 0x4e61ac89fb0226 0x209c4a8842f1421 0x8c437186230cde) (w 0x44c0ab832705d2 0x2bbc25f8359080a 0xd5c30b88ff0272 0x1c3438c8a470d12)) (q (w 0x1ac439a81b712b2 0x246450985a318ca 0x1c1c079413999f6 0x19944c081270dc6) (w 0x131425f835711fe 0x1ac409c895b1ace 0x34450985a318ca 0x258467d87350e32))) (q (q (w 0x34646589190b7e 0x12e435985a30cfd 0x24cc3938e4119ee 0xe4c4b08cb101a2) (w 0x17d429f818b1232 0x1dfc3bc87830062 0xaa42f18d5081a3 0xe441ca83871cbe)) (q (w 0x2122079c3b91b12 0x21ac07583570812 0x2c72f800d000e 0x36240798a070b46) (w 0xee438c8cfb066a 0xe4430f88f481d7 0xaa46f2822c81e7 0x1aec07989b91b1a)))) (q (q (q (w 0x17a414b89490ee2 0x168c2d88ce90a46 0xee4075892f142a 0x3ce11c832881d7) (w 0x29b418f83ab0e06 0xa6c09cc39105fa 0x55e38c80eb1262 0x46c30c8433049d)) (q (w 0x252c7258c87197e 0x1fdc1c8813902ae 0xc438c80eb1262 0x3ae068877f0ef2) (w 0x275c63283bf1b11 0x59c0d28d510b46 0xe4c4b0873519f6 0x1dfc06880eb1232))) (q (q (w 0x22d2018c0310f06 0xfc45a406180c2 0xa7414f83cc81a3 0xe544ea8cd681d7) (w 0x1a5c15986e082af 0xf220c5c4bf02cf 0x14ea0d2c29d053e 0x1c00583f9023a)) (q (w 0x1c6434d878f001a 0xd1c12a8aa0846f 0x16d46c24259868a 0x1cdc3c7429b8e32) (w 0x319a015ca170056 0x128c29a42ab8b62 0x1cd438c89ef12f2 0x24941ae890a859f)))))))) (q (q (q (q (q (w 0xc7e1dd89308603 0x229419bc21f0931 0x1c04299436d86be 0x38a40188300873b) (w 0x2bb465580f48603 0x62c57740f5870e 0x62e358872719ee 0x168c3e38935052d)) (q (w 0x33ec1c88a1519c2 0xf361b08956877f 0x1d8a1dfc90b077e 0xd941ab88990226) (w 0xefc4da877b12ae 0xefe018890b0602 0x22621eac1130655 0x6dc38183d506ca))) (q (q (w 0xefc1e687190722 0xc0618080311216 0x3be4418e5901dd 0x4ea180ce290601) (w 0x7ac3b88a1f0b76 0x275406a89ad127e 0xcd43e986b31d1a 0x26ac38c80010a7e)) (q (w 0xa740a288d305fa 0xde01b817081ab 0x4a412e80910699 0x276c1a98545127e) (w 0x26b430b8621104e 0xff43e386b50456 0x1c2428186890d2a 0x14f429a88390df6)))) (q (q (q (w 0x26ac38680370a6e 0x1c64114892505fa 0x14fc09082a3053a 0x234c06a89b50b96) (w 0x2bb424b4037828a 0x444129816481ab 0xa7417e80370f7e 0x24940f8871901aa)) (q (w 0x13a40308856806f 0x1a54083811b0f8e 0x1d441cd8737044a 0x16c09c8a7314ae) (w 0xa7401b81190722 0xde17e871901aa 0x29b416f84c30fad 0xbf461d825d0122))) (q (q (w 0x1f1c0b886b5053a 0x18649285b10b46 0x20cc2a48bbf0f9d 0x273a090c42f13b6) (w 0x1e54582847b0a16 0x289c3ac81331076 0x14e40ba834904aa 0xff4203840100a6)) (q (w 0x1f74217845508b2 0x20dc66841218242 0x48426986e10d46 0x5b453441218b96) (w 0x28c4c681210f7e 0x1bdc38087030e5e 0x42401a874d135a 0x25c429f8353127e))))) (q (w 0x51446984af135e 0xc6c4da8a6d0742 0xfa410d887d0e32 0x26ac0308aed05fa) (w 0x24942d885a30f8e 0xd6018892503e2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,712789),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,76775866442592144233513108),(8,490282290748621612846049706048),(9,792726454290980997),(11,1044931881915957381),(12,548888),(13,9076667382909313130665),(14,792726454291046533),(15,108313439338637),(20,8301940157310452310151),(21,8892362088803246653609),(22,287234733911822001647718531080),(24,14294982743),(25,1085491218207924377),(26,4888625282845967024249290548912215),(27,4888625282845930130761142391013463),(28,1843241),(33,113260906021007),(40,8449514115399096279176),(42,1148524019999645844),(45,8265100717857529208985),(46,68009198620786993706270744),(53,8265132206215576158260),(54,8560081976655388745861),(59,1040432131183132807),(60,315819258963730341326010331354719684100248),(63,7379382259649973657732),(65,900812294652559497),(66,954862087519273109),(68,1044961022799356073),(69,139650191573017),(70,3166850113202627106908418604445470220431294481),(72,106115691372716),(76,123155503898648),(80,1013416031312748703),(82,76775681952659249403863214),(83,53199193144125146398785671),(84,1376296),(86,810733705034899477),(90,1085478022457639057),(93,139648178307127),(95,1112516666678870180),(97,1013428677709955220),(99,8892344063958369771673),(101,74357830281905344559308966),(102,123157382946868),(103,574473093752453557095543177385),(104,4422080338314966267830386014953607),(105,12215058497),(106,1099010814995079342),(114,117661972979867),(117,1144019320927789214),(118,8892344074404938121361),(119,4888617853996288893424409937952792),(120,596741507091464576815783280772),(121,9002857884217955950761),(122,8892393607403165720765),(124,1085493416425758873),(125,981897982156128310),(126,8265145769249046364316),(129,123155503644737),(132,8892398102755180732585),(138,140200417616053),(139,8449599696438547423365),(140,14295670941),(147,1071984270166769830),(149,995412079304810628),(151,72846082571931021915398279),(152,1031441426146336915),(154,1013416031178530969),(155,42208060072759275015473041366467657881),(156,9003096581595477647519),(158,129757137445029),(159,604184865318429938479321612437),(162,106114214781081),(163,869295345141801113),(171,1148553161084510397),(177,963870386419859607),(178,6494042136800291659911),(179,1085498366040187053),(184,123157516910645),(189,1031427681043259561),(197,1148550410023706807),(199,8744765619865237749916),(200,1112515014659842217),(201,9408816864826030891161),(202,9224371956933029240979),(210,864796144030818462),(211,1013428127148531847),(213,1040432130579177619),(214,8892344075504718569632),(219,137455128584380),(222,1148550411634352305),(223,137453718905006),(224,8191322753158112985223),(225,1013431426019131444),(227,1085473625350774953),(229,9076694401208206639236),(238,8892344063956423540889),(240,140203907653852),(241,8892344074404938490016),(242,8892393620597171101872),(243,75564874335436931207626906),(247,855787295844262042),(248,123155503644725),(250,9371815283689343926297),(252,9076622340864584392851),(254,7379521872338403491912),(255,139648178307137),(256,869291496783978649),(258,1148552060498985117),(263,105565196386359),(275,68008829622849627174207512),(277,596759038545053893489635721385),(278,131952670539831),(279,125359158239381),(281,7933005268139679883414),(283,4807498119102402413242126735474840),(289,995408780232728640),(293,70126147164355531113824388),(299,1040435979809628310),(300,4989943235028163120981304092057673),(301,139650057355289),(308,1013428127954018457),(312,140203102052543),(315,628947897897755379059177734292),(316,1148553161084772559),(317,1612349146651205670),(319,9408965512754013913281),(322,140202833797310),(331,140204243017918),(332,9408663735840825065607),(333,137453249241245),(336,7933005268139210096788),(338,609136019684333936175377432744),(339,12654988911501934084132),(340,12483674284),(341,9371941404823164403838),(342,586846752337671729101654270020),(343,1040435979809603759),(346,131953609678902),(349,9076667379610442629270),(351,77077285957022083321692225),(356,1148552058351362201),(357,8892344063958235553945),(359,77077876464529666289082516),(368,139650191573045),(369,131954281275456),(371,8892402623947866505385),(373,106115355779217),(378,9261373529272213880982),(384,132505446711383),(385,9076798001593164652694),(386,1148524019999506456),(389,1080995317645164711),(390,1040432131384615062),(399,139650057699454),(402,13134604254669603110948),(403,103366241058964),(408,106115020095636),(410,1148552061573193921),(411,1085491219550183577),(413,100065759117365),(416,1044931881915940873),(417,104465886920854),(421,1107989974220185750),(435,8892375605649040023728),(436,4990022472863264925714901640593543),(438,76775681889599507697483829),(445,1148553159809392795),(448,8560320698774204096645),(450,869299193499730080),(453,12685000861),(457,17047224417),(460,1085493417768132796),(461,120959232549012),(462,9261364524272049627332),(465,2408769074122807399450644627130253941163556996),(467,72846488539946318780932272),(469,106115691282591),(474,7969862721992052097160),(477,1376309),(480,855784545857036423),(482,8892235973167320187033),(483,1085495068914892964),(485,1040435980078080166),(486,123158187999273),(488,8560158547195238596744),(489,12080840769),(491,9002880407713986551985),(501,586853704731496090487578239174),(503,1080995317645164721),(504,32039670540121858879045636),(505,1031445275377049801),(506,108311694327940),(507,109411205955716),(508,116008275722372),(509,124804368744580),(511,140203236270269),(516,9408875411621321023656),(517,869299743725363369),(518,13503584177088541343790),(523,567041827403423771604930527385),(527,1026937276964864197),(528,954875284611965060),(529,1026932878649892996),(530,1026937276696404100),(531,1026937276964839556),(533,1085493419378811056),(536,981897982156275784),(537,1085493417231220913),(538,8302030248547540533312),(548,963883583378350214),(549,1035941177416278150),(550,1035945575462789254),(551,1035945575865442438),(553,9408965512753544028359),(559,66498779337646440900370566),(560,954875284611965093),(564,9408852906269178667168),(568,1013431426019229760),(572,596756922703634757936043335833),(575,112709740839044),(577,113809252466820),(579,334874739488324541332101927262385362616454),(580,120406322233476),(581,9003056068993060806857),(582,990910129817165977),(584,990898033175994537),(586,1085495067505434800),(588,1085491219549913241),(597,594282856124500891624589729940),(600,1612345298024800335),(601,1148524019194241177),(603,1085497268139057319),(604,77078097807443052648186014),(619,9372031487261407821950),(620,1148550409084133545),(622,8892393620597372477615),(623,75869172064397314860966060),(627,8302034751047723122833),(640,1616836251590639684),(642,9003096605238333579428),(643,1148550410560512159),(644,102762421323924269040902169),(652,1040455223679312073),(654,9408947495057036394670),(655,8302025743848468717727),(658,137454323081373),(659,1531274456545656852),(666,990910679573102740),(670,1062970472835752084),(672,105015642783903),(673,9224471047120552165585),(675,347125403320250879887809131271706008281224),(682,999917878962077846),(685,1013428127551529110),(697,7084410015749225414812),(698,1148538315932745878),(701,1148518521837527190),(702,959367338091946117),(703,999917329071923353),(704,1031424932129742981),(705,1098977826827509908),(711,123709488275589),(718,968391028141875336),(734,8302003224201131188381),(737,8892375605650314944687),(738,8191327264456335212694),(739,9408839382274412011678),(740,12544240880419607224340),(742,1013430327178821791),(751,9408924968811891171487),(758,1376321),(760,1616842849465696276),(763,8892375592454497632431),(765,5152336226610657458862441816047769),(768,619043772973150718087984021664),(773,9003096601389707108548),(782,15436906723),(786,1148555360309190844),(790,4949484888639168088682494141178004),(794,1062977070777794724),(797,131401304367238),(802,6715317451105015078933),(804,1076488417469587590),(805,42374132432687430935744518901057437852),(810,8412688192242479177875),(812,8412728713642734059673),(816,1067472972280078469),(825,99517480640660),(827,140200686051488),(828,954878033323925636),(829,124807321936022),(830,139650056855604),(831,120958427185324),(833,124809201172684),(834,9076770979996205637767),(835,15235514556),(837,16107962433),(838,2721018982980599219931643570773290870170239129),(841,9003092097239921418444),(848,1080994217999302828),(851,118761551274131),(852,140201625657527),(862,1144046262788341966),(863,1080995317645164718),(864,1144046262788145326),(865,1144045712428351662),(867,1148552060902015169),(868,981901280825409620),(869,132503634845865),(872,140202498236589),(884,1013431426421997652),(888,105015844151468),(892,72846340857886446991106217),(906,70126220757662196286144644),(920,73753330460589436058640563),(921,12101519022649973981192),(927,74357940935341590908985522),(936,15839494332),(938,139650057117748),(940,1612345298226036774),(941,129757473153181),(944,1026935627428962436),(945,7121258445354744332312),(947,999917878961954963),(952,140203706269886),(953,1044961022799421613),(954,8892393616748611764393),(962,131953610063925),(964,7969961813278951940243),(965,557138912105511412872049262616),(966,72846562322412967751475366),(967,1031444175731146949),(968,106115489980583),(969,4949472510447885535449209307201684),(971,959366236768223379),(972,1148550409889439901),(973,3547445),(974,1040449724912705683),(976,33853944744784538091667500),(977,1013416031312748701),(978,68916630855267512113897604),(979,106115355779241),(980,21103583736698346516996984514950627336),(982,995412629463138356),(983,7084401003601631346843),(984,2793757),(985,3547421),(987,609136323133350497794323972231),(988,3547423),(989,5152289178844092492703613707804736),(990,72845750530553640209686664),(991,8265100695865148883040),(992,1040437629076996246),(993,9408852906269715611798),(994,564568667961439550270646845572),(995,1008926177124515936),(996,262470492037476332793191841836),(997,1085497268072390820),(998,869295345544569001),(1000,9408947495606255190175),(1001,1148552061572882615),(1002,106114684608672),(1004,3187055),(1005,123158187999285),(1009,3514697),(1010,1085495068646285488),(1011,80273342496875),(1012,74659582035878196790231193),(1013,8892362086604223357076),(1014,900800198816596040),(1015,8523395679932774531204),(1016,864771401797632064),(1017,120411020501188),(1019,17047617633),(1020,9076811512392851906713),(1022,3514709),(1024,869295345141809302),(1026,1148524020133961878),(1027,77078097879512192631947431),(1028,131951596798005),(1030,7969952817076222886035),(1031,8892402629996657107120),(1032,64080189707046046227693714),(1034,959376134184804486),(1035,1143994578694602878),(1038,15643275875352775884832),(1039,954862087519248519),(1040,9076653868811560345735),(1042,1080944183911415920),(1044,3416421),(1046,3481957),(1049,3383655),(1054,1098981675453816980),(1057,963850593599782998),(1060,819735405523927094),(1065,139650057355329),(1066,684627416702812184),(1067,1008886589873487968),(1068,4990002658265853808802149428289682),(1069,810728206269186100),(1071,1085487921216790728),(1072,132504104657056),(1073,569517707998579924663146971289),(1074,1085473625686147231),(1077,1148550409084117161),(1080,711654512695975969),(1090,8449622216635707965641),(1095,118761551700173),(1096,9408902448062492024982),(1108,123709488275604),(1116,105565331324983),(1126,981897982156251301),(1136,132506520617147),(1137,7969961830873688367239),(1138,968374537145360519),(1140,9408924968811622998164),(1141,8892344075504449691793),(1142,132504910045341),(1143,8892362086054467592393),(1145,1013430876867518665),(1146,1112521064658206901),(1148,9408920467961177366734),(1153,1376281),(1158,8892375604549595537584),(1160,106115020226720),(1174,131953610186806),(1178,1112514464904028328),(1191,8560329705973257527462),(1199,1148550411030290613),(1202,140202028310685),(1204,1026941673937477800),(1206,1040435979809603750),(1207,1148541615004549255),(1212,9224471047120552165580),(1214,8855464099805180633236),(1217,1148518522240204950),(1228,15302557813),(1247,131953475969076),(1251,1067452076256952372),(1253,105565196902452),(1256,846776247090651269),(1258,140200686117036),(1259,1126032410477502638),(1260,9408812373322977894598),(1266,140203706269907),(1269,837758051981418645),(1270,9408852908469007302810),(1271,140203572035797),(1273,9408839395470833500310),(1274,139650057248820),(1275,8302034753247350628505),(1276,8892344075504718635209),(1277,135802303979668),(1278,7969952822025367494789),(1280,135806062526684),(1281,1612349146651205702),(1283,140204108906684),(1286,869283249036984350),(1288,15237474527328594346039),(1289,140202498031797),(1290,140202498072757),(1291,137455128584412),(1293,129757137592507),(1296,977365238222078024),(1299,31133566520765789206003734),(1301,129757607370909),(1302,100065759109144),(1303,3416405),(1304,240188780772708476631948460052),(1306,9003096603039176081604),(1308,968378385771675798),(1310,1148539963052540076),(1311,240188780514431535002392174612),(1312,73752777004220180550230217),(1314,9371923354684687646792),(1315,140204109037756),(1317,8892393620597372362921),(1322,8117540287063462060180),(1324,999917878961578119),(1326,132506520879292),(1327,15839232179),(1328,16442359860),(1329,9371635122109512581172),(1330,8855126288044705611828),(1333,1098995419684708499),(1334,1085473625820594345),(1335,968384434159108228),(1336,140201759989950),(1337,137453719003317),(1338,98966247497780),(1340,9076901584935490994326),(1341,105565196288025),(1343,1148522370866495638),(1345,9408839360276326694936),(1347,8302025742199402438809),(1351,1098999267975372974),(1353,574473094970082794893887996036),(1354,105015844151461),(1355,132505916776636),(1357,2924885),(1363,855784546259771542),(1365,6641553030194527731764),(1366,7822144650911939199040),(1367,7895931627206777421888),(1368,8892375584755768656008),(1369,9076770979995400429718),(1370,725165861937872960),(1372,14765490285),(1373,609133602681357536394053042308),(1374,1130525566757953671),(1375,8302007728899599098006),(1376,1085498367651127504),(1378,999920078253867162),(1379,1013431976446263501),(1381,9408852906269245431961),(1383,1144045712428294318),(1386,15839494323),(1387,131951596412952),(1388,8560158544446727987336),(1389,1085495067505172649),(1390,123708011634833),(1391,968374537145335958),(1393,9408947495606255337644),(1394,8892235973167320187016),(1396,106114684526745),(1398,12953559214),(1399,140204243271902),(1400,126037453485803870320500804),(1401,869294245227430021),(1402,12685058222),(1403,139654084329524),(1404,1148524020133838998),(1408,881516070945989068599440474132),(1413,9076897086833690296498),(1416,8412616123095850721344),(1417,134156258083027),(1418,140204578291884),(1420,810733700538114069),(1421,74357940935341591244529842),(1422,8412616116498780954676),(1424,77078097798421557863170206),(1425,1026937276696404133),(1426,1098981675453816996),(1427,869295345141883030),(1429,9003042535651304448173),(1430,106115557138606),(1431,72846304040972138493558980),(1433,1085495067505172625),(1434,3481929),(1435,8560320698775009263749),(1436,2352987320683521356116354364768264),(1439,140204243271870),(1440,7969952822025031950489),(1441,73752444949314401467441285),(1443,75566940623001156706558099),(1444,1085473625350774944),(1445,8523260544995784310824),(1446,972894631594533017),(1448,549710667369995835210221011076),(1449,9076897086833086128283),(1450,9224471038873879150753),(1453,8117540287063193264261),(1455,9002984003701568995476),(1456,75566940623001156840734867),(1458,1085498367650930864),(1459,1026918033095172228),(1460,103367843513964111937658905),(1461,609134509597110200597730304150),(1462,995401077208121372),(1464,1148543812014350496),(1466,1126034059879096485),(1467,2150128559605231334346751075393563),(1468,4665518777507808689520197888180360),(1470,963857191877664901),(1471,74357239914028594649227462),(1472,9076811514592278274246),(1473,972895730301067411),(1474,103366240837765),(1475,9408965501208202059959),(1476,74357239909522245437104278),(1486,9003038032051945513128),(1487,1107994922022486151),(1488,1144046262788087982),(1491,8781695141208258961583),(1492,9371972920119111884869),(1493,972869339471618183),(1494,7969898762884168753285),(1496,7785431306752970793092),(1497,1013428677173125280),(1500,8302007728900270194847),(1501,8892344072205848141984),(1504,12215287849),(1505,972865490711134341),(1506,869299193432563872),(1508,102765631458230504574828612),(1510,140202632290487),(1511,12080971928),(1512,9371954918370355814558),(1513,124807187701924),(1514,13758931132),(1516,1148524020133937318),(1517,74357129233564152391721113),(1518,9076811516241478590614),(1519,131951596920856),(1520,8265145769249180598430),(1521,8523251546600475107475),(1526,74357424264358147099312296),(1528,968391031027835033),(1529,1013428677173018784),(1530,8302021240249378193558),(1531,1013430876934627488),(1532,9408852906269715513494),(1533,12101424440460393652241),(1534,9261364533069014925476),(1536,73753182868618049020723356),(1538,1144052307887489150),(1539,1031423832416747653),(1542,1108016912255041711),(1544,1107986125795221654),(1545,17047617601),(1547,1130504123932049558),(1549,123709488275652),(1551,824258248953725061),(1552,7785350250756039655556),(1553,8892344075504718643407),(1554,9408924968811891458255),(1555,15302295669),(1556,5071206588196382832071328220750034),(1557,77077876464532415068152018),(1560,9408947497256797872318),(1562,1108020211259728038),(1563,1148524019664150688),(1564,1035950523265114246),(1565,106115154387104),(1566,12544240884268099248148),(1567,7047444454062500708488),(1568,1098981675319574661),(1569,1026926830060634272),(1570,1080994217999442085),(1571,995412079304810661),(1572,9076766473646993752159),(1573,140204243140798),(1576,140202632470718),(1579,1080994217999442092),(1581,140202162528415),(1584,9408812373322977894601),(1585,972894631594926281),(1586,981897982156210240),(1587,1144034165945630846),(1589,76774722469722402436710526),(1590,981897982155882520),(1591,1148552061572841645),(1592,1148553161084821726),(1598,106115154485396),(1599,7932964712097090289694),(1600,9408924972660920287408),(1601,13134604257418516668484),(1602,140203571814581),(1603,106115154485412),(1604,1148524020469522608),(1608,9076798003793396162695),(1609,123709756727450),(1610,8781695141208057897161),(1611,9003002018100078477460),(1612,108312969494662),(1613,12101501001654058819601),(1614,74357461157846294518423702),(1615,972865490711117959),(1616,139653279383652),(1617,968378385771700374),(1619,139651399295048),(1620,139652204601428),(1621,132504104681649),(1622,139654083772513),(1623,7859218305040390627481),(1624,140203907260589),(1625,1148552060230803644),(1626,1013416031178530976),(1627,8043748802220925706372),(1629,981902380337037398),(1630,869298094457880751),(1631,869298094457880735),(1632,7969961829224622252167),(1633,139650191573033),(1634,9408947495606255362220),(1635,70126220906306276918108296),(1636,604183655912936430039030988932),(1639,1013429776953188487),(1640,13208364209366677250121),(1641,1126034063435989165),(1642,77078245471472032650027186),(1644,9408938480159858024626),(1647,609136020754362200886062203080),(1648,1148550409084199093),(1649,66800973678358627643179140),(1651,1085473625686147217),(1652,1080983771162443888),(1653,4949472510447701054496573549084804),(1654,8560262142083443769477),(1655,77078245480486929828659406),(1656,132505916580013),(1657,65289669010057028514799751),(1658,8191327264457543311495),(1659,140203705950380),(1660,9408965512754818957487),(1661,140203907522765),(1664,1067478469435760772),(1665,9076653868811560542377),(1666,1148538315999994054),(1668,981902380739747991),(1675,131956428759136),(1677,73753367372096930460377261),(1678,1126034062026727598),(1682,9076770979996407218326),(1683,8302025743849005637833),(1684,1148553161084510389),(1687,129757473317052),(1688,74357424264358147300638888),(1691,9408938462016574029997),(1692,33249260510085932839911446),(1693,9076798003793396162710),(1694,8892344075504382976160),(1695,8892344075504718618825),(1696,262470492037476332790507159556),(1697,8560113501852780404871),(1698,8892393620598513279152),(1700,7969898751338826875015),(1701,9003002018649834406021),(1702,9002898420463094104198),(1703,8043649699386536173714),(1709,140203907653820),(1710,968373436022988947),(1713,8523368657784919343254),(1714,1031427680908943508),(1715,1148555360108077278),(1717,8302034750497363517593),(1718,1148548761964372158),(1719,1040432131183288470),(1720,8892402629995650343087),(1722,69218973103236599478550661),(1726,7969862721992052097172),(1727,8302007728900203421856),(1728,9408866420359413891126),(1733,1126034063100485805),(1735,1013428677710069908),(1738,9076770979996205965462),(1739,8191327264457945718919),(1740,5152341173534742346508954449985686),(1742,9076798002144061571207),(1743,1080994217999245484),(1744,9371914347487110922366),(1745,8892393620597305114799),(1748,1085497815747567748),(1749,1049465172316979241),(1750,9224471047120015163565),(1751,118211795853513),(1753,9371954918371362455710),(1754,534855084371945943980223701127),(1757,1148541614467588279),(1758,7969754636150751002757),(1762,74356907868128918665355417),(1763,1013428677710069956),(1764,959366238378991749),(1766,7932955736241568268438),(1768,140203572076757),(1769,1031442526463664276),(1770,9408852905718818726041),(1771,1148555358832697527),(1772,959372835784401049),(1773,140203907670206),(1775,106115624247472),(1777,8302025743298779947161),(1778,1031430430090764457),(1779,824258248953766021),(1781,8892344070555641061533),(1784,1107989974488637606),(1787,1067459227310989472),(1790,864795044384989340),(1791,8302025743848468652185),(1792,8892344074404737130656),(1793,1148553160883183799),(1794,140203706032311),(1795,990909029500002437),(1796,105565196656692),(1797,76775681939149551442460846),(1798,869278299422359576),(1800,74357498236005667501957255),(1803,9076766458802244731033),(1805,9003042556542897725604),(1806,954875284611965077),(1807,1008926177124515953),(1809,9076901588234025877654),(1812,1843368),(1813,7859209275848755560580),(1816,896324638145159302),(1817,968378385771577497),(1818,1148524020133937302),(1819,135802303979684),(1820,1035941177416278183),(1821,851280389426561052),(1822,8302025743848535761049),(1824,140200551833772),(1828,8191165085933495566388),(1829,9371815265544851341364),(1833,9003096605238333579460),(1839,981897982156111924),(1846,1148555358832615596),(1847,1148539965535609013),(1850,140203236507855),(1851,9371959419221405409406),(1852,1035947774888738918),(1853,77077323035186406322208870),(1857,105563317338165),(1858,105565197107264),(1862,140200685936800),(1869,1148524020469407904),(1870,9003096601389706879145),(1872,105565330604057),(1874,1148550411030290604),(1875,1148541612990996633),(1876,12215058485),(1883,105565330604085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1955338 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102c030c359127d 0xe4402d8a6d1132 0xc41808037006a 0x255c1ad8924806b) (w 0xde4da8957057e 0x1dec01b810312ad 0xc4180803512ae 0x168c2d887c6806b)) (q (w 0xaa2051c02b006f 0x1ce404486cb1b46 0x226335868f0dfe 0x40e17e8da315d9) (w 0x1b74538836b0d95 0x1dec4da86b10db6 0x2240db810312ae 0xd4347866b0146))) (q (q (w 0x3ea01ac3010062 0x17446368e5f06a2 0x1acc1db87270ee2 0x33ec4358a0702ae) (w 0x1c642d480d5066e 0x34bc39b84d68147 0xdb4498839114e6 0x35b2051c5a90146)) (q (w 0x7d44984103876e 0x20a4311835f0462 0x1c3430b8cd1106a 0x26ec45289931386) (w 0x1b8c34486650206 0x1ad420682e70dc2 0x1f6405184af09ca 0x1b14018878710d2)))) (q (q (q (w 0xb1c19b82fd079e 0x28e38c85a901aa 0x4861a9833714e9 0x3c2099c3370675) (w 0x2a9c3378b7d00fe 0x2b7404880cf04ba 0x4ee14e82fd0142 0x4ec0908133122d)) (q (w 0xcdc38c85a901aa 0xc0401a81218a7e 0x31b41ac80fa8267 0x34bc65e87370d2a) (w 0xbf4099839114e6 0x1c642d480d5066e 0x188a099c301006a 0x172c30b8a11104e))) (q (q (w 0x226c077889d0e1a 0xa9c5b440ef86b2 0x250c464870d0c2e 0x3bc44589411272) (w 0x8c4143804d0852 0x41c08d83290906 0x1e440b1870305b2 0x29cc5368cbd0736)) (q (w 0x199409083910272 0x1b8437182e70d12 0x28c09984e50d6a 0xc438c853f01aa) (w 0xcdc18082fd0b52 0x1a543c940a3806a 0x35642f87190a7a 0x3be474896f1c55))))) (q (q (q (q (w 0xe7c287836f13d9 0x33ec50386d11cbe 0x222449884990426 0x4861a985a90e32) (w 0x33ec368857b01f5 0x17cc27786088267 0x5b40998c6702c7 0x1264104885f01aa)) (q (w 0x312a099c5a90ada 0x1c9c7208c6d0ba2 0x22944458cfb0da2 0x350c22741f58b52) (w 0x94c077894b08f2 0xb2c7038adb081e 0x13d43378d3f018e 0x4840fa856d0266))) (q (q (w 0x29ea077c5a90a7e 0x3be077812186be 0x67c002810719d5 0x2152099c50f13da) (w 0x2c006811306c6 0x4cc63280070f26 0x46438c8cfb0bbe 0x16a4678867f0546)) (q (w 0x15b408980d48267 0x258c0ff80d58b52 0x2a1c0ff41338266 0x1acc63389630a1e) (w 0x4cc33782e70fca 0x16a4678867f05d2 0x58c63240ef81de 0x15b424c820910be)))) (q (q (q (w 0x1d5c29f8e830b52 0x4bc1fb41339232 0x94c28785370202 0x8240638e070be6) (w 0x34fc56d8e850ad6 0x4cc27a8e010cde 0x1d5c2d487190a7e 0xec3d48010825f)) (q (w 0x1fc4145803f009e 0x14ec07481070646 0x24cc2be825d0846 0x254409681ed06b2) (w 0x15041e087f08023 0x6641ac89330afa 0x4446585d30b26 0x120439b850f0e9e))) (q (q (w 0x46445886c50e32 0x16a4678867f05d2 0xd6460689328023 0x1d2c56a86e10dee) (w 0x44632869509de 0xba438c80d5111a 0x16a40978cf10cfe 0x2a1c05a82228023)) (q (w 0xb5c632850f0b9a 0x380433782e70fca 0xba4008856b09ea 0x4bc08c8cf10cfe) (w 0x462d480ef0ef6 0x309406ac85312c5 0x28b2077c5a90ada 0x22244528a070316)))))) (q (q (q (q (q (w 0x16a438c80ef0242 0x1c246e4842281df 0x15b454381130186 0x34422640c38b52) (w 0x6b411182d909a2 0x11f42ed85df0ee2 0x19fc35a84e5090a 0x7fc4b140d199e2)) (q (w 0x1ad4371866501a2 0x139429f867f05d2 0x3bc08c80c319e2 0x88a068c47d0b52) (w 0xba417f8a8f0716 0x132c26282e7018e 0x15ac7008d3f0a3e 0x16a438c80d101df))) (q (q (w 0x1d3c380868c81a3 0xa741748dfd04ba 0x352c3e2412f8e32 0x962099c5a90e32) (w 0x1bec38087091a3a 0x11e44ad812f0266 0x84c3dd83531266 0x14fc2b684990412)) (q (w 0x25443ab85a90e32 0x11f4742891912b2 0x6246a0412f81a2 0x101c200802f031a) (w 0x1d7c31081cf039a 0x289c69c87b91052 0x4b40f6880b1006 0x10bc30b85cb16d2)))) (q (q (q (w 0xb7c2a08ea0805f 0x2bc268844d04be 0x256c01788cb0bba 0x1b8437186890cca) (w 0x22c444682e90d6a 0x46467880c30cfe 0x16a429f8951025e 0x257427284af08fa)) (q (w 0x1dec4ac870d129a 0x44077801101a2 0xc0405185a90e32 0x2240154011806a) (w 0xd42d48011142e 0xeec03540118602 0x19c406781708057 0x2bb417286c7142a))) (q (q (w 0x7c2017c719140e 0x15bc6314035828a 0x12e41af86fb1132 0x2754015802f006a) (w 0x25e403586d10902 0x26d439a87190a7e 0xd5c49f402f92ae 0x255c01780370d52)) (q (w 0x26cc3bb89b50d16 0x5c201ac0310022 0xbc01b80898d52 0x1ddc4da868b12ae) (w 0x28e01880111366 0x16c057c3591131 0xd448580a3124a 0xbc01b86a9127e))))) (q (q (q (q (w 0x1ddc4da868b12ae 0xbe01880111366 0x242a015c0370055 0x1aa401ac93f06ae) (w 0xae4ab89b50056 0x1c643f981790a75 0x5f429b40a38a1e 0x18bc0b282950f7e)) (q (w 0x226474680a30c52 0x1f1c172850f06be 0x27bc503869b15da 0x26d438c803700d6) (w 0x255a01bc02b12ae 0x642035c9b50112 0x1ac49240898722 0xac01b82970112))) (q (q (w 0x255c4da802f04e2 0xc44d9868b0eee 0x15b471e402b8022 0x15b408982ce805f) (w 0xfe46e340318b52 0x25bc3c78007001a 0x16a42b689f70ba2 0x1eba01bcdd10d36)) (q (w 0x143c4f68a87169a 0x15b438c85a9140e 0x33a43c08c6480d7 0x2c1fa85328147) (w 0x1c040888101111e 0x4dc4be86130bf6 0x16a438c856d043e 0x34660289788187)))) (q (q (q (w 0x258a077cbdf1149 0x29a08ccc1305c6 0x404175848900be 0x7c1c38aed09fe) (w 0x36b44428d4b0a6e 0x143c3f9874f0536 0x1c64674801f8e6e 0x16a410f8613111e)) (q (w 0x7c633405f8ada 0x184c447805f0eee 0x16a438c856d043e 0x15b46ff401f8232) (w 0x2bb435d810280bf 0x29e38c85a9140e 0x29c44f28a870ae5 0x2fdc30482130982))) (q (q (w 0x24ba081c5db0ada 0x4be1c8812d86be 0x150a09bce290055 0x16a438c802f006e) (w 0xec0b0402f8e6a 0x2d1c2ff86710a8e 0x28439380cf0af6 0x222c5418c3b006f)) (q (w 0x128c50a86d1079e 0x2bb46e8873512f2 0x187450383870f4e 0xd4c2d487190d8e) (w 0x5163ab853f1c1a 0x1b4461d80371799 0x1cd44bc84a3142a 0xe1c3d38aed1ba2))))))) (q (q (q (q (q (q (w 0x1c64363861d140e 0xd7c0a240378b52 0x14fc1ac8037122e 0xde0a285a9142a) (w 0xf3c70683531505 0xd7c72441458eae 0x28543ab83cf06b2 0xdc11b85d1028a)) (q (w 0x37444b28a15005e 0x7c061402f8b52 0xde1ac80ee803f 0x4dc017853f003e) (w 0x11fa061c0110056 0x305c08388f51042 0xc3c20587cd0afa 0x252c725839114e6))) (q (q (w 0x34638c80d11262 0x305c47a810710b1 0x102c3e68c7d0142 0x25241c88a73061e) (w 0xd7c0688777125e 0x7c07785a90186 0xac09b802f0a7e 0x1c0c19440c38022)) (q (w 0x3461c88a730482 0x7c0a2c25b01dd 0x344008802f0a7e 0xac2d481370186) (w 0x1ddc09641638e32 0x7c077816302cb 0x344008802f0a7e 0xac2d481370186)))) (q (q (q (w 0x102c6ef401f8e32 0xd641af894b1262 0x1ce43d3805f01de 0x1c6423e85a912f2) (w 0x44015801f014e 0x3cc096402f826e 0x1ddc0978d2f0d42 0x1c644bc8703005e)) (q (w 0x4dc05380ef08fa 0xac2d4801f00be 0x29c0a2402f8022 0x344008801f00be) (w 0xac2d48137005e 0xbc06881650e32 0x4dc05380ef0e32 0xac2d4801f00be))) (q (q (w 0xc1c145401f8022 0x37f4129864b04ce 0x5dc37d83f9043a 0x184c08681110202) (w 0x15b456582cf1856 0x1cd42a186d1140e 0x2232017c5a90e32 0x29fc01740a795ae)) (q (w 0x184c086816d0ae6 0x15b40188731059e 0x1cd42a186d1140e 0x29a017c5a90e32) (w 0x464017803186b2 0x4400f802b026e 0xbc09080a68187 0x7c01581370232))))) (q (q (q (q (w 0xad4499402f8022 0x30c0178115021b 0x4400f8119140e 0xbe01587190b52) (w 0x1a6c051806b0061 0x16a43688dd1005e 0xac008801f0232 0x30e736810c80d7)) (q (w 0x1cd405185d100d6 0xbc34d85a90da2 0x4400f81191ba2 0x40c018402f8056) (w 0x1b4438c8a07005e 0x7c01585a90232 0xbc2ed80c30022 0x7c08c86d10e6a))) (q (q (w 0x4601585a90022 0x34ba00fc0d70239 0x1c0c1c880f30d42 0xae38c85a912f2) (w 0x1b82017c7010265 0x2c4c6e340318d86 0x16a438c878f046e 0x149400583f880d7)) (q (w 0x371c35381170e02 0x1ae2d4878f00d6 0x248420483571275 0x448383350776) (w 0xeec53040a38022 0x2482051c0010146 0x28c061c86b06a6 0x1e0c4a9877f133a)))) (q (q (q (w 0x440008779133e 0x40c3e9893a8207 0x1de44cf877f133a 0x44000878312a6) (w 0x4361a9893a8207 0x40c37681571912 0x28c17e886b1242 0x1dfc4a9899f133a)) (q (w 0x400887830ef2 0x28e0008011132e 0x1b2472085d115c5 0x1d3c3a586950582) (w 0x1c9c13c86e90e6a 0x45e2ed8e748207 0x30a096ce290145 0x254a061c0010022))) (q (q (w 0x4400080c306aa 0x248409a88948187 0x254c000835306b2 0x30c4cf877b025f) (w 0x254a061c0010022 0x40c53084d906b6 0x4400080c31276 0xd7c0e389208207)) (q (w 0x1dec4a98033112a 0x30c49d8103133e 0x2252061c0010022 0x1e04097410386b2) (w 0x28c09680c3133a 0x2482097c0010022 0x225450a813786be 0x30ec3548aad0dd2)))))) (q (q (q (q (q (w 0x267c4a9812f1276 0x30c4ce87770f02 0x17d40008011025a 0x33c433f40118146) (w 0x30e1768aec8147 0x772096c3990856 0xd7c44a412f843e 0x58e3318366828b)) (q (w 0x1a820b2c2ef0551 0x15bc29941779bee 0x9b44b641898826 0x1c641ce874e8317) (w 0x736088885a8323 0xfa41f382d915d9 0xbec03a821b0192 0x27246ed89bc8193))) (q (q (w 0x1a4039882483bb 0x7d61208c8683db 0x18c2114c4b715c9 0x1e3c003800b07f6) (w 0x217c44784c1001a 0x1c6417e8a4b0dba 0x1c1fc42378d1e 0x36606c811c84b3)) (q (w 0x96e1e883a90795 0x1bec57683d91a05 0x4d44b0429b8e12 0xa8c0514135925e) (w 0x92420e8638854f 0x175c2b28552856b 0x1dfc6dd89ae857f 0x25144d189c9138a)))) (q (q (q (w 0x27244a283b303ba 0xb2e3c1895c83bb 0x175c3c08c711389 0x7744ae82cb135e) (w 0x27244a289a30e5a 0x199c32b41dd937a 0x2cb449542cf8876 0x2fb43d38c8906be)) (q (w 0x1c0c39e8a3d053a 0xd8c4ae83b3170e 0x18f44a2872d0bae 0xd0c618830a85c7) (w 0x25741d98b3f0d52 0x201416542ef9392 0x24aa165c35f1256 0xb2c4e4430186be))) (q (q (w 0xc1e11f8c868597 0xd941b1890f12ba 0x268c0aa815d0fce 0xb8c4d782cb0602) (w 0x7744e489a3128a 0x2c00387e68597 0x34ec3798d1d0b5a 0x1cd439687670f86)) (q (w 0x131c1e185d718a2 0x175c3968aef18a2 0x157c2a942e397f2 0xb2c44f43018a1a) (w 0xbbc37a8e348597 0x53c3c189c912ba 0xbbe4a2872d0c7a 0xbbc4d7856705c5))))) (q (q (q (q (w 0xb2c4a2814f1392 0x27120eec9a303ba 0x1ddc4ae89af0066 0xb2e4a2877b0ef2) (w 0xb8e71481c71255 0xb8a177cc0d0dc1 0x25744d789c506be 0x227c3bd87790eee)) (q (w 0xc2e379855285c7 0x25140ee82cb05c5 0xf841be8caa83bb 0x1944025826e8597) (w 0xb4c5e2426f8ca6 0xdbc0da819e85c7 0x9a18dc1d101be 0xa7c16182bd13d6))) (q (q (w 0x1a8422e846707ee 0x1bb438b85531b3a 0x74418d874f0ea2 0x217c27f42c381be) (w 0x150a191c481090a 0x1cdc19184f5110a 0xc8e38c850f0b42 0x12221b3c781134d)) (q (w 0x119469d80bf0492 0x2fe0d3855508ba 0x2fc1b6c36712a9 0x182400884f50a86) (w 0x66c1cf81d10332 0xb04306820d0406 0x1cdc2d0874f0e96 0x80e1b18896817f)))) (q (q (q (w 0x1ca471c82df0551 0xe762428d3b0aaa 0xe74101c20312a9 0x2fc27f86d90d9e) (w 0x66c0e881d503a6 0x8240088481090a 0x1824306820b041a 0x16843a5874f0582)) (q (w 0x324c10140bf8e6e 0x8341048011017e 0x80a05fc5a10c1a 0x1bcc2c981d10aae) (w 0x82400880bf0dda 0x16843068737041a 0xd9c1618d3a817f 0x25e437686f30b26))) (q (q (w 0x74e39b80010902 0x1d3c0da8c9306cd 0x439b81d30e2e 0x182427b822309ea) (w 0x2fc2d0860d079e 0xdbc4f5818283a7 0x155437684670e9e 0x144c64982c30aae)) (q (w 0x13d405f87370902 0x7562d0860d0c12 0x13d400081d306ce 0x2aba0e9c5a10c12) (w 0x168430685f503aa 0x8263bb89a883ab 0x29cc105c35f1245 0x168439b8955112e)))))))) (q (q (q (q (q (q (q (w 0xd6448b43678002 0xe7e754839d9112 0xb0c53985570e5a 0x13dc27a860d0446) (w 0x1bb42ab43bf8c12 0xefc0da874f0586 0x7541b385131926 0x183439b848103a6)) (q (w 0x182427a8001017e 0x2422541d38b42 0xdbc18d819f0aaa 0xb0e6ce844a83ab) (w 0x7543a786ed19bd 0x1dec107893283ab 0x53c0cf82a701aa 0x1ca46b38d3b01be))) (q (q (w 0x2fc2898c9303aa 0x87427f821313ee 0x1cdc24286090c1a 0x3560e984810b42) (w 0x83e73783551279 0x83c153c77b1351 0x3544aa835b1246 0x35600085a113ee)) (q (w 0x57c22585c30551 0x1b5c69d85531b3a 0x1d3c3a886ed0d2e 0x324c0cb81b50d0e) (w 0x182430684850a26 0x168439b8195017e 0x6d40008202836b 0x74c05f860d0446)))) (q (q (q (w 0x168430484fb01aa 0x1d440848e288407 0x367406f831b02be 0x324c0ea87291a76) (w 0x2fc24288970a26 0x86439b81d30002 0x3542d0860d0406 0xea436c83e0841f)) (q (w 0xc6c0af819f0ea2 0x1ca469d8d9d01be 0x12142898c9303aa 0x86405f86090e6e) (w 0x82c1b3c5a10c1a 0x1cdc1018a73041e 0x74c06a80010b42 0x80e000836c81ab))) (q (q (w 0x1d4414f87170d41 0x37c18d819f0e9e 0x324c0ea87291a76 0x88410b82030a26) (w 0x12140e980d509fe 0x183430487370902 0x88a06ac0bf0b42 0x1c5c35084fb06ce)) (q (w 0x67c3a78751053e 0x1ca469d80df0636 0x1cdc240848503aa 0x2fc2d086090c1a) (w 0x13fa0e9cc930a26 0x12140e98217036a 0x1684304860d0902 0x254c3bd899e836b))))) (q (q (q (q (w 0x75419184ff1ace 0x6d44fb8213043a 0x120424285131926 0x168430686090e6e) (w 0x26520dac0d5017e 0x75619181d38022 0x1684304860d043a 0x2552101c1b501aa)) (q (w 0xe244f5420f8022 0x143c6c789230b26 0x74c2d087370022 0x2fc39b8a610e9e) (w 0x3540da85a10c1a 0x352c06c8592817f 0x51438c850f1b1e 0x75410b80bf0632))) (q (q (w 0x183430487370406 0x2fe0da80d50b42 0x1ddc4ca87c3133d 0x18342c9831b0022) (w 0x35427b8323133a 0x1d3c30480bf09ea 0x74a06cc7370b42 0x13dc19180d90a26)) (q (w 0x3542d08609017e 0x17d43c08aac81b3 0xc8c27a899d0c1a 0x168430480bf09ee) (w 0x364530814501aa 0x35405f84f70646 0x30205fc5a10c12 0x82c44b40c18172)))) (q (q (q (w 0x267206cc01101ab 0x2c0449341b58eee 0x1ddc4d341d5963a 0x84e1b18ea08407) (w 0xf64576831b154d 0x67c06f8486842f 0x1c5c47286a1053e 0x1d3c3a881090dea)) (q (w 0xda218dc72d042e 0x934013848902ba 0x26c3a78717083e 0xa7c1ba836f06f2) (w 0x1cb439b8481033e 0x327415440278a26 0xe543a8409b8122 0x112c04d824d8d2e))) (q (q (w 0x37c0ce80e30aba 0x13fc04180270012 0x144c3968481090a 0x2b7439b8a73010a) (w 0x15942af85671926 0x173c2d0860f017e 0xbac1c240279876 0x1e346e640838156)) (q (w 0x20c27f80430c76 0x7a42ae80450896 0x12140cd83b102b6 0x10e289872d0902) (w 0x32ac34b809107c9 0xebc00180c0808b 0x23c1758123002a 0x13fc25581770d42)))))) (q (q (q (q (q (w 0x65c3a78717008a 0x9c0ca83970eb6 0x29cc24084850086 0x157c2b38c930e6e) (w 0x168430780bf0aca 0xc6c71440278b9e 0x1594013820d0432 0x324c28985cf017e)) (q (w 0x168439b8481090a 0x1d3c38c8576804f 0x1cdc2c680bf042e 0x38a410f80270b42) (w 0x1bcc14d874e8087 0x24840008922808b 0x23e1af88968107 0x20c04780010289))) (q (q (w 0x29cc5aa808f8e32 0x1142c9821f004e 0x10c2d087371c52 0x26e3768c348087) (w 0xa4c145862b04a5 0x26c3a5807f0157 0x2bb412e8aa716fa 0x10c1ca83d907ba)) (q (w 0x9c39b85a114e6 0x38a410f8221041a 0x1af450b813a8087 0x2ac03480b305be) (w 0x2bb412e8aa716fa 0x1d2c1ca83d907ba 0x1bb4393872b0e9e 0x1cdc2d08a73090a)))) (q (q (q (w 0x87c110820d004e 0x2ac034816080ff 0x2a9c1a28b7d062e 0xf641ee8aed04ba) (w 0x29cc3a7874b072a 0x38a4021807f011e 0x9c39b85a114e6 0x375a021c21f041a)) (q (w 0x269c39b82090ba2 0x44021802710c2 0x91c04883e2804f 0xf82021cc870722) (w 0x23d415d407f8f4e 0xc3c1c881c70f9a 0x26e21b8552811f 0x157c2c7811d1b1d))) (q (q (w 0x1d9c55d40ab8a1a 0x163c03585d50602 0x1ae396850d0abe 0x1ac44b81f50415) (w 0x38a4008802703ea 0x38a424880d880d7 0x2f5401540c18b52 0x32015c391038e)) (q (w 0xd1c2ea83d917aa 0x2ac18b81550ece 0x306c01587a31876 0x1ac060872d0abe) (w 0xaea015ce29004e 0xc3c3e6881102aa 0x1cb43d1813700d7 0x38a40158995112a))))) (q (q (q (q (w 0x1cb4035402b8022 0x39c1d481a280d7 0xc5c28a8155068e 0x19843a840ab8e5a) (w 0x155c2ac85fd07ee 0x24a2060c5650ab6 0x2c74493891f005a 0xaf41a0402d86be)) (q (w 0x1a740848671005a 0x155c30287510d12 0x2e242148e390baa 0x30ec39680270182) (w 0xa54027802c8183 0x15542ad84290ce2 0x1a2434e8109000e 0x2d5411d85ad0c0a))) (q (q (w 0x1bcc61080450e9a 0xf6c38780c10e02 0xd1c15d834907b2 0x30ec39688e51ade) (w 0x9c3d180a10156 0xf645538aec805b 0x2d545b5874e808b 0x1c0c37a8709008a)) (q (w 0xb661d872d005a 0x1fe18a833d00fd 0x3061f0837d0f4d 0x154c38586470c39) (w 0x3642818b3881b3 0xaf4146828b009e 0x2441ed833f0d3a 0x1d3c2ca86050182)))) (q (q (q (w 0x7ac396874d16aa 0x2843d181a11876 0x36603f8129004e 0xfdc11d80130589) (w 0x18143a080e38aa6 0x397a091c7010bfa 0xd7c0ea413786be 0x5ac3d58a2f1052)) (q (w 0x4dc24180730277 0x1a7c15e828b009e 0x1d44344869d009f 0xf84048833f0246) (w 0x9c06c87390f4e 0x2c6461d81eb0e5a 0x3660ae81290f46 0x7ac0138689009d))) (q (q (w 0x1c5c3d18b191876 0x17f430280e2809f 0xf6c19f804f0ea2 0x1bbc37980c10122) (w 0x1cb403f870f01b2 0x1e8c05581a11876 0x57409480270142 0x131c16f404f805a)) (q (w 0x154c1fb80070992 0x1fe2d685fd0c0a 0x182425e849f000d 0xd7c43a40c18aa6) (w 0x1641af891e81b3 0x309c09d40d981b2 0x1a6c35e82cf01b2 0x2cc00382df0d2a))))))) (q (q (q (q (q (q (w 0x30634480c10baa 0x304241847f026d 0x30603f8b1903d6 0x24c40ea861f138d) (w 0x38e1af870f0d12 0x38a091c4031905 0x5ac3d58a2f1052 0x2b54060856501b2)) (q (w 0x9741a2870700fe 0xf641ee8aed0536 0xb4094815d009e 0x1ac0428b190156) (w 0x28461d8add03d6 0xac28d80270f46 0x7ba016cdbb0e5a 0x13e1ed87a707ba))) (q (q (w 0x2d543a786050b89 0x98c02287030dea 0x28661d815d11ca 0x4c162810901dd) (w 0x131c37040138476 0x181c63685550183 0x1d442d685fd0c0a 0x2ac0d0804f0212)) (q (w 0xac28d806b010a 0x1740d483cf044e 0x3bc0168c3b004e 0xf840488013067e) (w 0x30ec0d0804f1b76 0x21405580a110aa 0x89c015851b00d6 0xb402e81a9079e)))) (q (q (q (w 0xe940e44013804e 0x166c2cb8b770f92 0x1ecc190808d046a 0x27c41887b90f36) (w 0x31b416f8123095e 0x1b34449889b113a 0x19bc33586650d2a 0x2b54184868901de)) (q (w 0x1fc0948345002e 0xa6c02282c704ba 0x4c1bf83d915da 0x1cb4199800103ba) (w 0x1c3c6dd88a50032 0x21bc0f580ad1106 0x684027888915ba 0x2ac05088551876))) (q (q (w 0xac28d806b010a 0x1740d483cf044e 0x23a009c027005a 0x31f40fa881101ae) (w 0x428d87a301aa 0x26a009c0130056 0xfe200cc5d50aca 0x6467a876719da)) (q (w 0x1cb42b284e1086e 0x4c714402b8baa 0xb62b28d7e8027 0x39e41fa8cb7165d) (w 0x2c006800719d2 0xb40e9404f8aca 0x87c5d980270d92 0x1762d480130ae2))))) (q (q (q (q (w 0x53c035c2031351 0xcc20b8aed1002 0x4c2b8821f0cee 0x49202ec05d0002) (w 0x6045e1807f801a 0x15c410f814f005a 0x1ae000806a810b 0x23603581b5133d)) (q (w 0x16bc04286770066 0x16a401385711766 0x4c10f805d1886 0x176009821f1876) (w 0x465d872d1b89 0xfdc1fc8dc70d92 0x2fdc006800707ea 0x15c40148bb300ba))) (q (q (w 0xa6009821f004e 0x51c400814f0be5 0x184c27f8bf315da 0x19dc013860d17ee) (w 0x2b740198029043e 0x436440278026 0x159c046405d9976 0x87c33b8033004e)) (q (w 0x15b401340858026 0x1aa013c013010a 0x4c10f80330cee 0x30ec02186588067) (w 0x2652021c013043e 0x9c2d480110066 0x6045e183a28067 0x10c0198567029e)))) (q (q (q (w 0x16a42d78c3b15ba 0x4c10f8029004e 0x154c382865a804f 0x1c142a940298e52) (w 0x10e3928aee8067 0x1ae25e800b0895 0x319a042c92d1295 0x306a046cce90eee)) (q (w 0x1754273408f87ea 0x13c400e809c8137 0x2bb406487d5187e 0xf9c5748187072a) (w 0x87c17d807507d2 0x112c5fa800c80eb 0x8ac40f812502de 0x32d42b3833701e2))) (q (q (w 0x2ba417182a3053a 0x38a417283e705b6 0x168403f409d843e 0x27427f8de30b52) (w 0x159c03a821f196a 0x1d671482e515d2 0x4d203fc6ed1401 0x2141a9809d93ea)) (q (w 0x27e65a8027079e 0x87c65a83cf0139 0x378c277808506a6 0x3a9c01380750b5a) (w 0xd4c42d40759c52 0x60464f81431092 0x32d42b3802700ea 0x36f203ac21f1c52)))))) (q (q (q (q (q (w 0xb941718075003a 0x767148567043e 0x2fca03ac5cf017d 0x286003809d95da) (w 0x27610f85670139 0xfa417e877719d1 0x2c7538aed102e 0x74050809d001a)) (q (w 0x159c714821f00ea 0x276376830a803b 0x38a42608043013d 0x175410f86111776) (w 0x23200ec567003a 0xb42b380751766 0xafa046c21f003a 0xfe465b808d0e4a))) (q (q (w 0x2ecc003800b001a 0x74016856700ea 0x4bc714408d843e 0x57a00ec01d011a) (w 0xd6442a408d8bb2 0x27e013801d1092 0x11d4213866d1c51 0x17542d48a5908de)) (q (w 0x27c667800b1a4e 0x27e2b28075196e 0xf74129828b1c51 0x2f5420883950722) (w 0x13ac01d804708de 0x28621e85651766 0x1d2a055c6f705e9 0x2b6055807f14f2)))) (q (q (q (w 0x128c23780691c51 0x16b421e80a1015a 0x27c23f856509d6 0x2860068007013f) (w 0x27c06ac00302bd 0x5740aa83f481b3 0x77c26680b681c7 0x4a61ca83aa8213)) (q (w 0x14ca097c3b11471 0x1c242a941358b4e 0xfe42a941378dfa 0x1dec40b413b87ee) (w 0x51e3c187f0828b 0x1c520b5c3151955 0x9941488d4300de 0x3cc04841778356))) (q (q (w 0x6e651830f0036 0xbf43d38de50ce1 0x397a079c28b0522 0x248a0c3c5e50bc2) (w 0x1a3c3e541958022 0x66e2b38610832f 0x10a0cec77b0fe1 0x30e42ac41b58bae)) (q (w 0x1434396814f0afe 0x10b422a41c98ac6 0x1a6c31c41d58962 0x66e2eb819a83bb) (w 0x18820efc20d1771 0x7a637385951572 0x7be2b38149157d 0x33620fac5e70ab9))))) (q (q (q (q (w 0x1b02101c30f0e36 0x82632b865105ae 0x82e1f18a9507d1 0x387a10bc7210a65) (w 0x11fc24484830bae 0x57a113c777102e 0x159c115cc5b179a 0x154c2ae877f0f8e)) (q (w 0x1ddc40b8725044e 0xfdc244878118ca 0x89e1fc847f0906 0x120c11380111975) (w 0x3352148c48908fe 0x17546ce429b861e 0xafe2e78d9c8547 0x110438585910019))) (q (q (w 0x1d0c31c42c78c36 0x1e5c2888b52859f 0xbae088853885c7 0xc3c402804717b1) (w 0xd6c6f38922808f 0xd8c44b8355127a 0x52c14c42f58bda 0x5040a588428533)) (q (w 0x3fc60886728283 0xa6417a88430282 0x24f449182a70e4e 0x17b41aa835b112e) (w 0xaf4705414b86c6 0x14e214cc29d0562 0x1a4431842a78c5a 0x54c0ac88168563)))) (q (q (q (w 0xaec18a82a882a7 0x1cb401d815e82b3 0x64237815301ae 0x32dc6338e770ab6) (w 0x15842868a410b3e 0x1e3c09a8c6682a7 0x1c7428685d50b9e 0x23bc3f982aa826b)) (q (w 0xfcc20985610fee 0x319c6d0855a8557 0x143452081530b3e 0x90448a41538ac2) (w 0xbd61af83651262 0x840a982ab1369 0x1c746e9841307e6 0xbd44524153933e))) (q (q (w 0xf642c2874e8557 0xd0c0c285ef0e06 0xd6c4b183b5173e 0x1a1409a8443007e) (w 0x1c74396857f11c6 0x205c170850d0ac6 0xaac0808da114c6 0x363a09ac99f0042)) (q (w 0x267c28681350ac6 0x8de11b87f685eb 0x296459a85bb1039 0x8dc48a808117f6) (w 0x60c4c9887f09b6 0xa9c0c081eb0436 0x368429b859507fa 0x14342b18539004a))))))))) (q (q (q (q (q (q (q (q (w 0x54c09a83930e3a 0x4d617a89b5133e 0x54e26384cb0aa9 0x31aa0c0c2db159d) (w 0x4d4155423782aa 0x1ca42208b7e826b 0x22943d28cc2854f 0x4d448a825106ca)) (q (w 0x2fc445242ab933e 0xaac012831f06ca 0x2ea155c99f122a 0x1564396894b0542) (w 0x39c40b42f5886e 0x155c21e86fd01cf 0xc262c285890aaa 0x155c21e858d01cd))) (q (q (w 0x14dc37686f50ab2 0x103c17a88cd0612 0x3322073c0250a1a 0x9428680e70e32) (w 0x368405d894a81cf 0x9407382f581c6 0x38e071808a81cf 0x1cb41af800f1261)) (q (w 0x229407180bb1296 0x9407385630a5a 0x94c15e813c801f 0x14bc01288a5091a) (w 0x267c09a82ab001e 0x24c4396801a8177 0xd8c1af894b12c6 0x3c29880bb06b2)))) (q (q (q (w 0xbd44cf81350556 0x169c0f1400f804a 0x8dc6ca8c66804b 0x14e429980210b62) (w 0x2ee28687190fe6 0xd4c4528bf11261 0x158c05d40e386b2 0x2ee071894b0e5a)) (q (w 0x1c8411f82370035 0xd8c1af89631262 0x252c39680bb114a 0x267c155800f01c6) (w 0x3c00889a8801f 0x6e2e78d3a801f 0xbaa05dc43b165d 0x41c29b40e3882a))) (q (q (w 0x792073c7210a22 0x50c2ac41358d32 0x32dc21b8006827b 0x12fc24e8e5e846f) (w 0x167c72f42538b0a 0x3b610e80ec8557 0x8760a6814310b5 0x1842175c2db0551)) (q (w 0x2acc1a642f583b2 0x190431f82550852 0xc2e11b85588613 0x339a18dc4f30929) (w 0x78c72f4215842a 0x78e03a8bbb0386 0xc7e27284ef1cbd 0xc8630686130b9e))))) (q (q (q (q (w 0x1b9437182c105d5 0x56c5ee42eb86d6 0x9415543238e5a 0xaae2af83211776) (w 0x238a036c2fb00d9 0xfbc1f04321888e 0x5ac1f043378eda 0x84461b820082d7)) (q (w 0xd1c37a8c30867b 0x1c945e083b3029e 0x2f3c00089231262 0x13b4486433f84ea) (w 0xbb457684328683 0x249455582aa86cf 0x155c2c5870a8557 0x249206dc0d701b6))) (q (q (w 0x61c4f943698efe 0x3414648844a86f3 0x159c2b68082870b 0x1de402189308107) (w 0x14342b185528727 0x65426083928747 0x78c57b43a584a6 0x249430186070086)) (q (w 0x6542608253074a 0x70413983c483c7 0xfa410d84fd016e 0x375c62d833f11f6) (w 0x1acc39286ab02ae 0x24bc49889190daa 0x1dfc3bc87830726 0x397c2c3819504a6)))) (q (q (q (w 0x24943d68921093a 0x2f6a1c9c1e30386 0xd6472443a58e5a 0x22243bc8783076b) (w 0x70c4928393077f 0xe920f1c25303c6 0x27944ec42538ad2 0x24ba1c9c4c1097a)) (q (w 0x9c414b43c18efe 0x1c9413f43c38e4a 0x9c00e839c84ff 0x15846d78378873b) (w 0x23e21e5c1950a1a 0x1c45d843d58bae 0xf7e0a78e3480e3 0x24641cec39d0329))) (q (q (w 0x2f421b4c3690f02 0x70c30443ed88fa 0x65449284f50aca 0x272a1f7c369125e) (w 0x1de41cec925073a 0x19bc5258e088803 0xda4497869509da 0x23ec19f8e08880b)) (q (w 0x24841b4892f080a 0x175c0c383cb124a 0x6542a784011262 0xf2c3c183ee8797) (w 0x292a202c195086e 0x78c203c8fb0cde 0x55c34b875106ae 0x24c47248725198a)))))) (q (q (q (q (q (w 0xfbc20289190ef2 0x10dc1b4892f0796 0x175c1f743cb832a 0xe74498872504f2) (w 0xda44978195124a 0x1c43378bce873b 0x1454250846f08da 0xf2c68285531cbe)) (q (w 0xda449781950e4a 0x15a41df43ef83c6 0xefe0ca839d07de 0x15a444483630769) (w 0xf2c1df8d1d013a 0x6540218c5105b6 0x101a1dac9310e6a 0x38241b4892f067e))) (q (q (w 0x13b434a8daf1242 0x65449883b5030e 0x1de41ce8369125e 0x1ac402143b5873a) (w 0xed41ce81950eaa 0x1d521b4c369125e 0xe740ca83690bca 0x17940214369876a)) (q (w 0x744e5439d8d62 0xed60ca8779124a 0x175c05f831f0c11 0x70e0ca80830386) (w 0xc7e3a881571c11 0x1a5c18f43bf8d2a 0x1c94562837b0552 0x1acc6288d1d0de6)))) (q (q (q (w 0xc7e39a81950086 0x1c9418f83bf1cbd 0xefc0c3431f832a 0x24940ca8725063e) (w 0xc7e1da89310386 0x29b417e87690dc1 0x246419f815711f6 0x1c940c386950f06)) (q (w 0xefe0f18931032a 0x5d62ae81750aa5 0x5d421485011405 0x3a6c379887509b6) (w 0x331447d8c6f0192 0x1c9448c833f02ae 0x10c3518369123e 0x1cd46b38929032a))) (q (q (w 0x2c741df87831262 0xc7c0f187ad1242 0xed449881c3124a 0x2eaa021c92706d2) (w 0xf3c4928aab0106 0x24c417e89be8193 0x10a100c4b30402 0xe745768735036e)) (q (w 0x1dfc3bc892f1262 0x3260ca80c904be 0x22b410082e515d1 0x6142b181248403) (w 0xc004814d02fe 0x18440f1860c824b 0x194092819482ff 0x652092c2010352))))) (q (q (q (q (w 0xe7449841a98a7e 0x8f4021c7790086 0x24bc17e80f10516 0x2aac0d489230efe) (w 0xf3c03280c9024a 0x1c9466240c98006 0x3c40ab8c6e81e3 0x111c6b141258e4a)) (q (w 0xc5c0aa834883c7 0x4445a142018e5a 0xda62eb817e863f 0x1dfc498839d125d) (w 0x24943d683b58ef2 0x143438c858f1a96 0x249210ec21d0ac6 0x1ddc3bf89310f86))) (q (q (w 0xaac3e1867c877f 0x8741df892f124a 0xde2155c50d0ac6 0xaac3bc893119f6) (w 0x158c28683bf125e 0x169c72f421d843a 0xd6400989168557 0x33410e88890242)) (q (w 0x14cc71885928027 0xde63778592843b 0x33ba1dfc1570781 0x107464b43cb8e76) (w 0xb6c57743ef8e3a 0x101639a876f1a3a 0x167c15544078e32 0xdac15986f08557)))) (q (q (q (w 0x57a204c28b0567 0x175c2a98bf90a2a 0x10fc708440d8e4a 0x145c39f44118e56) (w 0x2e9c16d834c882f 0x20f220fc72b04d6 0x38412b442386d6 0x95e38f80dd0846)) (q (w 0xdc41bb8be31079 0x186c39582570e16 0xaa212bc71f061e 0x95c30d826b0ee6) (w 0xc3c06b83488847 0xcba215c72b0846 0x1c7c12386330582 0x122c39b800c8583))) (q (q (w 0x55407084490e16 0x10ac16082a9083e 0x108c4a78653098e 0x186c395800904ae) (w 0x301a070c71f061e 0x1c7c1248381027e 0x824136848284af 0x1cac12b81cb0cae)) (q (w 0x826070830f0c36 0x137c3a7812b0c61 0x107c3608af50d1e 0x253c3298049088a) (w 0xc3c395841104da 0x4ae30d87730e3e 0x4ac34783f50c61 0xc3c30d82570412))))))) (q (q (q (q (q (q (w 0x215a095c0e10e3e 0xe2415442098f06 0xe0409f82c1065e 0x2e9c13683f70492) (w 0x186c39586530ca2 0x95e070871f061e 0x39040728af503cd 0x4ac66c87350d72)) (q (w 0x1c7c187861b0ee6 0x10441fa40e584ae 0xb0431b8023027e 0x1c7c187861b048e) (w 0x1c7c68d412b81c2 0x1e3c158800a83cf 0xd341bb870b0a1e 0xc3c32784490092))) (q (q (w 0x170c0f382a90e3e 0x1ab439580e50c36 0x18dc59b83f483cf 0x95c64c8a3484af) (w 0x186c0f3865704da 0x1cac07280e10e3e 0xfdc124825683cf 0x186c329865104da)) (q (w 0x1cac07280e10e3e 0xa4614888248563 0xdde38f82570492 0x91c16085290c6d) (w 0x2e843b28e410e16 0x253c024841f069a 0xc3c30d837704da 0x1cac07280e10e3e)))) (q (q (q (w 0x104c51a42c18562 0x39415882c103ce 0x137a072c71f0c36 0x38412b8377048e) (w 0xc3c072850d0e16 0x79e38f872b0c36 0x95e39584471c21 0x8c64c8389065d)) (q (w 0x2092158c71f07ea 0x18c412482270d1e 0x4ac15482b10c6e 0xc3c395865704d6) (w 0x95c0f380e10e3e 0x1c2a095c61b01ca 0xcbc00385130e86 0x18dc319813f0836))) (q (q (w 0xc3c39583f70492 0x95c0f380e10e3e 0x4ac220843b0c36 0x8041fb40e181ca) (w 0x39607084470c9a 0x772095c5131615 0x92409580070836 0xc3c30d872b01ca)) (q (w 0x582072c4410e3e 0x25b45cf83490762 0x72a09fc30f0e56 0x586187858103f2) (w 0x160c0488e410231 0x8c16741dd861e 0x35c1fb82491882 0x1214684870b03ba))))) (q (q (q (q (w 0x25b45cf83490892 0x197c38f830f0c36 0x1cac070865d0c9a 0x44d3402381ca) (w 0x5441fb40e5933a 0x91c2a0834d0092 0x2cb2024c30f0492 0x4fc535896d075e)) (q (w 0x444d3413f861e 0x1e04070865d03bb 0x58438f813f041e 0x8c39580e10c9a) (w 0x161c2538006827f 0x58638f83ef056a 0x18e42d980490345 0x164420c869b0a76))) (q (q (w 0x5543cb82e3058e 0x2054385816107ee 0x4fc22384410a1a 0x186c395864d0046) (w 0x8e070871f061e 0x1c7c0488b2d1655 0x4fe2f6888c8093 0xc3c0c58c0d0091)) (q (w 0x186c395826d0cb6 0x1ae468e40238046 0x45c0da8471050a 0x1cd43c0877f12ae) (w 0x175c73d840482c3 0x5844b0868b022e 0x5861b6863d0232 0x91c14880d70f81)))) (q (q (q (w 0x31f464380230492 0x1c7c395801102c2 0x9da011c0e10cba 0x38618785831306) (w 0x58638f82471c35 0xd0c14983151529 0x199c0bb807b1ade 0x88404d417784ca)) (q (w 0x394c62381968137 0xb64084418b8d1e 0x5060a781408213 0xc8a0cbc72114d5) (w 0x174405f41e78bb2 0x62638e8188817f 0x66a0fcc56b1481 0x56c097419b843e))) (q (q (w 0x83e28982be825f 0x4f2113c6690681 0x159405d413d8a2a 0x95e2f283928177) (w 0x342024c3af0091 0x1c4c09140d18e36 0x9de15982ea8247 0xc22067c29d019d)) (q (w 0xb3413742b18e5a 0x37c2137c6df0ca6 0x139426842b59c82 0xb060038290857f) (w 0x215a163c0910689 0xc9a166c143029a 0x2ff40db42cf821e 0x9ba171c7170d1e)))))) (q (q (q (q (q (w 0x194412482410cf2 0x394c282861b0e52 0x112a137c71f0cba 0x182455e855309d6) (w 0xbae38086f708fa 0xaa2184c7771381 0xc5433d8aa71d3a 0xb0c04e4323868e)) (q (w 0xd062d58b5a8587 0x72a191c6f50645 0xd1e187810f01fe 0x35221b6c5bb1461) (w 0x2b7a1bbc14d0ad2 0x14543e14381861e 0x11d21c9c5670286 0xe5469b43ef8872))) (q (q (w 0x96e132825a8823 0x24bc3d68157140d 0x1c94530877f076a 0x4e28d80131262) (w 0xed639a83bf0e9d 0x49452384a7030d 0xed41e0872502ae 0x2aac0bf41258e4a)) (q (w 0xbe40b2417f924a 0x61e37982c282cb 0xcfa05ec0bd039d 0x70c1e941cf8eae) (w 0x24c44928195073a 0x1e043bd8783125e 0x56c191812e8387 0x2462097c3b10e5a)))) (q (q (q (w 0x24820adc1c3004e 0x65447d8013039e 0x1dfc498892f09b2 0x24640ad89250ef2) (w 0x1c5c09240138386 0x56e08081cc824b 0x246449781250085 0x24c449287830efe)) (q (w 0x10e0d48923019a 0x10e0218013073d 0xcc64a40838106 0x38a4064815a8067) (w 0x245c1aa89190086 0x14d2064c013073e 0x32415586130936 0x248c72f80011242))) (q (q (w 0x5fc1b485d10bb6 0x2aac04184011262 0x4c48b839f06aa 0xf2a009c0430bea) (w 0x2e746554043890a 0xbf41c8871b06ce 0x32652e89688107 0x172066c0f50e99)) (q (w 0x3d65d980bf08d2 0x2fdc24f80bf1975 0x16a46e8856b0c26 0x56e1ac8896824b) (w 0x38a20bfc027127a 0x25520cac17f1d4e 0x6560ca814b8296 0x4a0d4c3531279))))) (q (q (q (q (w 0x2cb400941c386a6 0xd5c33b893c839b 0x1e0c4aa8e8d1212 0x6a20cac1951342) (w 0xd5c49e41a9804e 0x4c65a8909004e 0x1de44aa89a10352 0x6560ca89a90ef6)) (q (w 0x24f40ca821f02b5 0x28540e1415b804e 0x73e26c83ba8353 0x24f2155ca150026) (w 0x1de44d482ab0352 0x2f820d4c15b1342 0x359c1dc8747101e 0x376c19a86ab037a))) (q (q (w 0x32140e142ab8e6a 0x56c4d087791352 0xd5c53689088387 0x70c34b874913aa) (w 0x26843bc89a90352 0x34c45e741c382b6 0x1db45f086b3040e 0x136439386a9179a)) (q (w 0xaac0e1893d0766 0x1de44d487350352 0x56e0ca815b1342 0x1dfc4d08aaf02fd) (w 0xf3c0ca815b134e 0x4a0a5c14b02b7 0xa8c005417f8722 0x15940194195841e)))) (q (q (q (w 0x382019c7290876 0x262a070c6f30df6 0x5340f141a98022 0x39c6a587f08387) (w 0x20c1f441e38e42 0x1784021420f8722 0xaae16982728547 0x29637280a50db9)) (q (w 0x1b94052846b0451 0x16ac306422985fa 0x178469d42c38432 0x169c52a42f98e4a) (w 0x1e241bb82908647 0x327c1484335975a 0x26745328caf101a 0x2eb419a89a70002))) (q (q (w 0xcfe009821f0ae2 0xcfc1b4c3591145 0x1fda19fc99106a6 0x15a419a439f98b6) (w 0x1c846a68b5e866b 0x1cd42538600876b 0xe445038a4716e2 0xda21dcc7f70e36)) (q (w 0xd4c0098991066a 0x2c541be433583ba 0xa821dfc2a913aa 0x3212150c0ff0286) (w 0x2ac3fb8a73031e 0x15a421e814d0aaa 0xa440878af2831f 0x84465782a1031e)))))))) (q (q (q (q (q (q (w 0x264400983691366 0xcd40ee833f06a6 0x28546228326831f 0x8b219ac391148e) (w 0x38d43fb418f831e 0x4c187814f045b 0xf7403c433f83ba 0x39203cc38f165a)) (q (w 0xdf2072c201032e 0x89437b89fb0366 0x2b641ed82fb058e 0x3940f6829307a2) (w 0x8920d9c079061e 0x1b611f89d100da 0x1cb40aa840b0695 0x65c4ce8001134e))) (q (q (w 0x6cc131806d0522 0x321a036c1c500f2 0x4a03cc0e50502 0x3960c78949060e) (w 0x11e00980471959 0x26cc02380e50521 0x1e2023c18f1292 0xcfc03680470722)) (q (w 0x63c4a489b30026 0xd9448940479322 0x252419f88a3008e 0xeec023c9b3031e) (w 0x1afc70187f680db 0x15a439689b31b2a 0x1e60a78177164e 0x53c03c87090459)))) (q (q (q (w 0x1b440481dd1366 0x26440c78949008e 0x1e7428a8862808f 0x8cc5e18291062e) (w 0x7740a7856906ee 0x25244c8835f1146 0x4a036c047031e 0x26cc023806d0772)) (q (w 0x23741cf89a6808f 0x11e00889b3008e 0x1b60ae81550521 0x63c4a48027008d) (w 0x1e60b582a4808f 0x396331843b19d9 0x8da0b5cb490025 0x15940aa8b830036))) (q (q (w 0x1a6401841558e5a 0xea404883af1956 0x15ac191403188fa 0xf841d98ca682ef) (w 0x329a0c7c2f7072a 0x44c5872d02ae 0x4396898a8367 0x2440d98a6d00f2)) (q (w 0x44c541b3831e 0x63c3e041dd829e 0x263402381dd0366 0x2184023418f804e) (w 0x1bd41ec8cd28367 0x9b403b83430e06 0x1de0fe87ed0f82 0x14340a7831f0305))))) (q (q (q (q (w 0x44438c81a90ac6 0x16740d4407780ee 0x1400481ab0102 0x11c0d9821b00ee) (w 0x2be203bc18f1312 0x14340a781c90d0a 0x264c0d487270ac6 0x1dc4c4898d0ef2)) (q (w 0x4a03bc027031e 0x71c009408193ae 0x224c1b2835f120a 0x71c1c880c88223) (w 0x11c03b81108193 0x44612282ce80ef 0x13b409a86630061 0x120c36140318766))) (q (q (w 0x2ccc237866300c6 0x8940e584f90dc2 0x30046ec81970a56 0x93c1d986970062) (w 0x32fc0dd822f126a 0x31041cc83e1197a 0x31f410780830192 0x1c6c0e38391190e)) (q (w 0x9c0238013061e 0x440ad403180ee 0x4d61dd803080c7 0x119c4a78a2b0449) (w 0x13e412d826500f6 0x19bc61d86f9014a 0x2446558697026a 0xea40238077004e)))) (q (q (q (w 0xebc57683af0762 0x2945368134814b 0x444d0418f808e 0x6a606f81a0832f) (w 0x75c02084f90165 0x1c1c16f86e3069a 0x170c357826b02c6 0x172020c6630e56)) (q (w 0x1fac09781510912 0x89c1148225003e 0x2d400b80690d1e 0x17dc0678041078a) (w 0x30ec022825d07a2 0xe1c17681350cde 0x9c0c7839715da 0x11c018831900ee))) (q (q (w 0x105c0064017814a 0x1061d782ae8063 0xcba022c3b30821 0xa42034c313020e) (w 0x4a03bc7ef029a 0x50c3f740a5876a 0x2c160407780ee 0x179457740b3801a)) (q (w 0x2c12c40b58d6e 0x2ca018c031019f 0x2ca083c5a50b6e 0x2ca097c5a30b62) (w 0xbd40a9413589d6 0x175c1ea81b504ae 0x274229818682a3 0x63e2eb81638dde)))))) (q (q (q (w 0x6ae0598ccf07dd 0x14da021c7250085 0x1cdc2d18719043a 0x6ee1c780128367) (w 0x33ba0e3c4810d25 0x1bcc3778c610bae 0x71e2d181c68397 0x17944ec84c715dd)) (q (w 0x5246be41d78e4a 0x7b6620801283bb 0x30e1f380c307c5 0x2b1a0fec4371b69) (w 0x35c43b6422789de 0x59c2b942298d66 0x1f420b3c7350eda 0x42c009422d8bce))) (q (q (w 0x12142f083848217 0x8ce1898012845f 0x66a122c6ef17f9 0x8e4009419b84ae) (w 0x93e19480128473 0x4a12cc32d0025 0xe0c009425b8656 0x9b61c6801284d7)) (q (w 0x4a089c1130025 0xc9c00942a5865e 0x47618c811c855f 0x4a07fc0ff0025) (w 0x46c009410f821e 0xb0638d80128237 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,712789),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,139649050722388),(8,87),(9,1474612),(11,1144020420506026056),(12,9076811512392852299977),(13,9076811514592278274198),(14,123709488111769),(15,6641530511650326749316),(17,127008962437301),(18,8892344072205713907872),(19,15101075639),(20,71939609662750368669941926),(21,8560302678328783478967),(22,1013428127551529120),(23,75868507909544269978370248),(24,4990076945549834728880645088960690),(25,71939646596775861007605961),(26,123157517500512),(27,139654084100151),(28,1843241),(32,1040437629077045423),(33,9408920467961177399511),(34,1148552058351575213),(35,131954348261448),(36,1031430430359216309),(39,557138912068617926376648736870),(40,8449514115399096279176),(42,1148524019999645844),(45,8265100717857529208985),(46,981902380739707084),(47,8302025742199201210521),(48,123157516910617),(49,1753281),(52,9002970478057132163219),(53,8486484173537817460935),(54,1080982120351064196),(56,950370032562618505),(58,123709756735703),(59,72544072572557683256926340),(60,609139345595410449758844018856),(63,16577822940),(64,1126032410477445172),(65,132504104640689),(66,139654084345910),(68,1112515014995386537),(69,139650191573017),(70,557140423225784329681402740870),(71,8302003224196970233988),(72,106115691372716),(76,123155503898648),(77,8302007728900203356305),(78,1103503968993730758),(79,8302003217603054682244),(80,68010121102126211715899585),(81,132505916580014),(82,65289927318511755197464628),(83,131954281480216),(84,1376296),(85,1130522268155822230),(86,8707854113470615699606),(87,123155503644727),(89,131956026753228),(90,1148553160413601999),(93,8892371098751414640836),(94,5801001903854798780334207657975817),(95,140202833830104),(96,8892393607403165769904),(97,132504104714400),(99,8892344063958369771673),(100,1085488469428854965),(101,74357830281905344559308966),(102,75566866822519560209031361),(103,981900731069595794),(104,1031445273900392617),(105,12215058497),(106,6715326495144419672197),(108,4564074535794162257495909880488082),(109,4990076945549871644891738849583251),(112,7785390790851347792020),(113,73752444949314405024342149),(114,72846304000439192561197189),(115,990910679572979859),(117,1144019320927789214),(118,8892344074404938064017),(119,139654084100120),(120,9408924967162288283820),(121,569512871483514114816647397512),(122,77077323008160960670671008),(124,1085493416425758873),(125,981897982156128310),(126,8265145769249046364316),(127,84122639949876),(129,116558433779767),(131,131956228079773),(132,122608365469839),(133,86321931657268),(134,116560447045685),(135,84122639835188),(136,846776247359053957),(137,117108257234996),(138,140200417616053),(139,140203236532431),(140,17047617728),(141,117107988668468),(142,5756068780064155664437),(144,12886376473),(145,13134568225872584286281),(146,77077322999153210921582678),(147,1071984270166769830),(148,106115691421855),(149,9076897086833690337458),(150,1085493419378811073),(151,131956228137166),(152,1031441426146336915),(153,68917073725761663851397320),(154,8855450585157538005193),(155,999917878962077875),(156,9003096581595477647519),(157,74357129233564148096352388),(158,9076770979995400216723),(159,105564391800856),(160,824242854582845526),(162,1143994578694602817),(163,864771401797632097),(165,1753174),(168,631421964071236520533273600159),(169,1076479072627450006),(170,8302003219252859297939),(171,1148553161084510397),(172,9076667379610174193814),(173,14362878038),(176,1031448572636602541),(177,631423778013390785985061249224),(178,132503634845841),(179,5172623588277066584016581264048284),(181,1085473625350602804),(184,123157516910645),(186,74357129229057803179794585),(187,1013427027905683604),(189,1031427681043259561),(191,12953559092),(192,1144045712428294335),(195,609140554521360683072675758280),(196,8449599694789079015577),(197,73753367367593330497716424),(199,631423778013390787634328690888),(200,990910679573102780),(201,9408816864826030891161),(202,74357239914028594649202823),(203,15034138720),(205,77077323008161510090875033),(206,864771401797632127),(210,864796144030818462),(211,1013428127148531847),(212,981871590655615127),(213,4868352777064750424823605132066951),(214,8892344075504718569632),(217,67103463635410835574677638),(218,140203706294487),(219,137455128584380),(221,106115556941876),(222,1148550411634352305),(223,137453718905006),(224,8191322753158112985223),(225,8523368657784918974599),(227,1099010265776349397),(228,69521167687169556727668870),(229,5172623589486066289704840833196233),(230,106115557081140),(231,1148550409084133429),(233,14363033684),(234,108210962383546307593183300),(235,1148536666665402575),(238,7969961819875954598036),(239,8302007728900270465183),(240,140203907653852),(241,544758907139085347818329653312),(242,8892393620597171101872),(243,1013428127954034847),(244,107601334443946799694241860),(246,1098981675117879348),(247,1013428126947205273),(248,123155503644725),(250,77078097766906256881344662),(252,9003024534998502449353),(254,65289927291497307480203399),(255,139648178307137),(256,118209782268051),(257,1148542163887775925),(258,1148552060498985117),(260,1008886589873487937),(261,869298094659117216),(263,132504104640672),(265,12886392857),(266,1085473625686122641),(267,8117540287063797563573),(270,340322912878049595222113151707324710297734),(275,1085491220154351821),(276,77078245480487479987011759),(277,631416523351501782113957593222),(278,9408947495605785428127),(279,77078097834465200302645448),(281,12013690932),(283,981902929958609095),(284,95119098552372),(289,995408780232728640),(290,1130533264211607716),(293,70126147164355531113824388),(294,132505916678317),(295,1098981675118133300),(297,8191322758109136871577),(299,1148536666665394383),(300,1098976176620339252),(301,1098981675118002228),(308,1013428127954018457),(309,106115557187636),(310,106115557072948),(311,4888650045273899197649841059971253),(312,140203102052543),(315,1085495067505320125),(316,1148553161084772559),(317,1612349146651205670),(319,9408965503407695257793),(322,140202833797310),(328,131951194325124),(331,140204243017918),(332,9372031484513433788581),(333,77078245471472032650027189),(336,7933005274737353629843),(337,9408947495057036632279),(338,9002857882567748780084),(339,8523409190731657134287),(340,12483674284),(341,1035932929870848134),(342,586846752337671729101654270020),(343,103365100077108),(344,7261637493191042687327402715832418),(345,12819341489),(346,9408947465916823994534),(349,9076667379610442629270),(351,72846562295392469364818062),(352,2007092),(353,8302034751048126046365),(356,1148552058351362201),(357,75566755925857045728084122),(358,8265109703064537825376),(368,139650191573045),(369,1085493417432547492),(371,8892402623947866505385),(373,621515421257923492424256774349),(375,609139345816838928788807352495),(380,1148538315999994006),(384,9076811516241478590662),(385,9076798001593164652694),(386,1148524019999506456),(388,131956831412326),(389,609132393755537921765214331030),(390,1040432131384615062),(397,1085495067303870609),(400,8523368657785120546951),(402,13134604254669603110948),(408,106115020095636),(410,77078024092529847996686484),(411,5172633493308612027640250415694012),(413,100065759117365),(414,1148524019664003225),(416,8302007727800288780421),(417,104465886920854),(419,9076694401208408023189),(435,132506520658097),(438,552150577366989016878408794132),(444,9039904516195934159002),(445,1148553159809392795),(448,968374537346662550),(453,12685000861),(457,1148541614467260563),(460,1085493417768132796),(461,120959232549012),(462,140203907539151),(465,9076798001594171441305),(466,8191327264458147291289),(467,72846488539946318780932272),(469,106115691282591),(477,1376309),(479,77076142290419659933319322),(481,1148543813490958529),(483,1085495068914892964),(486,123158187999273),(490,9408920467961378693326),(491,9002880407713986551985),(495,9408807857626910441625),(501,586853704731496090487578239174),(502,1144037465621373086),(504,32039670540121858879045636),(505,1031445275377049801),(506,108311694327940),(507,109411205955716),(508,116008275722372),(509,124804368744580),(511,140203236270269),(514,1148553161286074588),(515,1148553159809663189),(516,7047507509406495703176),(518,5172571587238781630184716607094918),(528,954875284611965060),(530,1026937276696404100),(531,1026937276964839556),(536,981897982156275784),(538,8302030248547540533312),(549,1035941177416278150),(559,66498779337646440900370566),(560,954875284611965093),(575,112709740839044),(577,113809252466820),(580,120406322233476),(582,990910129817165977),(588,1085491219549913241),(601,1148524019194241177),(622,8892393620597372477615),(643,1148550410560512159),(644,102762421323924269040902169),(652,1040455223679312073),(654,9408947495057036394670),(659,1531274456545656852),(666,990910679573102740),(682,999917878962077846),(685,1013428127551529110),(697,7084410015749225414812),(698,1148538315932745878),(711,123709488275589),(734,8302003224201131188381),(739,9408839382274412011678),(740,12544240880419607224340),(760,1616842849465696276),(768,619043772973150718087984021664),(773,9003096601389707108548),(782,15436906723),(786,1148555360309190844),(794,1062977070777794724),(802,6715317451105015078933),(804,1076488417469587590),(805,42374132432687430935744518901057437852),(810,8412688192242479177875),(825,99517480640660),(833,124809201172684),(837,16107962433),(848,1080994217999302828),(852,140201625657527),(865,1144045712428351662),(867,1148552060902015169),(921,12101519022649973981192),(936,15839494332),(940,1612345298226036774),(944,1026935627428962436),(945,7121258445354744332312),(947,999917878961954963),(954,8892393616748611764393),(962,131953610063925),(965,557138912105511412872049262616),(967,1031444175731146949),(972,1148550409889439901),(976,33853944744784538091667500),(984,2793757),(985,3547421),(987,609136323133350497794323972231),(988,3547423),(990,72845750530553640209686664),(995,1008926177124515936),(1005,123158187999285),(1009,3514697),(1010,1085495068646285488),(1012,74659582035878196790231193),(1016,864771401797632064),(1019,17047617633),(1020,9076811512392851906713),(1022,3514709),(1026,1148524020133961878),(1027,77078097879512192631947431),(1030,7969952817076222886035),(1035,1143994578694602878),(1044,3416421),(1046,3481957),(1049,3383655),(1054,1098981675453816980),(1057,963850593599782998),(1060,819735405523927094),(1066,684627416702812184),(1067,1008886589873487968),(1072,132504104657056),(1074,1085473625686147231),(1077,1148550409084117161),(1080,711654512695975969),(1096,9408902448062492024982),(1108,123709488275604),(1116,105565331324983),(1136,132506520617147),(1138,968374537145360519),(1141,8892344075504449691793),(1142,132504910045341),(1145,1013430876867518665),(1153,1376281),(1160,106115020226720),(1199,1148550411030290613),(1206,1040435979809603750),(1212,9224471047120552165580),(1217,1148518522240204950),(1228,15302557813),(1258,140200686117036),(1271,140203572035797),(1273,9408839395470833500310),(1276,8892344075504718635209),(1277,135802303979668),(1278,7969952822025367494789),(1281,1612349146651205702),(1286,869283249036984350),(1289,140202498031797),(1290,140202498072757),(1291,137455128584412),(1293,129757137592507),(1296,977365238222078024),(1303,3416405),(1304,240188780772708476631948460052),(1311,240188780514431535002392174612),(1314,9371923354684687646792),(1315,140204109037756),(1324,999917878961578119),(1326,132506520879292),(1327,15839232179),(1334,1085473625820594345),(1335,968384434159108228),(1336,140201759989950),(1337,137453719003317),(1353,574473094970082794893887996036),(1355,132505916776636),(1357,2924885),(1367,7895931627206777421888),(1368,8892375584755768656008),(1370,725165861937872960),(1374,1130525566757953671),(1376,1085498367651127504),(1379,1013431976446263501),(1381,9408852906269245431961),(1386,15839494323),(1396,106114684526745),(1398,12953559214),(1399,140204243271902),(1400,126037453485803870320500804),(1402,12685058222),(1416,8412616123095850721344),(1421,74357940935341591244529842),(1424,77078097798421557863170206),(1425,1026937276696404133),(1426,1098981675453816996),(1434,3481929),(1439,140204243271870),(1440,7969952822025031950489),(1445,8523260544995784310824),(1448,549710667369995835210221011076),(1453,8117540287063193264261),(1456,75566940623001156840734867),(1458,1085498367650930864),(1459,1026918033095172228),(1462,995401077208121372),(1466,1126034059879096485),(1468,4665518777507808689520197888180360),(1472,9076811514592278274246),(1473,972895730301067411),(1474,103366240837765),(1492,9371972920119111884869),(1497,1013428677173125280),(1501,8892344072205848141984),(1508,102765631458230504574828612),(1510,140202632290487),(1513,124807187701924),(1514,13758931132),(1516,1148524020133937318),(1518,9076811516241478590614),(1519,131951596920856),(1528,968391031027835033),(1530,8302021240249378193558),(1532,9408852906269715513494),(1536,73753182868618049020723356),(1539,1031423832416747653),(1544,1107986125795221654),(1547,1130504123932049558),(1549,123709488275652),(1551,824258248953725061),(1553,8892344075504718643407),(1556,5071206588196382832071328220750034),(1560,9408947497256797872318),(1566,12544240884268099248148),(1572,9076766473646993752159),(1576,140202632470718),(1579,1080994217999442092),(1581,140202162528415),(1586,981897982156210240),(1587,1144034165945630846),(1590,981897982155882520),(1591,1148552061572841645),(1598,106115154485396),(1599,7932964712097090289694),(1600,9408924972660920287408),(1601,13134604257418516668484),(1603,106115154485412),(1612,108312969494662),(1613,12101501001654058819601),(1616,139653279383652),(1617,968378385771700374),(1620,139652204601428),(1621,132504104681649),(1623,7859218305040390627481),(1624,140203907260589),(1625,1148552060230803644),(1626,1013416031178530976),(1630,869298094457880751),(1632,7969961829224622252167),(1635,70126220906306276918108296),(1636,604183655912936430039030988932),(1648,1148550409084199093),(1649,66800973678358627643179140),(1656,132505916580013),(1657,65289669010057028514799751),(1659,140203705950380),(1660,9408965512754818957487),(1661,140203907522765),(1664,1067478469435760772),(1675,131956428759136),(1682,9076770979996407218326),(1684,1148553161084510389),(1687,129757473317052),(1693,9076798003793396162710),(1694,8892344075504382976160),(1695,8892344075504718618825),(1698,8892393620598513279152),(1701,9003002018649834406021),(1702,9002898420463094104198),(1703,8043649699386536173714),(1709,140203907653820),(1710,968373436022988947),(1714,1031427680908943508),(1715,1148555360108077278),(1717,8302034750497363517593),(1719,1040432131183288470),(1722,69218973103236599478550661),(1728,9408866420359413891126),(1733,1126034063100485805),(1739,8191327264457945718919),(1740,5152341173534742346508954449985686),(1742,9076798002144061571207),(1743,1080994217999245484),(1744,9371914347487110922366),(1748,1085497815747567748),(1749,1049465172316979241),(1751,118211795853513),(1753,9371954918371362455710),(1768,140203572076757),(1770,9408852905718818726041),(1771,1148555358832697527),(1773,140203907670206),(1781,8892344070555641061533),(1790,864795044384989340),(1794,140203706032311),(1795,990909029500002437),(1803,9076766458802244731033),(1806,954875284611965077),(1809,9076901588234025877654),(1812,1843368),(1813,7859209275848755560580),(1817,968378385771577497),(1819,135802303979684),(1820,1035941177416278183),(1821,851280389426561052),(1824,140200551833772),(1829,9371815265544851341364),(1833,9003096605238333579460),(1857,105563317338165),(1862,140200685936800),(1869,1148524020469407904),(1874,1148550411030290604),(1876,12215058485),(1883,105565330604085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1955338 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a163c7210025 0x8fc00942cf8e3e 0xb7e1878012847f 0x4a17ac3110025) (w 0x90400942fb8712 0x91e12380128483 0x942124c2490025 0x2c9400942518632)) (q (w 0xc3e4028012860f 0x4a188cb850025 0x2fc400943139682 0xc7e5e48012862f) (w 0x4a191caf50025 0x30440094115822a 0xca66038012864f 0x4a195cbd30025))) (q (q (w 0xcc4009432d983e 0xcc65788012865f 0x4a19fcca30025 0x321c009434b98fa) (w 0xda64af8012869b 0x4a1bbccb10025 0x284c009437d8a0e 0xe1641e80128707)) (q (w 0x4a1c3c6550025 0x27f40094389901a 0xe3e50a8012871b 0x4a1c8cd290025) (w 0x3594009439f99c2 0xec66a680128753 0x4a1daca730025 0x357400943b987ae)))) (q (q (q (w 0x9a613480128783 0x4a1e2c48d0025 0x117c00943cb99e2 0x16e02d801287a3) (w 0x4a1e9ccaf0025 0x38dc0094305860a 0xf9e18c8dfc87af 0x4a1f7c7630025)) (q (w 0x24440094401982e 0x10462e380128817 0x4a028c0510025 0x5ec009430d861a) (w 0x105e65a801282f7 0x4a1cdc39b0025 0x154009441993f6 0x106e435801280ab))) (q (q (w 0x4a0c9c1930025 0xc6412540f981f2 0x107e18c864a8497 0x4a044c0890025) (w 0xc6409040d181a2 0x108e18c85728243 0x4a215c6730025 0x4e4009442d8fd2)) (q (w 0x28e05180128273 0x4a079c0f30025 0xc6400f41bf837e 0x39e0738012803f) (w 0x4a10bc2170025 0x80c009429b8536 0x12602480128407 0x4a0b0c1610025))))) (q (q (q (q (w 0x9bc00940238046 0xe061c0801284df 0x4a1a3c3470025 0x78c009420f841e) (w 0x386070801283c7 0x4a034c0690025 0x20c00941118222 0x32606480128107)) (q (w 0x4a150c2a10025 0xc640b34013866a 0x38a41a9841682cf 0x48c54d85088633) (w 0x1d343a786890b2a 0x194c5b28682866b 0x291c20f8322885f 0x11bc21386290786))) (q (q (w 0x10340018a590356 0x11f40a880750bae 0x8141ea84c709c2 0xb6c39285650396) (w 0x1c2a0a8c285036a 0x4d20d5c73d05ea 0x1594663413589c2 0x68e2c481a28397)) (q (w 0x34f409a85190085 0x552021c5d70c22 0x88c30641559b5e 0x1c2e7860909ee) (w 0x15940f383411c0e 0x9c286872d0032 0x1434660808f1b5e 0x2ca047c1550aca)))) (q (q (q (w 0x2e02027c04f0d8a 0x14342b281950366 0x34fc18441558b9e 0x173c0aa87251386) (w 0x36bc479804f0a32 0x10f46798d24809f 0x6ce7038e2a82ab 0x79e703810108fd)) (q (w 0x79c10b808f1d51 0x14340fc86ed02aa 0x5dc2b284eb081e 0x352c1bc800682ab) (w 0x645ee801f03a2 0x5de0aa850d0aca 0x156c2aa821d0019 0x1bdc6a5801f023a))) (q (q (w 0x55428685650dda 0x4760bb860c803f 0xc2a0bbcd3f0521 0x15940ca815f0036) (w 0x156c5fa800a8037 0x1d4a0f3c43d0aca 0x67c14f836f1b3e 0x164c47980b2833f)) (q (w 0x79c2a88d3f033e 0x1bdc6a5853307ea 0x14342b2801b0dda 0x67e0aa808f07e6) (w 0x342e7801f1a75 0x2407380d70ab6 0x5da00fc1550aca 0x14342b286ed1a96)))))) (q (q (q (q (q (w 0x7c0cf85d9034e 0x14340d383d082ef 0x5dc08e85d90602 0x159400f819f0bb2) (w 0x31c0b78b78803f 0x6cc14883f51a4a 0xfcc2868565032a 0x40470381550c7a)) (q (w 0x5340f3404f809e 0x13c376853307ea 0x14342b28e070202 0xb0c08c404f82aa) (w 0x1c940aa81e70aa2 0x34fc2b2804f003e 0x31e0aa81e70aa2 0xa4440b8deb0339))) (q (q (w 0x15945ad8725018e 0x31e027801f020a 0x6c14884f50b79 0x2d6c08280c7032a) (w 0x14342b2804f003e 0xfd200dc155011e 0x1bb40ca8535082a 0x554286801b0a6e)) (q (w 0x37c2c9401f8aca 0x7c00685cf1a76 0x14dc37686ef0032 0x14342b281550036) (w 0x7e17e87748037 0x6a023c04712c1 0x16b411b401b8b52 0x145406c404f8b42)))) (q (q (q (w 0x159400e82a70ab6 0x1cec2f0876a811f 0x387415240c78e4a 0xe6417184a10e06) (w 0xb3c0bf8a5d036e 0x163c6d48c1a81b3 0x24ca06fc01b1a5e 0x4840f183211172)) (q (w 0x5a42e78c650b4e 0x416286855f054e 0x4762d3859f18c9 0x367408e812103c5) (w 0x14342af82a7020a 0x173c21a41058e52 0xba4051411d8baa 0x1994090811d0fca))) (q (q (w 0x4642ea85cf18ca 0x96208ece290bae 0x382090c09d026e 0x149a070c3a5029e) (w 0xc3a0aac82f0ffa 0x4a443241418282 0x20b419240c38186 0x2cfc15986dc8253)) (q (w 0x5de119825a82df 0x52a03cca6d00f1 0x67e286819d8022 0x6742b781fd025d) (w 0x15bc07181310522 0x104c0cf81890e3a 0x11b403383f6833b 0x168c005406788ee))))) (q (q (q (q (w 0x19c271849d034f 0x624098871d01c6 0x15bc0ce8669033e 0x1ec12540678826) (w 0x19c1fb83fb08e6 0xc4c071819d0cd2 0x1c74098856f033e 0xd9444540678826)) (q (w 0x29b2071c0a906ae 0x1de44a5413193aa 0x4fe481813e8313 0x61a0cec4dd0645) (w 0x4d430441878dda 0x67e2b383a4826b 0x154c30482eb00d5 0x16b4018406b8e02))) (q (q (w 0x101430e81ab1636 0xb0420886ab1642 0x9e40da836906fa 0x4d2018c5d70e4a) (w 0x2fe2b285d7017e 0x1a7412382450e99 0xf940bf83ab0582 0x2a5a09ac17f06ce)) (q (w 0x1adc05941b38b5a 0x2fc0da81510b5a 0x40ad41e38036 0x15c410f80f482b7) (w 0x2abc09240f5912a 0x56c07a8011112e 0x31b207ac3cf0bea 0x78c27a839d158e)))) (q (q (q (w 0x742b285d700ea 0x71c63340f581ea 0x1c64033805f0932 0x2ecc000899f0b52) (w 0x291400e821f1352 0xccc1ac80f5114a 0x1e2a000c4510bea 0x17e2b28075005a)) (q (w 0x3d602387770001 0x18c00e8bdf0001 0xb9c0c083ea824b 0x5fc536866f003e) (w 0x13d475480e30106 0x17f42a9401f825a 0x1d343a886f70e02 0x18f400f812481c7))) (q (q (w 0x159400d87570666 0x4960008063003a 0x1a546a283dd17a9 0x3bc05dc6630176) (w 0x49444e808f18da 0x159403a805f041a 0x1d5c1998063003a 0x1a5407a405f8002)) (q (w 0x282047c451079e 0xf82050c56500ea 0x19bc14486a101d6 0x109c004846f00fa) (w 0x1d240ef809b013e 0x138421b83eb11e6 0x3ae00d85650142 0x22206ac00501a9))))))) (q (q (q (q (q (q (w 0x18a423a408986a2 0x64044807d08de 0x27c07580090a2a 0x156c04d81df01aa) (w 0x23c050843709c2 0x5a400087570666 0x11a00cc56500be 0x38c3a280cd0eee)) (q (w 0x175401688f3013a 0x11441e7843709c2 0x600c85650002 0x16b43a8835102fd) (w 0x17c00c80010142 0x2754628400180c6 0x44c0e940198bae 0x7410f815b065e))) (q (q (w 0x1f6081805f86a6 0x36409a82490841 0x39c0ca83f48113 0x306c2c7855f17aa) (w 0xed437b870100c6 0xd4c0bf807d0b52 0x1754153806a80fb 0xda035c7010dee)) (q (w 0xde1a9838f00be 0xfdc09d808d0155 0x1a540ca8007001a 0x1bdc380806b006e) (w 0x419983b50ea2 0x1d41a9805f02fe 0xdc2fe8318806f 0x340af8b5080d7)))) (q (q (q (w 0x96a046c00b000e 0x8cc047c2c102fe 0x100c0aa8c828137 0xd64449889b113a) (w 0x6dc3a686890e1e 0x3a406b85570dee 0x5fc28a82a70136 0x165403e83530582)) (q (w 0xdc2d6806b011a 0xccc000805f00ea 0x110c09b825a813f 0x5fc04f811f0906) (w 0x1f428d83530582 0x16b4035808d0b5e 0x402f8075006e 0x8fc157409f8666))) (q (q (w 0xc4415580f2819b 0x1a3c33a8a6d047e 0x110404186e30dc2 0xc06a855502a6) (w 0x1ac04684e5013e 0x17c0bf80010666 0xdc2d6807506a6 0x83420b8e28806f)) (q (w 0x3ba01bc353006e 0xd4c01b8359060a 0x13541f8403780be 0x172402980570926) (w 0x1ff439984550a4e 0x100c313882f0fc6 0x224c44f886f1136 0x157421483590e1e))))) (q (q (q (q (w 0x93c08f823101ae 0x1c04381868903da 0x1d4406880e90dee 0x18142ff839b076a) (w 0x5fc20b82190442 0x1f41a9851b0582 0x601b800100be 0x38a201bc69b0165)) (q (w 0x603e815b0002 0x100c19881e9063d 0xba029c829145e 0x16a40c8874f17aa) (w 0x1adc28e402f8e32 0x33dc3938e410d76 0x100c09487fa80af 0x1d3a02fc713187a))) (q (q (w 0x2d82035c74d18ae 0x187411c88550802 0xc8c0bd830703da 0xb7c4728d6f0582) (w 0x4fc1ad872d064e 0x225a03ec88d01a6 0xd1203ec07d0022 0x9c04c408d8812)) (q (w 0xca04cc3b3114a 0x41c07e40338cc6 0x1fdc13f86c70786 0x27e38b89b312c2) (w 0x34623e84850b71 0xfd4166843d1a49 0x10b41c4838d0036 0x158c18b83d300ce)))) (q (q (q (w 0x5fc1d840678a1a 0x44c1638cc90006 0x19c18b850d0ac6 0x68c1e040678296) (w 0xec41fa81bb04d6 0x77418b83c5058e 0x1062069c1130ac6 0x60c01f8d2502fe)) (q (w 0x3562b18113029a 0x354069841d00cd 0x2a2033c14b062e 0xe4400940d386ae) (w 0xa5405440138582 0xfbc06680d281af 0x336087816902fe 0x215c04dc0ff0135))) (q (q (w 0x336066814b003a 0x29740db8db31579 0x1d7419c80bc81b3 0x190c05ec45708aa) (w 0x1ed43ef88350c7e 0x26ac02986170806 0x1c3c214844301b2 0x3f41da40d98eae)) (q (w 0x2ae2aa80ab07da 0x24fc22380d91359 0xe84055804b0702 0x7ac4cb808307c2) (w 0x263468b817f0eae 0x36421e80aa81b3 0xf3c55a814d0eae 0x86c43e8a0d040e)))))) (q (q (q (q (q (w 0x5fc659838e81b3 0x179437980cf01c7 0xbe439285550ab2 0x240a680d9136a) (w 0xb2c17a8caa819f 0x39e1f08735066e 0xa2a071c2c101c5 0xf6c1ab80a90472)) (q (w 0x12c0bf80e713aa 0x33c2218447007e 0x1c9417c893f1a9e 0x2406c89b50282) (w 0x52c066814d0006 0x2f450140cf80ce 0x1ee441987e30eb2 0x26d44188827105e))) (q (q (w 0x26ac4ea8403064a 0xd5c05483a90472 0x2f611883a10e1e 0x1c240688db302e9) (w 0x8e44ea808f0736 0x106410383cf156a 0x10a406983d9055e 0x28340f58997017a)) (q (w 0xf64157821b10fa 0x2dc38287b6817b 0x13408482d902ea 0x34a026c447029a) (w 0x2f44d6804d04ce 0xf6420c821b040e 0x334033816907de 0x5f40bc8a210296)))) (q (q (q (w 0xb94215404d819e 0x5fc1ab80a907c2 0x1340a6833f127e 0x52c06680cf02f2) (w 0x19e0bf83e2809b 0x3a6c4d987771369 0x2de06983e905fa 0xfa205ec2410151)) (q (w 0x124472834d16ce 0xc05b893f05be 0x52c066804d00ce 0x194714404982fe) (w 0x87c2b3814d030a 0x1260a580cd0092 0x13607f823304b1 0x11ba033c26d0221))) (q (q (w 0x50c2b481211932 0x5e405540b7829a 0x5fc1c28347029e 0xee41f4872d0582) (w 0x17d40a5814f067e 0x12428d817f0582 0x3341ab8188819b 0x1fda066c0490152)) (q (w 0x12406682070186 0x42c108832e8187 0x35405240c38186 0x122052c1130ac6) (w 0x52c0bf80a51952 0x5e403b40c38186 0x2754009860100ce 0x3f41518c5104fe))))) (q (q (q (q (w 0x38c16480d10166 0x1c941c8838f0e6a 0xb040bf80a50186 0x4e02485f50296) (w 0x34405980fd1a75 0xe3c07182c902da 0xb0402a8e8d0326 0x1562fa872500b6)) (q (w 0x14411f8a6f1525 0x15a403d866f1562 0x106c02a40518542 0x15602480130296) (w 0x5e404784190605 0x11542dd84290156 0x136c3ef881b0bf2 0x36845d4887f00a6))) (q (q (w 0x1de4650899f1326 0xbf4574817f00a2 0x3e44cc82c10272 0x86c0f585f500b6) (w 0x3662028c23f041e 0x5b437b87010e6e 0x19e1cd83b502f2 0xb4c38182f50101)) (q (w 0x1654028828b049e 0x4e410783e100ce 0x17d40a582c102fe 0x4c17e80550092) (w 0x26c1fb80aa80a3 0x844103817302fa 0x1bc03285f500b6 0x4c024814b041e)))) (q (q (q (w 0x1543fb805100aa 0x3fc0bb40138092 0x1460a783268093 0x2a2009c0110025) (w 0x30a43a5405580ca 0x1961a9801280b7 0x1ef2033c5b1034d 0x23e14883f507ee)) (q (w 0x73204dc49d0dc1 0x1c0c1dd83e10082 0x6f4391876d006a 0xd4c00980ae806b) (w 0x1f1a020c3b3127e 0x6f45b28c8114e2 0x1c8c020876d0e76 0x10401a40a58d56))) (q (q (w 0xd605286650d56 0xb12020c49d0db5 0x159c0cd40a585ee 0x2be34b8d8a8157) (w 0x24416581d10351 0x21843a086970576 0xc8c12e808c8187 0xb0419681ed002a)) (q (w 0xc1a00ac23f05be 0x390408a8a47057a 0xc32046c2c1050a 0xd94054801500da) (w 0x1cd431240158e5a 0x1ec2b4808e80db 0xc60188144811f 0xeec00980cd8fe2)))))))) (q (q (q (q (q (q (q (w 0x4c3f882090522 0x1c5c30540cf8776 0x9c000884881a7 0x3543bc885681ab) (w 0x210c3928c3081b3 0x1cd405789d50022 0x205a057c2910e32 0x822057c0af01b2)) (q (w 0x2bc3f883f51836 0x2bc0088842815f 0x17404780ce815f 0x120c23f8489015e) (w 0xa441fd83f501a6 0x33e33780a8811f 0x10c4047835f10a9 0x23e241847f0912))) (q (q (w 0x316c2ac81cf02bd 0x1de43f888170e4a 0xfe41fb82910f06 0x120c23f848900ba) (w 0x114405781690af2 0x7d2047c5f5011e 0x93206cc7250292 0xeec25981310b72)) (q (w 0x1fc440b872502ae 0x23c63687830ef2 0x2bc02e82910bea 0x23e241847f0912) (w 0x215c06a835b0fe1 0x4c182408f811e 0x1a6163806881cf 0x2d2074c7250545)))) (q (q (q (w 0x1c9411740b58e46 0x10e2b2804281d7 0x62a077c3b719f1 0x1cd413f40f38e2e) (w 0x3e6392822c81eb 0x36a070c01301c1 0x1bb40b140db81ba 0x3fe392818e81bb)) (q (w 0x16a081c7490339 0xbc4054405b8e32 0x42617980a8820f 0x2a2085c23b0151) (w 0xbf405441118472 0x45633580a88227 0x2a2090c6650151 0x9f4054412585fe))) (q (q (w 0x4b617480a88253 0x2a2098c2830151 0x1bc054407b80f6 0x4d611f80a880df) (w 0x2a209cc25d0151 0x984054413f84be 0x52613280a88283 0x2a20a6c23d0151)) (q (w 0xa1c054407380e6 0x56e14080a882ab 0x2a20b1c2630151 0xa2c0544169851a) (w 0x5e614980a882ef 0x942054c28f0151 0x1c4c029417b84ea 0x174018829080a7))))) (q (q (q (q (w 0x2bc23f84830912 0xc604780130fe2 0x1fc401887830f8d 0x120c244808f0026) (w 0x3bc0a3403188fe 0x1c9439a81ab0102 0xa441fd8779102e 0x1741fc808f0582)) (q (w 0x11fc05784830912 0x215c00080cc828f 0x1740478291028e 0x2bc23f84830912) (w 0x21241018144819b 0x23c1fc83fb019a 0x5ac67180c8828b 0x21240a287f10696))) (q (q (w 0x2bc1488031019a 0x76c0444031811e 0x156409d8cbd02be 0x6dc2bc82a90dee) (w 0x4c06a836711c2 0x1741fc83f702fe 0x11fc05784830912 0xfec1fa80d302c2)) (q (w 0x1fc202ec291011e 0x18c408a805d06c2 0xfec1fa82910d1e 0xc6018808f0582) (w 0x17649981630fe1 0xc203cc3b300f1 0x72a044c06f0402 0x1cb470b408f89ea)))) (q (q (q (w 0x42409682a8815f 0x1ec0678474819b 0x3560a48bd881a7 0x256a09dc2d50cb5) (w 0x12743a84105820a 0x51e0878328828b 0xaba0afc4c51c71 0x3492087c10f026a)) (q (w 0x2220b0c03b007e 0x4e4154416b8292 0x260c72083150686 0xd4c00989568303) (w 0x4840bc418386aa 0xd7400941798292 0x6260c1893e830b 0x1bc0aa804d0061))) (q (q (w 0x1c9c15a404d80aa 0x1b6c0b7814482ab 0x1aac2f087c70d2a 0x2d439a87231ace) (w 0x1bd41ae80d4828b 0x17843e380e300da 0x65c1ff80b5179a 0x39a0b8c17101ab)) (q (w 0x35449f817106b2 0x1a2c4ab8777136a 0x1aa403040d59366 0x18607380e30f8e) (w 0x3540cb80e906a6 0x255c4d98777136a 0x201c71941718d16 0x5c449f83b31c0a)))))) (q (q (q (q (q (w 0x65c392868b12ae 0x3544d98777136a 0x354074806103e2 0x1ddc4ab89b5032e) (w 0x302030c9b30d16 0xd9408840c1897a 0xd3404183e10122 0xd6449f835f02fe)) (q (w 0x56c14c40d580c2 0x297c1a4814902b7 0x44c1f080910d2e 0x53c396801306ba) (w 0x112c7114171832e 0x7240688c0101fa 0x12a41a481630292 0x93434b80a514be))) (q (q (w 0x1cb408983e10122 0x5c41ae80d1829e 0x11441e78ab50026 0x21840cb86c5002e) (w 0x58e0898ae88293 0x1843ab81490311 0x6220a4c0d51132 0x26d401a872500f2)) (q (w 0x22640cb80610292 0x1c940ab403581aa 0x38cc1ae81388293 0x4c0c1893f075e) (w 0x226401a819715da 0x100c2f8403581aa 0xc8c24e822881ab 0x1cd434a806d0e96)))) (q (q (q (w 0x4840a241578582 0xdac6ad861c828b 0xda42088b210e16 0x1f1c28985e118a2) (w 0x1f6c1be82c102ae 0xe7439283cd028a 0x1dec4da81970e6a 0xd6030803512ae)) (q (w 0xc8c63286b3018d 0x5241ce872502ae 0x51612a80ae80c3 0x20cc1a986411266) (w 0xd7c293888d0fea 0x18d4383861507fa 0xd740b8c1150c66 0x108c4ad80f70572))) (q (q (w 0x31446b386a312a6 0x1cd42f080c70b46 0x22c42ca87170d1e 0x5241ce81e10486) (w 0x24ca0c1cd5b00c2 0x4a4066835302aa 0x4540b886e5029a 0x3dc4ad86a306ba)) (q (w 0x12744a98e5302ce 0x60c6328cfb0942 0x165438b868f0e4a 0xe740f082431162) (w 0x4a66ad80610292 0x128463285a3084d 0x15e40a18574829b 0xa6a075c0eb0896))))) (q (q (q (q (w 0x1cd41af82130582 0x50c4f941558a2a 0x3ac0aa888d0ad2 0x18f428a85e10b46) (w 0x112c03d847682cf 0xdb42ae407b827a 0x25442258b1109b6 0x14540a1807b0ad2)) (q (w 0x3e443c88711d06 0x1c943728109024a 0x254c45880f70c7a 0x6340f981ae80f7) (w 0xd4c3d0831d18fe 0x2cd441681d50c42 0x1fec11a87b31066 0x30f402f87ff0fea))) (q (q (w 0x1ec06789511622 0x55c24e895301ee 0x31942478cfb0d2a 0x18f430b861d02ce) (w 0x2564386894d0e4a 0x90c45885950252 0x1a540204125873a 0x1aac09080c718ca)) (q (w 0xe740a6812512b6 0x1d42020c0310252 0x31c632869502de 0xe7439286ab0242) (w 0xd4c1588932824b 0x223441981430ad2 0x1094293835f0fea 0xc403d827707fa)))) (q (q (q (w 0x166407b89590c2e 0x312203dc9531162 0x7ec4468a310286 0x112c588887906be) (w 0x1ec26984ed09e6 0xe2c45880f70b32 0xe740b786a30d66 0x1a544ad80310a2a)) (q (w 0x33ec4a9872502ae 0x6c43d88c3c80f7 0x21c07b859903e6 0x1b4c1c584ad1162) (w 0x33ec4a986950d66 0x3dc51f408786fe 0x22441a98e3a827b 0x21e40fb813d1162))) (q (q (w 0xacc37084d309e6 0x15742dd8087167e 0x223406c81431196 0x112c2128b1106be) (w 0x1d4403d80cf12a2 0x33ec34a815712a6 0xc428a839d0e4a 0x223203dc959024a)) (q (w 0x6640aa83c904a6 0x164c35980eb06f6 0x17840638c51080e 0x49430e807b18ca) (w 0xe7439287350082 0x10609480310a2a 0x18740b3835d0145 0x31c6b386b312b6))))))) (q (q (q (q (q (q (w 0x4a41ce87350bc2 0x31941ae815680f7 0xe74392804100f6 0x5d475440418062) (w 0xf8403c83e90ed2 0x15e203dc6ab0e4a 0xfa43b480dd02ea 0x1924043c72507c2)) (q (w 0x1b8437286ab019e 0xd7407140d98226 0x1b43a8849d01b2 0xc428a8cfb0d2a) (w 0x15d206ec0410292 0x82a092c2f908c6 0x2940928143044a 0x33c37284f9012e))) (q (q (w 0x16942d180eb06ba 0xeb412682f70d2e 0x31446b380f1073e 0x52406e800d0bc2) (w 0x1cd4018804118b6 0x127406c4041873a 0x52452387510de6 0x2a204bc69519f6)) (q (w 0x33c07881130216 0xd7404b407380e6 0x8ac1d18086812f 0x144c392844b0aea) (w 0x1ca043c0c70bc2 0xbdc637808706ba 0x25c00385e101e2 0x24cc077814904e6)))) (q (q (q (w 0xe74392873506a6 0x440a58041000a 0xd43bc87830efe 0x53c2258574800b) (w 0x3a0c2f0851304a6 0xe7439a85e11bae 0x254406a827a80e7 0x35c0bb80cf04aa)) (q (w 0x4241af888d00de 0x2bbc75286a30216 0x22c41ae859901ee 0x21e67d89530f32) (w 0x134c26d80c510f1 0x33c4a88b111462 0x42c08480b901ae 0x1bc0c0829d0126))) (q (q (w 0x21c2dd8e83029e 0x3dc2cc835d03e6 0x31fc4a988b1038a 0xccc392895912b6) (w 0x1cc003879919f6 0x52403c4073873a 0x4a4392800500e6 0x1dfc008814b0082)) (q (w 0x1601a87790f06 0x178409580f10821 0xb041bb8157000e 0x1c9430e800506fa) (w 0x52c0208129073a 0x1de43c1877f0022 0x3342174005806a 0xef41ae81211696))))) (q (q (q (q (w 0x55c6ed86ab0666 0x1aac063839d1d6e 0x1d42039c72502ae 0x1cc0a481bd0136) (w 0x31c00380738d2a 0x1de402080050d56 0x440a5839d0efe 0x2a002c0350f06)) (q (w 0xe7435580c700e6 0x191402f89388083 0x3602039c3531286 0x434039c07306a6) (w 0x1e406782cb0ed2 0x8c40bd86e10dca 0x12a41df80a505ee 0x297c0d08595093a))) (q (q (w 0x1a540ab88ed0ea2 0x316c094848119f6 0x524392873501de 0x1cc118817680f3) (w 0x1ec537804b007e 0x52402080030012 0x31c39a8dd70a26 0x165417b8c51073e)) (q (w 0x1784078824d0b4a 0xe7c39a8dd7021a 0x3c412685a318a2 0x31441cf835d0bc2) (w 0xe7403c800b0bc2 0x1402080030012 0x1e0c008814b0252 0x5741a4403f806a)))) (q (q (q (w 0x24392893300ba 0xd7456a83530006 0x2c841ba85928097 0x144c2f08c511d4a) (w 0x1a5c34a80f90016 0xe7439287350096 0x3a941b98b208097 0x2c07e812b18a2)) (q (w 0x1a5c34a874701f2 0x5da039c39d0e4a 0x1540848a5f0572 0xd7c03e81810692) (w 0xd4c499805d02ba 0x146c025824300e6 0x187400180090e4a 0xe74094804106ba))) (q (q (w 0x10142f0800a8007 0x1c9438c8cfb00ce 0x90c0394009873a 0xb040308383148e) (w 0xfc00489530006 0x4a400280410c3a 0x1e0c008814b073a 0x44406b4003806a)) (q (w 0x1609f803d0552 0x3ca004c111049d 0x1a3c1d38a5d0732 0xfe1708012807b) (w 0xfc0bc805502d5 0x57c3b3403f8226 0x5f404480311706 0x342020c05500de)))))) (q (q (q (q (q (w 0x4e4576815902b6 0x12e396814f02c6 0x1bd404883d916e9 0xd2471981770e06) (w 0x1cb422880410096 0x44c00b8861029e 0xfe009803f05c2 0x18c01f818512c5)) (q (w 0x1e0c3bf800312c6 0xf201fc0350ef2 0x229201ec3670cba 0x1de4001803f06ca) (w 0x5840bb4041806a 0x1d3c040813f0a56 0x46c38182f50062 0x1a41eb82af049e))) (q (q (w 0xd7c089871902fe 0x18c007899f0082 0xfc452878312c6 0x3e01a87790006) (w 0x12e09081410195 0x22a02ac0cf03c9 0xaa41af817f197a 0x17608988a50e72)) (q (w 0xd7c160817f0e99 0xfc452805d00c3 0xc3c189630d2a 0x1b0a02ec0350ef2) (w 0x127437286e10242 0x44c02e829d049a 0xd43bc878312c6 0xd94001869508fa)))) (q (q (q (w 0x1de4001803f114a 0x1cdc030405d806a 0x1b7437284c118ce 0x44c452868f022a) (w 0x8406d811e80c3 0xb7c183872d0186 0x252c7258c010192 0x326c43f8359042a)) (q (w 0x14c20185790fbe 0xb0428d88a508a2 0x5c045402182fe 0x18741af8021002f) (w 0x18c3bf80611942 0x174007803f114a 0x1e0c00189630082 0x2292010c0350ef2))) (q (q (w 0x2444a54017802e 0x85460083590d2e 0x14c3ef8c9b10fe 0x5fc1f080170806) (w 0x146c08988a50582 0x8401e8ca106be 0x3c28d805d0082 0xc4b1803f114a)) (q (w 0xd43bf87830ef2 0x1c5c036809e8007 0x3e4b083ff0e6a 0x27541b287090011) (w 0xb04392829703ae 0xd644a4400982fe 0x2405980e9002a 0x228c2bc835f01c6))))) (q (q (q (q (w 0x2734031804708a2 0x1dfc3c189610ef2 0x2628d8003006a 0x4c2f08bcd0f09) (w 0x1941ef8948802b 0x5a200bc06d0dea 0xb5c168805f0462 0x2cfc1ae859901ee)) (q (w 0xedc4e086711182 0x5c57683ff072e 0x11444dc80150166 0x1e1200ac0130e4a) (w 0x2cfc28e82d71c66 0x11c00a8271001e 0x1de44e680630e4a 0x258400480130a36))) (q (q (w 0xd43bf87830006 0x5d43798978801f 0x131c19e83e90b72 0x25241a78395020e) (w 0xf0c35489d515de 0x11f424282970bca 0x146c0048013001e 0x258403187250e6a)) (q (w 0x1de400189cd0f06 0x27ba004c0350efe 0x3d409785e1006e 0x152c02d400f8786) (w 0x2f340228181025e 0x143438c87350d52 0xd4c073400f801e 0xd741c7401386b2)))) (q (q (q (w 0x2524354800f025e 0x18c004899d0026 0x1dfc00189cd12c2 0xe01a87790f06) (w 0xd541ad808d1291 0x440a5877b139a 0x1aa004c7810006 0x3e1e481a506d6)) (q (w 0x7040388d750061 0x3401840138a2a 0x16b42d080070016 0x1acc1ad80a28017) (w 0xc1ce800b036a 0x3600480110296 0x18c41e387e508c1 0x285c1b886ff019a))) (q (q (w 0x45438b868f14ba 0x252c02880a2802b 0x1a5403f835506b6 0xc2b3807518ce) (w 0x5e3bd80110296 0x5c010c5d51845 0xc1b188a50ace 0x5e3bd80110296)) (q (w 0x1cb46b5834701c1 0x159c1aa835b1296 0x52c00585d50ef6 0x1dec0ff80030022) (w 0xab43714017802e 0x4b409386150dba 0x4840a086af0096 0xa416a80b0806b))))))))) (q (q (q (q (q (q (w 0x159c4758d9703de 0xa62ea8441057e 0x15436d812d0d85 0x2201bc039019e) (w 0x29a004c00d002e 0xc754835f004e 0x264000888a801b 0x51a00bc003014e)) (q (w 0x24cc3f8800f06a6 0x2b2c6cb80ff026e 0xe4c05585671baa 0xa1416d87350bae) (w 0xf5426084c70012 0xc008814b036a 0x1a7402b8932807b 0x341918a4706b2))) (q (q (w 0x6d416d83c30e2e 0x52c142801707aa 0x9ca01fc0030022 0xe40468169000a) (w 0xaf414281b505b6 0x1ac523829f056e 0x19c400682c10646 0x2416d8735007e)) (q (w 0x52c142803d036a 0x24ea002c0030022 0xf64a98001004e 0x1c590849f1435) (w 0x1fe40cf80750c12 0xa142b3801d00ee 0x2d400584050de6 0x6fc00685d70e4a)))) (q (q (q (w 0x1cd400280b50016 0x52c14281b505b6 0x3a002c0030022 0x1cd40558dd50026) (w 0x133c0eb825705b6 0x175c04e81b50016 0x13c2b28bf903b2 0x1e0218285017e)) (q (w 0x54400b835f0119 0x2fc0058117000e 0x440a58285000a 0x93400c40058006) (w 0x28c0c385671d06 0x359c00589f9080a 0x6d416d8005073a 0xa142eb87350e4a))) (q (q (w 0xc00480110296 0x40138084800b 0x52003c0030232 0xc00280070072) (w 0x184c2778c64801b 0x4c4057400f9776 0x1b0c49986db0dc2 0x1a541f38ad506a6)) (q (w 0x2ad463281b309de 0x159c03a800f0bea 0x741ae8005000e 0xc00480110296) (w 0x4d404a84ac8027 0x13416b81771646 0xe409687e50dc2 0x1a5416080a30796))))) (q (q (q (q (w 0x84632801309de 0x1d4006800f156a 0x17d42b3801d01da 0xc00480110296) (w 0xbba007c005000e 0x319434a8365025a 0x84c39682df0256 0xb0400480110296)) (q (w 0x4e00280070146 0x1a243ef88290245 0x1cdc02c874b08b6 0x13bc27d8c6510f2) (w 0x2401e801309a6 0xb0400280070006 0x1b846d580cc8027 0xb6426840158db6))) (q (q (w 0xb7c19383450a9a 0xe410981390e5a 0x175427280210d6a 0x18744ac8b110026) (w 0x22341af80a3001a 0x440a5895112b6 0x1c0018009007a 0xafa006c00f000a)) (q (w 0x16416c87330852 0x20bc43b87e307c2 0x6b435a81230442 0x250407d86890baa) (w 0xbb452e81b30ea2 0xed4051817f0e6e 0x222c49c89430676 0x3c0068001004e)))) (q (q (q (w 0x2401e80110296 0x3600280070006 0x1394560835d0229 0xc00280070016) (w 0x25640a28758801f 0x14843fa800f1066 0x1c2428181530852 0x24cc0cf814f1ad6)) (q (w 0x165438780f706a6 0xf42fa8b6d0baa 0x440a5800b0ace 0xf1a007c0090006) (w 0x45405e81030656 0x2c27280390027 0x43c02487f0802f 0xc8c35a80148033))) (q (q (w 0x6201fc74905f6 0xb0400b803f0072 0x17542b38d97001e 0x52c006800b09ca) (w 0xc00280070022 0x93a007c00912b6 0x1c0c41683250462 0xfc28483350ff6)) (q (w 0xe400989591622 0x3c446835f0582 0x17d44a8895b16da 0x1654004803d0e1e) (w 0x1c006800b09ca 0x154a007c003000a 0x1bdc38087410182 0x102c4a08605066a)))))) (q (q (q (q (q (w 0xd7c160817f0026 0x250c45780390226 0x74013888b1272 0x1754272800f0002) (w 0x52c00685af0016 0xc004803d0022 0x25b2006c005000e 0x24cc09082771696)) (q (w 0x13bc00683530072 0x319434a8ad50366 0x159c03a80090042 0x1c00180110296) (w 0xe4025400f800a 0xb04051874b0dfe 0x846328695001e 0x1ca4003856700ea))) (q (q (w 0x14008814b001a 0x2474180030012 0x1a3c011826e801f 0x2c4401c80348027) (w 0x28c357801312b2 0xf43878951001e 0x1400380030012 0x440a5800d0e52)) (q (w 0x110409d84d0801f 0x6cc07d85d509ca 0x5fc37f87370d5e 0x9c19d83b50146) (w 0xc0078001003a 0x343948005000e 0xcea007c0110296 0x247418001004e)))) (q (q (q (w 0x3c00586ad0052 0x52c0028007001a 0x49a009c0030022 0xe41ac81211696) (w 0x4843714017911a 0x4c00b80390106 0x139435684410052 0x52c006800f0016)) (q (w 0x1c00180090022 0x50c446400d800a 0x474056803b0fe2 0x198c21d808f01ca) (w 0x319434a89f909ea 0xdc2b2807511e6 0x1d40048c650d2a 0x440a5856511e6))) (q (q (w 0x1c001800d09ea 0x2ec00f400f800a 0x3c00e80270142 0x52c2b288f30c26) (w 0xc00684f50022 0x2da007c005000e 0x5cc0b68933069e 0x13d42b280d31ad6)) (q (w 0xc016855b0baa 0x33c01582128027 0x1c009888d06ca 0x52c006800b009e) (w 0xc00480050022 0x1ab40194009801e 0x9c00f40138baa 0x2c0098009003a))))) (q (q (q (q (w 0x1c0068565001e 0x440a58003000a 0x260eb83d4800b 0x142af850d0232) (w 0x2e00180110296 0x88c01881610189 0xf9c1688269070e 0x1ce400a86c305ba)) (q (w 0x1fc3a585d90372 0x33ec1138025094a 0x1e3c0998d010ec2 0x1c6400580df0042) (w 0x6c2d488a90a1a 0x157c03a8c1b0b1e 0xc008814b000a 0x70c08080308017))) (q (q (w 0x3e2af850d001b 0x59418d83650241 0x1dec0078223114a 0x1ce46e880070266) (w 0x6e438c8d010e96 0x1764454802f0c26 0xa9c3c787610c12 0x6c03a850d0016)) (q (w 0x16a42af8c1b0b1e 0xc008814b000a 0x414006888c801f 0x1434005863d001e) (w 0x142c7855f1152 0x2e00180110296 0x157c2868009000d 0xc008814b000a)))) (q (q (w 0x261af817e800f 0x222c002800701be 0x2c00e8001004e 0x1e00180110296) (w 0xa9c3c78009005d 0x74013888b000e 0x306c03a800b0002 0x14286855f0036)) (q (w 0x180110296 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h44 h59 h60 h64 h81 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u52 := (R u64 (R u60 (R u28 Z3070 28) 60) 64)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1955338 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z806,Z1724,Z2470⟩,⟨⟨Z190,Z3918,Z190,Z190⟩,Z1019,(R u101 Z1891 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z489,Z4020,Z489,Z489⟩,Z1228,Z2061,(R u121 Z2940 121)⟩,⟨⟨(R Z614 u92 92),Z4095,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1517,(R u37 Z2291 37),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,Z823,Z1760,(R Z2562 u52 52)⟩,⟨⟨Z305,Z3935,Z305,Z305⟩,(R u85 Z1064 85),(R u101 Z1936 101),Z2802⟩,⟨⟨Z508,Z4039,Z508,Z508⟩,Z1313,(R Z2140 u44 44),(R u121 Z2982 121)⟩,⟨⟨(R Z666 u69 69),Z4124,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1553,(R u126 Z2358 126),Z3401⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3817,(R u65 Z125 65),(R u65 Z125 65)⟩,Z924,Z1808,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z400,Z3957,Z400,Z400⟩,(R u85 Z1111 85),(R u101 Z1987 101),Z2856⟩,⟨⟨Z541,Z4057,Z541,Z541⟩,Z1387,Z2188,(R u126 Z3192 126)⟩,⟨⟨Z720,Z4150,Z720,Z720⟩,Z1596,Z2392,Z3505⟩⟩,⟨⟨⟨Z173,Z3875,Z173,Z173⟩,Z969,Z1848,Z2677⟩,⟨⟨(R u65 Z447 65),Z3981,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1192,Z2042,(R Z2909 u128 128)⟩,⟨⟨Z560,Z4075,Z560,Z560⟩,(R u60 (R u28 Z1412 28) 60),Z2251,(R u64 Z3221 64)⟩,⟨Z771,(R (R Z1654 u92 92) u128 128),Z2420,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,Z810,Z1729,(R Z2482 u128 128)⟩,⟨⟨Z258,Z3923,Z258,Z258⟩,Z1034,(R u101 Z1898 101),Z2753⟩,⟨⟨Z496,Z4024,Z496,Z496⟩,Z1235,(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨⟨Z619,Z4103,Z619,Z619⟩,(R u126 Z1533 126),(R u101 Z2311 101),Z3317⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,(R u21 (R u1 Z836 1) 21),Z1765,Z2579⟩,⟨⟨Z333,Z3941,Z333,Z333⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1940 101),Z2830⟩,⟨⟨Z512,Z4043,Z512,Z512⟩,(R Z1336 u92 92),Z2152,(R u121 Z3039 121)⟩,⟨⟨Z671,Z4132,Z671,Z671⟩,Z1580,(R u126 Z2367 126),Z3432⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R u65 Z129 65),(R u65 Z129 65)⟩,Z929,Z1813,Z2626⟩,⟨⟨Z404,Z3965,Z404,Z404⟩,(R u21 Z1142 21),(R u101 Z1997 101),(R u64 Z2873 64)⟩,⟨⟨Z545,Z4061,Z545,Z545⟩,(R Z1391 u92 92),(R (R Z2195 u44 44) u59 59),(R u126 Z3204 126)⟩,⟨⟨Z745,Z4160,Z745,Z745⟩,Z1600,Z2400,Z3524⟩⟩,⟨⟨⟨Z177,Z3887,Z177,Z177⟩,Z979,Z1860,Z2685⟩,⟨⟨Z459,Z3990,Z459,Z459⟩,Z1215,Z2047,(R u57 Z2927 57)⟩,⟨⟨Z565,Z4081,Z565,Z565⟩,(R u21 Z1461 21),Z2258,Z3257⟩,⟨Z775,(R (R Z1658 u92 92) u128 128),Z2428,Z3665⟩⟩⟩,⟨⟨⟨⟨Z35,Z3746,Z35,Z35⟩,Z815,Z1750,(R Z2486 u128 128)⟩,⟨⟨Z291,Z3927,Z291,Z291⟩,(R Z1039 u92 92),(R u37 Z1906 37),Z2791⟩,⟨⟨Z500,Z4029,Z500,Z500⟩,(R u121 Z1268 121),(R u121 Z2100 121),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z645,Z4110,Z645,Z645⟩,(R u126 Z1539 126),(R u101 Z2322 101),Z3322⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3783,(R u1 Z101 1),(R u1 Z101 1)⟩,Z883,Z1774,Z2588⟩,⟨⟨(R Z347 u69 69),Z3946,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1103 85),(R u37 Z1959 37),Z2840⟩,⟨⟨Z522,Z4049,Z522,Z522⟩,(R Z1340 u92 92),Z2163,(R u57 Z3117 57)⟩,⟨⟨Z697,Z4136,Z697,Z697⟩,Z1585,(R u126 Z2372 126),Z3454⟩⟩,⟨⟨⟨Z146,Z3830,Z146,Z146⟩,(R Z933 u81 81),Z1818,Z2641⟩,⟨⟨(R u1 Z411 1),Z3971,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1159 85),Z2009,Z2889⟩,⟨⟨Z550,Z4067,Z550,Z550⟩,(R u28 Z1397 28),Z2215,(R (R u126 Z3208 126) u128 128)⟩,⟨Z751,(R u64 (R u28 Z1613 28) 64),Z2411,Z3578⟩⟩,⟨⟨⟨Z182,Z3896,Z182,Z182⟩,(R Z985 u81 81),Z1867,(R Z2694 u124 124)⟩,⟨⟨Z472,Z3999,Z472,Z472⟩,Z1219,Z2052,(R u121 Z2932 121)⟩,⟨⟨Z595,Z4085,Z595,Z595⟩,(R u85 Z1482 85),Z2267,(R Z3261 u128 128)⟩,⟨Z780,(R u37 (R u1 Z1677 1) 37),Z2433,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,Z819,Z1755,Z2511⟩,⟨⟨(R Z296 u69 69),Z3931,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1046 21),Z1931,Z2795⟩,⟨⟨Z504,Z4035,Z504,Z504⟩,Z1288,Z2112,(R u126 (R u121 Z2978 121) 126)⟩,⟨⟨Z657,Z4116,Z657,Z657⟩,(R u126 Z1544 126),Z2342,Z3331⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3789,(R u65 Z115 65),(R u65 Z115 65)⟩,Z920,Z1798,Z2592⟩,⟨⟨(R Z352 u69 69),Z3952,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1107 85),(R u37 Z1972 37),Z2850⟩,⟨⟨Z531,Z4053,Z531,Z531⟩,(R u28 Z1349 28),Z2167,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z709,Z4144,Z709,Z709⟩,Z1589,Z2377,Z3467⟩⟩,⟨⟨⟨Z159,Z3861,Z159,Z159⟩,Z956,(R (R Z1843 u44 44) u52 52),Z2645⟩,⟨⟨(R u65 Z437 65),Z3975,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1169 85),Z2027,Z2901⟩,⟨⟨Z556,Z4071,Z556,Z556⟩,(R u60 (R u28 Z1404 28) 60),Z2220,(R u64 Z3213 64)⟩,⟨Z756,Z1635,Z2415,Z3620⟩⟩,⟨⟨⟨Z186,Z3903,Z186,Z186⟩,(R u28 Z994 28),(R u37 Z1879 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z479,Z4015,Z479,Z479⟩,Z1224,Z2056,(R u121 Z2936 121)⟩,⟨⟨Z604,Z4090,Z604,Z604⟩,(R u85 Z1490 85),(R Z2275 u124 124),(R u64 (R u60 Z3270 60) 64)⟩,⟨Z788,(R u101 (R u65 Z1703 65) 101),(R Z2457 u44 44),Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R u65 Z19 65),(R u65 Z19 65)⟩,Z807,Z1726,Z2472⟩,⟨⟨Z192,Z3919,Z192,Z192⟩,Z1022,(R u101 Z1894 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z491,Z4021,Z491,Z491⟩,Z1230,Z2064,(R u121 Z2941 121)⟩,⟨⟨(R Z615 u92 92),Z4096,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1527,Z2299,(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,Z824,Z1761,(R Z2563 u52 52)⟩,⟨⟨Z308,Z3936,Z308,Z308⟩,(R u85 Z1066 85),(R u101 Z1937 101),Z2806⟩,⟨⟨Z509,Z4040,Z509,Z509⟩,Z1331,(R Z2141 u44 44),(R u121 Z3036 121)⟩,⟨⟨(R Z668 u69 69),Z4127,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1563,(R u126 Z2361 126),Z3410⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3818,(R u65 Z126 65),(R u65 Z126 65)⟩,Z925,Z1809,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z401,Z3960,Z401,Z401⟩,(R u85 Z1112 85),(R u101 Z1988 101),Z2858⟩,⟨⟨Z542,Z4058,Z542,Z542⟩,(R Z1388 u92 92),(R (R Z2191 u44 44) u59 59),(R u126 Z3193 126)⟩,⟨⟨Z723,Z4153,Z723,Z723⟩,Z1597,Z2394,Z3508⟩⟩,⟨⟨⟨Z174,Z3881,Z174,Z174⟩,Z970,Z1849,Z2679⟩,⟨⟨(R u65 Z449 65),Z3983,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1194,Z2043,(R Z2910 u128 128)⟩,⟨⟨Z561,Z4078,Z561,Z561⟩,(R u60 (R u28 Z1413 28) 60),Z2253,(R Z3237 u59 59)⟩,⟨Z772,(R (R Z1655 u92 92) u128 128),Z2424,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R u65 Z27 65),(R u65 Z27 65)⟩,Z812,Z1732,Z2483⟩,⟨⟨Z261,Z3924,Z261,Z261⟩,(R Z1036 u92 92),(R u101 Z1901 101),Z2765⟩,⟨⟨Z497,Z4025,Z497,Z497⟩,(R u57 Z1239 57),(R u57 Z2076 57),(R u121 Z2945 121)⟩,⟨⟨Z621,Z4104,Z621,Z621⟩,(R u126 Z1536 126),(R u101 Z2316 101),Z3318⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3778,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u21 (R u1 Z842 1) 21),Z1770,Z2580⟩,⟨⟨Z334,Z3943,Z334,Z334⟩,Z1076,(R u101 Z1941 101),Z2837⟩,⟨⟨Z516,Z4044,Z516,Z516⟩,(R Z1337 u92 92),Z2156,(R u121 Z3040 121)⟩,⟨⟨Z678,Z4133,Z678,Z678⟩,Z1582,Z2368,Z3433⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3824,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z930 u81 81),Z1814,Z2627⟩,⟨⟨Z405,Z3966,Z405,Z405⟩,Z1154,(R u101 Z1998 101),(R Z2882 u52 52)⟩,⟨⟨Z546,Z4064,Z546,Z546⟩,(R Z1392 u92 92),Z2203,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨Z746,Z4161,Z746,Z746⟩,Z1603,Z2401,Z3527⟩⟩,⟨⟨⟨Z178,Z3889,Z178,Z178⟩,Z980,Z1862,Z2686⟩,⟨⟨Z465,Z3993,Z465,Z465⟩,Z1216,Z2048,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R Z587 u44 44),Z4082,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u85 Z1475 85),Z2260,(R Z3258 u128 128)⟩,⟨Z777,Z1659,Z2430,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3749,(R u65 Z62 65),(R u65 Z62 65)⟩,Z816,Z1752,(R Z2487 u128 128)⟩,⟨⟨Z292,Z3928,Z292,Z292⟩,(R Z1040 u92 92),(R u37 Z1907 37),Z2792⟩,⟨⟨Z501,Z4030,Z501,Z501⟩,(R u121 Z1271 121),(R u121 Z2102 121),(R u57 Z2954 57)⟩,⟨⟨Z647,Z4113,Z647,Z647⟩,Z1540,Z2325,Z3325⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3784,(R u1 Z102 1),(R u1 Z102 1)⟩,Z898,Z1782,Z2589⟩,⟨⟨(R Z348 u69 69),Z3947,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1104 85),(R u37 Z1960 37),Z2841⟩,⟨⟨Z525,Z4050,Z525,Z525⟩,Z1341,Z2164,(R Z3129 u62 62)⟩,⟨⟨Z698,Z4137,Z698,Z698⟩,Z1586,Z2373,Z3458⟩⟩,⟨⟨⟨Z148,Z3833,Z148,Z148⟩,(R Z934 u81 81),Z1819,Z2642⟩,⟨⟨(R u1 Z417 1),Z3972,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1166 85),Z2011,Z2891⟩,⟨⟨Z551,Z4068,Z551,Z551⟩,(R u60 (R u28 Z1398 28) 60),Z2217,(R u126 Z3209 126)⟩,⟨Z752,(R u64 (R u28 Z1619 28) 64),Z2412,Z3579⟩⟩,⟨⟨⟨Z183,Z3897,Z183,Z183⟩,(R Z988 u81 81),Z1868,(R Z2695 u124 124)⟩,⟨⟨Z475,Z4001,Z475,Z475⟩,Z1221,Z2053,(R u121 Z2933 121)⟩,⟨⟨Z596,Z4086,Z596,Z596⟩,(R u85 Z1484 85),(R Z2270 u124 124),(R Z3262 u128 128)⟩,⟨Z781,(R u37 (R u1 Z1678 1) 37),Z2434,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,Z820,Z1757,(R u121 Z2516 121)⟩,⟨⟨(R Z297 u69 69),Z3932,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),(R u126 Z2796 126)⟩,⟨⟨Z505,Z4036,Z505,Z505⟩,(R u28 Z1291 28),Z2117,(R u126 (R u121 Z2979 121) 126)⟩,⟨⟨Z660,Z4119,Z660,Z660⟩,(R u126 Z1545 126),Z2347,Z3339⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3791,(R u65 Z116 65),(R u65 Z116 65)⟩,Z921,Z1799,Z2593⟩,⟨⟨Z353,Z3953,Z353,Z353⟩,(R u85 Z1108 85),(R u37 Z1974 37),Z2852⟩,⟨⟨Z532,Z4054,Z532,Z532⟩,(R Z1367 u59 59),Z2168,(R u121 Z3143 121)⟩,⟨⟨Z710,Z4147,Z710,Z710⟩,Z1591,Z2382,Z3475⟩⟩,⟨⟨⟨Z160,Z3866,Z160,Z160⟩,Z957,(R (R Z1844 u44 44) u52 52),Z2646⟩,⟨⟨(R u65 Z440 65),Z3976,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1170 85),Z2029,(R Z2906 u128 128)⟩,⟨⟨Z557,Z4072,Z557,Z557⟩,(R u60 (R u28 Z1407 28) 60),Z2221,(R u64 Z3214 64)⟩,⟨Z757,Z1640,Z2416,Z3632⟩⟩,⟨⟨⟨Z187,Z3904,Z187,Z187⟩,(R Z1012 u52 52),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z480,Z4017,Z480,Z480⟩,Z1225,Z2057,(R u121 Z2937 121)⟩,⟨⟨Z606,Z4092,Z606,Z606⟩,(R u85 Z1493 85),(R u37 Z2278 37),(R u64 (R u60 Z3271 60) 64)⟩,⟨Z792,(R u101 (R u65 Z1704 65) 101),Z2462,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,Z808,Z1727,Z2474⟩,⟨⟨Z193,Z3920,Z193,Z193⟩,Z1028,(R u101 Z1895 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z492,Z4022,Z492,Z492⟩,Z1231,(R u57 Z2067 57),(R u121 Z2942 121)⟩,⟨⟨(R Z616 u92 92),Z4101,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1529,(R u101 Z2304 101),(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R u65 Z71 65),(R u65 Z71 65)⟩,Z825,Z1762,(R Z2565 u52 52)⟩,⟨⟨Z309,Z3939,Z309,Z309⟩,(R u85 Z1068 85),(R u101 Z1938 101),Z2812⟩,⟨⟨Z510,Z4041,Z510,Z510⟩,Z1334,Z2142,(R u121 Z3037 121)⟩,⟨⟨(R Z669 u69 69),Z4128,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1569,(R u126 Z2365 126),Z3412⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3820,(R u65 Z127 65),(R u65 Z127 65)⟩,Z926,Z1810,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z402,Z3963,Z402,Z402⟩,Z1128,(R u101 Z1995 101),Z2859⟩,⟨⟨Z543,Z4059,Z543,Z543⟩,(R Z1389 u92 92),(R (R Z2193 u44 44) u59 59),(R u126 Z3194 126)⟩,⟨⟨Z724,Z4154,Z724,Z724⟩,Z1598,Z2395,Z3519⟩⟩,⟨⟨⟨Z175,Z3883,Z175,Z175⟩,Z971,Z1850,Z2680⟩,⟨⟨(R u65 Z450 65),Z3985,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1213,Z2045,(R Z2911 u128 128)⟩,⟨⟨Z563,Z4079,Z563,Z563⟩,(R u60 (R u28 Z1414 28) 60),Z2254,Z3252⟩,⟨Z773,(R Z1656 u128 128),Z2425,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,Z813,Z1735,(R Z2484 u128 128)⟩,⟨⟨Z262,Z3925,Z262,Z262⟩,(R Z1037 u92 92),(R u101 (R Z1904 u69 69) 101),(R Z2777 u62 62)⟩,⟨⟨Z498,Z4026,Z498,Z498⟩,(R u57 Z1245 57),(R u121 Z2093 121),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z622,Z4105,Z622,Z622⟩,Z1537,(R u101 Z2317 101),Z3319⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3780,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R u1 Z847 1) 21),Z1771,Z2583⟩,⟨⟨Z344,Z3944,Z344,Z344⟩,(R u21 Z1083 21),Z1957,Z2838⟩,⟨⟨Z519,Z4045,Z519,Z519⟩,(R Z1338 u92 92),Z2157,(R u121 Z3041 121)⟩,⟨⟨Z684,Z4134,Z684,Z684⟩,Z1583,(R u126 Z2369 126),Z3439⟩⟩,⟨⟨⟨Z139,Z3825,Z139,Z139⟩,(R Z931 u81 81),Z1815,Z2630⟩,⟨⟨Z406,Z3967,Z406,Z406⟩,(R u85 Z1156 85),(R u101 Z1999 101),Z2886⟩,⟨⟨Z547,Z4065,Z547,Z547⟩,Z1393,Z2205,(R (R u126 Z3206 126) u128 128)⟩,⟨⟨Z747,Z4164,Z747,Z747⟩,Z1605,Z2406,Z3543⟩⟩,⟨⟨⟨Z179,Z3891,Z179,Z179⟩,Z982,Z1865,Z2689⟩,⟨⟨Z466,Z3995,Z466,Z466⟩,Z1217,Z2049,(R u121 Z2930 121)⟩,⟨⟨Z592,Z4083,Z592,Z592⟩,(R u85 Z1478 85),Z2262,(R Z3259 u128 128)⟩,⟨Z778,(R u37 (R u1 Z1666 1) 37),Z2431,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3752,(R u65 Z63 65),(R u65 Z63 65)⟩,Z817,Z1753,Z2488⟩,⟨⟨(R Z294 u69 69),Z3929,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1041 u92 92),(R u37 Z1910 37),(R u126 Z2793 126)⟩,⟨⟨Z502,Z4033,Z502,Z502⟩,(R u121 Z1274 121),(R u121 Z2106 121),(R u57 Z2956 57)⟩,⟨⟨Z651,Z4114,Z651,Z651⟩,(R u126 Z1541 126),Z2329,Z3327⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3786,(R u1 Z103 1),(R u1 Z103 1)⟩,Z901,Z1785,Z2590⟩,⟨⟨(R Z349 u69 69),Z3948,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1105 85),(R u37 Z1961 37),Z2842⟩,⟨⟨Z528,Z4051,Z528,Z528⟩,(R u28 Z1343 28),Z2165,(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨Z700,Z4140,Z700,Z700⟩,Z1587,(R u126 Z2374 126),Z3462⟩⟩,⟨⟨⟨Z152,Z3835,Z152,Z152⟩,Z936,(R (R Z1839 u44 44) u52 52),Z2643⟩,⟨⟨Z429,Z3973,Z429,Z429⟩,(R u85 Z1167 85),Z2018,Z2895⟩,⟨⟨Z554,Z4069,Z554,Z554⟩,(R u60 (R u28 Z1401 28) 60),Z2218,(R (R u126 Z3210 126) u128 128)⟩,⟨Z753,(R u64 (R u28 Z1625 28) 64),Z2413,Z3582⟩⟩,⟨⟨⟨Z184,Z3901,Z184,Z184⟩,Z989,Z1869,(R Z2697 u124 124)⟩,⟨⟨Z477,Z4006,Z477,Z477⟩,Z1222,Z2054,(R u121 Z2934 121)⟩,⟨⟨Z598,Z4087,Z598,Z598⟩,(R u85 Z1487 85),(R Z2272 u124 124),Z3263⟩,⟨Z782,(R u101 (R u65 Z1692 65) 101),Z2435,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,Z821,Z1758,(R Z2537 u81 81)⟩,⟨⟨(R Z298 u69 69),Z3933,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1060 85),(R u101 Z1933 101),(R u126 Z2797 126)⟩,⟨⟨Z506,Z4037,Z506,Z506⟩,(R u28 Z1299 28),Z2135,(R u121 Z2980 121)⟩,⟨⟨Z663,Z4120,Z663,Z663⟩,(R u126 Z1546 126),(R Z2353 u62 62),Z3341⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,Z922,Z1800,Z2594⟩,⟨⟨Z360,Z3954,Z360,Z360⟩,(R u85 Z1109 85),(R u101 Z1985 101),Z2853⟩,⟨⟨Z533,Z4055,Z533,Z533⟩,Z1379,Z2169,(R u121 Z3144 121)⟩,⟨⟨Z715,Z4148,Z715,Z715⟩,Z1592,Z2388,Z3500⟩⟩,⟨⟨⟨Z162,Z3868,Z162,Z162⟩,Z967,Z1845,Z2674⟩,⟨⟨(R u65 Z441 65),Z3977,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1171 85),Z2030,(R Z2907 u128 128)⟩,⟨⟨Z558,Z4073,Z558,Z558⟩,(R u60 (R u28 Z1409 28) 60),Z2222,(R u64 Z3219 64)⟩,⟨Z760,Z1646,Z2417,Z3652⟩⟩,⟨⟨⟨Z188,Z3909,Z188,Z188⟩,Z1016,(R u101 Z1889 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z486,Z4018,Z486,Z486⟩,Z1226,Z2059,(R u121 Z2938 121)⟩,⟨⟨Z609,Z4093,Z609,Z609⟩,Z1496,(R u37 Z2284 37),(R u64 Z3272 64)⟩,⟨Z803,Z1712,Z2465,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3721,(R u65 Z23 65),(R u65 Z23 65)⟩,Z809,Z1728,Z2476⟩,⟨⟨Z247,Z3922,Z247,Z247⟩,Z1031,(R u101 Z1896 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z495,Z4023,Z495,Z495⟩,Z1232,(R u57 Z2070 57),(R u121 Z2943 121)⟩,⟨⟨(R Z617 u92 92),Z4102,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u126 Z1530 126),(R u101 Z2310 101),(R u64 (R Z3288 u62 62) 64)⟩⟩,⟨⟨⟨Z87,Z3775,Z87,Z87⟩,Z827,Z1763,(R Z2567 u52 52)⟩,⟨⟨Z332,Z3940,Z332,Z332⟩,(R u85 Z1073 85),(R u101 Z1939 101),Z2829⟩,⟨⟨Z511,Z4042,Z511,Z511⟩,(R Z1335 u92 92),(R Z2143 u44 44),(R u121 Z3038 121)⟩,⟨⟨(R Z670 u69 69),Z4129,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1572,Z2366,Z3424⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3821,(R u65 Z128 65),(R u65 Z128 65)⟩,Z927,Z1811,Z2623⟩,⟨⟨Z403,Z3964,Z403,Z403⟩,Z1129,(R u101 Z1996 101),(R u64 Z2861 64)⟩,⟨⟨Z544,Z4060,Z544,Z544⟩,(R Z1390 u92 92),(R (R Z2194 u44 44) u59 59),(R u126 Z3201 126)⟩,⟨⟨Z737,Z4155,Z737,Z737⟩,Z1599,Z2399,Z3521⟩⟩,⟨⟨⟨Z176,Z3885,Z176,Z176⟩,Z972,Z1851,Z2683⟩,⟨⟨Z455,Z3987,Z455,Z455⟩,Z1214,Z2046,(R u57 Z2926 57)⟩,⟨⟨Z564,Z4080,Z564,Z564⟩,(R u28 Z1415 28),Z2256,Z3255⟩,⟨Z774,(R (R Z1657 u92 92) u128 128),Z2427,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3742,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z814,Z1749,(R Z2485 u128 128)⟩,⟨⟨Z287,Z3926,Z287,Z287⟩,Z1038,Z1905,(R u126 Z2790 126)⟩,⟨⟨Z499,Z4028,Z499,Z499⟩,(R u121 Z1265 121),(R u121 Z2096 121),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R Z643 u5 5),Z4109,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1538,(R u101 Z2320 101),Z3321⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3782,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 (R u1 Z849 1) 21),Z1773,Z2586⟩,⟨⟨Z346,Z3945,Z346,Z346⟩,Z1102,Z1958,Z2839⟩,⟨⟨Z521,Z4046,Z521,Z521⟩,Z1339,Z2161,Z3105⟩,⟨⟨Z694,Z4135,Z694,Z694⟩,Z1584,(R u126 Z2371 126),Z3441⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,(R Z932 u81 81),Z1817,Z2639⟩,⟨⟨(R u1 Z408 1),Z3969,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1157 85),(R u101 Z2000 101),Z2888⟩,⟨⟨Z548,Z4066,Z548,Z548⟩,(R u28 Z1396 28),Z2214,(R (R u126 Z3207 126) u128 128)⟩,⟨Z749,Z1606,Z2409,Z3570⟩⟩,⟨⟨⟨Z181,Z3895,Z181,Z181⟩,(R Z983 u81 81),Z1866,Z2692⟩,⟨⟨Z469,Z3997,Z469,Z469⟩,Z1218,Z2051,(R u121 Z2931 121)⟩,⟨⟨Z593,Z4084,Z593,Z593⟩,(R u85 Z1481 85),Z2264,(R Z3260 u128 128)⟩,⟨Z779,(R u37 (R u1 Z1672 1) 37),Z2432,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,Z818,Z1754,(R u57 Z2490 57)⟩,⟨⟨(R Z295 u69 69),Z3930,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1044 21),(R u37 Z1913 37),(R u126 Z2794 126)⟩,⟨⟨Z503,Z4034,Z503,Z503⟩,(R u121 Z1277 121),(R u121 Z2109 121),(R u126 (R u121 Z2977 121) 126)⟩,⟨⟨Z654,Z4115,Z654,Z654⟩,(R u126 Z1542 126),Z2336,Z3328⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3787,(R u1 Z104 1),(R u1 Z104 1)⟩,Z903,Z1796,Z2591⟩,⟨⟨(R Z350 u69 69),Z3949,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1106 85),(R u37 Z1969 37),Z2849⟩,⟨⟨Z530,Z4052,Z530,Z530⟩,(R u28 Z1346 28),Z2166,(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z707,Z4143,Z707,Z707⟩,Z1588,(R u126 Z2375 126),Z3463⟩⟩,⟨⟨⟨Z154,Z3854,Z154,Z154⟩,Z946,(R (R Z1842 u44 44) u52 52),Z2644⟩,⟨⟨(R u65 Z434 65),Z3974,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1168 85),Z2026,Z2897⟩,⟨⟨Z555,Z4070,Z555,Z555⟩,(R u60 (R u28 Z1403 28) 60),Z2219,Z3211⟩,⟨Z755,Z1634,Z2414,Z3613⟩⟩,⟨⟨⟨Z185,Z3902,Z185,Z185⟩,(R u28 Z991 28),Z1870,(R Z2698 u124 124)⟩,⟨⟨Z478,Z4009,Z478,Z478⟩,Z1223,Z2055,(R u121 Z2935 121)⟩,⟨⟨Z602,Z4089,Z602,Z602⟩,(R u85 Z1488 85),(R Z2273 u124 124),(R u64 (R u60 Z3269 60) 64)⟩,⟨Z786,(R u101 (R u65 Z1698 65) 101),(R u64 Z2438 64),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,Z822,Z1759,Z2541⟩,⟨⟨Z300,Z3934,Z300,Z300⟩,(R u85 Z1062 85),(R u101 Z1934 101),(R u126 Z2799 126)⟩,⟨⟨Z507,Z4038,Z507,Z507⟩,(R u28 Z1302 28),(R Z2138 u44 44),(R u121 Z2981 121)⟩,⟨⟨(R Z665 u69 69),Z4123,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1547,Z2356,Z3352⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,Z923,Z1801,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z371,Z3956,Z371,Z371⟩,(R u85 Z1110 85),(R u101 Z1986 101),Z2855⟩,⟨⟨Z539,Z4056,Z539,Z539⟩,Z1384,Z2170,(R u121 Z3150 121)⟩,⟨⟨Z719,Z4149,Z719,Z719⟩,Z1595,Z2389,Z3501⟩⟩,⟨⟨⟨Z172,Z3871,Z172,Z172⟩,Z968,Z1846,Z2676⟩,⟨⟨(R u65 Z443 65),Z3980,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1180,Z2035,Z2908⟩,⟨⟨Z559,Z4074,Z559,Z559⟩,(R u60 (R u28 Z1410 28) 60),Z2250,(R u64 Z3220 64)⟩,⟨Z770,(R Z1653 u92 92),Z2418,Z3653⟩⟩,⟨⟨⟨Z189,Z3917,Z189,Z189⟩,Z1018,(R u101 Z1890 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z488,Z4019,Z488,Z488⟩,Z1227,Z2060,(R u121 Z2939 121)⟩,⟨⟨(R Z612 u92 92),Z4094,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1500,(R u37 Z2285 37),(R u64 (R u60 Z3281 60) 64)⟩,⟨Z804,Z1723,Z2468,Z3715⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
