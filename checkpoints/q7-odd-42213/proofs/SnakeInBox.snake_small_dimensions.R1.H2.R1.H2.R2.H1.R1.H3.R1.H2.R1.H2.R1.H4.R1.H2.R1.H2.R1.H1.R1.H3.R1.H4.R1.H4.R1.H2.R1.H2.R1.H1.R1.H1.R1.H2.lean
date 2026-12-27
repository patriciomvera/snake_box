import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1885780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195211) (lf 57349) (lf 57349)) (lf 10773348927599370608644) (lf 117661570236615) (lf 56631493189671)) (node (node (lf 2951695242168969035784) (lf 85772107743256) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 35737416572945) (lf 13893165199) (lf 140203907735783)) (node (node (lf 117659959279767) (lf 138549740404776) (lf 117659959279767) (lf 117659959279767)) (lf 101717107974297) (lf 9076770979996205891734) (lf 68727731888189)) (node (lf 52228882882575) (lf 96114251522628260181950494) (lf 53332690001999) (lf 3277077))) (node (node (node (lf 2617434119) (lf 3162463) (lf 2617434119) (lf 2617434119)) (lf 26940786663433) (lf 7969930299079227113608) (lf 7584161895)) (node (node (lf 46731190509587) (lf 86871887822876) (lf 46731190509587) (lf 46731190509587)) (lf 33538661834773) (lf 132505178595529) (lf 132507192074417)) (node (node (lf 6789122479188201341064) (lf 126456051843126) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8254906427) (lf 6376104027) (lf 69827243532351)) (node (lf 18144022470673) (lf 4362477601) (lf 140202833862863) (lf 3195173))) (node (node (node (lf 79791760605864921497911300) (lf 3342701) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 163831125229612) (lf 7315529805) (lf 128108608430249)) (node (node (lf 117110136316053) (lf 98966650126366) (lf 117110136316053) (lf 117110136316053)) (lf 34638307581975) (lf 5704933395) (lf 2056439)) (node (node (lf 10604478619) (lf 125357748158536) (lf 10604478619) (lf 10604478619)) (lf 68723570810909) (lf 53332555816989) (lf 1024065)) (node (lf 87045020344130017658339344) (lf 55530505183301) (lf 6510338081) (lf 3326251))) (node (node (node (lf 13691388045) (lf 85771570872336) (lf 13691388045) (lf 13691388045)) (lf 4228243495) (lf 15906480269) (lf 139104396091621)) (node (node (lf 30238650327059) (lf 1736788) (lf 30238650327059) (lf 30238650327059)) (lf 4362543159) (lf 8117540287063797563540) (lf 2056315)) (node (node (lf 3394471143134332141580) (lf 126458870415456) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 35738356244511) (lf 121510733455517) (lf 3178761)) (node (lf 106113677893777) (lf 125358554284229) (lf 59930162520133) (lf 3244351)))) (node (node (node (node (lf 1409359877) (lf 3342667) (lf 1409359877) (lf 1409359877)) (lf 30239321546759) (lf 44535120453701) (lf 468430992672604198)) (node (node (lf 1812111379) (lf 98966247473176) (lf 1812111379) (lf 1812111379)) (lf 106114751733905) (lf 8781650092566125265038) (lf 131957436235982)) (node (node (lf 252219172996694036) (lf 109963242962996) (lf 252219172996694036) (lf 252219172996694036)) (lf 106115288703145) (lf 119311441764553) (lf 563017030879117372)) (node (lf 3468132018089646800910) (lf 140200551833759) (lf 69825364451415) (lf 3227927))) (node (node (node (lf 22541129293831) (lf 3293535) (lf 22541129293831) (lf 22541129293831)) (lf 3837174995301750325256) (lf 8560262142083443753096) (lf 62129454227497)) (node (node (lf 46731190542357) (lf 100066027552796) (lf 46731190542357) (lf 46731190542357)) (lf 270246767524986900) (lf 132505178579145) (lf 1085498367919390896)) (node (node (lf 7969822190145161576584) (lf 109964048269376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1548349) (lf 8255168603) (lf 1148555360443678910)) (node (lf 35736342749209) (lf 106115557171377) (lf 122610245099679) (lf 3326245))) (node (node (node (lf 110512261177481) (lf 3260783) (lf 110512261177481) (lf 110512261177481)) (lf 7315267629) (lf 5167947789) (lf 132506789159081)) (node (node (lf 116560313385109) (lf 116558836432926) (lf 116560313385109) (lf 116560313385109)) (lf 279253966913847318) (lf 14698586323) (lf 16980549861)) (node (node (lf 33537051025429) (lf 139651399532616) (lf 33537051025429) (lf 33537051025429)) (lf 95509714830349899919622172) (lf 68725987057749) (lf 14167666970339222224960)) (node (lf 87046201075363972785569808) (lf 55531042086981) (lf 123710025212113) (lf 3260721))) (node (node (node (lf 9961593105863934074886) (lf 98965710602256) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7449600047) (lf 7449747535) (lf 131957302001868)) (node (node (lf 47830836371463) (lf 1884262) (lf 47830836371463) (lf 47830836371463)) (lf 35737953542185) (lf 9003002018649834291348) (lf 8523833435)) (node (node (lf 121506572230805) (lf 126459138850916) (lf 121506572230805) (lf 121506572230805)) (lf 35738356146207) (lf 123709890928797) (lf 3178765)) (node (lf 123705863905425) (lf 56630151028807) (lf 486445941139456068) (lf 3178821)))) (node (node (node (node (lf 2483200005) (lf 3293521) (lf 2483200005) (lf 2483200005)) (lf 56628540137479) (lf 468414498119122952) (lf 130857454854342)) (node (node (lf 3422740499) (lf 116558433779736) (lf 3422740499) (lf 3422740499)) (lf 3691421747) (lf 53331750395977) (lf 7584210993)) (node (node (lf 88520954929301) (lf 126455917625396) (lf 88520954929301) (lf 88520954929301)) (lf 833265998702641304) (lf 119311441666201) (lf 1139548161054572732)) (node (lf 105014166282383) (lf 1581121) (lf 69825364418591) (lf 3244315))) (node (node (node (lf 22541666164741) (lf 3195235) (lf 22541666164741) (lf 22541666164741)) (lf 101166882300040) (lf 181425459019852) (lf 7584161865)) (node (node (lf 29139004465157) (lf 123155772080156) (lf 29139004465157) (lf 29139004465157)) (lf 134153036562613) (lf 132506252353737) (lf 1007667)) (node (node (lf 32437673631771) (lf 125357211287616) (lf 32437673631771) (lf 32437673631771)) (lf 68723570860085) (lf 14967087323) (lf 9408965512754617893054)) (node (lf 18143888220177) (lf 7121298999747529801888) (lf 140202699579551) (lf 3260711))) (node (node (node (lf 109962438312073) (lf 3162491) (lf 109962438312073) (lf 109962438312073)) (lf 4094009357) (lf 14027432133) (lf 1941613)) (node (node (lf 30238247673875) (lf 131951999451166) (lf 30238247673875) (lf 30238247673875)) (lf 135252682408119) (lf 51132995510293) (lf 16443547829)) (node (node (lf 51129505521685) (lf 138552693194836) (lf 51129505521685) (lf 51129505521685)) (lf 139101174472885) (lf 51132995575837) (lf 3227907)) (node (lf 88521357598865) (lf 11953868503918762827780) (lf 8302034753247350751392) (lf 3309875))) (node (node (node (lf 13825720463) (lf 116557896908816) (lf 13825720463) (lf 13825720463)) (lf 35737416622121) (lf 5302181903) (lf 62129856897103)) (node (node (lf 84023517438318590189256710) (lf 98967321215016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3825639465) (lf 51682885648406) (lf 17114833147)) (node (node (lf 8117414157133615890572) (lf 131956831289446) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823216672815) (lf 139103053717709) (lf 3162383)) (node (lf 29140078370853) (lf 56630687948871) (lf 130307766132933) (lf 3342661)))) (node (node (node (node (lf 1543577607) (lf 3244381) (lf 1543577607) (lf 1543577607)) (lf 10847144912193109417990) (lf 110514274869385) (lf 62129454243941)) (node (node (lf 15944596496403) (lf 126454038577176) (lf 15944596496403) (lf 15944596496403)) (lf 3691405331) (lf 101553310987325458780586000) (lf 4169459615997977296944)) (node (node (lf 101715631349909) (lf 105565330604086) (lf 101715631349909) (lf 101715631349909)) (lf 4094124083) (lf 123709622395033) (lf 8523833439)) (node (lf 8191210140627843104918) (lf 4362592289) (lf 140202833862875) (lf 3211553))) (node (node (node (lf 40134926016521) (lf 3178861) (lf 40134926016521) (lf 40134926016521)) (lf 1044936280432255112) (lf 14631420108) (lf 128108608659657)) (node (node (lf 83417800140907063963435012) (lf 138548935098396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1499191) (lf 8855378520966094717072) (lf 67076786634802)) (node (node (lf 10404369013426501156891) (lf 139650862661696) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 68723839311925) (lf 14698569883) (lf 1040481)) (node (lf 53328528777233) (lf 869299194036617376) (lf 1843297) (lf 3195179))) (node (node (node (lf 9887797121270329483268) (lf 3309947) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 15906480325) (lf 68726792429613)) (node (node (lf 47830836387863) (lf 1474612) (lf 47830836387863) (lf 47830836387863)) (lf 1515577) (lf 50583239688212) (lf 17114783927)) (node (node (lf 51131384569877) (lf 131955757547606) (lf 51131384569877) (lf 51131384569877)) (lf 138551351550108) (lf 123709890978005) (lf 3293443)) (node (lf 123705863954577) (lf 125908377215173) (lf 1013430876934635680) (lf 3309885))) (node (node (node (lf 44533509529617) (lf 126453501706256) (lf 44533509529617) (lf 44533509529617)) (lf 35737416605737) (lf 14966989007) (lf 13503584177088541540430)) (node (node (lf 118209782161559) (lf 123156577386536) (lf 118209782161559) (lf 118209782161559)) (lf 4362543129) (lf 135804653068487) (lf 2072701)) (node (node (lf 52231030448159) (lf 139654083887216) (lf 52231030448159) (lf 52231030448159)) (lf 96114251527134608856891438) (lf 9298154428528259072156) (lf 3326223)) (node (lf 55528088969221) (lf 12027736550504854511622) (lf 134155989721284) (lf 3260743))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 155653) (lf 155653)) (lf 30239724216359) (lf 126457663258823) (lf 61029808136231)) (node (node (lf 7674638256168252850312) (lf 86871619387416) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446953) (lf 16040845519) (lf 132507192058063)) (node (node (lf 1253401) (lf 139649252048936) (lf 1253401) (lf 1253401)) (lf 106115288719529) (lf 9076798002144061472918) (lf 8389501021)) (node (lf 52231030431767) (lf 106115691372703) (lf 69825498701911) (lf 3293461))) (node (node (node (lf 4764917767) (lf 3211615) (lf 4764917767) (lf 4764917767)) (lf 26940786647049) (lf 8560226109437932765320) (lf 7047274569)) (node (node (lf 46732801122323) (lf 1277980) (lf 46732801122323) (lf 46732801122323)) (lf 29140480991253) (lf 132506252353743) (lf 132507057856721)) (node (node (lf 7969714099905612644488) (lf 131953610063926) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840795) (lf 8255152219) (lf 69826438225983)) (node (lf 35736342749213) (lf 2398355985748246003744) (lf 123710025097375) (lf 3227941))) (node (node (node (lf 79791760605869319544422404) (lf 3162479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 3288703013) (lf 5436448781) (lf 132506789388489)) (node (node (lf 117110136348821) (lf 100066161770526) (lf 117110136348821) (lf 117110136348821)) (lf 279253966913945638) (lf 6107619411) (lf 2023635)) (node (node (lf 14631010459) (lf 126457259802696) (lf 14631010459) (lf 14631010459)) (lf 68723570745373) (lf 68725718605909) (lf 925793)) (node (lf 87046201075363972919820312) (lf 55531042054213) (lf 6510321697) (lf 3178801))) (node (node (node (lf 13691486349) (lf 86871082516496) (lf 13691486349) (lf 13691486349)) (lf 3154436111) (lf 1695823) (lf 132507057823949)) (node (node (lf 47830836371475) (lf 1753174) (lf 47830836371475) (lf 47830836371475)) (lf 31339772715033) (lf 9003002018649834406036) (lf 8523849851)) (node (node (lf 88521223397525) (lf 131956428636256) (lf 88521223397525) (lf 88521223397525)) (lf 35738356211759) (lf 139103053766813) (lf 3211529)) (node (lf 123705863938193) (lf 125358554316997) (lf 59930162520101) (lf 3277119)))) (node (node (node (node (lf 4630585349) (lf 3178833) (lf 4630585349) (lf 4630585349)) (lf 56628540153895) (lf 40136939708425) (lf 495453140528185382)) (node (node (lf 3422724115) (lf 100065759117336) (lf 3422724115) (lf 3422724115)) (lf 132504104607913) (lf 1712209) (lf 139654084813006)) (node (node (lf 252215324504653832) (lf 117659824472116) (lf 252215324504653832) (lf 252215324504653832)) (lf 106115288703129) (lf 119311441764505) (lf 139104127525053)) (node (lf 3468267126628559306766) (lf 105565935550622) (lf 52232909938719) (lf 3277079))) (node (node (node (lf 22541666164743) (lf 3318163) (lf 22541666164743) (lf 22541666164743)) (lf 3837174995301750308872) (lf 647245) (lf 7047258185)) (node (node (lf 29138736029701) (lf 105563585773596) (lf 29138736029701) (lf 29138736029701)) (lf 252230719546621972) (lf 132506252353741) (lf 1085498367650955440)) (node (node (lf 7969822190145161560200) (lf 116561118134336) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738222026805) (lf 6376087579) (lf 1148555360443547838)) (node (lf 53328528793625) (lf 106115557171361) (lf 140202699612319) (lf 3162407))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (lf 4094009381) (lf 7315628109) (lf 1080992019110461608)) (node (node (lf 116560313417877) (lf 123155906297886) (lf 116560313417877) (lf 116560313417877)) (lf 279253416822489110) (lf 14698602707) (lf 16980549845)) (node (node (lf 51129237069845) (lf 117661971955796) (lf 51129237069845) (lf 51129237069845)) (lf 95509714816837451367415836) (lf 53332555767837) (lf 3162371)) (node (lf 88521357631641) (lf 46734412128261) (lf 123709890961569) (lf 3326257))) (node (node (node (lf 9961593105864873598982) (lf 100065222246416) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7449468943) (lf 5436465167) (lf 138554371768524)) (node (node (lf 47832447049751) (lf 1966192) (lf 47832447049751) (lf 47832447049751)) (lf 35737953542169) (lf 1761367) (lf 8523833403)) (node (node (lf 6936696433977169445004) (lf 131956697071716) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 34638576148511) (lf 139103322218701) (lf 3195149)) (node (lf 123708011454617) (lf 56630687899719) (lf 486445941139456036) (lf 3227973)))) (node (node (node (node (lf 4630683653) (lf 3342673) (lf 4630683653) (lf 4630683653)) (lf 10846928735012546469894) (lf 468418346611163144) (lf 135255501365446)) (node (node (lf 5570224147) (lf 117657945423896) (lf 5570224147) (lf 5570224147)) (lf 3959857203) (lf 53331750363153) (lf 7584194609)) (node (node (lf 101715094462613) (lf 131953475846196) (lf 101715094462613) (lf 101715094462613)) (lf 864792845495894168) (lf 123709622493385) (lf 1139548160517701820)) (node (lf 122608365592731) (lf 35738356260897) (lf 105785658228184424664121374) (lf 3277083))) (node (node (node (lf 40133852209157) (lf 3228003) (lf 40133852209157) (lf 40133852209157)) (lf 127555698294953) (lf 1695949) (lf 7584161833)) (node (node (lf 46731190509573) (lf 125354795368476) (lf 46731190509573) (lf 46731190509573)) (lf 1098981675520925844) (lf 123709085524113) (lf 811091)) (node (node (lf 50029859676187) (lf 126456722931776) (lf 50029859676187) (lf 50029859676187)) (lf 68723570860061) (lf 14832853203) (lf 1040509)) (node (lf 35736342732825) (lf 869299194305118384) (lf 140202699514015) (lf 3309863))) (node (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (lf 7315365933) (lf 14832771277) (lf 68727060930661)) (node (node (lf 47830433718291) (lf 138549069316126) (lf 47830433718291) (lf 47830433718291)) (lf 1107989974287310998) (lf 50583239802948) (lf 16443416757)) (node (node (lf 51131384602653) (lf 139652204838996) (lf 51131384602653) (lf 51131384602653)) (lf 139101174472861) (lf 68725718556701) (lf 3252619)) (node (lf 106113677910169) (lf 11953940561512800755716) (lf 1013431976714764448) (lf 3178813))) (node (node (node (lf 1187857) (lf 117657408552976) (lf 1187857) (lf 1187857)) (lf 26941189333009) (lf 7449862223) (lf 62129856897071)) (node (node (lf 84023517546408279781031942) (lf 100066832859176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3825639449) (lf 47834259308566) (lf 16980599003)) (node (node (lf 1302559) (lf 138553901154406) (lf 1302559) (lf 1302559)) (lf 69823216672799) (lf 121510330736797) (lf 3211535)) (node (lf 55528357437477) (lf 56630687883271) (lf 1099008067021611204) (lf 3162439)))) (node (node (node (node (lf 2617319431) (lf 3277149) (lf 2617319431) (lf 2617319431)) (lf 1384489) (lf 128107132035271) (lf 7047274597)) (node (node (lf 29138736029715) (lf 131951596797976) (lf 29138736029715) (lf 29138736029715)) (lf 3959840787) (lf 101553901283135817486237712) (lf 132507192107241)) (node (node (lf 119307280490633) (lf 109963377180726) (lf 119307280490633) (lf 119307280490633)) (lf 8254890043) (lf 1008925627905638600) (lf 8523833407)) (node (lf 8191210140627843072142) (lf 35738221944865) (lf 123710025162959) (lf 3244321))) (node (node (node (lf 40134926082057) (lf 3195245) (lf 40134926082057) (lf 40134926082057)) (lf 385069) (lf 1679437) (lf 128108608659625)) (node (node (lf 83418980840616371454885892) (lf 139648446742556) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 34638307680295) (lf 1728595) (lf 2023669)) (node (node (lf 10404369013426366930962) (lf 116561655005256) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738221912093) (lf 9224371956933029675162) (lf 1040449)) (node (lf 35736342700049) (lf 869298094524989600) (lf 6510338141) (lf 3244331))) (node (node (node (lf 9887797121271134814221) (lf 3342715) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 4228259887) (lf 13758931085) (lf 13429734148748914294828)) (node (node (lf 30238247673863) (lf 1490998) (lf 30238247673863) (lf 30238247673863)) (lf 31339772813353) (lf 121510599237829) (lf 16577781975)) (node (node (lf 51131384569869) (lf 138552827412566) (lf 51131384569869) (lf 51131384569869)) (lf 138551150149788) (lf 139103322218715) (lf 3318163)) (node (lf 123708011454623) (lf 125908377247941) (lf 6913040483) (lf 3326269))) (node (node (node (lf 2951623176328392572936) (lf 131951059927056) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 26941055115281) (lf 16040730831) (lf 13503521126143398363182)) (node (node (lf 118209782210711) (lf 125355600674856) (lf 118209782210711) (lf 118209782210711)) (lf 3825541145) (lf 9076798002144061571270) (lf 8389615709)) (node (node (lf 17044242358287) (lf 139654889193596) (lf 17044242358287) (lf 17044242358287)) (lf 96114251527134608856891422) (lf 1826911) (lf 3178773)) (node (lf 55528894341157) (lf 118211393167559) (lf 134156258156740) (lf 3293511))))) (node (node (node (node (node (lf 155655) (lf 3260747) (lf 155655) (lf 155655)) (lf 25841275035655) (lf 126458200129735) (lf 495453140528414790)) (node (node (lf 7674638256168252833928) (lf 1245208) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695639569) (lf 14966972559) (lf 140203907735759)) (node (node (lf 18143619768341) (lf 100067638165556) (lf 18143619768341) (lf 18143619768341)) (lf 106115288719513) (lf 9076798001593970114710) (lf 8389369917)) (node (lf 52231030431759) (lf 140200686117047) (lf 53332690001951) (lf 3162391))) (node (node (node (lf 4765048839) (lf 3244383) (lf 4765048839) (lf 4765048839)) (lf 3837174995301750325284) (lf 8560262138234951729288) (lf 7047274537)) (node (node (lf 15944596496389) (lf 92369446043676) (lf 15944596496389) (lf 15944596496389)) (lf 33538661720085) (lf 123709085573265) (lf 132507057660081)) (node (node (lf 7969822190145161576596) (lf 138550679928886) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8254873627) (lf 6241869851) (lf 572024230268092478)) (node (lf 53328528793629) (lf 106115691421881) (lf 140202833862815) (lf 3260709))) (node (node (node (lf 92919001391241) (lf 3211631) (lf 92919001391241) (lf 92919001391241)) (lf 4094042157) (lf 6241755205) (lf 132506789388457)) (node (node (lf 98966516727957) (lf 105563719991326) (lf 98966516727957) (lf 98966516727957)) (lf 279253966913945622) (lf 5839151123) (lf 2056403)) (node (node (lf 14631026843) (lf 131954818023496) (lf 14631026843) (lf 14631026843)) (lf 95507501207548606221221916) (lf 51133398294557) (lf 925761)) (node (lf 87046201075363972919820304) (lf 46734143692805) (lf 436900847076114464) (lf 3211569))) (node (node (node (lf 25840603766799) (lf 1179664) (lf 25840603766799) (lf 25840603766799)) (lf 7449468967) (lf 5436465223) (lf 139104396091597)) (node (node (lf 47832446984211) (lf 1835104) (lf 47832446984211) (lf 47832446984211)) (lf 3825655849) (lf 9002984002601856041108) (lf 8389615707)) (node (node (lf 103914654638235) (lf 138553498501216) (lf 103914654638235) (lf 103914654638235)) (lf 35738356211743) (lf 123709890928845) (lf 3227913)) (node (lf 123708011454621) (lf 1630279) (lf 55531981545509) (lf 3326271)))) (node (node (node (node (lf 1409392645) (lf 3211601) (lf 1409392645) (lf 1409392645)) (lf 56627600613383) (lf 44535120453641) (lf 1108016365787996358)) (node (node (lf 5570207763) (lf 105563317338136) (lf 5570207763) (lf 5570207763)) (lf 132504104607889) (lf 53331750412361) (lf 139654017630414)) (node (node (lf 252219172996694024) (lf 123157382692916) (lf 252219172996694024) (lf 252219172996694024)) (lf 101716973658265) (lf 123709622509769) (lf 1139548161054703836)) (node (lf 3468267126628559273998) (lf 139650863194294) (lf 69825364418639) (lf 3293463))) (node (node (node (lf 40133852209159) (lf 3342687) (lf 40133852209159) (lf 40133852209159)) (lf 101716705222793) (lf 745549) (lf 7047258153)) (node (node (lf 46730922074117) (lf 109961632350236) (lf 46730922074117) (lf 46730922074117)) (lf 270246767524872212) (lf 123709085556881) (lf 1085497268139327664)) (node (node (lf 1269787) (lf 117660629778496) (lf 1269787) (lf 1269787)) (lf 35738222026781) (lf 8255135771) (lf 1148555359906676926)) (node (lf 35736342749201) (lf 106115557105825) (lf 140202699579599) (lf 3211559))) (node (node (node (lf 92369178460297) (lf 3342703) (lf 92369178460297) (lf 92369178460297)) (lf 3020201997) (lf 6241755149) (lf 1080992019110232232)) (node (node (lf 1237015) (lf 125354929586206) (lf 1237015) (lf 1237015)) (lf 135802102669463) (lf 119861130461395) (lf 16980549813)) (node (node (lf 51131384569883) (lf 125358553464916) (lf 51131384569883) (lf 51131384569883)) (lf 95509714830349899516968988) (lf 53332555702301) (lf 3187075)) (node (lf 106113677910173) (lf 55530505150469) (lf 123709890896033) (lf 3162419))) (node (node (node (lf 113260302041231) (lf 105562780467216) (lf 113260302041231) (lf 113260302041231)) (lf 4058562945784431820814) (lf 6375989319) (lf 1957999)) (node (node (lf 47832446984199) (lf 2064508) (lf 47832446984199) (lf 47832446984199)) (lf 4362543157) (lf 52232641372183) (lf 8255135803)) (node (node (lf 8117288054694580748428) (lf 138553766936676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216705591) (lf 123709890863261) (lf 3244301)) (node (lf 123708011454609) (lf 47833655336967) (lf 468429893160960036) (lf 3260741)))) (node (node (node (node (lf 4630814725) (lf 3178845) (lf 4630814725) (lf 4630814725)) (lf 10847144907794660253702) (lf 468418346611146760) (lf 135255904018630)) (node (node (lf 3025491222364862709779) (lf 123155503644696) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3557187603) (lf 62127843385361) (lf 62129722499121)) (node (node (lf 119307280507029) (lf 138550545711156) (lf 119307280507029) (lf 119307280507029)) (lf 864792845361676440) (lf 123709622493337) (lf 1139544861982818492)) (node (lf 7010483411371519295630) (lf 35738356162593) (lf 105785658223678075989245982) (lf 3326235))) (node (node (node (lf 22541666230281) (lf 3309923) (lf 22541666230281) (lf 22541666230281)) (lf 127555161366664) (lf 1794253) (lf 7047028777)) (node (node (lf 46732801187861) (lf 126454307012636) (lf 46732801187861) (lf 46732801187861)) (lf 134152768102548) (lf 132505178546321) (lf 811059)) (node (node (lf 32437673615379) (lf 131954281152576) (lf 32437673615379) (lf 32437673615379)) (lf 35738221977645) (lf 16846135515) (lf 8523849793)) (node (lf 53328528777241) (lf 869299194305118368) (lf 8265145767599913156766) (lf 3326247))) (node (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (lf 7315234829) (lf 15906513101) (lf 62129722662957)) (node (node (lf 17044108140551) (lf 139648580960286) (lf 17044108140551) (lf 17044108140551)) (lf 135252279746710) (lf 50583239802900) (lf 17114783975)) (node (node (lf 33537050976269) (lf 125358687682646) (lf 33537050976269) (lf 33537050976269)) (lf 139100905971869) (lf 105181121531399715726917660) (lf 3260675)) (node (lf 123705863954585) (lf 117111747322053) (lf 1013431976714698912) (lf 3244349))) (node (node (node (lf 44531361898505) (lf 123154966773776) (lf 44531361898505) (lf 44531361898505)) (lf 62125695688745) (lf 6375989263) (lf 69826438291535)) (node (node (lf 100615985504407) (lf 105564391079976) (lf 100615985504407) (lf 100615985504407)) (lf 35737953443865) (lf 51682885550102) (lf 17114816731)) (node (node (lf 18144022454295) (lf 139653412798566) (lf 18144022454295) (lf 18144022454295)) (lf 69823216607263) (lf 139103053717661) (lf 3244303)) (node (lf 29139809902597) (lf 12027664488512367419398) (lf 134156258181349) (lf 3211591)))) (node (node (node (node (lf 4764803079) (lf 3293533) (lf 4764803079) (lf 4764803079)) (lf 26940786663461) (lf 128106595147913) (lf 57731273498697)) (node (node (lf 46730922074131) (lf 138548666662936) (lf 46730922074131) (lf 46730922074131)) (lf 11289668611578937106450) (lf 101553901350691461298487312) (lf 132507192107217)) (node (node (lf 119309428007061) (lf 123157516910646) (lf 119309428007061) (lf 119309428007061)) (lf 4228341811) (lf 1008925627905638552) (lf 8523604031)) (node (lf 1318945) (lf 4362575921) (lf 140202833862871) (lf 3326241))) (node (node (node (lf 79790579942186610048679940) (lf 3244397) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 483373) (lf 5436448837) (lf 132506789404873)) (node (node (lf 99516339658901) (lf 1294366) (lf 99516339658901) (lf 99516339658901)) (lf 34638307680279) (lf 5839167571) (lf 2056437)) (node (node (lf 10404369013426501148690) (lf 117661166649416) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33538661785629) (lf 1810525) (lf 1024113)) (node (lf 53328528744465) (lf 1613893) (lf 53332690051105) (lf 3260715))) (node (node (node (lf 9887797121271134789636) (lf 3342721) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288719375) (lf 15906611405) (lf 13429788193594314162220)) (node (node (lf 47830433718279) (lf 1572928) (lf 47830433718279) (lf 47830433718279)) (lf 31339772813337) (lf 121510330671253) (lf 16577781943)) (node (node (lf 2213753419977885646860) (lf 139652339056726) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 1564735) (lf 123709890977949) (lf 3326211)) (node (lf 106113677893785) (lf 116561924391109) (lf 194620404039779) (lf 3162431))) (node (node (node (lf 2951695233922430500872) (lf 138548129792016) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 62125695672361) (lf 14966972615) (lf 13503584177088541343790)) (node (node (lf 100066162573463) (lf 126455112319016) (lf 100066162573463) (lf 100066162573463)) (lf 106115288719541) (lf 8191327264458147414166) (lf 8389615677)) (node (lf 34636696870935) (lf 96114251527134608856825886) (lf 53332690034775) (lf 3195157)) (node (lf 55528894275589) (lf 127008023060679) (lf 1892455) (lf 3342663))))) (node (node (node (node (node (lf 141838207991812) (lf 3293515) (lf 141838207991812) (lf 141838207991812)) (lf 56628003282983) (lf 1646665) (lf 495453140528414758)) (node (node (lf 1543675923) (lf 92369177608216) (lf 1543675923) (lf 1543675923)) (lf 91882494649641645491191824) (lf 16040714383) (lf 140203773452495)) (node (node (lf 13745439023113) (lf 105565196386356) (lf 13745439023113) (lf 13745439023113)) (lf 101717107875993) (lf 123709622509781) (lf 68726792364093)) (node (lf 2287540397372235497486) (lf 140200686117023) (lf 53332689936415) (lf 3211543))) (node (node (node (lf 1122313) (lf 3277151) (lf 1122313) (lf 1122313)) (lf 3837174991453258285064) (lf 8560262142083443769480) (lf 7584161893)) (node (node (lf 29139004497941) (lf 98966515908636) (lf 29139004497941) (lf 29139004497941)) (lf 270246767524986916) (lf 123709085556937) (lf 1085498367919587536)) (node (node (lf 7969822186296669536392) (lf 139650191573046) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4501284810151336230938) (lf 6376087635) (lf 1148555360443678942)) (node (lf 18144022437905) (lf 106115691323553) (lf 140202699612375) (lf 3309861))) (node (node (node (lf 110511187435657) (lf 3244399) (lf 110511187435657) (lf 110511187435657)) (lf 3288702989) (lf 7315497029) (lf 128108474212521)) (node (node (lf 116558702772373) (lf 109961766567966) (lf 116558702772373) (lf 116558702772373)) (lf 252231819058266134) (lf 14430150867) (lf 137455464251602)) (node (node (lf 1286173) (lf 138551887888456) (lf 1286173) (lf 1286173)) (lf 95509714830349899919687708) (lf 53332555767885) (lf 794689)) (node (lf 87046201075363972919787536) (lf 55530236715013) (lf 123710025212121) (lf 3244337))) (node (node (node (lf 25840603750407) (lf 92368640737296) (lf 25840603750407) (lf 25840603750407)) (lf 4228243471) (lf 6376005711) (lf 139104127590605)) (node (node (lf 30238650327047) (lf 1867876) (lf 30238650327047) (lf 30238650327047)) (lf 3825655833) (lf 9003002017000365523092) (lf 8389615675)) (node (node (lf 103914386186389) (lf 139653010145376) (lf 103914386186389) (lf 103914386186389)) (lf 69823350956087) (lf 139103322218709) (lf 3326217)) (node (lf 106113677861009) (lf 47834058006599) (lf 59930162274341) (lf 3350935)))) (node (node (node (node (lf 4630618117) (lf 3244369) (lf 4630618117) (lf 4630618117)) (lf 56628540203047) (lf 468418346611163204) (lf 135255904026855)) (node (node (lf 1812127763) (lf 109961363914776) (lf 1812127763) (lf 1812127763)) (lf 131953274978448) (lf 53331750412305) (lf 1974385)) (node (node (lf 252219172996677640) (lf 125356405981236) (lf 252219172996677640) (lf 252219172996677640)) (lf 106115288604825) (lf 123709622509721) (lf 1139548161054703804)) (node (lf 88521357615255) (lf 139650863194270) (lf 52232641437727) (lf 3162395))) (node (node (node (lf 40134925950983) (lf 3162467) (lf 40134925950983) (lf 40134925950983)) (lf 128105521225897) (lf 745551) (lf 57731139051561)) (node (node (lf 46732801155093) (lf 117658213859356) (lf 46732801155093) (lf 46732801155093)) (lf 103366442524820) (lf 132505178579089) (lf 1007715)) (node (node (lf 17044376608787) (lf 123158187999296) (lf 17044376608787) (lf 17044376608787)) (lf 33539064504349) (lf 4501428942933745877018) (lf 1148553160883421374)) (node (lf 53328528793617) (lf 106115288670369) (lf 122609976598687) (lf 3227943))) (node (node (node (lf 109961364504713) (lf 3252619) (lf 109961364504713) (lf 109961364504713)) (lf 7315234853) (lf 7315496973) (lf 1080992018976014504)) (node (node (lf 17044108140563) (lf 126454441230366) (lf 17044108140563) (lf 17044108140563)) (lf 104465954168982) (lf 1744981) (lf 16443547861)) (node (node (lf 33537319477269) (lf 131955623329876) (lf 33537319477269) (lf 33537319477269)) (lf 106115557138589) (lf 68725718556749) (lf 3195139)) (node (lf 123705863954589) (lf 55531042021381) (lf 1013431976714764496) (lf 3277107))) (node (node (node (lf 13825605775) (lf 109960827043856) (lf 13825605775) (lf 13825605775)) (lf 1450033) (lf 7449731143) (lf 69826572574823)) (node (node (lf 84022336846697872777953286) (lf 2080894) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339638497305) (lf 51682885648454) (lf 13946306041455445753914)) (node (node (lf 8117414157133615939724) (lf 139653278580836) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 34638307647519) (lf 139103322218653) (lf 3260685)) (node (lf 7084274890716363292816) (lf 56629748359175) (lf 486445941139210276) (lf 3293509)))) (node (node (node (node (lf 2508919334607006007301) (lf 3195229) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 10847144912192706764806) (lf 114912455614661) (lf 1908841)) (node (node (lf 1220629) (lf 125354526933016) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 101553901350691461298487368) (lf 7583965233)) (node (node (lf 119307817394327) (lf 139650057355316) (lf 119307817394327) (lf 119307817394327)) (lf 4228358203) (lf 119311307448473) (lf 2089087)) (node (lf 8191075032088930599054) (lf 4362592305) (lf 123710025195735) (lf 3178785))) (node (node (node (lf 40133852274697) (lf 3342691) (lf 40133852274697) (lf 40133852274697)) (lf 127555698237576) (lf 1794255) (lf 132506789404901)) (node (node (lf 46732801122309) (lf 131951865233436) (lf 46732801122309) (lf 46732801122309)) (lf 134153036538004) (lf 132506252353681) (lf 679987)) (node (node (lf 10404368998033204142098) (lf 138551351017536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738221977629) (lf 14967070931) (lf 1040497)) (node (lf 35736342732817) (lf 869299194305052832) (lf 9371950412022486253726) (lf 3162411))) (node (node (node (lf 42333143965709) (lf 3277179) (lf 42333143965709) (lf 42333143965709)) (lf 3984766962290204639244) (lf 14832738501) (lf 68726792429645)) (node (node (lf 30238650343447) (lf 1376296) (lf 30238650343447) (lf 30238650343447)) (lf 135252682399894) (lf 46734747664404) (lf 17114783959)) (node (node (lf 51129237020685) (lf 126458199326806) (lf 51129237020685) (lf 51129237020685)) (lf 105565801316508) (lf 105181121517887267174711324) (lf 3285391)) (node (lf 106113677910161) (lf 125907840344261) (lf 1013431976446263456) (lf 3277117))) (node (node (node (lf 26940249612297) (lf 125353990062096) (lf 26940249612297) (lf 26940249612297)) (lf 35737416622097) (lf 14027448519) (lf 69826438291503)) (node (node (lf 118208171548823) (lf 109962437656616) (lf 118208171548823) (lf 118208171548823)) (lf 4362543145) (lf 122609976631447) (lf 139654890217690)) (node (node (lf 52229017165847) (lf 138554572243056) (lf 52229017165847) (lf 52229017165847)) (lf 96111964126363120197550110) (lf 139103053652125) (lf 3260687)) (node (lf 55528894308389) (lf 12027736546106405347334) (lf 129757943210180) (lf 3227975)))) (node (node (node (node (lf 4764852231) (lf 3342685) (lf 4764852231) (lf 4764852231)) (lf 22542605918217) (lf 8560262142083443769540) (lf 57731273498665)) (node (node (lf 29139004465171) (lf 139648178307096) (lf 29139004465171) (lf 29139004465171)) (lf 1482805) (lf 123709085573321) (lf 132507192107185)) (node (node (lf 119309428007049) (lf 125356540198966) (lf 119309428007049) (lf 119309428007049)) (lf 4228341787) (lf 977398781112287384) (lf 69827243663455)) (node (lf 18144022470681) (lf 4362575905) (lf 123710025162911) (lf 3178789))) (node (node (node (lf 79791760533807327459983364) (lf 3309933) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 483375) (lf 6241787981) (lf 132506789404841)) (node (node (lf 117108525703317) (lf 92369580261406) (lf 117108525703317) (lf 117108525703317)) (lf 30239992635415) (lf 6107603027) (lf 2007251)) (node (node (lf 120407194837147) (lf 123158724870216) (lf 120407194837147) (lf 120407194837147)) (lf 68723570810925) (lf 53332555817045) (lf 1024097)) (node (lf 53330676293657) (lf 46734412161093) (lf 6510338129) (lf 3309867))) (node (node (node (lf 112710479126669) (lf 83572547584016) (lf 112710479126669) (lf 112710479126669)) (lf 7449485359) (lf 14832738445) (lf 13429788191944442740780)) (node (node (lf 47832447000599) (lf 1638472) (lf 47832447000599) (lf 47832447000599)) (lf 3825655861) (lf 9003002018649834406084) (lf 16577650871)) (node (node (lf 3394345040695296950284) (lf 125359358771296) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 35738356244535) (lf 139103053766869) (lf 3350935)) (node (lf 123705863938201) (lf 125358017413317) (lf 1876069) (lf 3211583))) (node (node (node (lf 2951695242168969052172) (lf 139647641436176) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 35737416605713) (lf 16040714439) (lf 13503584176538181550126)) (node (node (lf 117658348617879) (lf 131952670539816) (lf 117658348617879) (lf 117658348617879)) (lf 101717107974313) (lf 9076798002144061571222) (lf 68727732019293)) (node (lf 34636696838159) (lf 96114251527134608588390430) (lf 53332690034719) (lf 3227925)) (node (lf 10773348923201055662084) (lf 127008023109831) (lf 61029808365639) (lf 3162443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ba4bec3eb09dd 0x16d24bfc3f10b02 0x14de29b82d709ee 0xf8a4c0c4bd09e1) (w 0x1c4a4c1c6d10da6 0xaa2389c7150d7a 0x26161488715815e 0xd3c4c3c30b0565)) (q (w 0x1b5c2d684fa9313 0xdc410182c29317 0x1e7c3dd81ff0482 0x1d2c3a8874d0ea6) (w 0x37c084498d800e 0x1cb436c838a931f 0x1b1439349918e4e 0x19841ef49938d86))) (q (q (w 0x1b2c379870d09be 0x58c0a049958992 0x265e35b84f082c7 0x138627486bf09c1) (w 0x1b2c38686c509c5 0x3ac14882c489d3 0x1b2c378870c9333 0x267625e84d49337)) (q (w 0x3dc4cfc6d709fd 0x13f436185029343 0x140e2cd83fb09fb 0xb3635d82cd0565) (w 0x1ec24d1c0a70551 0x198448747b19096 0x234a4d2c913122a 0x269e4b2893703b6)))) (q (q (q (w 0x23d24d4c1d50251 0x4a24d5c30d0616 0x176c30249ad83a6 0x26c63788710935f) (w 0x20024d9c0c109c5 0x74c46549b590aa 0x12c42e749b783d6 0x26ee1c381949373)) (q (w 0x26c24dec3511361 0x174a4dfc3510d9a 0x1a0439449c18b4a 0x234436e86f1070a) (w 0x230c46788d311aa 0x27161c482ce9387 0x24c24e3c6b30bd9 0x272647a89290c8e))) (q (q (w 0x272e47a83071231 0x272c182830f11e5 0x221c181888c9397 0xaaa4e6c9cb1116) (w 0xff430949cf85be 0x14b4192813c93a3 0x274e11f813c8a5b 0x275649c89c51231)) (q (w 0x137a4ddc1d31375 0x146449749d787aa 0x14644b349d99252 0x146446549db9292) (w 0x1bc438749dd918e 0x26ce36989b293bf 0x6523abc7570eed 0x98c16141958396))))) (q (q (q (q (w 0xf54270477784ce 0x278e14583ba93c3 0x22c24f2c4b10bb1 0x273a4f3c8ad0a32) (w 0x16c427e49cf8522 0x27ae330871293d3 0x23c23adc75b0f19 0x1e364d58907061e)) (q (w 0x10c43df882b100d 0xd4438849ed8482 0xe1c1dc49ef8d9a 0x1d7c3e049f183a6) (w 0x131c27147c18482 0x22e44df88ba93e7 0x27de36c82d293eb 0x17b24fcc3870335))) (q (q (w 0x1b3438849fb8d6a 0x16c44d049fd86aa 0x1e2642787889343 0x24124ffc1cb117d) (w 0x23ca500c8f1060e 0x2806500830d0602 0x280e45283071151 0x28162128451084d)) (q (w 0x15de2bb86650e25 0xaca503c6f113f9 0x7ac4834a0986aa 0x7744974a0b921a) (w 0x72c4654a0d83be 0x194438941cb83be 0x2846379853a941f 0x284e11b864911d5)))) (q (q (q (w 0xb5250ac56b0b9d 0x1adc26b4a178db2 0x1efe3df82409433 0x286e0ea85a50bad) (w 0x10e250ec56f13f9 0x176423e853108ae 0x1d1444d4a1f8bae 0x288e14583b89443)) (q (w 0x27e60ed85a513f1 0x238c512c0f71179 0x28a636f82d4944f 0x1b345044a2b91b6) (w 0x192414582389413 0x7741a983ba8473 0x28be0238122945b 0x1c9a518c3d90bf1))) (q (q (w 0xe442f4a338de2 0x28de4278750946b 0x200a51cc0070f76 0x28de2188007146e) (w 0x200a51dc291054d 0x158c29d4a3d909e 0x199c2fa4a3f827e 0x290e14882c29483)) (q (w 0x17a23aec75f0eb9 0x2916269875f8d66 0x18a4523c1f70449 0x292637986c68c53) (w 0x292e2a580b509a9 0x293649883c31251 0x134a527c4bd09dd 0x2a44534a518786)))))) (q (q (q (q (q (w 0x29560e683b494a7 0x1d463a98751000d 0x1d4e15586b709a9 0x295e01d862f0821) (w 0x296648483c3121d 0x246a52dc0cd0211 0x250252ec91f0786 0x90252fc3cf078a)) (q (w 0x1eec1204a399472 0x298635a82c28f77 0x18a2401c8030861 0x2bc1554a638506) (w 0x294e0578a5294cb 0x219e01d803710cd 0x22aa533c3531141 0x134a534c1bf036a))) (q (q (w 0x1d2c0034a6b8a8e 0x152c26a474b8e9a 0x29b606d810c8e9b 0x1ca2537c3650591) (w 0xd741644a718de2 0x29d606c88c294e7 0x43a53bc6b709e5 0x18bc1134a798156)) (q (w 0x214c3c74a7b83ee 0x117622e84de8f1f 0x165421889b51045 0x29f6025812a936b) (w 0x174253fc0cd09e5 0x11642fa4a818b3e 0x11dc2e84a838bf2 0xaac35a85ea950b)))) (q (q (q (w 0x13cc3598604950f 0x125624a84129513 0x27b2545c55309a9 0x192a546c1310266) (w 0x143421084250962 0x132c2cb84fa951f 0xe142ce872a9523 0xd44374a938dbe)) (q (w 0x1a044894a958076 0x2a662d2872a952f 0x231254dca4d09ad 0x275606680d913aa) (w 0x27b2345c47f0d15 0x182233bc6750cee 0x14f42e74a9d8d66 0x2a8625385d8953f))) (q (q (w 0x296426b4aa38ad6 0x175a552c407097a 0x3e45154aa78b3e 0x128c2cd85d69553) (w 0x2ab61c388c09557 0x256c4bd859111a5 0x2abe38185ee92b7 0x2ac626b80970565)) (q (w 0x227254eca9d09e5 0xe141684ab38e66 0x226a55bc6d9156b 0x18944a14ab98e6e) (w 0x19843874abb8c6a 0x2af639989728e1f 0x184a55fc73d1245 0x1b6c30a4ac18daa))))) (q (q (q (q (w 0x2b1622a85d89587 0x183a3aec75d000d 0x167427e4ac78daa 0x2b2e36d86129593) (w 0xe420a4acd8c6e 0x18cc316896a959f 0x2b4e39b897a95a3 0x2b5649180eb11a1)) (q (w 0x181a56bc73d1269 0x1cdc49a4ad98bb6 0x2b762ce899e95b7 0x2b7e141828110f5) (w 0xfac570c5db0c11 0x2b961c289f695c7 0x25da573c3eb0821 0x109a574c87d050a))) (q (q (w 0x2a2a575c4b10c7a 0xae45544aed897a 0x2bbe39988ec9553 0x2bc655b88ef06a2) (w 0x2bc415886cd15dd 0x236a578cab711de 0x237416c8af105ca 0x159c2714af185ee)) (q (w 0x2bd6399891695e7 0xb3a57bc0b51515 0x17c43864af98706 0xbc417d888895f7) (w 0x2bc417888d895fb 0x2bfe3a088d295e3 0x2c0639386f50871 0xf4c2188a3d0fd5)))) (q (q (q (w 0x1cec3a28978947b 0x1d043a289769607 0x2c1e07a89c4960b 0x2c2646980eb1249) (w 0x1cba569c73d15a5 0x25b2396c72d0d82 0x1ba397c9470786 0x14342814b0b890e)) (q (w 0x2c3617e8ae48a07 0x2622587c301160d 0xb744c24989817a 0x29063648a40930b) (w 0x2b8a518c6cf1461 0xba45314ae38c3a 0x29be0758a6e94c7 0x14da588c6c90bf5))) (q (q (w 0x37c4ea45378d86 0x2ac63668ab093ab 0x1a3acc759000d 0x1d54003474f8e9e) (w 0x1d563db8240800f 0x9023dbc7b90481 0x1f3c14e42418f7a 0x1ef63e8829c8f73)) (q (w 0x10c214ec7cd0539 0x200421847cd8ffe 0x1f4640284308f9f 0x10c23ffc8070861) (w 0x20cc2ee44319012 0x201641b85dc9003 0x1772403c8310bb9 0x20bc2ee4809906a))))))) (q (q (q (q (q (q (w 0x20be42b86ee8bbb 0x1bba418c85b0ddd 0x2144377483390b2 0x1f7642987dc8ddf) (w 0x1e123b8c8530ee1 0x214c3d5478590a6 0x1fce42987f28f57 0x210a410c8531041)) (q (w 0x214c3aa483590a6 0xa76429829c8eab 0x17723e6c8530f99 0x214c37745dd90a6) (w 0x1dae42a876a8ddf 0x1e823bec8550ef9 0x215440b47a190aa 0x20de42a883a902f))) (q (q (w 0x1eda3a7c8550e9d 0x21543e747b790aa 0x201e42a88068f9f 0x1dfa3b2c84f0ec9) (w 0x213c3d1477f909e 0x1ebe42787ae8f47 0x1fda3f5c84f0fd5 0x213c40047f7909e)) (q (w 0x1e9642587a49003 0x1fb241dc84b1091 0x212c3b747ed9096 0x1f2642587c88edf) (w 0x1a3fcc84b0ff1 0x212c12040079096 0x1f4642587d08483 0x1fba3c1c82b0f05)))) (q (q (q (w 0x20ac3fd47ef9056 0x204641588108ff7 0x20a240ec82b1039 0x20ac3ac48299056) (w 0x1ffe41587fe8eb3 0x1de23f2c7e70fc9 0x1f9c3d447798fce 0x1e563f387948f53)) (q (w 0x1d9a3dac7e70f69 0x1f9c3ed47678fce 0x1e763f3879c8fb7 0x26523e5c7e70f95) (w 0x7dc54347e7886a 0x210e0fb85ee9057 0x21260fb89fb054d 0x212e19b83391171))) (q (q (w 0x213e31a862d1281 0x214614a82931471 0x214e1b280eb0589 0x266242ac6dd0c25) (w 0x21661b9885785be 0x109a42dc0b509ad 0x27b2213c4b10c92 0x17ac2f68249088e)) (q (w 0xb841768904932b 0x24241f5891093f7 0x1bc41c5872a950f 0x13141f687509627) (w 0x1ffa58ac4f109ea 0x252258bc58f0b16 0x24ea58cc96f0786 0x25ea4a6c94d0c56))))) (q (q (q (q (w 0x1c3258dc7410e76 0x128c2e74b1d8cd2 0x1a043074b1f8b42 0x2c8e1de84e69643) (w 0x2c9626084bf146d 0x43a593c0a909b1 0x25c1574b298152 0x28641544b2b89b2)) (q (w 0x81c1068a389433 0x2cbe378872a965b 0xada047c08f026d 0x82c56c4b318d9a) (w 0x43416082289667 0x2cde14b8a38966b 0x1bcc2d484cb147d 0x2ce6003878a947f))) (q (q (w 0x7844544b3b81e6 0xbf41584b3d90d6 0x27406d875c967f 0x2d06087810d015a) (w 0x2d0e068809d0211 0x2d04018802b0eb9 0xa641624b459686 0xb4a5a4c0d1168f)) (q (w 0x1b7c17e80fb0706 0x2d3604b84d69697 0x134a5a7c19d14b5 0x8641124b518a7e) (w 0x2d5636b8b2e96a7 0xdfa5abc53d141d 0x230a1bdc37b047e 0x23521bfc927070e)))) (q (q (q (w 0xdfe1bf8383070a 0x2d6604e80cf0211 0x1ae25adc6b70589 0xe1c5aa4b5d8bc2) (w 0x1c3c04b5f8b62 0x17ac0fc83d096c3 0x30c15b4b638bd2 0x2640844b658d9a)) (q (w 0x82c3044b6781a2 0x2dae1fd898a96d3 0x10525b6c57113ad 0x2dc601d8b6f8786) (w 0xeda5b9c209058d 0xbf41d84b75870e 0x2de617e82d296ef 0x6d45348b4b1151))) (q (q (w 0x2dde1c18b7694d3 0xc405683cf002d 0x354086401783f2 0x7344314b7b8056) (w 0x35c1624b7d83c2 0x6ac53488a096ff 0x1f4c1a24a69836a 0xdf412087e29703)) (q (w 0x176c10c47e3862e 0xff44d789729707 0x116c1ef4b8587ca 0x30c28484e2970f) (w 0x131c36988ab1252 0x2e2e3ac87a69713 0x2dd44774b8d8402 0x35451b4b8f86aa)))))) (q (q (q (q (q (w 0x43401082269723 0x2d2c4694b938056 0x2e5e0e68b74972b 0xa1c32e88370f89) (w 0x2e6e12484411733 0x2e763e688390cb9 0x89a5cfc2490882 0xf4412c8ba18062)) (q (w 0x20fc3e587ef050e 0x179c223865d1082 0x9245ce4ba38492 0xa1c3aa87c2974b) (w 0x2ea600985ee974f 0xb0a5d5c7cd1015 0x17a42f786b5043a 0x2ebe124865c975b))) (q (q (w 0x4c1e8875d0fe1 0x2ece17e82b29763 0x2ed6263850909fd 0x1b6c5dbc6811465) (w 0x2ee64918921124e 0x254c5ddc389165d 0x2ef636f80fb176a 0x2efe0868221058d)) (q (w 0x17bc5e0c013021d 0x36c3a781f90062 0x1b5c3634bc381a2 0x24ac49c84c70de2) (w 0x2ccc4994bc58d9a 0x1b5c519866d0d02 0x26d25e3c9351272 0x2dd44614b919722)))) (q (q (q (w 0xd3c1d882fd124e 0x96416443b186fe 0x96c1614bc984b6 0x12fc528849a9797) (w 0x195c1e48a44979b 0x2f460eb8b74979f 0x33c06a81f90ea1 0x126c01d810d044e)) (q (w 0x3563e688031016 0x2ed25b0cb610175 0x2f4e4a489750db6 0x2e0e1138b830bd9) (w 0x2f5646285b11271 0x270a5dccbb91249 0x2ee446e8bd79696 0x2f6e011860897b3))) (q (q (w 0x43c086809d1676 0x5c2f58223043a 0x5e02d8bd90bb6 0x43c260802b01e5) (w 0x5c05484d50212 0x2ebc3e187850ed6 0x165200bc7c5106e 0x208400b842b085a)) (q (w 0x2b6200bc57b0f86 0xa1c02dc25f04b2 0x5e2bd8bd9002e 0xa5c3a780db177d) (w 0x1dae1438ba70f8a 0x21fc45d81d7171d 0x1a044b941d792f6 0x1e165aa872d12ee))))) (q (q (q (q (w 0xada5c7c1d7070e 0x2f7e3668bdd86a2 0x24da5c7cb8f11a6 0x2b40874bc7978e) (w 0x2a45c74be18062 0x1adc5c7c4d5012e 0x97c12c8b330586 0x2f1c5f0876b04b6)) (q (w 0x15ec13780171686 0x1dae2ed85ea802f 0x17ac5e386b3171d 0x924121876b17b2) (w 0x5e2bd801704de 0x4d414d80cf0129 0x1f143a784c1013a 0x2c9209ac287174e))) (q (q (w 0x2e3e26a84d90792 0x2cac5f1c35111d9 0x10c41e488dd05fa 0x2ee45c7809d0eba) (w 0x4d412f825915b2 0x28da09acb7b17c2 0x134c26a83c9013a 0x28aa595cbe116f6)) (q (w 0x2f9e46e8be585fa 0x2caa09ac57b0269 0x2fa606b8bbf0d6e 0x90c59586b31329) (w 0x2fa409a823d0476 0x2ebc10e876a826b 0x165433e842d15b2 0x11cc3024b2b80b6)))) (q (q (q (w 0x2fae595846d17d3 0x1f0c41b8821106a 0x176c02d82870f8a 0x7e41e685ec97db) (w 0x165441289b50ea2 0x2fbe5d78bac936b 0xb0c06d86b51369 0x96c12c8b490592)) (q (w 0x165441387c9050e 0x2efc5d78bc28f93 0x2e9c3e28297106e 0x2d8a4dac42d050e) (w 0x21041fc8baf0826 0x7e43ae87f10ffa 0xec5d14bc38446 0x2fc62f585ed044e))) (q (q (w 0xb0c06d86b51786 0x96c12c8b490592 0x2fb43e4842d136a 0x43c2098bb08f93) (w 0x1d3c0fc80310bde 0x2efc5d780db01a2 0x2e9c3e28297106e 0x21045f749b5850e)) (q (w 0x43c209875d1762 0x2fc45a4822303f2 0xb2416180db0d6a 0x11b44da825b04b2) (w 0x2fb45ec87c90856 0xec1e847c98af6 0x2d843f8810f136b 0xc45e04bc38eba)))))))) (q (q (q (q (q (q (q (w 0x14ac0b08bc29783 0x2f0a5f6cbc1085a 0x4f42ca81610856 0x1d44416879117da) (w 0x2efc0688bc10eba 0x2e4c2f585ef0d6a 0x90c122876b17b2 0x1f2411e8249048e)) (q (w 0x5e2bd829f002e 0x43c08680870eb9 0x26d2123c22303f2 0x91c2f782271782) (w 0x1fac3e5828704b2 0x1f265ce88030862 0x2ee23e5cbc5126d 0x1f1c143805b17ca))) (q (q (w 0x43404380cd0ea2 0x26d611181f9021e 0x2f0e1a8834f1171 0x2ee417e8bc58766) (w 0x19f40c3860b06ba 0x22404c806907ea 0x1d3c3b887f3106a 0x9bc14387c50f86)) (q (w 0x1b341a88bb28ee3 0x16c5dc88ed106b 0xec01882210ee2 0x2dec084810d012e) (w 0xc41e68b828ee3 0x1f143e1874f0f56 0x2f4c4a943cd850e 0x2ee401d8b0d0f87)))) (q (q (q (w 0xf3412c805b044e 0x26d43b880cd019e 0xac21e6cb7b0f92 0x23b43b8c6cd06a2) (w 0x2ee43e4c2fd0f8b 0xf3412482430ed6 0x2e8c2f543cd8f96 0x1ad401d82230bda)) (q (w 0xf3406b8bbf021a 0x5c2bf8587026a 0x1ce42bd85bf0b82 0x5e3a187470e7e) (w 0x2faa09ac02117b5 0x1e2441b883b104a 0x4d407987870f16 0x176c086810f010e))) (q (q (w 0x1ea1e6c57b17b2 0x1ac21687cb80ba 0x11d43e548378b2a 0x1db43ba88370856) (w 0x2a45a28751105a 0x34406d810f17c2 0x1ea3e5c035021a 0x1d3c3ab800d00d6)) (q (w 0x1f0a3abc823104e 0x104c193835d0f0a 0xa5c03d83f902aa 0x1eec3fe806b1656) (w 0x2d843ba883d108e 0x9ec2bd87510eba 0x1d5c2ca85290a56 0x1de4420483784e6))))) (q (q (q (q (w 0x17bc03d865d00d6 0x20dc0fc8013001a 0x9ec3ab8595085a 0xd743c2475784e6) (w 0x1d4441e8baf175a 0x1ec5d887c3001a 0x11cc23a84131666 0x1f2c3ab842b08da)) (q (w 0x43c06680db01a2 0x15ec14f83cd021a 0xf36139827b006a 0xf2403d844f1489) (w 0x2f840c080cf1722 0x2e42227c035021a 0x1ec0068b6100ae 0x4340878181019e))) (q (q (w 0xd414f844f16f6 0x35c086400d879a 0x15fc2c3800c80af 0x17042df8017079a) (w 0x1ce439f87470e86 0x1b5c2d8872a801b 0x24e448c86f10712 0x29a200bc937118a)) (q (w 0x4321e6c19d0762 0x88c10e89b517b6 0x17145cd85eb0486 0xf345ec85db00b6) (w 0x249a227c26f002e 0x15fe5eb89c30b62 0x43c09a80871675 0x17ac5e08223021a)))) (q (q (q (w 0x16c2e28b9b0bd2 0xf34227857f0bb6 0x17b2227c26f002e 0x21c59d81f90026) (w 0x176c086810f026a 0xfd430245bf97b2 0x1e2c41d87f90cfa 0x21c249848f01e6)) (q (w 0x43408785c5026a 0x9cc2df857f0bb6 0x5c1e6844f006a 0x2d9445d40f384de) (w 0x1ad45cd85ea879b 0x4345df8bc90446 0x10f45d785ea889f 0x135426c82230d66))) (q (q (w 0x75c46a448f821e 0x15fe2d888bc83af 0xf422dfc5b111a5 0x11045d74757887a) (w 0x1fc43ab85ef0f0b 0x1f2e3a8875d107a 0x20de01d80310446 0x22f241dc73f11d9)) (q (w 0x23bc4dacb55070e 0x1cfc39c8bc71076 0x16fc4bd4a698e8e 0x29a42bf88ee8b7f) (w 0xd741614a698e72 0x2b2e1fe8aca9657 0x25244ba8b838c7a 0xc841be4b9192f2)))))) (q (q (q (q (q (w 0x2eb634086aa9747 0x176c2f44bb98c7a 0x1d1c53480f29783 0x20f2079c7390e7e) (w 0x123c0678a698ea2 0x123e5f08b7b0212 0xde45e9c13b0315 0x126c11e842f08d6)) (q (w 0x291421e83c3050e 0x10b45e64bd79736 0x9740c5813b085e 0x203c5eb823f04b6) (w 0x1d443f087910f8e 0x2dec247809d0152 0x33c41b448f97c2 0x20de5bd8109021e))) (q (q (w 0x1f2c10c803b044d 0x1eb414382430ed6 0x2e6c3a8874f0f8e 0x2ea60fc8ba88f97) (w 0x1abc21e852f01a9 0x88423585eb0bde 0x33c08681890446 0x2dec3e5808d0112)) (q (w 0x2265cd88371752 0x21043a582471741 0x2ee448d408d9072 0x35649389231242) (w 0x354248848d1005 0x2d843a8813317ce 0x2343c288371752 0x6340c580cd019e)))) (q (q (q (w 0x96c12c825d00b6 0x1714245848f0112 0x6ac137829f16f6 0x23617e87708113) (w 0x33e217842d0935 0x3560668be711b5 0xd40d58189821a 0xd422740898112)) (q (w 0x22406b810d0b8a 0x1ce400680f30356 0x363a187470e7e 0x226222844b0bdd) (w 0x206c04e80990aad 0x3ce40187d10ea2 0x2312123c2491731 0xb5c16880fb05fa))) (q (q (w 0x1f04420444f8dbe 0x13445d8446b975e 0x12462e1800c891f 0xaba3c2cb891255) (w 0x20de17e87cb9786 0x9740c647858f0a 0x112c2f4418d84b6 0x2e66340872c9713)) (q (w 0x25dc4bd89730b7e 0x2e865ea8bc69737 0x2e6c396866d1665 0x25ec46985bf070e) (w 0x25c5d08bdf1773 0x624086810f01ae 0x1b4c4a841898446 0x14fc2a08784978f))))) (q (q (q (q (w 0x15343c245418a7a 0x25c2a080f30a8e 0x42401d80310056 0x2e522a0c53d021a) (w 0x155a2a6c017106a 0xf4404c87eb1032 0x17ba2abc4d1091e 0x15342ab818d048e)) (q (w 0xd404b842b085e 0x150401d80310056 0x35446d810d0212 0x17b206ac5bb0312) (w 0x1ad414c803b091e 0x2e4c5df810d0212 0x26c4477418d8112 0x23b43668351048f))) (q (q (w 0x63406b8ba10a7a 0x1ce4248818901aa 0x1832006c743001a 0x356340863d07fa) (w 0x139a0c4c5db0269 0x12d4211418d898e 0x25d443f863d07fa 0x572248c9791292)) (q (w 0x1d1c0064541865a 0x153601d8412801b 0x17ba2abc6590bdd 0x1cfc00647858e0e) (w 0x29b60158a6c801b 0x13525c9c011044d 0x239a049c09d0126 0x16c45de400d801a)))) (q (q (q (w 0x2e564688979128a 0x2e1425a863d0845 0x25dc4a3887d12e6 0x2ef63668bc6970b) (w 0x23744768351167d 0x2d9259fcbbd11b6 0x1ce44774b6586aa 0x2ef447689b1177f)) (q (w 0xfe25e3c8dd17c6 0x1cfc5e343f9891a 0x24e25e3c7470a7a 0x1ce449b8bcd940e) (w 0x15245eac53d1156 0x1f2446d4bd78a96 0x20dc598892497b3 0x2f645eb4bdb9786))) (q (q (w 0x2f5e5e385490e8e 0x21925f2c73903ad 0x25e25f2cbe5051a 0x42406b8be50e72) (w 0x26c401a8b31012e 0x23b25f2cbc311da 0x2f965f28be78d9a 0x1abc5f5c3270f75)) (q (w 0x4dc1a6865d0bd2 0x13440f98203057e 0x43c115822901ae 0x20f45f28b35021a) (w 0x1c3a887930fae 0x29b45f08b4317aa 0x151c2a5853f17ae 0xa7c3a38bc70a92))))))) (q (q (q (q (q (q (w 0x20f629e800d0e86 0x20f259ac1bf11b9 0x1640b0483d8b86 0x2f1e3a388dc9687) (w 0x25225eac73f1779 0x91c4764bd79362 0x2cfe1c88b3e97cb 0x1cfc39c8be317c9)) (q (w 0x23455b897a97db 0x2fc646d8bef85fa 0x2f565ea8bed178d 0x291621e84411489) (w 0x2fb63a3873f126d 0x2e125f2cbc317c9 0x2cec5998491136a 0xef4049858708e6))) (q (q (w 0x2a426c8109171e 0xac0138be117ca 0x2e12049c57b006a 0xef43028491137a) (w 0x1364359846908ca 0x171405484d5171e 0xac0138be117ca 0x2e6a049c093006a)) (q (w 0x1246469897b070e 0x35c114820b17be 0x2a45e18bb311b6 0x24c086810f012e) (w 0x1d0c39f873917ce 0x2f1c5ea883d001a 0x1ff410583f88127 0x2d141148b710822)))) (q (q (q (w 0x25c39f8bdb14da 0xec1e1810f1652 0x345ea8bc70126 0x248c146886a8127) (w 0xf361e6895287f3 0x75c43f828d12f1 0x23b436689b103af 0x6d439f87391786)) (q (w 0x24c59a81bd0356 0x2d545cd40938e86 0x26f606b82c68b0f 0x2d2c4768b2f11a9) (w 0x2cd646d837f0dbe 0x2cee47689b50799 0x3341ae85870f85 0x2d8c35a82c70586))) (q (q (w 0x1fa411281f30cba 0x4f40b045879072 0x197411e825304aa 0x1e442c3821f0bde) (w 0x2d9c3a587511072 0x2cea5a2c02b0062 0x2ccc5a24b3b9786 0x10ac217847307a2)) (q (w 0x2d9c3a587e90af6 0x161a5c2c0310056 0x9540b0458795c2 0x87c2f7865d04a6) (w 0x10b429583d10b0e 0x20e45c283f50b2a 0x1d2c3fa88230fd2 0x2cd459d8b670e9e))))) (q (q (q (q (w 0xf4601580310af6 0x218c1a8828d0765 0xbf45a588ed172a 0x22822c3c8db06fe) (w 0xf342d888c90aea 0xf365e188ed1676 0x41c0af831f0279 0x57e35a82c70586)) (q (w 0x7cc02c865d16c6 0x10ac01a8031044a 0x277c5c84595885e 0x165410f85ef0ca2) (w 0x2ccc5a285bf06a2 0x2ef4215842f08d2 0x1d443c888390ed2 0x2d9c3a587e90eae))) (q (q (w 0x57a2cac0310056 0x110c2f785e9043e 0x165424d80cf0882 0x20343f487910eae) (w 0x2d9c3a7874b0ea2 0xf442c385c5079a 0x33e018802b006a 0x57e46d8b4b1179)) (q (w 0x26d44a88bb5128d 0x16fa1e6c7c30dae 0x25c10583cd17ba 0x4340878229019a) (w 0x1ce45e380cf02be 0x23b2067c73f177a 0x35c084809717ba 0x2ef40678bc7167e)))) (q (q (q (w 0x1a1451940cf8e7e 0x236c1bf844e82bf 0x82c5ee8490879b 0xf340878229012e) (w 0x236a1e8c03b177a 0x2f1c1e88bef00ae 0x1cfc39c80cf0076 0x20f400687430e8e)) (q (w 0x2e8400b400d8126 0x15e2bf89b4802f 0x23b2049cbb911de 0x25c0548bc31662) (w 0x2fc404980d70212 0x345e3873f0e72 0x1ce400b400d8e86 0x6ac0df87430e7e))) (q (q (w 0x15c0eb4017801a 0x1d0c39f83cd1772 0x6f40d581bf036a 0x3639c8017001a) (w 0x239a00bc7f71005 0x18b4473400d801a 0x9e43df400d801a 0x34471405784e2)) (q (w 0x24e0a4852e801b 0x1c22067c4bf09a5 0x90c12285eb0d5e 0xf1c20841d78492) (w 0x2ccc2378608878f 0xf3610585db0c3e 0x138c272845707bd 0x2d645f0875087a3)))))) (q (q (q (q (q (w 0x12fc5a8444396f6 0x12461aa8b30889f 0x15fe06683e50a09 0x161e451834f0561) (w 0x165650283e30849 0x28ca2dfca490871 0x15c44cd47578d12 0xfa45f445718cca)) (q (w 0xf0432b85e88f87 0x195e22c83de8783 0x20f61b1820f0585 0x1812464c211058d) (w 0x19f24a8c46908ca 0x169c27d49b5908a 0x35636b80d4940b 0x1362590c63f1641))) (q (q (w 0x3ba598c3cf015a 0x175a59ac0070f16 0x1bc0cb4b3b893e 0x2d163a08900967f) (w 0x13ba5a5c73b1205 0x159c2704b518af6 0x2d9e330870c96c7 0xfac5bdc3c30821)) (q (w 0x2e4633186ac970b 0x2e5647d862711fd 0x23f25cdc0eb1301 0xf4a47ec8f70c46) (w 0x1a225d0c74b0fd2 0xf0c5934bb58906 0xd4c2ba89b0964f 0x34c06e875c9773)))) (q (q (q (w 0x200c2188b15177b 0x144c1ec84de962b 0x27ce28389f297ab 0x1c4a5edc6d905a1) (w 0x12c43564be58ace 0x2c9e2a98b268d5b 0x17aa5f3c75f09ad 0x2cda30cc5db0c32)) (q (w 0xb241628b49041e 0x166c24f85ce966f 0x2fc625885d697df 0x149c26a4bf38a1a) (w 0x37c27945278a42 0x278e18489e297eb 0x422594c1b51651 0x14544d94bf7814e))) (q (q (w 0x12c428685ce9367 0x2fee25b85d497f3 0x1b545fec6810e4d 0x131c28589a097ff) (w 0x2a162cd8a849803 0x300e34285a10e59 0x2cea602c30b0769 0x2d41544b3b8b36)) (q (w 0x30261a98712980f 0x492605c28b13e1 0x49a606c30f03a6 0xd4c3884c0f8096) (w 0x26c2609c6c91823 0xc241574c158d76 0x30661ec84e4982f 0xc2460dc6490465))))) (q (q (q (q (w 0x16cc3964c1d8516 0x1bc450e45b38d0a 0x30863658af2983f 0x14f4611c6650e19) (w 0x309e0f583b4984b 0xb12517c1d1145d 0xa4406b8c2985ba 0x74402281209857)) (q (w 0x30ae1b98c2a985b 0x17d2617c1e50ba9 0x2bc26b4c318cc2 0x198433283de9867) (w 0x30de01b810c986b 0x306261cc6890e4d 0x1b2c5b64c198d9e 0xaa25b6c4c70a12))) (q (q (w 0xc3c0904c3b8682 0x30fe0f38082987b 0x2d9a620c6850e59 0x1b143884c438d92) (w 0x2b165628712988b 0xaa2623c1eb0ba5 0xd3c60b4c498522 0x31362d285d49897)) (q (w 0x48a5b3c6f116cd 0x165c5084c4f812e 0x1c3e364870e9423 0x14ea5dcc6cb1771) (w 0x1c32628c5990dea 0x114422a84df0d8a 0x1b8c35c4c538d96 0x315605e81248dc7)))) (q (q (q (w 0x27aa02fc05f0109 0xd543874c5786aa 0x12843554c598de2 0x316e1b98a268943) (w 0x2a4a62ec4cb09fd 0x1afc2fc4a938de2 0x3186258842898bf 0x2d9a631c6df05ad)) (q (w 0x99433e4b678d92 0x159c36584de98cb 0x31a62b3899a98cf 0x31ae06086d30569) (w 0xe8a636c6d10569 0x12c0944c6f8502 0x57a639c51918e3 0xe2416b415f8b42))) (q (q (w 0xd5415b4c758db2 0x31e64cb82c698ef 0xb1c1af80871471 0xb4241ec2c3107a) (w 0x13741f14c7b8dba 0x31f636a860c89bb 0x183c30886db0801 0x112c290843098ff)) (q (w 0x31f63408c7c9903 0x320e1b6837113d9 0x2bc45589fd120d 0xd544554c858152) (w 0x18241328212990f 0x76c5ba4c898c0a 0x28c05b875c9917 0x156c2658a10991b))))))))) (q (q (q (q (q (q (q (q (w 0x265e4cb82c49423 0x1b2647c19f17ed 0x1b618282cf01ea 0x2812428c8510551) (w 0x4aa502c6d70996 0x146a648c04b0a2e 0x11e0908125008e 0xa4414a80151669)) (q (w 0x324e26882a9055a 0x275a42ac63b10a9 0x2dcc0ff49d78aca 0x1eec3ac87a301da) (w 0x121c3444c958f7e 0xb1c01284f2992f 0x11941fb4c9981da 0x32763ff88329937))) (q (q (w 0xb5264fc3c30bd9 0x15ec3964ca181f6 0x10a625a84289947 0x2cba652c035021d) (w 0xed2653c6d70b3a 0x142460c4ca983a6 0x1b545384c19898e 0x19b46514cab8d02)) (q (w 0x1cc436285049947 0x32b636a872a8e63 0x1846308847718fd 0xeda657c3851445) (w 0x1762658c35d04de 0x12c4289856903ca 0x128634284a09967 0x283a4f2c51913c9)))) (q (q (q (w 0x11843344a0f8652 0x29f628c8a7c996b 0x494090804b0a35 0x32e61878ca8996f) (w 0x48a65dc1d51381 0x31145794cbd8096 0x2bce36585150ace 0x311c23cc4790bb1)) (q (w 0x1ba435c4c4583d6 0x12c428985d8997f 0x2d5e1948b569983 0x2b12516c26f1459) (w 0xd4c3874ac58ad6 0x331625b85d69987 0xd4c2bb4cc783d2 0x13843678b869993))) (q (q (w 0x1372271c4e302e2 0x186c57044dd88ae 0x62630d818895c3 0x2c825c3c28d17a1) (w 0x1b3c5ea4b218daa 0x2f562298c5297a3 0x1daa3f3c55f0fcd 0x1a545cf4c538c36)) (q (w 0x29b61718a6c973f 0x2dc25f7c50d17dd 0x1b5c3ab4b718c5e 0x332e35d82b08eaf) (w 0x235a666c6cd0561 0x187c59942f785ee 0x2f3e2a78bce9667 0x10c2522c43f1489))))) (q (q (q (q (w 0x17b2667c53f0a8e 0x315a668c5db03ee 0x2aec47e4c578ade 0x2a5451a888e91fb) (w 0x2aee30d8cd0946b 0x21245288b571085 0x5c2669c62b05e2 0x286265ac713196a)) (q (w 0xbcc1544cd585e6 0x21c09a8a3899af 0xaac153825b062e 0xa4452182c7044a) (w 0x9141534cd98416 0x82c1488cd9044a 0x336400482aa99b3 0x187c66cc2270522))) (q (q (w 0x19f266dc5db0416 0x337642387bb0caa 0xaaa66fc8050d71 0x15bc4554ce183fa) (w 0x1bcc2b189fc99c7 0x339622c87128ac7 0xfac26280d309e5 0x1754258851e898b)) (q (w 0x1b645dd4ce78ba6 0xc5c18c82c29777 0x96c530860699d3 0xfac3024ceb84be) (w 0x258459988f899db 0x176c6764cef923a 0x33ce06f810a99e3 0x1ccc4bc4cf585ce)))) (q (q (q (w 0x32b2569cad312ee 0x1b643634cad8de2 0x144c2e74cf78de2 0x15bc65a4cf98962) (w 0x28344b6895f06a6 0x1d1439e87431262 0x2c3c4694cfb8d1e 0x245444e892512f6)) (q (w 0x1ad417682aa99fb 0x1d0c621897899ff 0x340e39f897a9a03 0x13bc06983f1146d) (w 0x208c2c94d059302 0x13ca684c7cf1a0f 0x132c2824d0b87d6 0x150c2694d0d8dae))) (q (q (w 0x1d745d08d0f8862 0x39414c82c69a23 0x3456132867e9a27 0x345e3a5877b0171) (w 0x104a68cc30d196d 0x346e1f38a4f08ce 0x127268ec2430401 0x2e3268fc27d04f6)) (q (w 0x90c05680af013a 0xec11482270216 0xb9406f8c78971b 0x14540f5812a9a43) (w 0x349639988ee9a47 0x25da693c3df09cd 0x25ea694c73f0e86 0xc2c6354d2b8e72)))))) (q (q (q (q (q (w 0x34ae39f8d2a9a5b 0x2592697c73312cd 0x93c32e4d318e66 0x34ce35985ed0bd2) (w 0x345a23cc4790ba5 0x34d606f80e501da 0x34de255856d0ba9 0x34e61c18303059d)) (q (w 0x1752633c50718cd 0x2a6269dc49f0b42 0xc0c55b4d3d870e 0xbc4057882a9a7f) (w 0xb0c01080f09a83 0x19544f640f1858a 0x350e2f685eb088e 0x2a4636d83fd1521))) (q (q (w 0x351606c858b09e1 0x351e3ae87fd07ed 0x434084801d015a 0xf2c26b4d4996b2) (w 0x1fd43e7874f015a 0xb245a4802507ee 0x162c5fa8d4902f2 0xb9c06c84bd1302)) (q (w 0x16242c689ec8797 0x1c5614987149a93 0x352e06c81a90219 0x1d646a6c7b30429) (w 0x227418389249a9f 0x354e034818a9aa3 0x8c26aac63b0c1d 0x12442f4045808a)))) (q (q (q (w 0x17ac223865c9aaf 0x35660fb85db19a2 0x1efc3c8826b17a5 0x1d825e9c7590ea2) (w 0x2e2c0ff4d5b8e96 0x2e3c2918c9c9717 0x1ad43034b8f8d72 0x26644414c9d858e)) (q (w 0xd741c283871116 0x339622b8ce49abb 0x22826afc1f70555 0x235a6b0c1a70362) (w 0x143c2ec4afd95fa 0x14e40a14d6383d6 0x16341f384ee8a73 0xfb464688049acb))) (q (q (w 0x21c68b4d6787d6 0x16042be88029ad3 0x35b619b8c069ad7 0x35be3a2873d126d) (w 0x2846b8c3bf146d 0x12f457684d30166 0xb526b9c3ed07ce 0x145c2704d758dba)) (q (w 0x35e6171800c9aef 0xa4416e80df0589 0x35ee31b860e85bb 0x35f640187f707ed) (w 0x290a6bfc2e50449 0x35c1644d818416 0x69c0864d838416 0x361e057810a9b0b))))) (q (q (q (q (w 0x8a2690c20b1a41 0x17626c4c2e50416 0x1b543944d8b83da 0xb1c35b8bf49b1b) (w 0x364657888d69b1f 0xad26c9c329056d 0x365e3668d958602 0x2fd26ccc30118d5)) (q (w 0x319a5adc0df16b6 0x13b41644c67898e 0x94c2f54d9b95c2 0x1d743fe4d9d8496) (w 0xe3c16b4d9f87ea 0x368e1e18cd09b43 0xfa6d2c1f50455 0x3b454e4d5b9ab6))) (q (q (w 0x366c6904a9d87e6 0x3346274da78416 0x313e25e898109aa 0x8926d4c03b0455) (w 0x1d643d94dab965a 0x2bc50c4c899912 0x2fc09242eb85d6 0x36be0fb82a69b5b)) (q (w 0xa9a6d8c0d10211 0x141c2e84db38526 0x36de2b48db58b3e 0xf0c6dcc543019d) (w 0x7cc13c822a9b77 0x2eae5d5849c9b7b 0x36fe069809d0215 0x37060fc83cf0bd9)))) (q (q (q (w 0x8346e1c3f315c1 0x37162c68430841b 0x2a0266ac0af19a9 0xec20a4a818a1a) (w 0x174625985d09b8f 0x37263dd82090ea1 0xee26e5c35d0e59 0x6c6c74dcd8606)) (q (w 0x1d7200dc0df003a 0xc7c09c4dcf804a 0x37361c18dcc8273 0x30226e8c06102e1) (w 0x12dc3544dd38ade 0x375e35786069bab 0x181a6ecc0390825 0xa9a6edc26104d2))) (q (q (w 0x3c26eeca43043a 0x144460740f19672 0x7dc2ed8cd89673 0x377e2888c7099b3) (w 0x271a6d6c1dd1b59 0x1b242fa49c78786 0xac06e810a9bc3 0x379601282289bc7)) (q (w 0x35a26f3c3f7003a 0x12f44c084ef0046 0x240fc822a9bd3 0x37b62d28bba9bd7) (w 0x6a60d480d90211 0x134a6f7c46d09e5 0xfcc2794df19742 0x33a6f9cbbd0eba))))))) (q (q (q (q (q (q (w 0x1fc421883d30a42 0x25cc60f8974819f 0x14ba6fac961116a 0x1ae42478df78646) (w 0x341432e86ed0bd2 0x2b46f988410bb6 0x134a247c4bd013a 0x2cb25c4c3c91712)) (q (w 0x41c6de8229091e 0x123e04e80ad1302 0x22826fccc7511a5 0x37ee45488bb18ea) (w 0x22dc5818c1f1609 0x11bc33e4dfd92c6 0x314c10e8ad915c2 0x16c420884d175e))) (q (q (w 0x38066f9873b1bff 0x176c5c4809d015a 0xf4c6874e03897a 0x169458d4d0f8fe2) (w 0xd541234e0591a6 0x17547028e078d9a 0x232a702c73b0962 0x3814677896718ea)) (q (w 0xe8c33e819d1bf6 0x1ef418e8319047e 0x155421785230d72 0x37cc3ac881f109a) (w 0x176c29e829f05ee 0x208440a4e098e76 0x149c23685550b26 0x3824069898109e6)))) (q (q (q (w 0x135422281a90e76 0xbdc25e84d7079e 0x382629186b89043 0x2fa2410c20d1041) (w 0x10c45f4cd0507e2 0x6cc2a28109177a 0x176c10687411042 0x135c1e784d5088a)) (q (w 0x10e2410c2f7097a 0x158c67385770b46 0x25ca2b1c1cf06aa 0x14f426785630e82) (w 0x169439d89748ac7 0x21e40ec8bfb0aef 0x22d40d9810f006a 0x20844b088cf0ac6))) (q (q (w 0x12f426a853d0352 0x31d45a54e0b85ee 0x23cc17b81a9117e 0x2e946294e0b9c16) (w 0x13cc111852708da 0x38040698dbf1302 0x135c1e784d5088a 0x2fa44014ba5897a)) (q (w 0x1ae25f4c4bd0ea2 0x314c4ca86ff0536 0x2604279822308da 0x150c5f480d31b7e) (w 0x11142ed820d174a 0x12f426b83cf09aa 0x1a3c410429b84e2 0x21ec25984228dff))))) (q (q (q (q (w 0x36fc279803507ca 0x37f2410c4bd01a6 0x20825d2cbe90a8a 0x258c5d28dbf004e) (w 0x1f4440d85549043 0x192c3a28820974b 0x177c2ed820d0dfe 0xf3c26a8445077a)) (q (w 0x1bfe17b84bd09ae 0x13ac325868f1c15 0x2fea410c5df0206 0x21e41f281d916a2) (w 0x43c01380350846 0x12c42b188b50366 0xef429e810309d6 0x233c25e84d509ae))) (q (q (w 0x25c22b1c2f70352 0x258441085630e8a 0x15dc67345638dfe 0x21e44b088cf03b2) (w 0xa0c140829b12e2 0x40c27584cf0ac6 0x12f426a853d0352 0x207c2aa429b85ee)) (q (w 0x13cc2778bbd0a4e 0x12f426a84d7088a 0x108c258851c8ac7 0x1b545194577884a) (w 0x21fc43e86ff8d02 0x21e636e8bb69043 0x76446188d311aa 0x208639d8ce71042)))) (q (q (q (w 0x21d25a8c4eb099e 0xd45a8851d0852 0x158c2bd81b3021e 0x133c2bb83e509de) (w 0x14f40d4810309d6 0x12f426b83bd09aa 0x10bc2aa44298c7a 0x158c5dbcde716a3)) (q (w 0x2ef40d987fd103e 0x10a4013810b021e 0x12f426a84d7088a 0xf3c1e187410bfa) (w 0x37f2214c4bd09ae 0x207c5db4e018e8a 0x37b44684bb78ffa 0x2c0c58289631246))) (q (q (w 0x6a42148e0b8e8a 0x15ec41088e48853 0x9c2bb83e509de 0x40c27583a1021e) (w 0x14f40d484cf0c7a 0x12f426b84d5077a 0x10a470587410502 0xa6e17b81a90536)) (q (w 0x6cc39d8e071159 0x12f426a853d021e 0x12dc0ec85d88853 0x1d043978429152a) (w 0x147c26a853d0bbe 0x231c267810309d6 0x135c1e1893f0352 0xa6c0d48e0b097a)))))) (q (q (q (q (q (w 0x11b43e6429b85ee 0x20543a085548853 0x135c26a84450852 0x20862938747097a) (w 0x260427981090366 0x12f43a3829b019a 0x3745f4429b85ee 0x6cc2a2810901a6)) (q (w 0x12f426a84d7088a 0x10c43b38040952b 0xa6e14d88d69c0f 0x23b2706c5a517f5) (w 0x22ea707c7410922 0x383c45488b91776 0x234a707c73b0e82 0x1d0470788a10922))) (q (q (w 0x1a3c04b848f0af6 0x2a43a08be91a8a 0xa6c056820d013a 0x12f417b85db1712) (w 0x2e1601d8b84891f 0x1a3c24787411c05 0x2a47008b850536 0xac6f2448f8536)) (q (w 0x37965de875d09e6 0x8fc130834b0745 0x41c6de82290432 0x11b41fb4e03820a) (w 0x380c4c08e0f89e6 0x1d443a787d50f5a 0x2746f287fd0152 0x379a708c4bd015a)))) (q (q (q (w 0x12f44c084f308da 0x3743a08e109c27 0x12f46f287fd1c26 0x2602708c09d015a) (w 0x1eb42a185211c06 0x1d443a784310faa 0x291452b83ed07ce 0x38445b883c314a2)) (q (w 0x2a414f84bd1bca 0x25ca701c09d015a 0x1cb2708c8b50922 0x25ec34085a50712) (w 0x32aa709c92511a6 0x228445d8e158712 0x384470984911152 0x259c70a89609c23))) (q (q (w 0x384448e88cb12ca 0x260406c873b1c23 0x384270ac0a9012e 0x1cec707809701b2) (w 0x12f43ae87fd1c2a 0x383e04e80ad0152 0x37401583a10219 0x164a707ce031c1e)) (q (w 0x1d047074e11904e 0x1d74409849c9c1f 0x291452b83ed07ce 0x2b47078b710786) (w 0x380c140868f013a 0x291429080f29c07 0x12f45b88a5107da 0x3802079c46d015a))))) (q (q (q (q (w 0x2a417b848f1c06 0xfda247c7470536 0x380e3fe84311b76 0xd542b789b11695) (w 0x1d747014b4b8d9a 0x23e45a58b449c1f 0xa6c05488a5168b 0xf24269429b891e)) (q (w 0x333c70ac431091f 0x1d1c14d4e178eba 0x82c6898a368537 0xf3c00d8d7d1c33) (w 0x33d429384450786 0x2fd423684d509ae 0x386e06f8981097a 0x33743dd81f318a5))) (q (q (w 0x1d441af836306ce 0x33761068da71666 0x2dc40798a451c1d 0x274056846d1a8e) (w 0xb241ca822881e7 0x3cc53682090056 0x386c056809d19ba 0x260425e8bf508da)) (q (w 0x6c703439581be 0x11141e183cf0376 0x135c4c78cf50a4e 0x12f45fa846d09aa) (w 0x2d12522c0df1302 0xfcc5c487511ad6 0x260425e8bf50bb6 0x229404e80ad01be)))) (q (q (q (w 0xa6c1ca8a450152 0x2d2c4804a6d85ee 0x333c21888f9179e 0x1d746a38a510a42) (w 0x260425e8bf508da 0x229404e80ad01be 0xa6c1ca8a450152 0xb221caca6d05ee)) (q (w 0x6c012810d0732 0xa6c06f8bf5072a 0x2be214dc4bd05ee 0x24dc1cac8d305fa) (w 0x23446d4399924a 0x108a522c39911ba 0x150c522464b8c96 0x364066829b09aa))) (q (q (w 0x321a522c4bd1302 0x37dc3de4a6d86a2 0x2c344554b458d62 0xada5a5c8bb1152) (w 0x33763668c8794da 0x2d1435c4df7812e 0xe642a18e078dca 0x2fa452280a91bee)) (q (w 0x176c6e08b890eb2 0x33414d829f097a 0x260406c80dd01a6 0x249c36e8b78948b) (w 0x37de1bf89b112ea 0x29b43668b4b179a 0x14f406685550e72 0x37b449c4e1d8df2)))))))) (q (q (q (q (q (q (q (w 0x387e4978919118a 0x1b3470f83511bed 0xc7618e87bc9bef 0xbf449186650871) (w 0x27bc3898ccd0de6 0x199639b88dd06a2 0x388636e838316f1 0x38742a586651bed)) (q (w 0x14f406c80cd0536 0x2ef440f84d5088a 0xf3c6a3842f08c6 0x34c06e84d70786) (w 0x12f42778a451302 0x37de25985d48ccb 0x1ccc70ecc751271 0x24644628e23926e))) (q (q (w 0x2de436e89749c4b 0x12cc5854b79961a 0x16944fc85d50e5a 0x38844694e2783b6) (w 0x38864b98925126e 0x246c4938e271239 0xdfc714cb791186 0x38842a487331c4a)) (q (w 0x135c29e83c30cca 0x33425e829b09aa 0x1996522898101b2 0x89c11582590431) (w 0x25c14d8cdc9c57 0x2afa716c6650152 0x230c4358927170e 0x23741bf834f16f2)))) (q (q (q (w 0x11c403d87331696 0x2f3c707805d08ca 0x38ac0f98e2d1c42 0x1d3c3a587ad0ed2) (w 0x2a40568105020e 0x37406c8a450cca 0x260427780cd01a6 0x199617d829b097a)) (q (w 0x24bc5fd84b30c95 0x2472325ca9b10da 0x291648d886b1bee 0x192e29e864b011a) (w 0x2a6c4368df7125d 0x67425e84d50a7a 0x3fc58688ee9537 0x7140b98733148a))) (q (q (w 0x14f42bd84eb0aaa 0x259255fc5bd033a 0x2a2c4a3887d1bee 0x20543258a9b157e) (w 0x16f421887cd0f3a 0xd41f2846d033a 0x36fc2798109004e 0x14f41de8be901a6)) (q (w 0x40c26a84d70a4e 0x19942bd829b0bbe 0x37045c2820d0bfa 0x12f417d85db1712) (w 0x249c60f891c8c97 0x29b470f8bb31152 0xd3c1664a9b8d9a 0x2adc16782d11176))))) (q (q (q (q (w 0x23741bf88db05fa 0x2745f48d450b12 0x2e2432580970152 0x12f42ed820d1b82) (w 0x2052166c6650536 0x149c2aa85630852 0x12f426a84d7088a 0x4245de8cce8ac7)) (q (w 0x12f426a85bd0b02 0x1d74015810a8c97 0x163c70f4abf977a 0x141fb4b858b1a) (w 0x2ef455f87f509e6 0x38a25f4c4310f9e 0x163c279837f019a 0x135429e846d0b1a))) (q (q (w 0x23743258be9097a 0x149c22283c3079e 0xbec25e84d509ae 0x35142c48a9a9b7f) (w 0x941134a9b8afa 0x37401584f31c53 0x1eb40838e2a9c5b 0x38b4079874f09e6)) (q (w 0x38be04e80ad097a 0x1ae418c829d1701 0x134c2f385e50e12 0x185214ec5210a52) (w 0x37dc4364b818dba 0x38ce14d88dc9c63 0x249271ac7330aa9 0x3fc5a54837906e)))) (q (q (q (w 0xbf4157834f1c6f 0x209c2c9817311b6 0x38e608184eb0fa2 0xdfc0668b7911b5) (w 0x38e4236858f09e6 0x20dc14e8bcf0e66 0x38bc0f9809719ba 0xbec6df80a9013a)) (q (w 0x20dc39f84bd053e 0x25c0548e3319ba 0xa6c33282cd1b7e 0x1f7c6a2837c853b) (w 0x9a43918431052e 0x37cc5c482c70e9e 0x82c1068da71666 0x12f45fa846d0bb6))) (q (q (w 0x27405680df1302 0xdf2166c2fb1c36 0x2e243db8d490fbe 0x8a40f983cb04b6) (w 0xfb416486b5052e 0x82464c802b1c5a 0x11b470d82cd01e6 0x37c4c084bd17ea)) (q (w 0x235c14d829d05f6 0x69c09c809481e7 0x1045a482990362 0x10c43ca87670eba) (w 0x11141e183cf0036 0x135c4c78cf50a4e 0x12f45fa846d09aa 0x32d214dc0df1302)))))) (q (q (q (q (q (w 0xa760f2856f19ce 0x1ef2166c3871959 0x1ae4332c201047a 0x1eb43d385231c56) (w 0x201401d83e7162a 0x2ef45d0874f0eb2 0x13bc06e80d301be 0x315c4bc4837888a)) (q (w 0x26c45bcc96f12ce 0x249a62bc6cd1bf6 0x247c454892318b2 0x2f841d0822a995b) (w 0x2e846d3c00b002a 0x31d44bd4dbf87d6 0x36fa717c92511a6 0x369c41b4dbf888a))) (q (q (w 0x135426b88dd1b7e 0x34c25e84ef053e 0x369e17d898101ba 0x804114823b0431) (w 0x388a6dfce2b1a3a 0x33448c88c519ba 0xe041d14e239302 0x80411e823b0496)) (q (w 0x15bc46543819a3a 0xd545bc8c5718ea 0x38ba62bccad1bf6 0x1d1439d8c570e82) (w 0x25c0548e230e8e 0x37c06680f31b4e 0xeea62bc98101b2 0x248a6d3c35105fa)))) (q (q (q (w 0x369c48f86610e6e 0x37ee1a8853d0e26 0x2dde46a8b77124d 0xd4429e89bf1bf6) (w 0x2f84115819d04de 0xfac5d0800b002a 0x36406e80d301be 0x135c22284ef1302)) (q (w 0x37ee17d84bd09aa 0x18e44f786c10c25 0x369c48f891b1242 0x2f84115819d04de) (w 0x20dc1e2800b002a 0x260406f829f1bf6 0x135c29e84ef07ca 0x37ee17d84bd09aa))) (q (q (w 0x34c41b83eb1741 0x20de22284ef01ba 0x1ccc1d8c3b11695 0x2492711c3910732) (w 0x1ed47154395872a 0xe545768e229c67 0x2f84115819d04de 0x37ec41b800b002a)) (q (w 0x33414f84d509ae 0x12f44c080d901be 0x2e1c4914dfb85f6 0x21ac46189270d32) (w 0x8a404082fd0c06 0x2e1e14f8d1d055e 0x1ac03d8b7d076d 0x89c115825904de))))) (q (q (q (q (w 0x2d2c1bf834f170e 0x10f422384490e66 0xe64688854f09a6 0x36fc1f583f117be) (w 0x1d643b987ad0f4e 0x2b408281070e9e 0xe446fd80970152 0x34c06e80d918ae)) (q (w 0x260427780cd01be 0xbec079829f097a 0x1534233843096fb 0x13b40698bbd1742) (w 0xe845c287cc970f 0x16f437c8555102a 0x23c1934b859c4a 0x3341d08b8498af))) (q (q (w 0x24bc7188928970b 0x15ec5c281b30362 0xf1406c80df0a7a 0x67400580150456) (w 0x11145c38be10b7a 0x3cc26b85271bc6 0x2df417d84bd09aa 0x246470e88c4970b)) (q (w 0x20542c687cc9bf7 0xd444df855516ee 0x164a5bbc53d0df2 0x1f444138e1d8e66) (w 0xe441d84e238b7a 0xec42c68e228763 0x16f40ce8b77072a 0x29125bbc22b04de)))) (q (q (q (w 0x2a2c0d883951b4e 0x16f41378b8516ee 0x545f0822b033a 0x3645c383c50016) (w 0x15ec07980cd01be 0x14f46f18b7d0a4e 0x12f426a84d7088a 0xc451e4a4585f6)) (q (w 0x13cc085846d0076 0x135c2938445148a 0xbec07984bd09aa 0x1d046fd4a4596fa) (w 0x35ac06785550b1a 0x1d7406c80cd0152 0x2743a588150ea2 0x148406f80dd015a))) (q (q (w 0x13b408384d10822 0x2e1639d88dc96ef 0x10ac2a38da78b26 0x3645be852116ee) (w 0x2b404e874f1046 0x2dde07980dd148a 0x8ac14082830939 0x16242a68dfb0702)) (q (w 0x2e1c6b58ba1085e 0x1d4427680d9019a 0x1d643d3880d0fbe 0xa7c06f80dd0e9e) (w 0x208c06c8da68a9b 0x24e2711c0dd0e9e 0x2fb448c88c51776 0x10b471185830e8e))))))) (q (q (q (q (q (q (w 0x2ddc269854d0856 0x15ec17d80f3097a 0x37c04e80ad16fa 0x2914083810501b2) (w 0x7340f288ca8a9b 0x1a6417e83f896ef 0x204100824f055e 0x5c413780530456)) (q (w 0x2d2c1a78b770762 0x10c423384730b1a 0xe4414f853d0a42 0x93c125870880a7) (w 0xec4137822b0402 0x2a6c5a5839916ee 0x134c5c385290b12 0xa7c25e8d6b00a6))) (q (q (w 0x36406e80df019a 0x33741cc40538722 0x10ac2c987330722 0x20d46564081885a) (w 0x160c39f87430732 0x15341c880530102 0x1d743a888230f4e 0xbec079874f0eb2)) (q (w 0x2b4054809716fa 0x37406f80cd013a 0x2914083810501b2 0x1d7468e8e2c80a7) (w 0x369a040c7a91bca 0x2b404e8081105a 0x13cc236829f01e6 0x2df429084bd00a6)))) (q (q (q (w 0x11b466782fb148a 0x14c0408b7d09e6 0xbec52280ad013a 0xe6625e829f01e6) (w 0x24e436883551361 0xec649888ab126e 0x310c1aa86f11175 0x78c67343f993d6)) (q (w 0xfe445c896510fa 0x1ae21fccdfd11ce 0x1d141fc454d9066 0x153c1d88d4b006a) (w 0x40c27584cf0862 0x2b404e80810152 0x14f425e829f05f6 0x14841cc85850b22))) (q (q (w 0x2df4279846d0af6 0x12f40798a4500a6 0x1eb43d38dbe8733 0xfb41d8c74f0eb2) (w 0x10b4067803b07d6 0x13cc236873b0b26 0x2b404e8081105a 0x1cba1fcc4bd05f6)) (q (w 0xad438486cd0da2 0x15c115824f0496 0x1ae410182970f7e 0xfb44028759171a) (w 0x33c203803b07d6 0x1cec2c9842d0a52 0x23741fc82b90626 0x13cc23680970206))))) (q (q (q (q (w 0x14c040882d16fa 0x3cc52280ad013a 0xbec1cc84d3053e 0x170408643f9897a) (w 0x190c3a189348b83 0x89a54dc027084a 0x1e9c1058d891a3a 0x17026d3c7591a8e)) (q (w 0x10c41df89291536 0x13cc23683e51262 0x2b404e80530102 0xef414f80f3148a) (w 0x12f417d839909a6 0x16e428e8b7d0afa 0x40c26784eb07f2 0x22ea1fcc3f90e8e))) (q (q (w 0x228a54dc97b16f2 0x190c2bb4b7998b2 0x31645bc894698b3 0x37f43a088e71536) (w 0x2a408184eb099e 0x134c01383bd07ca 0xec25e84f30e8a 0x164446e82fb1a96)) (q (w 0x3cc1cc83f90b0a 0xe665be8053148a 0x22cc4af829d12d9 0x2de640f8e3487f3) (w 0xfe46f2c6d1056d 0x388e2a783f99786 0x40c27584cf16f2 0x11b429085930af6)))) (q (q (q (w 0xbec040882d09e6 0x2a404b84bd053e 0xfe25bcc0ad013a 0xf4c21685930e66) (w 0x15ec08184eb099e 0x20b43f884f308da 0xbec269829f0102 0x16242184e25897a)) (q (w 0x8ac126807c9c5b 0x1ae414b87bf04f6 0x1ac71685930a52 0x1e9c0e28dbf0406) (w 0x2e343b987990f5a 0x434402874f0eb2 0xfac1df840907da 0x2de42698e250076))) (q (q (w 0x13cc23680a9012e 0x2b404e8081105a 0xe4425e829f05f6 0x24944df892696f3) (w 0x133c7118430971b 0xa7c040810309d6 0x388e25e82fb1a8a 0x38963a8843f1005)) (q (w 0x2b405480971c45 0xe141da4e23813a 0xd3c17e81e51c5b 0x22cc48f895f12de) (w 0x89c68e82289c63 0x38de1c88e369c6b 0x38dc1a78bb311b5 0x40c2758e310da2)))))) (q (q (q (q (w 0x1cf41fc4bb382e6 0xdbc35a86070cfa 0xf2c1058d83058e 0x40c27584cf1766) (w 0xbec14f8081109a 0xefc21843f9897a 0x388c26983f91767 0x15ec5bc85911a8a)) (q (w 0x13cc23680a9012e 0xbec056809d0102 0x25b2040c4bd053e 0xdf21fcc91f106a) (w 0x37944734b7984d2 0x20404b873f1786 0x291405480530732 0x2e82029c0f316fa))) (q (q (w 0x28f2040c00b0816 0x42c236800b0816 0x2c08740f389e6 0x135c26a864b0b7a) (w 0x149c0794399897a 0x135426b84451302 0x1cec2c945bd897a 0x192e236874f1046)) (q (w 0xd22029c05311ad 0x7dc15682931b3a 0xcd46ac4a45920e 0x245a5bec1f7055a) (w 0x298a6f2c8c1138a 0xa4c5be8335165a 0x2412531c1f7055a 0x291439d8a631bca)))) (q (q (q (w 0x148c6a385db0d72 0x1d643ec8555085e 0x298e38382ac948b 0x241a5becd4103ee) (w 0xf0c5228b7d0e82 0x36406e80df019a 0x207c26a84d7088a 0x12f42778abf1082)) (q (w 0x388e0a3898101a6 0x25d2718c2650451 0x38e616a86dd0db2 0x249471dc6611621) (w 0x1cec7058e39123e 0xef406c80cd11ba 0x3740698ba107d6 0x135406f844509de))) (w 0x38f625e898109ae 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(6,68915449876284992429301785),(11,179776191578188),(13,3209985700642842288135),(34,828759099802067089),(35,4543789653634645879776375574003857),(41,6678478016600699740185),(43,1819489987478298665),(45,468430992873758767),(47,62871706577752443885592712),(54,62266801009150399167463567),(64,30225949715258441121996806),(68,468429892825489444),(70,139101174423733),(71,10404368998033204142103),(73,302085782737004513073710735381),(103,1010189298707624892906248667140),(106,1148550411634532553),(120,14290458602749181012074031122571378692),(121,136128733176457621942610087982897402396692),(154,468430992672219143),(156,10404369016175280226331),(175,9408979023553701355727),(177,88521290506389),(196,56631627014151),(198,9003002018100078477460),(202,57429843203460139597349006),(212,3210026233589647220756),(229,725165861937872926),(235,4612154448320146055213),(262,463926292795170823),(284,8892235973168326844552),(288,220455974060076),(291,1139544860908814462),(333,250090185208422158063183798292),(334,344403642885961466011735053620360579842196),(358,9408979015306088816799),(366,391847256133115929),(373,3136252773043439837209),(379,11274821689),(398,14905252968024146075666),(445,11732696719620923899934),(447,869299739899117598),(448,3546215957308302071151426653226533738965614596),(458,76169447894168094141497374),(460,29319956398888662885146644),(472,141574414324436284450127576055788496535556),(480,4612154448320548937801),(483,3837377671030823256069),(485,252566065287092007151639715865),(486,463926292258414633),(488,73752887684684622807498900),(508,68915892976479219582009398),(531,72846082639502610793832584),(532,1751952487889862727),(536,224306412503116),(545,119989023795468597482217497),(551,53332421550148),(558,73753219726077949579468996),(565,307042983687456031321362907180),(572,1013430876934627488),(583,454914145604223053),(584,139100368904340),(586,4169432575156477370376),(592,9408924972659309617328),(610,463918595274121235),(622,125359158239381),(624,990910679573102740),(625,4462664967283387205360403575185556),(628,9335115471769868869780),(638,999917878962077846),(641,1013428127551529110),(659,52232909922324),(662,1270082716897075218),(667,67708074096648892068585630),(668,14161248411),(672,19647221428669554555518988),(678,1000293637481139055464473378866),(683,4612154448318535409700),(689,2515256504055548257719871319736324),(696,1148557009375371469),(699,4888635183343634662821144357437576),(703,9076798001593969074199),(707,1098984424299995164),(714,70126110225840184923570312),(729,1148550410023714975),(734,30226355606671311159607316),(735,9335160520959879397580),(736,3579096223052256690184),(744,68010268698602296885641361),(750,213861857525859),(776,1071984270166859976),(780,508966138433806372),(788,34155880898646882927321126),(805,1947346557761475254689259805786116),(811,130307430351045),(818,8194816467083355486296141260275716),(827,38387490413869084560539692),(837,139654084812999),(854,8892393620598513279152),(881,572025878730129458),(887,14352134411077055889466),(895,1148557009375518942),(903,1139548160853319868),(905,139104060407996),(906,3136216740947617554457),(918,140203706269886),(919,9298185943824139460677),(920,631423777755100336306609701014),(933,213856219611140),(934,436895898602283028),(935,216055242866692),(936,218254266122244),(937,3394583746320766631956),(938,213858904293420),(939,77078356133924276226678990),(940,222652312633348),(941,3318039),(942,224851335888900),(943,486445941139333188),(946,3252489),(947,3350793),(949,486445941273698340),(951,3285261),(952,139101174431925),(955,252231819058339855),(956,3350799),(958,3219733),(959,3252501),(961,3318037),(962,37782769240639187515318308),(964,3252503),(966,833250047998459944),(967,3186971),(970,3350811),(974,3350817),(976,3219749),(977,3252517),(978,3285285),(980,3350821),(981,3186983),(983,3252519),(984,3285287),(986,3350823),(987,216057927548972),(988,14757656497436332810258),(989,217707194990636),(990,14905230450026009223186),(991,222105241501740),(992,224854020571180),(993,3837386691975651647561),(994,106115221594236),(996,106115154485372),(997,7121271974299058536476),(998,213861052039244),(999,216060075294796),(1000,220458121805900),(1005,3350845),(1006,3187007),(1009,38083524784862568542208030),(1010,3350847),(1011,9335137989218249908424),(1013,3252549),(1014,3285317),(1015,3318085),(1017,3187015),(1019,3252551),(1020,3285319),(1021,3318087),(1023,222657145061452),(1024,218259904036963),(1025,217709342736460),(1026,224307217989731),(1027,216060880781411),(1028,222108194734179),(1032,3318097),(1035,3219805),(1038,3318109),(1040,28715198332161273712836628),(1044,3318111),(1045,32644834507256671550906388),(1047,14757962780698666025018),(1048,15053110685878018850874),(1049,14905536733288342437946),(1050,1139516820879220884),(1051,9500875807872419501977568647995618344084808327172),(1053,2064481),(1054,17115128941020938197068951058986876932),(1057,3984965149812410720297),(1060,31435797858561011640344617),(1061,1134992872366907445),(1063,125357748199465),(1064,148569731631282299383010344964),(1065,3210026233591258038303),(1066,1040457421293019305),(1067,391847256133115935),(1068,572004985123282975),(1069,382851052867067933),(1075,756683907134595081),(1084,9408979020804251173047),(1124,3800281511003225767943),(1150,126457260343401),(1190,1026937276695650388),(1192,468430992672694351),(1197,9372081014208897974367),(1214,463922444504809545),(1215,463924093772251215),(1216,51682885672982),(1217,134703866224821),(1218,382838957366747161),(1219,9002880406064584663188),(1220,1098984424098472089),(1221,9408812373322977894598),(1222,172880058922302473808577337630568917024772),(1223,3209985700643312181268),(1224,9408965508355497394334),(1225,140203706269907),(1226,2109620692289712716710386317246500),(1227,3468379733113595944982),(1228,3210012722792375951391),(1229,1148557009039884501),(1230,50583374045204),(1231,9408839395470833500310),(1232,9408812373322977501337),(1233,2213861519564692758553),(1234,8744567407048492089396),(1235,9297884160865784561694),(1236,68010047175512486482985096),(1237,833265447134036008),(1238,65289115531152180200521864),(1239,495453140528439366),(1240,1148557009576755388),(1241,8302025742199402438809),(1242,14462814868921438027822),(1243,869283249036984350),(1244,8892344075504718643401),(1245,77076142159802075190575246),(1246,2066283061725316243481),(1247,1148557007965921461),(1248,9408852908468805566623),(1249,477892612383169578471560495134),(1250,1148519072331456662),(1251,3837377677628765970468),(1252,8597047484457519939624),(1253,833250047998476328),(1254,833201119059836952),(1255,30240126828564),(1256,1108013067185873097),(1257,10404369007379187195922),(1258,58035228310822711600554007),(1259,73752777004220180550230217),(1260,8006751703237483102272),(1261,9371923354684687646792),(1262,8006598580850152505374),(1263,1148557009576886460),(1264,8117540287063462060180),(1265,8892199941622327484576),(1266,8892344074403931488409),(1267,8006589573650897764380),(1268,9408812373322172194966),(1269,1139543212245614780),(1270,3320765255823988736044),(1271,1139548159443738805),(1272,9408708773486836048025),(1273,9003024538847128756372),(1274,66498041337254359413522460),(1275,1148522370933645462),(1276,9408852893621573304462),(1277,100067638255673),(1278,1139548159443640477),(1279,6198831174628346757150),(1280,833250047327371304),(1281,6825997952930667626524),(1282,1148538315999994054),(1283,1148557007965823133),(1284,1139511872942481556),(1285,6641553030194527731764),(1286,725165861937872960),(1287,139102985756733),(1288,1139534415481462938),(1289,905324691513737328),(1290,9335065933273479381197),(1291,140200082071702),(1292,3136252770294392332308),(1293,9408852906269245431961),(1294,1139548159779184797),(1295,8302007725051375820960),(1296,131951596412952),(1297,8892199942722040438944),(1298,118207768879134),(1299,84122773667870),(1300,118209849516182),(1301,118209849245750),(1302,9334921797190722723889),(1303,65289410566464070132859025),(1304,127558718496969),(1305,1148557009711120606),(1306,900803498021822473),(1307,3320765255821304053764),(1308,2140029502323630850052),(1309,270246767659229220),(1310,30226466255621554296102916),(1311,1139531116677685405),(1312,139103792046285),(1313,279253966913970214),(1314,370783817728788390100330737028626275623253448049186986620079737741547595976318865977936756740),(1315,31435797804513967284232230),(1316,1139545962031309010),(1317,436895898602479645),(1318,8412616123095850721344),(1319,51682885673030),(1320,454914145604223049),(1321,810733700538114069),(1322,7121298999747529662621),(1323,3726571104149598183449),(1324,8412616116498780954676),(1325,680074332206211092),(1326,8412616117598292582454),(1327,1026930671908069381),(1328,445890451728687142),(1329,37782953672030785619918868),(1330,3136198723250170396697),(1331,9334921799939567894556),(1332,200662080077828),(1333,436895898602676292),(1334,1139514621720789020),(1335,3210026233591257939999),(1336,1148557009711120574),(1337,860218318844641302),(1338,6715326459403781218327),(1339,47833453846550),(1340,2066274044629584248837),(1341,30528070422134867198525448),(1342,68009493773195773224362132),(1343,83018967040070),(1344,68010194889103605864071327),(1345,134155989721293),(1346,68010194893611054185111712),(1347,8486403092793753395252),(1348,4058752127208035762198),(1349,562996688168656916),(1350,23576857594774246954082331),(1351,4665518777507808689520197888180360),(1352,8523409192380991725769),(1353,9408979012007084171447),(1354,141574580437447700009398826680155692498948),(1355,9408915964908486393908),(1356,9408965512753745215647),(1357,628928248499448756126874337308),(1358,3837386685925653004295),(1359,1013431976446263389),(1360,8302025743848334500000),(1361,9335065929974206242976),(1362,68915412937760300121620500),(1363,8302007728900270194847),(1364,118209849516185),(1365,8892344072205848141984),(1366,9408708777335394304030),(1367,4612154448320213319716),(1368,76471494895158853034983492),(1369,138548666687512),(1370,1148553157863211191),(1371,140200686059703),(1372,131951596920856),(1373,463926291520200745),(1374,138553901178982),(1375,1012661248338237680637463117828),(1376,140203303690438),(1377,130857387614406),(1378,9335065929974206136480),(1379,140203706351847),(1380,9408852906269715513494),(1381,127558852731081),(1382,1085494519158988998),(1383,3837283095438514528273),(1384,131956697014313),(1385,17047716080),(1386,8855256897381701705751),(1387,131954281259072),(1388,495453140528439334),(1389,131954281275456),(1390,9408852906269715611798),(1391,1080943079768596521),(1392,56631627399206),(1393,463926292795432998),(1394,1148524020201087126),(1395,3837386685926861209608),(1396,9298239956233342033961),(1397,72846304040972138493558920),(1398,562997787881611284),(1399,2064511),(1400,466985),(1401,9335065928323797557396),(1402,139650057347124),(1403,562996688168853533),(1404,869295895434485910),(1405,76473782561668567628742853),(1406,98967322034233),(1407,138549068832798),(1408,9408947493956988027084),(1409,17047617601),(1410,16913399873),(1411,1148519072331456665),(1412,9297978755151536250903),(1413,16040198287),(1414,1148524020133961878),(1415,1148518522441425049),(1416,139104060481732),(1417,77078356160941473930854558),(1418,232759931426677612220204130308),(1419,1824010081726464031),(1420,9371972920119111884869),(1421,17047715905),(1422,76473782561672415852331212),(1423,9408924968811891458255),(1424,140203907670185),(1425,9003002017000365129797),(1426,3136320334185749331972),(1427,4612140928723895689241),(1428,3579051187056251445256),(1429,860218318844739622),(1430,31131979875570177766735876),(1431,1148557009710989502),(1432,454914145603756037),(1433,495452590638030889),(1434,16321605477540953080250372),(1435,2089241710667984255445699846520836),(1436,64987179224159199817810068),(1437,8302007728900203421856),(1438,7121262956098378498064),(1439,67102983767833649421140112),(1440,123615801254320181587681288),(1441,44531004028663239178086170507977293828),(1442,8194326240411312030649116459950098),(1443,279253966913716243),(1444,279253966913740819),(1445,54709649397322185169092636),(1446,81919321194564),(1447,725162556892848148),(1448,105181121531399714988720156),(1449,48851238468251133071095738901568192518),(1450,1148557008100319422),(1451,139095536541757),(1452,3136198711704023146515),(1453,3210048754887996923929),(1454,4501496501875354673202),(1455,1148557007630377119),(1456,25389360799403214108672004),(1457,9335065929974743072916),(1458,139102516584605),(1459,1148557009375502556),(1460,3837386691973973729321),(1461,9408812373322977894601),(1462,1139528917520589001),(1463,3837377677628564643848),(1464,3726625152843020312601),(1465,2066283061725517496327),(1466,9408708775685859311775),(1467,869283249305419806),(1468,96114251738804341434695710),(1469,3837377677628094857224),(1470,20771297054830088884997654738515468308),(1471,2287648496959042609177),(1472,130857387475127),(1473,132506655056073),(1474,1572991),(1475,1159774879056768860979986313155740887886643204),(1476,3837377684775725842509),(1477,30224768984008543076139012),(1478,66498041341771702936240182),(1479,11510708177673530382704159784512483238466725920772),(1480,8892375604549595537584),(1481,31434137529985090864611333),(1482,1080989266169634856),(1483,9408708775685859303581),(1484,1148550411634589886),(1485,423386199433338911),(1486,37480832969667857997201452),(1487,4575283472122811891761),(1488,30225949719762040749342724),(1489,96114251792847536963043358),(1490,37480242601799905253621788),(1491,33852284393686771224117264),(1492,3984965149810598518789),(1493,33853465129440271045066768),(1494,9408924972660920287408),(1495,13429788193594314162225),(1496,25390246441303524251942918),(1497,15052948534847936733253),(1498,131957436235999),(1499,37269674539714747556226998697056146472272746848284),(1500,1148557007496159389),(1501,1148557008100057247),(1502,1842020078028251140),(1503,2080865),(1504,486445941273698372),(1505,869298644079050780),(1506,58337681387915716359847964),(1507,1572961),(1508,252231818991230998),(1509,2066283061726054572070),(1510,76472675522808372297449536),(1511,563007134804648013),(1512,8449622216635707965641),(1513,1237819319643484462807568488569613075613794308),(1514,1139529467276435661),(1515,76473561092635147363139656),(1516,106115019800630),(1517,140200484733111),(1518,1139544859096817812),(1519,139101174407316),(1520,3136198716651892580357),(1521,106115557138556),(1522,1139540463198052540),(1523,3984965149813551693844),(1524,1137460521234171122955246377242778902072557572),(1525,980485385639185932518439616538),(1526,16913006689),(1527,1013430876867518665),(1528,8892344075504450085024),(1529,8892344075504382976160),(1530,391858252256043033),(1531,2066274044629852823574),(1532,8892344075504718635209),(1533,8892344075504718184593),(1534,9408965512754819293406),(1535,1148555360108077278),(1536,1148536116774953113),(1537,1148550411231813822),(1538,7121298999747328344217),(1539,3136216739298148761629),(1540,1139540462862344349),(1541,77077913200372032386359449),(1542,65289115463598185789964436),(1543,65289410679062857111486612),(1544,9335178535359059861661),(1545,9335178527112722653341),(1546,1148557009778081980),(1547,869298094323605652),(1548,1031442526463664276),(1549,1085478023464353961),(1550,1085478024068374697),(1551,1148557008301367453),(1552,9335065929974743187604),(1553,9335178535360469369037),(1554,9335178535360469246045),(1555,8301904132363603345561),(1556,2287643992259903561750),(1557,571987392802840601),(1558,55616823417926319323906193),(1559,8302034753246813757597),(1560,1139544862318461157),(1561,382851052867067929),(1562,1139543212782321861),(1563,2693476853934591229969),(1564,77078245480486929828659406),(1565,4611938249146934468628),(1566,58336906516562834594365576),(1567,62871263855890825760325768),(1568,1148550411030487230),(1569,1139548160853319900),(1570,8302025743848468652185),(1571,8302034753247350628505),(1572,270246767659229204),(1573,869294245227503764),(1574,9408852908468268695711),(1575,534838459649385091711076327509),(1576,9408852908469007302810),(1577,59380540940324),(1578,65288783476248604570755222),(1579,46857761528237877659098425386554589207),(1580,4888627755703398950539494962692232),(1581,5645383799923615981623),(1582,9076798003793396162710),(1583,127558718480580),(1584,72846340934460285912645768),(1585,118210252169366),(1586,13503584177088541343783),(1587,1139534415213011140),(1588,1148557009039925461),(1589,117110337872025),(1590,125906430894228),(1591,19647332235249630792908817),(1592,65289410679062857581273238),(1593,68009493773195773224362134),(1594,140200014766230),(1595,1139544858291314836),(1596,3468379729814993813526),(1597,127006345199799),(1598,1148550411701772486),(1599,1071984270166835400),(1600,1837528577726980174),(1601,38386715538020300621275180),(1602,626473225859560463716573192213),(1603,9335151479121846468636),(1604,2109625644049131880372248789434372),(1605,9408852893623519674527),(1606,1842018980395655174),(1607,2066274044080097009686),(1608,64382716314351885700243604),(1609,15453999626669818789443533495823687686),(1610,136127403299347969266239420352513815232516),(1611,131957436235919),(1612,3210102794784923336711),(1613,12027736547755672788998),(1614,33249297426071185527193622),(1615,3837377684775725768740),(1616,1108003718182658207),(1617,140200484135007),(1618,2066220001434055901201),(1619,1148557008301646014),(1620,7121298999747529662617),(1621,1148557009375518910),(1622,626452672681483754541674840092),(1623,77077913200372033325965472),(1624,869298092913451057),(1625,8892344070555641061533),(1626,626470203840285489743847989396),(1627,4543789653634645920312620712378516),(1628,7121298999746523029657),(1629,9408852908468805558425),(1630,65289410611503914898604180),(1631,572011034853392434),(1632,8892344074404737130656),(1633,9335178533710396399773),(1634,8892344075504449749137),(1635,8892344075504449691793),(1636,1139543210634780829),(1637,135802304004277),(1638,139100838887605),(1639,1837521980522930254),(1640,3837386693623106936873),(1641,626428188391663516322424594473),(1642,382843355748802585),(1643,270245118056013844),(1644,257522661737708708588855566374),(1645,31133566349611409837727780),(1646,1139510221459685404),(1647,15053092659383337893938),(1648,3726494533608875917317),(1649,9335065932722111774748),(1650,139101979844796),(1651,596755109204251893699490087064),(1652,274752016621166630),(1653,31435871591491361701224486),(1654,4058752127208774099017),(1655,69521499588933697965695072),(1656,4058752127208975425609),(1657,3209985700642842378248),(1658,391843405828882440),(1659,1148557009576673463),(1660,8892344075504718618825),(1661,8412422446875625267300),(1662,76166975773704256911294488),(1663,445892100794646548),(1664,76776124724056065315946593),(1665,139654889193569),(1666,17115717215089039464917264092310323204),(1667,118479379334138030998536222),(1668,38084705520614419095715870),(1669,463918595878494230),(1670,9408839397120100843670),(1671,8275532633525984684235518795907076),(1672,20771215885574268217015515326938398724),(1673,391843957598109715),(1674,13503584176538181550119),(1675,15717068780756244143063044),(1676,4543789653634535239848178455068820),(1677,3837314627233714348040),(1678,10773348927599706152964),(1679,831924723608170158329017245737),(1680,3800452665381587591193),(1681,68009936535594184767340680),(1682,2080893),(1683,604183656060510382628976263316),(1684,16913399905),(1685,17047715937),(1686,117110941851801),(1687,139653010137184),(1688,138553498525792),(1689,901257829432703996034072281156),(1690,26296165952668867930267652),(1691,8892344075503711551645),(1692,869295344739147926),(1693,9408852908468201922720),(1694,9408965512753745240223),(1695,140200686051497),(1696,32644834507272614469509145),(1697,2292169807269803029477903456124964),(1698,409875400349704217),(1699,30830486416546749686530052),(1700,38386900045993434027507756),(1701,3210026233589647220744),(1702,14905428604010761609222),(1703,30829305680793252013326340),(1704,9297992271997732044824),(1705,44863351597381040143491275976083636230),(1706,1108016365720871081),(1707,7416352309540343185424),(1708,7383104138712711144528213442920489),(1709,21761550277852453192908804),(1710,631407757753681177189156298776),(1711,3726494533608876089364),(1712,711654505246302225),(1713,8302025743298779947161),(1714,572004986935435337),(1715,247617931981227831982626873365),(1716,15717068780757343856017412),(1717,1783478785128718412),(1718,3136239257296285614109),(1719,16913006705),(1720,222854899623056136557652131844),(1721,309512818436001998365243531293),(1722,127005942538390),(1723,8117526769666905809044),(1724,68915449876284992362192921),(1725,1108018015458091237),(1726,30830929165428868883472390),(1727,3837170491702122954788),(1728,3800308533151081603113),(1729,31132127503573659687313433),(1730,2066174961589290147848),(1731,3136198723248492560392),(1732,3837386668332997222408),(1733,8302025743848535761041),(1734,1148555359906750654),(1735,26296719373020322139938838),(1736,1376313),(1737,134152566505533),(1738,1098978926540300436),(1739,1139511323186634900),(1740,117110270763161),(1741,255046176975006827276895969318),(1742,468429893160902701),(1743,25994783138088232987705348),(1744,9372053980518183846038),(1745,31435871794169839217975337),(1746,31434137584033785293373445),(1747,9500875786090858470965640810315712261434418184196),(1748,31434764786843090300469273),(1749,17282053177011053759467487049396928516),(1750,65289853441461269392728214),(1751,3726512549656854413353),(1752,2066283051828839088147),(1753,270248416993779748),(1754,68010194889106355112902815),(1755,68010010412655666762342557),(1756,68725584339012),(1757,563005484866117705),(1758,31435797845048012996681736),(1759,3278607011270598256519489436786753319976615940),(1760,3837377684775725506565),(1761,463926292795146247),(1762,15053115173532513001548),(1763,3837283095438514528281),(1764,143617668984422448746939432964),(1765,140203706269759),(1766,7121267467952061677727),(1767,1842011282874712068),(1768,66498447197151379519078544),(1769,1139540463197888669),(1770,8892402629996791070865),(1771,554003234286264358),(1772,3837283095438648746001),(1773,468430992672546863),(1774,153522700824964436900501135401),(1775,64987179224159200287596694),(1776,139104060506341),(1777,3209985692946260983815),(1778,55617340021334324487290910),(1779,6612323053149102333850735174090793),(1780,232759024658408804971605827588),(1781,31435797804511218035236869),(1782,1148557008301383839),(1783,427889798859579414),(1784,2028468767025094827517420203196420),(1785,123616465476733266517180420),(1786,69519912916717590018785308),(1787,8302034753246343725201),(1788,9408974485313349976094),(1789,7084225333522101354526),(1790,8855252368492232974364),(1791,67793183675683753131677788843477966889),(1792,1080963422814216220),(1793,8275532634131037903363990971015174),(1794,40047557459935784783517548837350154270),(1795,67128549331003368891751509828651352082),(1796,441403896880578610),(1797,1080916691489570846),(1798,77077913344507011067535505),(1799,20771256490008463471853242440338161668),(1800,120897230973367289347948574),(1801,623994626103872581204460355614),(1802,123314160257375714595717198),(1803,2048763557540407333751741470523396),(1804,17115636078020264207270655277385433092),(1805,250090185208422158063250907156),(1806,105785621334696277245018142),(1807,76471642207855933670211614),(1808,623976489227750945065361915934),(1809,1177094276974896482966319223201489249430529040642222489604),(1810,28110846084807848009711620),(1811,631417430230369985162558824598),(1812,31434690999862946835791879),(1813,5963285945831437142463892603076614),(1814,9408708775686396371104),(1815,9297834622371274080286),(1816,33551528669301261751099400),(1817,8295763050251379241217826500968454),(1818,5922721126019670882801484392628228),(1819,4340913554746344838845198420590620),(1820,828762946817474662),(1821,139104396026052),(1822,261367432554450200883300745191279510585348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1885780,get4 s1885780 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1885780 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9c71e85431629 0x3740698e231742 0x135c22284ef1302 0x1c92711c4bd09aa) (w 0x1b7435882d306ba 0x387c237893314ca 0x24dc2188d0503ee 0x12f427789071232)) (q (w 0x24346f689169c7b 0x38fe48288c1122a 0x7dc720c3370559 0x38f439d8e3f1c87) (w 0x37c0668a450a8a 0x37426a844501b2 0x13bc55f8841103e 0x135c1e1898101a6))) (q (q (w 0x2df44534a45897a 0x12f426a8a4515da 0x1cec45d4a459c46 0x228445c88b11bda) (w 0x2c5271ec8a91156 0x13bc1f38e458a8a 0x150c2184e47897a 0x2e841f38e471c7a)) (q (w 0x37c55f8e23148a 0x260406c80dd01a6 0x135426b844509de 0x9043eb4a45897a) (w 0x388e12287d78692 0x241c53282ad0526 0x39260a982ac9c8f 0x13541d089071c8e)))) (q (q (q (w 0xab2723c259097a 0x39364838e4b8e0a 0x24344348e0d1225 0x1ccc15689171182) (w 0x39340dd82830736 0x89c115819d1c8e 0x2914005801517c2 0x12f426a84d70a7a)) (q (w 0x38fa522c98101b2 0x241c39d8e478e82 0x37c18a8a45015e 0x14c57e898101b2) (w 0x1cdc4894a458206 0x38be3898e2e9c9b 0x94c194865d0e6e 0x35040fb82ad0ca2))) (q (q (w 0x36406f80cd11b2 0x14f44c08bbd1082 0x12f426a84d7088a 0x8a4131807c9c9f) (w 0x1ae414987bf04e6 0x155402e81c50a46 0x202471581f11c8a 0x43c1f5840907ce)) (q (w 0x393c41b80811742 0x1d641c880d901be 0x1eb43cc8bbd103e 0x34c3a587690e9e) (w 0x11144c080dd09de 0x391625e84d509ae 0x2bd61c18e2715e9 0x2414460890d14b2))))) (q (q (q (q (w 0x393e29e85df16fa 0x393c5d083e71629 0x135c2228e450a86 0x34c06f80cd09aa) (w 0x13bc4c080d901ba 0x1cdc4d24e45897a 0x32d414680609c9f 0x5c42308e4f0bbe)) (q (w 0x15bc6e98353076e 0x2ddc48689151c7e 0x393e46089050706 0x245a728ce27122d) (w 0x2304727873318ea 0x25c0578a53120a 0x36406f80cd1c8a 0x54c7114e459302))) (q (q (w 0x236453282ad0526 0x2bd44844e238722 0x33448288c1121a 0x388c725853d1302) (w 0x54113822b04b2 0x2f8426a84d7078a 0x291472280ad0062 0x12f44c080df01b2)) (q (w 0x2916081805315fa 0x16345f485db1529 0x149c4838e3f0ac6 0x135c1e184d5088a) (w 0x275254ace1b097a 0xcdc21881090b1a 0xa542b18abf02a6 0x149c0fb8a65055a)))) (q (q (q (w 0x12f426a84d7088a 0x241c0d48a9495eb 0x2e1c0794a9595ea 0x149c54a80f39bc6) (w 0x12f426a84d7088a 0x10c42c68de4952b 0x13ca57ac0cd177a 0x24140d48af51042)) (q (w 0x149c5be8e1b120e 0x12f426a84d7088a 0x291418a8a9515da 0x2086081805315fa) (w 0x135c222852701e5 0x38fa079c4bd09aa 0x2a5606c8bbd1b8a 0x67457acdf710d1))) (q (q (w 0x2a540858109006a 0x149c2bd890d14b2 0x135426b84450a7a 0x3cc70d85df097a) (w 0x3642c68e2e952b 0x2afc0848431019a 0x158c14a832902a6 0x7dc3288a65055a)) (q (w 0x14f42938a951a82 0x12f426a84d7088a 0x394254ac0f31c36 0x230421883830b1a) (w 0x2afe06680d9177a 0x2afc085803515e9 0x243452c890503ca 0x2a545768b7d114e)))))) (q (q (q (q (q (w 0x3cc2ef8e1b1042 0x135c293853d088a 0x14c57e84bd09aa 0x3ce522857b0206) (w 0xa72410c7590f79 0x1b6416b429d86a6 0x2afe05788d8952b 0x182079c0f300a6)) (q (w 0x174c333851f0966 0x374c1a985d502e2 0x236257ac1e50ade 0x18147154b7d80a6) (w 0x27b43db84730f5a 0x2e1e113822b04b2 0xab435a8293048a 0x13b41158b7d14ca))) (q (q (w 0x33d40858445002a 0xc426a84d70a4e 0x29140798001015a 0x40c0298afd097a) (w 0x244c13786988063 0x302465583b70ca2 0xe0c1a98739122e 0x326c2378907039a)) (q (w 0x333c3a383c31222 0x2ef441b8d050ffa 0x37c48284ef01ba 0x135c4c080d91182) (w 0x24542a3853f0a7a 0x13542a588a70a92 0x170c5f040f3897a 0x3ce25e84d501e6)))) (q (q (q (w 0x1b6453886a116e9 0x245448b891306a6 0x1cfc39c8743083e 0x17141de8a590916) (w 0xe0c0e6853f089e 0x245c6558912889f 0x152439c8743122a 0x10c448884650b8a)) (q (w 0x241c1c18bbd1a0a 0x3cc05681050e8e 0x241425e84ef01ba 0x260406c88c101be) (w 0x20dc1e48a6a906f 0x16e428e85df089e 0xf9408184cf09d6 0x36446080df120a))) (q (q (w 0x4143a3890714a6 0x12f4277898101e6 0x171421e8ba0889f 0xfac1f88ccf09a6) (w 0x1eb43d3844f1b7e 0x41c5de874f0eb2 0x37c07980ad020a 0x13bc4c080dd01a6)) (q (w 0x1d1c1a440f3897a 0xab43ec82931b3a 0x7dc3ac85e114ca 0x37406983cf1a82) (w 0x152426b8a4b1302 0x41625e80af09aa 0x41404085c3021d 0x2bc26a84d70a8e))))) (q (q (q (q (w 0x13bc06980dd01e6 0xc42079c4bd1302 0x7341a983b51776 0x1cfc48a4105870e) (w 0x294c3a38907020a 0x15ec46089170732 0x2bf407985830b0a 0x41601880530206)) (q (w 0x3cc08280af0731 0x40c0298afd0062 0xcd40fd82ac8063 0x3ce31e857680a7) (w 0x158a082c03111ad 0x6c414a85db0dc6 0x74020875d07ee 0x1fdc279810b0212))) (q (q (w 0x10c44018767177a 0x149c26a84450b1a 0x2bc26b83c3079e 0x7544f24107897a) (w 0x220460f889c8733 0x113e4448895113e 0x22b44a380bd0921 0xe8c0ce857793ca)) (q (w 0xc743de8dff0632 0x1ae404887590eba 0x38145eb431d8bb6 0x1b3471e81df06aa) (w 0x351c6fa80e31c26 0x14f43a28dfd063a 0x113c2778023088a 0x259c5038964863b)))) (q (q (q (w 0x14f418e88379162 0x6742bb8836863b 0xd2c33983a31bfa 0x15c11281f30f7e) (w 0x82c35c82bd052e 0x351c3ec85db1666 0x237418e80e50eb2 0x113c27780230a7a)) (q (w 0x148c2a2854311b2 0x260408284bd085e 0x220a18ec3c3079e 0x22121a5c88b1bda) (w 0x37b44a44577820a 0xe8a3ecc91b118e 0x2b64629819d043a 0x382c33e865d13ca))) (q (q (w 0x232a41bc7d90e8a 0x24744b38a45961e 0xcb4190883714d7 0x1ae45c7823d047e) (w 0x155467e85db1c3e 0x39404880e307ee 0x1fdc40a8839108a 0x200c3e687cf0eba)) (q (w 0x1354222853d0862 0x135c1e183cf0046 0xc0471c4837897a 0x2df6258841e95fb) (w 0x2f8628c8bd78c7a 0x2fa652e89231242 0x307e1de874515fa 0x75462ac30118a9))))))) (q (q (q (q (q (q (w 0x350646a89271176 0x1bc450e8afd1151 0x38c3ec85191a82 0x3342aa88150e96) (w 0x33460f88dc95fb 0x260425e84ef07ca 0x32ec4624c1f8bbe 0x2c0a6f1c9d91272)) (q (w 0x2c6446a81d513ca 0x107c31e88ce9bcb 0x14644f284b103aa 0x2c7422a8a1a9beb) (w 0x1c3428c8df515aa 0x16945194df78de2 0x231c4a286d50d02 0x1d146fbcdf71286))) (q (q (w 0xef43668de31bca 0x32ea6fec3c30bbe 0x1cbc4bd8b090a32 0x307c15c8b9b1bfa) (w 0xfc42ef83e50a7a 0x135c18e8577106e 0x4144c08b8509aa 0x20de47284bd09de)) (q (w 0x2f5c60fc7451225 0x32ee1f283f11222 0x1d7407280e31c7d 0x241c28c8cbb0862) (w 0xef441b890d14b2 0x26042778023088a 0x2e1418e83cf0bbe 0x15dc25e84d509ae)))) (q (q (q (w 0x37f61348ad8906f 0x244702c6fb0d71 0x176c1f884310eba 0x77c62a4e138046) (w 0x31564ec88ab1232 0x25d470dcbd712f1 0x177c1de89db1632 0x1d0462a4e238786)) (q (w 0x35ba62ac3c3019a 0x34dc5804e2f8df2 0x77c36a86810b4a 0x37d44568943118e) (w 0xfc47178e2311d6 0x3943ae843108c6 0xef429e8c551736 0x13bc01183e5088a))) (q (q (w 0xf0c1e78981097a 0x38c4e088c09603 0x77c65d84310eba 0x241c48b88a70a32) (w 0xef429e8b0114b2 0x12f42778023088a 0xc741e785df1302 0x2c06340860c9383)) (q (w 0x1b5471789630c7a 0x24fc4b38e1312c2 0x15dc41b8aed1382 0x13542228b85063a) (w 0xf3c4c084ef07ca 0xc7625e84d70786 0x236441bc30b0f89 0x315608288851383))))) (q (q (q (q (w 0x220c65dc3871c4d 0x227c586888b1736 0x34de4478889112a 0x384e05e834f055d) (w 0x16944504e2f8616 0x2d2c4f38b9b0ba6 0xe440f58e2f1176 0x38e470988b09c73)) (q (w 0x166421c4e398616 0x17642e984a71c7b 0x282c48b85191a76 0x34dc71c890d14b2) (w 0xe4462a8aed0e66 0x26040668105063a 0xf0c2ef84d50a7a 0x1ae218ec4bd09ae))) (q (q (w 0x1ebc6df4d3b8bfe 0x39163e688030f3e 0x76c713851f0ba5 0xc045044e27870e) (w 0xafc71a4a09817a 0x1ed46df4e4b8d72 0x393e2ee88050f3e 0x22a445083011351)) (q (w 0x26c471a8355004e 0x151435c8d410c02 0x12f41f88a3d0a46 0xf4c3f887a90a7a) (w 0x1f6428c86cd088a 0xe0411f8b528fb3 0x2bf414081b70dde 0x2024217803f0d72)))) (q (q (q (w 0x12f43ec83f71b7e 0x38fc3f78091019a 0x2e8407280e319fa 0x1fcc3d587dd0046) (w 0x1fc43b387a90fd2 0x24721c0c44507a6 0xe0453546ef948a 0x2e8407280e31c7e)) (q (w 0x39121c0c023088a 0x24472786b90a46 0x148c72547678762 0x10c43ecc8050f4e) (w 0x1d9c072875d0eb2 0xe041f3840b07d6 0x8c22284bd11ba 0x26a61808a168703))) (q (q (w 0x2a6c4d48cad1249 0x243c5b38912948b 0x2912535c915122e 0xd840c54a458a8a) (w 0x3bc03481a3151a 0x20543c487790aaa 0x1f34401843113da 0x1804719880480d3)) (q (w 0x4c40c54789844e 0x155407781a306c2 0x1ecc40b87b70eb6 0x11c41f88e2b0f5a) (w 0x8c0668a4500d2 0x9e4140822704b2 0x2022034c22b0506 0x148c1fb86b90ff6)))))) (q (q (q (q (q (w 0x276c70d4817885e 0x286a522c9751292 0x2b7c56a85190966 0x1b346fb8c43128a) (w 0x37d44bb4afd8506 0x1bc457e4b53928e 0x29161418a4516a6 0x258c57ec63918f9)) (q (w 0x257c49f896712c2 0x2e6c1058a4516a7 0xa0c53580690572 0x54115822711ba) (w 0xe0400183c50016 0x11141de853d1302 0x2e1425e84ef07ca 0xe063a088dc80d3))) (q (q (w 0x82c5d08015044d 0x28da522c08107d6 0x28ba656c3c507ce 0xe040344d418a32) (w 0x221425e84d509ae 0x38d2034c105063a 0x1fc435c87a90c02 0x28f41e980910a46)) (q (w 0x37de01184451742 0x244a5e2c30b1789 0x24245058e1b93ca 0xd745e28e33921a) (w 0x148c2a287250e6e 0xeea5e2c3910a7a 0x391618581eb17c6 0x258c725c35113d5)))) (q (q (q (w 0x3916722895f12ca 0x8ac13787371c66 0x14f46fb8e33802a 0xfc41f583911302) (w 0xdda6fbc4bd09de 0x894100823d0476 0x17fc5e2872504de 0x1ae43ee87a90c02)) (q (w 0x38c29187e90fe2 0x20451e83d30122 0xfac1f88df70016 0x12f42778023088a) (w 0x36fa1bbc3911302 0x1fa43f887ab0f52 0x1f761c88e3307a6 0x1f741e283e70ecd))) (q (q (w 0x8c222853d097a 0xe444f78e208ecf 0x146418289ac8fbb 0x243448489051182) (w 0x177435c86e10fba 0xf4c04880e30fd2 0x9c005840b0102 0x14f406683770ece)) (q (w 0x12f42778023088a 0x279456943779302 0x27bc4a38965134e 0x35f423787250dc2) (w 0x89c16082bf102e 0xe4429e8ba1002a 0x39452280810e2e 0x1f623b3c4450046))))) (q (q (q (q (w 0xf14656875d0eb2 0x3945228081097a 0x39323ecc4450046 0x1d9c48689091bea) (w 0x2e6c0728a450fb2 0x11141de853d06ee 0x12f4277802307ca 0x1b044f743779302)) (q (w 0x2e3458682d512f6 0xc1457247678616 0x26b648b89050fbb 0x14f406687678ece) (w 0x2b961a883ba95a7 0x2b944bd89f111a5 0x259a572c30b03d6 0x2b965728965137e))) (q (q (w 0x230428c85a5188d 0x2b944868909122e 0x2e8400a822b04de 0x2e6c07287d90102) (w 0x111429e837715a6 0x260425e84ef0046 0xc2c7098b4a86ef 0x2b024d6c9ad0722)) (q (w 0x1b442c34ad38c72 0x230465d8908978b 0x32ee71c890d122e 0x1ccc4d68b9b0fb2) (w 0x12f4277853d019a 0xddc57683771302 0x135c082888500d2 0x1a618e84bd09aa)))) (q (q (q (w 0x24dc4558a091231 0xfc410389ec863b 0x22ec504892686ef 0x248c58788d08fb3) (w 0x24dc5e688aa9413 0x37d618d86b8979b 0x152429e87471799 0x241a5e6c7390a96)) (q (w 0x22ca5e6cbcd0e8e 0x37de3788b6713fa 0x25ac4a28ad312e1 0x251c57e897295a7) (w 0x38ce71788b895fb 0x33365e1830b199a 0x3936182838505a5 0xe1c5cb869f14e1))) (q (q (w 0x39344828b9b1182 0x30241a987110d76 0x245c45389130de2 0x1a7e3a18ccd122a) (w 0x22124face2f13e9 0x33408287390d3e 0x152c2a489810a7a 0x1bc4609469f979a)) (q (w 0x245c48788a7179b 0x135434f80689827 0xc744464069897a 0x1a7e39c88e4863b) (w 0x2212034caf100d1 0x333618e89f593ea 0x228a728ce2f1165 0x28da729c6d11312)))))))) (q (q (q (q (q (q (q (w 0x395605985450aa2 0x245c94e5787ce 0x24008822a9727 0x227418089249cb3) (w 0x247450e88a89cb7 0x1f644d48e5d8de2 0x249272fc6f9089e 0x2c6e3a08b1b1352)) (q (w 0x39861f38bab0829 0x33472f8b1b1109 0x1fc01f4b1b9302 0x86402b82291cbf) (w 0xfc40c5836906c2 0x3954232847107ce 0x1d3c3ac87630f5a 0x5440ab814b166a))) (q (q (w 0x8c0438b1b0166 0x2c6e4c084bd09de 0x3832248c4911175 0x218445b8e6383aa) (w 0x281c732c8b11142 0x399e37c844f0922 0x226c44181e31c19 0x225444f888110be)) (q (w 0x276c517894890bf 0x23542a785431cc2 0x25da734c97b10fe 0x234c4b2887d1cc6) (w 0x231c706886e9cd7 0x35044a24e6d93ca 0x77c736887b15aa 0x18f463e4e6f819a)))) (q (q (q (w 0x39ce4b1893f1ce3 0x150c7308e6f12c2 0x39a47328e6b0a9e 0xa0c1058e6710be) (w 0x4472c82270502 0x14f404b8de90012 0xf944c080cd09a2 0x2e6c15c84bd09de)) (q (w 0x27944a44e619636 0x39540ea83e71606 0x39a629e896711aa 0x39be0ea81e910c5) (w 0x39bc29e8e571cd9 0x21c140828311d6 0xfc44024e578046 0x1ae472a87bb03e6))) (q (q (w 0xaf41608833044a 0x12f41d1835f06c6 0x154c2a2815902a2 0x2cc3ac87510eba) (w 0x23920acc023010e 0x2e6c4428e691cae 0x13bc0ac8023010e 0x2c6c7308981097a)) (q (w 0x1a40828b8511ba 0x1f663ec889e9637 0x41455987331c65 0x2c6c034809717be) (w 0x25c5ef4e57853e 0xf9c28c89469cd3 0x7ac1858e55024a 0x154c7348965113a))))) (q (q (q (q (w 0x21c27780231cae 0x12f44c08b1b019a 0xa7c0348097020a 0x27646274e5795e2) (w 0x13bc26980270816 0x1cdc33d4e69897a 0x39d621786e90e4a 0x222c73bc30b0561)) (q (w 0x39e641a83510d9a 0x261a73dc2730f75 0x15da4c3c6cd06a2 0x2e1436683511cee) (w 0x1ccc636872e9cfb 0x3340f581250a32 0x2acc2698d310616 0x2e1473e8981097a))) (q (q (w 0xa7c0348097020a 0xcd41564ab39cae 0x9141564e5783e2 0xdb473a4e7d83e2) (w 0x29144c68cad047e 0x7dc0f8884d1742 0xa4407289cf0eba 0x11144c084ef0046)) (q (w 0x39d625e84d509ae 0xefc6568d67197d 0x39fe05184bd0786 0x3a0600983c30761) (w 0x37a44538a2d1cb1 0xfac74084d31caa 0x1464013890907ce 0x241418281250242)))) (q (q (q (w 0x12f42778023019a 0x260404380971112 0x82c237867a945b 0xa5c37582c30e4a) (w 0x315233dc23f06da 0x190c20f4e838df2 0x2362742c5190962 0x94c32e4ab39566)) (q (w 0x7dc41582ad1d0f 0x273c0fa8e749d13 0x1c9412f8e309ceb 0x1ae414987bb06ea) (w 0x38ac402852303e2 0x2e8404083eb195a 0x135c22287371d12 0x1d74420875109aa))) (q (q (w 0x13bc011874f0f5a 0x8c59a8981097a 0xdd64c084bd09de 0x248c360830505a9) (w 0x239c36489eb0e22 0x3a2e19487371c63 0xa5415582a903ee 0x1be44c080cd06ea)) (q (w 0xdd625e84d50a7a 0x7d41e78e8b0559 0x135c4c080cd06ea 0x39d425e84d50a7a) (w 0xc1428c8a5c86eb 0x39d60f581210246 0x8ac6298737175d 0xf2473a80271c56)))))) (q (q (q (q (q (w 0x2122745c5df1082 0x2d5e269884316ae 0x1be425e81f71d16 0x22b474288b69d17) (w 0xd4c2b78e309d1b 0x3a3639b88e71d1a 0x2d41f283bd1cfe 0x310c36082d49d1f)) (q (w 0xd4c45488b7060a 0x1cdc718c8e71c62 0x3a3c748c4d30a7a 0x1eb474580b50546) (w 0x323405180b70e9e 0x12f42778023012e 0x38aa747c981019a 0x3a562058e9387d6))) (q (q (w 0x2d41f283bd1d1a 0x2dc3a787ad1d16 0x8c04b8c8d0146 0x260406684bd09de) (w 0x3347458e8f1d22 0x1eb464680b5012e 0x13bc01180b70e9e 0xdd40518981097a)) (q (w 0x3a3603f8d5a9d17 0x94612282510456 0xd241b686eb0e49 0x351c237847104a2) (w 0x3a3e3a887d51936 0xa9c74783c319a5 0xa4437c81f719b6 0x7c412882a69d1f)))) (q (q (q (w 0xdc41b687bb00d6 0x10ac21e8d471b02 0x32343f88e7f07a6 0x28c05b87510eea) (w 0x1cdc33d4e918522 0xa440f8898c8cf7 0x1c4436488e69d2f 0x82c40286b90dc2)) (q (w 0xca41a48245044a 0x14f433d8e97054e 0x70c7478e9109a6 0x1f547458b9b0522) (w 0x1d443fe884d0f36 0x2d405b80a3191a 0x8c082857706ea 0x1be44c084bd09de))) (q (q (w 0xdd65598b850722 0x239233dc1f71d2d 0xc1457c437586ea 0x227449288d31567) (w 0x2e6e2a2834895f3 0x14640138e93128d 0x7ac18281250242 0x3a2e4b2889d124a)) (q (w 0xdd6578837515dd 0x38aa18ec31d120d 0x89c3dd83770f5e 0x25fc4be8a3c9d1f) (w 0x2454719889c9d27 0xdd639c83749c67 0x249c52e8b671245 0x2c4433088ea9d2f))))) (q (q (q (q (w 0x3a6e1de8e9991ce 0x9d411482650d31 0x31f631b8c7c9d3b 0x25ec4b68e9f92e6) (w 0x1d2474d8ea1960a 0x197c14987bf1d3a 0x202429185430d72 0x2e841f58cad0812)) (q (w 0x12f40fb81f10102 0x1d641f2844505e2 0x3a8e3ae885d1082 0x9840a9814d0315) (w 0x18a43df834904c6 0x3a246ce87450d26 0xa4c3828ba11056 0xaac1568e950d6a))) (q (q (w 0x21043ea87ad1d46 0x1d743a8874f0eb2 0x135426b8445166a 0x260425e84ef0046) (w 0x37b4466462985e2 0x3a8e48f895f12de 0x91e75186c9048d 0x66c25184b700dd)) (q (w 0x24dc58281d50baa 0x234c57c85a50712 0x25ec4b28925113a 0x7dc1948705048e) (w 0xa5407182ab0552 0x91e29e80cd05e2 0x1d5474787d31735 0x1c1473e8259073a)))) (q (q (q (w 0xab4113822b0526 0x18a40fa800b0556 0x13bc1238023088a 0x260425e84d509ae) (w 0xf9c1e9424785e2 0x205440d87cd0fda 0x2022314c4450aaa 0x1fb61f383eb0ffe)) (q (w 0x28f43f483f10bb9 0x1c0435c87ed07a6 0x153257cc4450c52 0x2e6e1f387ed0ffe) (w 0xdd4082824700d1 0x356c0d683a2848f 0x15c3dd822906d2 0xc9a752c7590ea2))) (q (q (w 0x20243008ea506c2 0x148c29286b91ace 0x2dc0518759097a 0xa9415181f103ee) (w 0x239c62188ea9d4f 0x1ae43708ea10e8a 0xf9425e83eb1ace 0x2cb47524ea98e82)) (q (w 0x25044f2896a9d4b 0x1762755c95f112e 0x226c4b184b30a32 0x3aaa756c87b128a) (w 0x27944a34eaf9886 0x3ab47578965113a 0x8741d1819d035a 0x3abe35c86070dc2))))))) (q (q (q (q (q (q (w 0x225c45981df1d55 0x2d9c4774eab92be 0x258c0f48eac9d63 0x2b7e1408adf1136) (w 0x2792758ceb11d55 0x22e44a38eb383be 0x2b7c7588965113a 0x1abc19381750746)) (q (w 0x8fc1b0867d1d5e 0x10ac7548d471d4a 0xa8c1528ea70aaa 0x2d425e81f703e2) (w 0x28c05b8b3505e2 0x8c646884d103e 0x3a9e3a287410a7a 0x2d9c3608da1124d))) (q (q (w 0xe4447388eb1886 0xfac3a08ea10e8a 0x249a6d0c53d07ca 0x310c5b386c105ae) (w 0x2c0c54a89229d43 0x3a847554ea98e8a 0x25ec54a89249d43 0xe8c1ae8ea91d42)) (q (w 0x15c1158d5b035a 0x1d6417882930542 0x2eda750c7450e82 0x8945968d470856) (w 0xa9c1ce83350656 0x2dc05a8da11d42 0x5cc64682f10146 0x21225dbc7410a7a)))) (q (q (q (w 0x2edc04485ef1d0e 0x2cd417880cd1d4e 0x323442080a3016e 0x1d143a084d10046) (w 0x19fc1118698976f 0x112c21f823f082a 0x148c3a485551062 0xfac6b386b90df6)) (q (w 0x207c05a84bd07ce 0xa8c268885d109a 0x1ae41f888089b43 0x12f42a786fb1a1e) (w 0x225c67d88b29d0f 0x22a41a9891899f7 0x1cac5da8a709d43 0x1bc43888ea10db2))) (q (q (w 0x3a9e0f585d8976b 0x227c49c896713b6 0x1d4136835d176a 0x8a434c8d5b0916) (w 0x2ed2754c68f04ea 0xc140924eb58d92 0x249c4ed81eb1d6f 0x3ae644f893912ce)) (q (w 0x3ad4754835d17d5 0x2fae34787510d92 0x7ac18285190249 0x249444e8d6f128e) (w 0x18045f54ea992ca 0x205c35c85fd0bfe 0x1c3432885230a4a 0x205e29e86c90de2))))) (q (q (q (q (w 0x29c45f5c38511b9 0x2fac75a4ebb8db2 0x15542158d470bfa 0x1bc43888ea1102e) (w 0x33ec75c8ea90d92 0x368474387490d1e 0x12f40f882a3054a 0x1d6417880b5012e)) (q (w 0x217440f80b70146 0x1eea40bc53d191a 0x197a75ac27d04ea 0x8ec34c8ebd8896) (w 0x3ad411282191a2a 0x150c4014ebf8e92 0x37d41534ec18a9e 0x3b0475f82931d87))) (q (q (w 0xfac6b38e2b081a 0x21043a884bd07ce 0x1eb4646885d109a 0x103605180b70e9e) (w 0x3a8475fcbeb1529 0x3aa436486f10e22 0x3b1675c874919f6 0x247c44b87dd1261)) (q (w 0x24a44ec8aea9d8f 0x2d4c569888d1266 0x2bae36c82d7070a 0x248a73dc27b1cf5) (w 0x3b1c575892118fa 0x343c1f88e2b004e 0x12f4762854f0e7a 0x323442e83e5016a)))) (q (q (q (w 0x28c05b874f0f5a 0x205c2068eb90a7a 0x35ba206c09705e2 0xca438987491d16) (w 0x17bc42486510e0e 0x13445db840d03ee 0xbc406680970a7a 0x1d3c3d68c8d10ba)) (q (w 0x103605180b70046 0x25cc36c86370c25 0x1d04492896d160a 0x257c2b788b2902f) (w 0x2ede3a28e9a95d7 0xfac5db881712f5 0xe8a40bc74107ca 0x1abc56f832702ea))) (q (q (w 0x5d61b08eaf1d62 0x2b7e49f856f1159 0x2ede33086430bed 0x31f64b1856f116d) (w 0x5d45758adf176e 0x2c14742894682eb 0x5d44b2889d12da 0x351c752823f0cfa)) (q (w 0xa9440b8ba10856 0xf9405a81f10546 0x213405b80a3166a 0x134c1de8023191a) (w 0x1d0425e82f1081a 0x95c75241758e8a 0x1d6414982a100ae 0xcd41958daa902f)))))) (q (q (q (q (q (w 0x351c40b82a7073a 0x2e8421584470892 0x1eb459a81751d2a 0x28c05b80230e9e) (w 0x12f4178840d09a6 0x10c40be852e82eb 0x8640d683f10746 0x8ac112823b1ab6)) (q (w 0xa842f580570cba 0x2cd435886b50526 0x1d3c3d688410eb2 0x1fa0d6c1f70046) (w 0x1eec6ad8c9b04c6 0x8ac1128d5900ba 0xe741cf83350656 0xf0c1e481ad054e))) (q (q (w 0x1d043a2817503ee 0x323442087fd016a 0x28c01187510eda 0x13bc20684d3016e) (w 0x5d625e82f11302 0x1d2432f8e9d0f75 0x200c35c86e50dda 0x102c2048d67077e)) (q (w 0xa8c0f884bd07ce 0x225c73a8930835b 0xc14090439f92be 0x223c48d8929102f) (w 0x3a14182891c9a1f 0x133c62c8e690242 0xef427783e509d6 0x316601384bd09a6)))) (q (q (q (w 0x226c49188171269 0x9c1cf8d0f18b2 0x97c5e98229033a 0x1eec596860704d2) (w 0x1d2438486e70d5e 0x10b43a88b35019a 0x2e842158d47088e 0x13bc4c0802309a6)) (q (w 0x19cc34c425f897a 0x3a821cfceb50f76 0x205e37887111d76 0x22a25e9cce3125d) (w 0x3aec62cc91d0ade 0x2ed240bc6c9102e 0x1b243888ea117d6 0xc144424bb58de2))) (q (q (w 0x1c2c62c8beb0766 0x9bc2fd8bb517a6 0x1b2440b866d0d32 0x1a3c39e8cfb1d52) (w 0x111c6a385fd04be 0x2e8475c842b087a 0x25c0f882a5035a 0x2dc0518751019a)) (q (w 0x8c646885d1082 0x13bc20684d3077a 0x5d425e82f11302 0xcc45964bb5816a) (w 0x2e842158d4704be 0x13bc4c0802309a6 0x2f4e3a484bd05e2 0x8945e9833f04ad))))) (q (q (q (q (w 0x3a545d08449088e 0x13bc011874f0f5a 0x12f417884d31302 0x39ec6ad4c598e92) (w 0x97c5e98331044e 0x1d3c3d68e950ea2 0x13bc4c0802309a6 0x31643a482f1097a)) (q (w 0xde40e48d5284bf 0x8f411d827b0276 0x1f8459a8c5904be 0x1d443cd87910eea) (w 0x3a545d0842d0856 0x13bc011874f0f5a 0x12f417884d31302 0xa4c3c48ec284bf))) (q (q (w 0x1a641428eb51ab6 0x1cf475488170cda 0x10f422388e704be 0x2ed474a8ba11d72) (w 0x21743a880cd012e 0x8c3a787ad191a 0x103426980a3016e 0x12f4178898109de)) (q (w 0xc5212fc0b502ea 0x2a5416a83851cd2 0x39d448c47898db2 0x22aa40bc88b123a) (w 0xe143c4888d141a 0x33414f810505ae 0x1b64178822b1302 0x2a56734888c8f13)))) (q (q (q (w 0x8ac0138789102d 0x3ae40fb85df016a 0x134c12f87898786 0x5d404b80cd081a) (w 0xbc44c084bd09de 0x205e1ba8247020a 0x39ec12c8d5b044d 0x36ca5dac7510f76)) (q (w 0x205c0eb8bb50662 0x217405180b70e92 0x7dc0ba8023191a 0x1034269825f0786) (w 0xdd4123898109de 0x205e25e82f1020a 0x33425e878909a5 0x91c04b82f11302))) (q (q (w 0x38aa3c4c10506ea 0xa1430c8bd39ab6 0xf0c40b87890d26 0x134c0ba825f03ee) (w 0x8c3a787ad081a 0x2dc051898109de 0xdd408284bd05e2 0x2c6c5354175848e)) (q (w 0x58212fc3750a7a 0x934206c3a302fa 0x68c1008d1d0676 0xcec1968b2c8c33) (w 0x356c03f817f0746 0x5fe0d1822b044a 0xe7402b813102c1 0x10f42248d4702fe))))))))) (q (q (q (q (q (q (q (q (w 0x186474a8ba10856 0x1d640d187ad0f4e 0x4c6b48b350e9e 0x5d4082825f09a6) (w 0x21c3a287410722 0x12f42778023048e 0x32aa0bfc2f71302 0xfc40c5891106ba)) (q (w 0x245c48a891308e2 0xdd458d814b1caa 0x12f42778023010e 0xda43dd46199302) (w 0x356c114436186c2 0x1eec0c5806504c6 0x68c1d1832d0292 0x2d0a032c75106c2))) (q (q (w 0xe7402b82810262 0x134c52883c900ca 0x1d640d1876d0c32 0x7cc6b48b350ea2) (w 0xe440ba81050022 0x91c04387450e82 0x260425e84ef0046 0x1852098c17f05ee)) (q (w 0x1b642ed89110d02 0x245c48289130bda 0x91c1ba8b1b09a2 0xf943a2839102ea) (w 0x5fc25e82f709de 0x15420643618262 0x8ac0328d5b0676 0x2f4a032c1a3010e)))) (q (q (q (w 0x1eb403282811bfe 0x35a459a875d0e9e 0x134c52880130792 0x8c0bf813106c2) (w 0x1d144c0808709de 0x41425e82f70e82 0x1960ba824706ea 0x52c72a84710315)) (q (w 0x3a14494413182a2 0x24bc44689351262 0xb3c18288888297 0x247a0bfcbeb161a) (w 0x247448d89231d0a 0x3ae40a5817f1116 0x1d2438486e51ae6 0xef43ae885d07ca))) (q (q (w 0x3a020bfc4bd09a6 0x1a62167c3eb0816 0x10f46a388311a76 0xb3c5d0842b085a) (w 0x4c4269817f0e7a 0x92c12787bd06f2 0x80468e823d0476 0x1d443ac87e10f4e)) (q (w 0x446b48b350eba 0x8c04380cd012e 0x4c64c084bd09de 0x1ebc42e8ec10e91) (w 0x105471586970f6a 0x113a1b0c3e707d6 0x34da206c31d0ece 0x2472c8361135a))))) (q (q (q (q (w 0x13bc01180cd1bd2 0x14f40988981097a 0x28b21b0c8dd09a2 0x17b673c890d1416) (w 0x1d3c44287ad1d16 0x23741b080b30aa6 0x8c04380cd012e 0x4c44c084bd09de)) (q (w 0x24644d4888c86c3 0x17b44424619920e 0x3ae43a48ea90c32 0x1d7442e8097019a) (w 0xd8426982cf0026 0x21c25e84ef0046 0xccc3dd46199302 0x1fc0bd81610686))) (q (q (w 0x8946ad82070342 0x1c220bdc7510456 0x5fa199c6e70666 0x1cf43a887bb0686) (w 0x8ec5da417f8666 0x18640bd833302fe 0x10f422384491a8e 0x35a459a8ba10856)) (q (w 0xd842698013059e 0x21c06680970262 0x260425e84ef0046 0xf9c2f68ea88263) (w 0x395442e8749110a 0x25c6b4875d0aa6 0x13bc0118087019a 0x5ee46e8981097a)))) (q (q (q (w 0x2cc5d487030819 0x2604066853d02f6 0x3a0c46e417b8262 0x1d220bfc06502ea) (w 0x27645eb43619d52 0x223449a89291266 0x2f84488440d925e 0xef4486891314b2)) (q (w 0x2c345f4891c8bdb 0x222a30cc3bd0bda 0x103430c8889161a 0x381c2184619877a) (w 0x1cf430c83f10bb6 0x1d6442e817f06c2 0x4c1e48eb90eba 0x177c0bd84d314a2))) (q (q (w 0x13bc1f280230262 0x12f44c080cd010e 0x91c04b8375020a 0x196578806502ea) (w 0x62a098c42b16a1 0x62a0bac26104c6 0x5d4112825d04b6 0x5ee746822882eb)) (q (w 0x5fe5968bb50449 0x21246a387070261 0x2d4268884319a2 0x91e646881f016e) (w 0x9a413581a10315 0x2cb41148ad91ab6 0x1eec21781331a8e 0x1bb435c41a18ea2)))))) (q (q (q (q (q (w 0x10c43da821884bb 0x3822135c3e707d6 0x7dc2228cad1012 0xa444e784d509ae) (w 0x10521b0c3eb097a 0x10fc30cca43043e 0x148c418855506be 0x12f40fb8d670d72)) (q (w 0x1a4e268881f0522 0x1a5e11282030f75 0xa9c1ce83350656 0x1ddc13647678522) (w 0x325402b83630406 0x1ae41df8cad0dda 0xd843498d6709a6 0x12f41f383eb0cf2))) (q (q (w 0x35b43ae884d0eb2 0x7c40fb829105ca 0x135c2228ba08cf3 0x82c41e469389aa) (w 0x10ac0988df08f13 0x1e2440bcd470f6b 0x7dc0f886790d26 0x1d043a28d6d0ece)) (q (w 0x1d4425e82e50522 0x368233cc75d103e 0xc6c418476783ee 0x25ca4d6c523107b) (w 0x334c327897b1582 0x26b435c8d670bbe 0x1d243478767054e 0xa441f284d11d82)))) (q (q (q (w 0x101c42e84bd05ca 0x1eea327c3eb07ce 0x1ae410182450636 0x2024113822b054e) (w 0x134c528840b035a 0xa441f583610c9e 0x1d643a884bd05ca 0x19e43ae885d1082)) (q (w 0x273c0fb8692835b 0x24bc6f1888c8c9f 0x17542d289dc8ecf 0x23944eec1eb0246) (w 0x7ac0914a2d910a 0x2b0644f896713b6 0x28b61cf848b1459 0xc440f283530769))) (q (q (w 0x27764ee889d1102 0x27744b28bcd1161 0x1ae42ff86990916 0x9c5608a2d0642) (w 0xa4414f82b91b12 0xb946c0835d03e2 0x279c1a989468bff 0x7ac09183b70a32)) (q (w 0x169453388d293bb 0xedc1dc811f0ba6 0xeda516c1eb13ba 0x259445881d306a6) (w 0xd4c45d4a679196 0x7ac51683b712f6 0x9bc4428b1b94ce 0xd743b38ebd0bfe))))) (q (q (q (q (w 0x4c467d8d471b02 0xa4429e8e870e92 0x210440f87590ea2 0x25c33c875d10ba) (w 0xb940d6864f016a 0x7c40fb84bd020a 0x24dc2b787668bff 0x17ea5a1c92f1156)) (q (w 0x2ba2385c6c90e16 0x1c2c5848947145e 0xedc1dc811f1636 0x221453381eb13ba) (w 0x1ac0bd826f1686 0x1a3c67d839f047e 0x1d7442e80cd0e92 0x1d443cd81c30eea))) (q (q (w 0x9a464a439f86ba 0x1c2435786e70c0e 0x351c1058d81073e 0x10ac21e84470892) (w 0x17fc26983bd1742 0xae40fb81f1054a 0x19e414880eb019a 0x6b432780b5012e)) (q (w 0x41407280ed05ca 0x3ad4112439f897a 0x82c40b45ff99d2 0x207c3a887490bfe) (w 0x20222ffc75d10ba 0xcc419f86b902fe 0x1d6414885ff0dfa 0x234c65a88a08bff)))) (q (q (q (w 0x25ec65a88ba8dfb 0x205e1db86fd070e 0x2776469856f1141 0xe1c4bd856f1175) (w 0xe1c4654a2f93ba 0xedc40b8a2f12ce 0x1a641378885136e 0x1a3c18d86b90bc2)) (q (w 0xca43a48b430692 0x2ed434b48178bbe 0x94440b8331145f 0x351c64d846f08e2) (w 0x17fc1238cdb09a6 0x2d40e1839f054e 0x19e40d6864f012e 0x1ff442e879b0faa))) (q (q (w 0x394082875d0ea2 0xb9414880ed01d6 0x7d44e741ad897a 0x15c34b4247816e) (w 0xa4415383350656 0x17fe10f8a42873f 0x20c421f83210c31 0x207c26885230aaa)) (q (w 0x96c1144523816a 0x1bb464a82031486 0x134c20583bf0862 0xa4425e81f10a46) (w 0x102c115452387ce 0x26b41a484d3048a 0x12f429182a70636 0x134a291c0b50522))))))) (q (q (q (q (q (q (w 0x148c76086e51766 0x12f41488d670d72 0x1ed2291c3e70faa 0x1aa30cc75d103e) (w 0x33a45da464f84ce 0x96c3dd4679848a 0x6b612381ac8d2f 0x25ac4668e0d10ed)) (q (w 0x2d9c46847b592de 0x2d9c4754a6791a6 0x174c28f8e6b15d3 0x2c0a58dca670b4a) (w 0x1ed458d897b1886 0x258c5b3895e8f6b 0x1ed63da896712ca 0x2c6e1f28e3b1d3d))) (q (q (w 0x1c2c3874b5191d6 0x2d444bd8b031767 0x1b840ce87b511ce 0xafc3a486b90746) (w 0x1f411486990582 0x134c1de840b0812 0x934035867f1caa 0x347411d824b049e)) (q (w 0x12f427584cf0402 0x217442682e501d6 0x1e9c3a887750eba 0x1d6440483e7080e) (w 0x1ed61f580ed01ca 0x8ac2058e5509a5 0x58429686b896a3 0xefc1138059057e)))) (q (q (q (w 0xe8412f84d30816 0xe443a2839d0502 0x1d443c8876d01d6 0x2d441f587591012) (w 0x1a46f483e70f6a 0x3b42778375035a 0x194172898101ca 0x10c21cec4bd020a)) (q (w 0xa5c1df86b90dda 0x9d472a87bb09a6 0x21743a8839d0e92 0xfac3ac88090eba) (w 0x37a41f387b516a2 0x13bc1ba81ad00d2 0xb944c080e501da 0xe7625e810500ca))) (q (q (w 0xe7413c827d0e91 0x1a46f487b516a2 0x1d7442e8375035a 0x2604072810501da) (w 0x19417284ef07ce 0x1b946b9439d897a 0x102c71a82bf0d72 0x20241ce855309a6)) (q (w 0xdd40d680691bd2 0x41407287590f4e 0x13bc1f5898101da 0xe7625e806505ca) (w 0xf9c1ce8e5514a1 0x4146f480ed01ca 0x12f427781ad00d2 0xe7603283751302))))) (q (q (q (q (w 0x134c34c81590e91 0x10ac2378ba10cbe 0x8941058d471936 0x21043fe84bd0402) (w 0x1d643d3875d10ba 0x58232fc0ed01ca 0x369c09e8d5b036e 0x134c5d0842b085a)) (q (w 0xb9407584bd02b2 0x3b407287510f22 0x243428c8a868f6b 0x22140908c4f0616) (w 0x10f40bd819d152a 0x82c01384d31742 0x369c0358e550bfa 0x13bc07580cd1a8e))) (q (q (w 0x1dd46f48097097a 0x260407680e50ea2 0x11bc34c477585ca 0x1ed43a4877508ca) (w 0x2174125824f049a 0x8f407280ed0eba 0x13bc6f4865f0476 0x1dd61728981097a)) (q (w 0x202421788310d71 0x89410582bf1a8e 0x13bc32f823d0eea 0x1d643ae8de9097a) (w 0xb944c080ed01ca 0xa0414287488cbf 0xe443a2825e8eeb 0x260425e84ef035a)))) (q (q (q (w 0x1ed61ba806505ca 0x24445a8c6d51a79 0x245c5e6c90d1182 0x1ed446e888515ca) (w 0x1ae426986e10a7a 0xafc21588091742 0x356c71a8da70416 0x3ac32f826f0eea)) (q (w 0x12f427781ad00d2 0x1e9c3ae885d06ea 0x3b408280e50eb2 0xe7403282e51302) (w 0x1c2433e8dd68cbf 0x894100824b0476 0xccc1058d5b1cf6 0x10ac2238d471b4e))) (q (q (w 0x1cf42a984d31742 0x6b40348de90cbe 0x1d441ba84bd09de 0x1d643d3875d109a) (w 0x2604076810501ca 0x197e1ce806505ca 0xaf429781490745 0x1ed63c481b70d62)) (q (w 0x19cc3dd829704b9 0x395421887b50e92 0x35fc5c48d5b03e6 0x82c59985db1b12) (w 0x21743a882e51a8e 0x9b43dd425d8eba 0xaf614b82bd057e 0x19ce7568e6d1109)))))) (q (q (q (q (q (w 0x1ed62ad856b0871 0x251c44e8d4110f9 0x19ca5f0c0cd1612 0x227a5f4c4630f6a) (w 0x2f845f48c4f9c46 0x12f427783f107ca 0x259c7398cee97d3 0x6740db8be918b3)) (q (w 0x20c4190831b0746 0x1d741f280eb0572 0x11bc21780e501da 0xe8a5f4c4bd09de) (w 0xb040db87bb065a 0x8ac1128d5b0406 0xaf45f486b90bca 0x11c42378751012e))) (q (q (w 0x3b41ce865f04ba 0x564269874501ca 0x13bc0d680691bd2 0xb9408283751302) (w 0xe8a0acc4bd00ca 0x8946ad82c1036e 0x5640f9833b1b7a 0x4146f480ed01ca)) (q (w 0x12f427781ad00d2 0x19417283751302 0x34f20acc65f073a 0x1c3448b88c10d76) (w 0x25920dbcbe113de 0x2fa64b3890d137e 0x14f446e86e1036e 0x179c2f184d30d72)))) (q (q (q (w 0x260425e8d5b0456 0x1fa0dbc651012e 0x24520a8c15702a2 0x2214090830b1d06) (w 0x25c0668105152a 0x260427781ad00d2 0x9c25e806506ea 0x41462a876682af)) (q (w 0x12f427781ad01d6 0x178e1ba80651302 0x17342e5842111bd 0x22544db892e8843) (w 0x9c0ab85e30842 0x134c1de85e70456 0x195415e81b702a2 0x11c40ac87490d32))) (q (q (w 0xae412e846508de 0x1a46f483e501d6 0xdd425e84ef035a 0x3b43ae885d0ea2) (w 0xb944c080e5020a 0x54632f839d00ca 0x21346a3867d1665 0x39bc44241578eba)) (q (w 0x2f8462787b50ce6 0x13bc1f8846307ca 0x8742f78c59097a 0x2ebc02b82970586) (w 0x9c40ab842b08de 0x3ac15c8745072e 0x6b4034809707ca 0x21043ac84bd09de))))) (q (q (q (q (w 0x5443ba865f073a 0x414076875d10ba 0x194172898101ca 0xc8435c415986ea) (w 0x259212ec2c3036f 0x2254497890d130e 0x24443788b5084e3 0x23745ef89171182)) (q (w 0x1a44599827117c2 0x5443ba81590e92 0x1a404b80eb0572 0xdd425e84ef035a) (w 0x414076875d10ba 0xe74032898101ca 0x24c38441518cbe 0x38646bf86e50bce))) (q (q (w 0x13bc1728d470416 0x80c19987ba8127 0x8ac11481f30bce 0x17b4185812082b3) (w 0x3cc44d42bd936e 0x9c15e888f1132 0x24c1f8840d02b2 0x3ac06684eb099e)) (q (w 0x1d4404b84ef07ca 0x177c4c080ed01ca 0x154c26983bd179e 0x24e25e82e51bd2) (w 0x16e6a3805b02ad 0xaf64db8e6d1d59 0xeea1cbcc8b1105 0x10864db85ed0616)))) (q (q (q (w 0x108444a8397113d 0xa1c4e98160872f 0x2d72143c1c700b2 0x39ec14b83330dce) (w 0x10341cb8329050e 0x75c02d842f07e2 0x134c1de809304de 0x1d0439e8553179e)) (q (w 0xe7432f85df02a2 0x1a46f483e501d6 0xdd425e84ef035a 0x1f1c3cd87910eda) (w 0x260407680e50ea2 0x58202dc10500ca 0xa5c67482c3063e 0x82c6ad80771cf6))) (q (q (w 0x10ac2248d471b4e 0x1d4417284d11742 0xe44141825e80ef 0x16c00984d31cb2) (w 0x260427781ad00d2 0x12f403282e506ea 0x245c62688c08127 0x237413889b715ca)) (q (w 0x3ac082844f0126 0x396413780b3012e 0x16c00984d30a7a 0x260427781ad00d2) (w 0x12f403282e506ea 0x1b9c68f87c08127 0x10c43e786b9101a 0x24c76085431002)))))))) (q (q (q (w 0xf9c20a848b087e 0x80c00984d31cb2 0x2411382bf0416 0x6b4034805b0022) (w 0xb944c0837509de 0x244a049c4bd00ca 0x245c0a8c8c11cc6 0x3984434885f16a6)) (q (w 0x13bc1f282810506 0x34da0ebc53d097a 0x24c0eb88dd1976 0x2cc07580cd020a) (w 0x24113820b1cb2 0x4c269853d0022 0x13bc0d6806900b6 0x19417283751302))) (w 0x93897a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(6,68915449876284992429301785),(11,179776191578188),(13,3209985700642842288135),(24,6198574430962116272153),(34,828759099802067089),(35,4543789653634645879776375574003857),(41,3726535067654991224852),(43,1819489987478298665),(45,415979288813396001076315234308),(47,62871706577752443885592712),(50,415979288813396001076315340841),(52,415979288739577498482359214100),(54,62266801009150399167463567),(59,5223161705669193556833985822880497275067280298415485551165444),(64,30225949715258441121996806),(68,468429892825489444),(70,139101174423733),(71,10404368998033204142103),(73,415979288960978964713671663657),(103,1010189298707624892906248667140),(106,1148550411634532553),(120,14290458602749181012074031122571378692),(121,4888632707463556092060594559189128),(130,756661917842055193),(131,21103543194168711042185921561532629017),(152,12839492374438441771036),(154,468430992672219143),(156,10404369016175280226331),(165,4016402432051002475596771664330776),(168,5172571588446415975031858828574750),(171,1405099410790895491366855688446563714106179588),(172,4415717707774536547631502336931785479022682120),(175,9408979023553701355727),(177,88521290506389),(186,2109603348433855028797310392066074),(189,77829347495685631476593199304102107053973259459543044),(191,1159778958622992310490643010308337705651585028),(196,56631627014151),(198,9003002018100078477460),(202,57429843203460139597349006),(208,42788190964839973761496233634274157547193804514731715177132113924),(212,3210026233589647220756),(214,228690688021412569436975331155171262930967),(219,441397847687389234),(229,725165861937872926),(262,463926292795170823),(284,8892235973168326844552),(288,220455974060076),(291,382836208453361669),(296,77829347495692438453240750925551310838449998953234436),(302,29621708112329671178600486),(309,1825632288867770111421064421892102),(312,67705306693164186458292248),(333,250090185208422158063183798292),(334,42041460313227718019010626660561256596),(350,347125403259346687395644272525705836953616),(358,9408979015306088816799),(359,9500730840775140449233157662932253350397340696582),(366,391847256133115929),(373,3136252773043439837209),(379,11274821689),(398,58033014422292546810249240),(409,563009333223710749),(421,77078356066327389586833432),(432,549910762022876294933521524788267092951046),(442,50779570365235191695974441),(443,2089311044680134223620899460161575),(445,11732696719620923899934),(447,869299739899117598),(448,1572989),(458,76169447894168094141497374),(460,8892344074403931480217),(463,8195073959820858511394169669623844),(472,141574414324436284450127576055788496535556),(480,4612154448320548937801),(483,3837377671030823256069),(485,252566065287092007151639715865),(486,463926292258414633),(488,73752887684684622807498900),(508,68915892976479219582009398),(518,4016402432051002484603970919071768),(531,72846082639502610793832584),(532,1751952487889862727),(536,224306412503116),(545,119989023795468597482217497),(551,45943830283361617287807000),(558,73753219726077949579468996),(565,307042983687456031321362907180),(572,1013430876934627488),(583,454914145604223053),(584,9372085499665912414236),(586,4169432575156477370376),(592,9408924972659309617328),(610,463918595274121235),(622,125359158239381),(624,990910679573102740),(625,4462664967283387205360403575185556),(628,9335115471769868869780),(638,999917878962077846),(641,1013428127551529110),(657,1375120191303813571178619342462966254030892303371735366850644432535556),(659,52232909922324),(662,1270082716897075218),(667,67708074096648892068585630),(668,14161248411),(672,19647221428669554555518988),(678,1000293637481139055464473378866),(683,4612154448318535409700),(689,2515256504055548257719871319736324),(696,1148557009375371469),(699,756688307261988949),(703,9076798001593969074199),(707,1098984424299995164),(714,70126110225840184923570312),(729,1148550410023714975),(734,30226355606671311159607316),(735,9335160520959879397580),(736,3579096223052256690184),(744,68010268698602296885641361),(750,213861857525859),(767,18740416487090126993006601),(776,1071984270166859976),(780,168796671290054585869378190158191243870212),(788,20605062413339159585956242541011763204),(805,1947346557761475254689259805786116),(807,9961593115210722435078),(811,130307430351045),(818,8194816467083355486296141260275716),(827,38387490413869084560539692),(828,9500563552516219311090384912270992157923017277444),(829,21102670951508460364754357702486966276),(837,139654084812999),(841,247613700556333164107648778244),(843,1783460090947706924),(847,1835135),(854,8892393620598513279152),(881,572025878730129458),(887,77077285957013283403120670),(894,39881464807687551470729834008892653596),(895,1148557009375518942),(901,1139536614638780605),(903,1139548160853319868),(905,139104060407996),(906,3136216740947617554457),(918,140203706269886),(919,9298185943824139460677),(920,631423777755100336306609701014),(933,213856219611140),(934,436895898602283028),(935,216055242866692),(936,218254266122244),(937,3394583746320766631956),(938,213858904293420),(939,77078356133924276226678990),(940,222652312633348),(941,3318039),(942,224851335888900),(943,486445941139333188),(946,3252489),(947,544751650373920714881748942872),(949,486445941273698340),(951,3285261),(952,139101174431925),(955,252231819058339855),(956,3350799),(958,3219733),(959,3252501),(961,3318037),(962,37782769240639187515318308),(964,17115128941020938197068952708254318596),(966,833250047998459944),(967,3186971),(970,3350811),(974,3350817),(976,3219749),(977,3252517),(978,3285285),(980,3350821),(981,3186983),(983,3252519),(984,3285287),(986,139103322218702),(987,216057927548972),(988,14757656497436332810258),(989,217707194990636),(990,14905230450026009223186),(991,222105241501740),(992,224854020571180),(993,3837386691975651647561),(994,106115221594236),(996,106115154485372),(997,7121271974299058536476),(998,213861052039244),(999,216060075294796),(1000,220458121805900),(1003,37479061866046405432672284),(1004,76776124413251055037677592),(1005,3350845),(1006,1148524020133732502),(1009,38083524784862568542208030),(1010,3350847),(1011,9335137989218249908424),(1013,3252549),(1014,30226798351064124178899015),(1015,3318085),(1017,3187015),(1019,3252551),(1020,3285319),(1021,3318087),(1023,222657145061452),(1024,218259904036963),(1025,217709342736460),(1026,224307217989731),(1027,216060880781411),(1028,222108194734179),(1032,3318097),(1035,86852791234180342803707307852427802740984243959528133615054066672368378675224),(1038,3318109),(1040,17531416866987303042596868),(1044,3318111),(1045,32644834507256671550906388),(1047,14757962780698666025018),(1048,15053110685878018850874),(1049,14905536733288342437946),(1050,1139516820879220884),(1051,106115020038268),(1053,2064481),(1054,15053110685878018850877),(1057,3984965149812410720297),(1060,31435797858561011640344617),(1061,1134992872366907445),(1063,125357748199465),(1064,148569731631282299383010344964),(1065,3210026233591258038303),(1066,1040457421293019305),(1067,391847256133115935),(1068,572004985123282975),(1069,382851052867067933),(1071,4462506484660606069767353340723216),(1075,756683907134595081),(1084,9408979020804251173047),(1124,3800281511003225767943),(1150,126457260343401),(1190,1026937276695650388),(1192,468430992672694351),(1197,9372081014208897974367),(1214,463922444504809545),(1215,463924093772251215),(1216,51682885672982),(1217,134703866224821),(1218,382838957366747161),(1219,1139516820744773780),(1220,1098984424098472089),(1221,9408812373322977894598),(1222,172880058922302473808577337630568917024772),(1223,3209985700643312181268),(1224,9408965508355497394334),(1225,140203706269907),(1226,2109620692289712716710386317246500),(1227,3468379733113595944982),(1228,3210012722792375951391),(1229,1148557009039884501),(1230,50583374045204),(1231,9408839395470833500310),(1232,9408812373322977501337),(1233,2213861519564692758553),(1234,8744567407048492089396),(1235,9297884160865784561694),(1236,1148518522441375894),(1237,833265447134036008),(1238,15053110685878018875453),(1239,495453140528439366),(1240,1148557009576755388),(1241,8302025742199402438809),(1242,14462814868921438027822),(1243,869283249036984350),(1244,8892344075504718643401),(1245,77076142159802075190575246),(1246,2066283061725316243481),(1247,1148557007965921461),(1248,106113140752436),(1249,477892612383169578471560495134),(1250,1148519072331456662),(1251,3837377677628765970468),(1252,8597047484457519939624),(1253,833250047998476328),(1254,833201119059836952),(1255,30240126828564),(1256,1108013067185873097),(1258,58035228310822711600554007),(1259,73752777004220180550230217),(1260,8006751703237483102272),(1261,9371923354684687646792),(1262,8302030215556687446044),(1263,1148557009576886460),(1264,8117540287063462060180),(1265,8892199941622327484576),(1266,8892344074403931488409),(1267,8006589573650897764380),(1268,9408812373322172194966),(1269,1139543212245614780),(1270,3320765255823988736044),(1271,1139548159443738805),(1272,9408708773486836048025),(1273,9003024538847128756372),(1274,66498041337237866604101656),(1275,1148522370933645462),(1276,9408852893621573304462),(1277,100067638255673),(1278,1139548159443640477),(1279,6198831174628346757150),(1280,833250047327371304),(1281,6825997952930667626524),(1282,1148538315999994054),(1283,1148557007965823133),(1284,77077876252823643182514206),(1285,6641553030194527731764),(1286,725165861937872960),(1287,139102985756733),(1288,1139534415481462938),(1289,905324691513737328),(1290,9335065933273479381197),(1291,140200082071702),(1292,3136252770294392332308),(1293,9408852906269245431961),(1294,1139548159779184797),(1295,8302007725051375820960),(1296,131951596412952),(1297,8892199942722040438944),(1298,118207768879134),(1299,84122773667870),(1300,118209849516182),(1301,118209849245750),(1302,190834208590042352221326823977107594781189619358875676),(1303,36173325260701130530095402093120368481850932379652),(1304,127558718496969),(1305,1148557009711120606),(1306,900803498021822473),(1307,3320765255821304053764),(1308,2140029502323630850052),(1309,270246767659229220),(1310,30226466255621554296102916),(1311,1139531116677685405),(1312,139103792046285),(1313,279253966913970214),(1314,1159778963275878535142117317719323794070454278),(1315,31435797804513967284232230),(1316,1139545962031309010),(1317,436895898602479645),(1318,8412616123095850721344),(1319,51682885673030),(1320,454914145604223049),(1321,810733700538114069),(1322,7121298999747529662621),(1323,3726571104149598183449),(1324,8412616116498780954676),(1325,680074332206211092),(1326,8412616117598292582454),(1327,1026930671908069381),(1328,445890451728687142),(1329,37782953672030785619918868),(1330,3136198723250170396697),(1331,77077470600097156624678942),(1332,200662080077828),(1333,66497561474192870334038068),(1334,1139514621720789020),(1335,3210026233591257939999),(1336,1148557009711120574),(1337,860218318844641302),(1338,6715326459403781218327),(1339,47833453846550),(1340,2066274044629584248837),(1341,30528070422134867198525448),(1342,68009493773195773224362132),(1343,83018967040070),(1344,68010194889103605864071327),(1345,134155989721293),(1346,68010194893611054185111712),(1347,8486403092793753395252),(1348,4058752127208035762198),(1349,562996688168656916),(1350,23576857594774246954082331),(1351,4665518777507808689520197888180360),(1352,8523409192380991725769),(1353,9408979012007084171447),(1355,9408915964908486393908),(1356,9408965512753745215647),(1357,628928248499448756126874337308),(1358,3837386685925653004295),(1359,1013431976446263389),(1360,8302025743848334500000),(1361,9335065929974206242976),(1362,68915412937760300121620500),(1363,8302007728900270194847),(1364,118209849516185),(1365,8892344072205848141984),(1366,9408708777335394304030),(1367,4612154448320213319716),(1368,76471494895158853034983492),(1369,869295344068010134),(1370,1148553157863211191),(1371,140200686059703),(1372,131951596920856),(1373,463926291520200745),(1374,138553901178982),(1375,98961750958101),(1376,5152209929522867528821949965336600),(1377,130857387614406),(1378,9335065929974206136480),(1379,140203706351847),(1380,9408852906269715513494),(1381,127558852731081),(1382,1085494519158988998),(1383,3837283095438514528273),(1384,131956697014313),(1385,77077876329362296188731464),(1386,8855256897381701705751),(1387,131954281259072),(1388,495453140528439334),(1389,131954281275456),(1390,9408852906269715611798),(1391,9335047906772287815708),(1392,56631627399206),(1393,463926292795432998),(1394,4462608012368918930650442805018654),(1395,3837386685926861209608),(1396,1148557008570122352),(1397,9335079443514820132892),(1398,562997787881611284),(1399,2064511),(1400,466985),(1401,9335065928323797557396),(1402,42041480595637321670681050607812542612),(1403,562996688168853533),(1404,1115167943809529880737083957033292312701272068),(1405,76473782561668567628742853),(1406,631425591254541738539205050440),(1407,138549068832798),(1408,9408947495606926762182),(1409,17047617601),(1410,16913399873),(1411,1148519072331456665),(1412,9297978755151536250903),(1413,16040198287),(1414,1148524020133961878),(1415,1148518522441425049),(1416,139104060481732),(1417,77078356160941473930854558),(1418,232759931426677612220204130308),(1419,1824010081726464031),(1420,9371972920119111884869),(1421,77077913362508213021098055),(1422,76473782561672415852331212),(1423,9408924968811891458255),(1424,140203907670185),(1425,9003002017000365129797),(1426,3136320334185749331972),(1427,4612140928723895689241),(1428,3579051187056251445256),(1429,860218318844739622),(1430,31131979875570177766735876),(1431,1148557009710989502),(1432,454914145603756037),(1433,495452590638030889),(1434,16321605477540953080250372),(1435,2089241710667984255445699846520836),(1436,64987179224159199817810068),(1437,8302007728900203421856),(1438,7121262956098378498064),(1439,67102983767833649421140112),(1440,123615801254320181587681288),(1441,3894534642271263144437163032281112),(1442,8194326240411312030649116459950098),(1443,279253966913716243),(1444,279253966913740819),(1445,54709649397322185169092636),(1446,81919321194564),(1447,725162556892848148),(1450,1148557008100319422),(1451,5131707151780557237450307476561961),(1452,3136198711704023146515),(1453,3210048754887996923929),(1455,1148557007630377119),(1456,25389360799403214108672004),(1457,9335065929974743072916),(1458,139102516584605),(1459,1148557009375502556),(1460,3837386691973973729321),(1461,9408812373322977894601),(1462,1139528917520589001),(1463,3837377677628564643848),(1464,3726625152843020312601),(1465,2066283061725517496327),(1466,9408708775685859311775),(1467,869283249305419806),(1468,96114251738804341434695710),(1469,3837377677628094857224),(1470,72846340934460285912662212),(1471,2287648496959042609177),(1472,130857387475127),(1473,132506655056073),(1474,1572991),(1475,77830991941532481580265816858798378814708060363227142),(1476,3837377684775725842509),(1477,30224768984008543076139012),(1478,66498041341771702936240182),(1479,11510708177673530382704159784512483238466725920772),(1480,8892375604549595537584),(1481,3837174991453258162181),(1482,1080989266169634856),(1483,9408708775685859303581),(1484,1148550411634589886),(1485,171522917990551467650971406959234030977074),(1486,37480832969667857997201452),(1487,4575283472122811891761),(1488,30225949719762040749342724),(1489,96114251792847536963043358),(1490,37480242601799905253621788),(1491,33852284393686771224117264),(1492,3984965149810598518789),(1493,33853465129440271045066768),(1494,9408924972660920287408),(1495,13429788193594314162225),(1496,25390246441303524251942918),(1497,9335178533710396629188),(1498,1159736761283304539347202920939182067812450308),(1499,1139543212245459140),(1500,1148557007496159389),(1501,1148557008100057247),(1502,1842020078028251140),(1503,2080865),(1504,486445941273698372),(1505,869298644079050780),(1506,1031430429889437724),(1507,1572961),(1508,252231818991230998),(1509,2066283061726054572070),(1510,631424985020523770988321996830),(1511,563007134804648013),(1512,8449622216635707965641),(1513,26856252363552834606049673715979141826959066054660),(1514,1139529467276435661),(1515,72846304040972138493558980),(1516,106115019800630),(1517,140200484733111),(1518,1139544859096817812),(1519,139101174407316),(1521,106115557138556),(1522,1139540463198052540),(1523,3984965149813551693844),(1524,67707963335075671623598132),(1525,140200551833664),(1526,16913006689),(1527,1013430876867518665),(1528,8892344075504450085024),(1529,8892344075504382976160),(1530,391858252256043033),(1531,2066274044629852823574),(1532,8892344075504718635209),(1533,8892344075504718184593),(1534,9408965512754819293406),(1535,1148555360108077278),(1536,1148536116774953113),(1537,1148550411231813822),(1538,7121298999747328344217),(1539,3136216739298148761629),(1540,1139540462862344349),(1541,77077913200372032386359449),(1542,65289115463598185789964436),(1543,65289410679062857111486612),(1544,9335178535359059861661),(1545,626464157919735153364323172380),(1546,1148557009778081980),(1547,869298094323605652),(1548,1031442526463664276),(1549,1085478023464353961),(1550,1085478024068374697),(1551,131953475461172),(1552,9335065929974743187604),(1553,9335178535360469369037),(1554,9335178535360469246045),(1555,8301904132363603345561),(1556,2287643992259903561750),(1557,571987392802840601),(1558,55616823417926319323906193),(1559,8302034753246813757597),(1560,1139544862318461157),(1561,382851052867067929),(1562,1139543212782321861),(1563,2693476853934591229969),(1564,77078245480486929828659406),(1565,4611938249146934468628),(1566,58336906516562834594365576),(1567,62871263855890825760325768),(1568,1148550411030487230),(1569,1139548160853319900),(1570,8302025743848468652185),(1571,8302034753247350628505),(1572,270246767659229204),(1573,869294245227503764),(1574,9408852908468268695711),(1576,9408852908469007302810),(1577,59380540940324),(1579,46857761528237877659098425386554589207),(1581,5645383799923615981623),(1582,9076798003793396162710),(1583,127558718480580),(1584,72846340934460285912645768),(1585,118210252169366),(1586,13503584177088541343783),(1587,1139534415213011140),(1588,1148557009039925461),(1589,117110337872025),(1590,125906430894228),(1591,19647332235249630792908817),(1592,65289410679062857581273238),(1593,68009493773195773224362134),(1594,140200014766230),(1595,1139544858291314836),(1596,3468379729814993813526),(1597,127006345199799),(1598,9335133486711153885212),(1599,1071984270166835400),(1600,1837528577726980174),(1601,38386715538020300621275180),(1602,626473225859560463716573192213),(1603,9335151479121846468636),(1604,2109625644049131880372248789434372),(1606,1842018980395655174),(1607,2066274044080097009686),(1608,64382716314351885700243604),(1609,15453999626669818789443533495823687686),(1610,136127403299347969266239420352513815232516),(1611,131957436235919),(1612,3210102794784923336711),(1613,12027736547755672788998),(1614,33249297426071185527193622),(1615,3837377684775725768740),(1616,1108003718182658207),(1617,140200484135007),(1618,2066220001434055901201),(1619,1148557008301646014),(1620,7121298999747529662617),(1621,1148557009375518910),(1622,1825632291587963895034968969199622),(1623,77077913200372033325965472),(1624,869298092913451057),(1625,8892344070555641061533),(1626,626470203840285489743847989396),(1627,4543789653634645920312620712378516),(1628,7121298999746523029657),(1630,65289410611503914898604180),(1631,572011034853392434),(1632,8892344074404737130656),(1633,9335178533710396399773),(1634,8892344075504449749137),(1635,8892344075504449691793),(1636,1139543210634780829),(1637,135802304004277),(1638,544748325828042871042367258648),(1639,1837521980522930254),(1642,382843355748802585),(1643,270245118056013844),(1644,257522661737708708588855566374),(1645,31133566349611409837727780),(1646,1139510221459685404),(1647,15053092659383337893938),(1648,3726494533608875917317),(1650,139101979844796),(1651,596755109204251893699490087064),(1653,31435871591491361701224486),(1654,4058752127208774099017),(1656,4058752127208975425609),(1657,3209985700642842378248),(1658,391843405828882440),(1659,1148557009576673463),(1660,8892344075504718618825),(1662,76166975773704256911294488),(1663,445892100794646548),(1664,76776124724056065315946593),(1665,139654889193569),(1666,17115717215089039464917264092310323204),(1667,118479379334138030998536222),(1668,38084705520614419095715870),(1669,463918595878494230),(1670,9408839397120100843670),(1672,20771215885574268217015515326938398724),(1673,391843957598109715),(1674,13503584176538181550119),(1675,15717068780756244143063044),(1676,4543789653634535239848178455068820),(1677,3837314627233714348040),(1678,10773348927599706152964),(1680,3800452665381587591193),(1681,68009936535594184767340680),(1682,2080893),(1683,604183656060510382628976263316),(1684,16913399905),(1685,17047715937),(1686,117110941851801),(1687,139653010137184),(1688,138553498525792),(1689,901257829432703996034072281156),(1690,26296165952668867930267652),(1691,2453344695084006103406579658890509457562173464),(1692,869295344739147926),(1694,9408965512753745240223),(1695,140200686051497),(1696,68009493660596985775947921),(1697,2292169807269803029477903456124964),(1698,409875400349704217),(1699,30830486416546749686530052),(1700,38386900045993434027507756),(1701,3210026233589647220744),(1702,14905428604010761609222),(1703,30829305680793252013326340),(1704,9297992271997732044824),(1706,1108016365720871081),(1707,7416352309540343185424),(1708,7383104138712711144528213442920489),(1709,21761550277852453192908804),(1710,631407757753681177189156298776),(1711,3726494533608876089364),(1712,711654505246302225),(1713,8302025743298779947161),(1714,572004986935435337),(1715,247617931981227831982626873365),(1716,15717068780757343856017412),(1717,1783478785128718412),(1718,3136239257296285614109),(1719,16913006705),(1720,222854899623056136557652131844),(1722,127005942538390),(1723,8117526769666905809044),(1724,68915449876284992362192921),(1725,1108018015458091237),(1726,30830929165428868883472390),(1728,3800308533151081603113),(1729,31132127503573659687313433),(1730,2066174961589290147848),(1731,3136198723248492560392),(1732,3837386668332997222408),(1733,8302025743848535761041),(1734,1148555359906750654),(1735,26296719373020322139938838),(1736,1376313),(1737,134152566505533),(1738,1098978926540300436),(1739,1139511323186634900),(1740,117110270763161),(1741,255046176975006827276895969318),(1742,468429893160902701),(1743,25994783138088232987705348),(1745,31435871794169839217975337),(1746,31434137584033785293373445),(1747,9500875786090858470965640810315712261434418184196),(1748,31434764786843090300469273),(1750,65289853441461269392728214),(1751,3726512549656854413353),(1752,2066283051828839088147),(1754,68010194889106355112902815),(1755,68010010412655666762342557),(1756,68725584339012),(1757,563005484866117705),(1759,3278607011270598256519489436786753319976615940),(1760,3837377684775725506565),(1761,463926292795146247),(1762,15053115173532513001548),(1763,3837283095438514528281),(1764,143617668984422448746939432964),(1765,140203706269759),(1766,7121267467952061677727),(1767,1842011282874712068),(1768,66498447197151379519078544),(1769,1139540463197888669),(1770,8892402629996791070865),(1772,3837283095438648746001),(1773,468430992672546863),(1774,153522700824964436900501135401),(1775,64987179224159200287596694),(1776,139104060506341),(1778,42207613812700225789323649288455594014),(1779,6612323053149102333850735174090793),(1780,232759024658408804971605827588),(1781,31435797804511218035236869),(1782,1148557008301383839),(1783,427889798859579414),(1785,123616465476733266517180420),(1786,441397847553171506),(1787,77078356138422375543504924),(1788,9408974485313349976094),(1789,7084225333522101354526),(1790,3837386693622771343398),(1791,67793183675683753131677788843477966889),(1792,1080963422814216220),(1793,8275532634131037903363990971015174),(1794,563003835732869170),(1797,1080916691489570846),(1798,77077913344507011067535505),(1799,20771256490008463471853242440338161668),(1800,120897230973367289347948574),(1801,869295895300251801),(1802,123314160257375714595717198),(1803,2048763557540407333751741470523396),(1804,17115636078020264207270655277385433092),(1805,557139516014901781844579975220),(1806,105785621334696277245018142),(1807,76471642207855933670211614),(1808,623976489227750945065361915934),(1810,28110846084807848009711620),(1811,42373706457516891333603217620029603990),(1812,31434690999862946835791879),(1813,5963285945831437142463892603076614),(1814,9408708775686396371104),(1815,106115020071065),(1816,5131994381677474360273546460446748),(1817,9298028276050907332632),(1818,5922721126019670882801484392628228),(1819,4340913554746344838845198420590620),(1820,2453344699902518494785899556341947399414546460),(1821,139104396026052),(1822,1148541615004565708),(1823,54406311020664021645164574),(1824,2398328960300848750612),(1825,30527775274229687845625876),(1826,4462608012368918930649342488117344),(1827,54406310894546189648560158),(1828,28109591580086957456465940),(1829,9335137994716076318901),(1830,9408947469215358722198),(1831,141574414324542747898042865095279531573252),(1832,8412584591855708831772),(1833,1031430429687881756),(1834,28110661603829374198628358),(1835,2398328960301452828692),(1836,3837174995301750185989),(1837,9297992278594801811480),(1838,77078355872688551347273756),(1839,359351473208921209955036354238706356371460),(1840,1109621065481362231042524844511464049659096882363358183445),(1842,5172559189702213698540534466052112),(1843,2821343746173799766501921567690041337447645200),(1845,5172638437207541130764190855970832),(1846,5172611204040306152774431586631696),(1848,1148550411634417862),(1851,1098984424568430745),(1852,9334921795540850491416),(1853,1783457341564592145),(1854,2066274053976775532564),(1855,21103259213192929372145870189560504326),(1858,72846230253987597116801177),(1860,60482389104334529622075559888753598484),(1863,77830261101491778691125758663104042795388234125869062),(1864,6378172956134699560195777918473124389751587516366141956202502),(1865,17115838926879937729609419262651834372),(1866,400189345227719233163686481308197662785542),(1867,5131994383794164347669030606774326),(1868,139101375168612),(1870,279807093712908623206175547400),(1872,9334903781686459678748),(1873,76472970373431441928667166),(1875,8302025743848535761049),(1877,564567152966733295213676298264),(1878,594277715680523896082900647952),(1880,42041723972144147114561336598610542616),(1881,8892344074403931463833),(1882,1783487578738401321),(1883,65289115526649130328965268),(1884,5152103466074214239398076776628248),(1886,13429788191944442880044),(1887,140200014692416),(1888,1783494178157273166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1885780 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc9c24e82810699 0x20fc29287db1022 0x19742358b9f1082 0x315a0ebc6950492) (w 0x380c38389ed0f2a 0xf9c20a81d71b76 0x75e12484bd09a6 0x21a448b81511219)) (q (w 0x14f414082831cc2 0x23041c38a2c82a3 0x2d0c1388ae5122e 0x2604066844f02a2) (w 0x97e29e826f012e 0x14f4140815110bd 0x243470d890882a3 0x237469b89b71c72))) (q (q (w 0x75c12f865302a2 0x37045d480890d5e 0x82c15f853d0126 0x89c26982030582) (w 0x4c0088e590166 0x6b4034805b0012 0x33407580ed09de 0x12f403282e51302)) (q (w 0x2e6a02dc375020a 0x32b41358295047e 0x32b2032c3bf097a 0xefc011806501ca) (w 0x24c45b3893480cb 0x38ec49a4093926e 0x248a0a8c9371262 0x6b648f89251c76)))) (q (q (q (w 0x227444b8e3b1135 0x5460a881ad1d6e 0x1ae437687bb0406 0xa8c3a1819d0ea2) (w 0x171404b80871ace 0x7c4032853f09aa 0x102c20482290456 0x8c06683bd078a)) (q (w 0x12f4178898109de 0x13ac2dc84070a36 0x333a032c747099e 0x19426984d7191a) (w 0x13bc1f389810046 0x37d41544065897a 0x1fb465682951736 0x323426b81ad897a))) (q (q (w 0x12f429f8547199e 0x3340a841d787ce 0x39ea0a8c19d012e 0x3ac35c81c10dda) (w 0x1e643a181510522 0x32b43a787510b8a 0x359c1de8409077e 0x13542698087016e)) (q (w 0x292c032874703ae 0xbc44c084ef0046 0x16e4203851b097a 0x19639f84cf09d6) (w 0x5465d080811b49 0xc6c35c8e931011 0x1fbc0f887db0692 0xf4c15482ab0fe2))))) (q (q (q (q (w 0x3a3a0ebc003052a 0xaac113829304b2 0x5440fa82471cfa 0x1d1c0eb8ba10102) (w 0x13bc0118a4b09a2 0x1941788981097a 0x8620a8c5470a7e 0xa8c09d822502ea)) (q (w 0xc840c541758526 0x5d435c8831064a 0x1d443c88b350b86 0x5d6043874f0f5a) (w 0x75e4a08e7112d1 0x2b4c0eb8c4315f9 0x25ec680896e83af 0x8f475e869903ae))) (q (q (w 0xa4435c86e11062 0x11bc238880902ea 0xf94178897f08ca 0x21c42087590a7a) (w 0x2f4a0bac4ef0046 0x1d4414982a31cf6 0x62a0ebc74f0f5a 0x20c419283210b86)) (q (w 0x202459a81d70d72 0x37720ebc0870eb2 0x1ae441889ad0642 0x5d440481d70522) (w 0x1d64667897f08e2 0x135c04380b7191a 0x8c525853f02a2 0xbc44c084bd09de)))) (q (q (q (w 0x2edc49a415180ca 0xd4c45641759252 0x23ac0ebcbb70e1e 0x11a12fc8e702ea) (w 0x2c2444e887d060a 0x3342dc84eb17da 0x1ae4370825f008f 0x8a411586010546)) (q (w 0x2cd40b981af1ab6 0x12f41788a4b099e 0x2dc04380970046 0x9ae0ce87430e8e) (w 0x22dc1a9828f076d 0x25e2138c6f103ae 0x5d41388949176e 0x1cc476827191ce))) (q (q (w 0x3ac6c081c106ba 0x1e6c1de8a4b04d6 0x1d1c2158d470ea2 0x10f42e2819d0e86) (w 0x13bc01180b71742 0x260426a808700ca 0x54417884bd09a6 0x9ae082837500b6)) (q (w 0x11c47786f104bd 0x133c59a8173035e 0x1d0c3a384bd1496 0x16ac21c4047833a) (w 0x17e435d86bd0e56 0x25dc4b686430942 0x9c44bd8b09128e 0x36040e0835d00e6)))))) (q (q (q (q (q (w 0x9bc02382b901d6 0x1d1c3a1819d04d6 0x10ec21e8d470b8a 0x1d445d0879b0856) (w 0x25c04380b7077a 0x292c0a884d509a6 0x260425e84ef0046 0xdd402d806505e2)) (q (w 0x11e02d873f020a 0x16a032cdf715a5 0x26fc3ec41518e8e 0x2ac40ee88b88383) (w 0x2f0c442830b0776 0x9bc25e8a6b11ba 0x37a400480110456 0x1a426881050e86))) (q (q (w 0x152429e8151008e 0x97e1ba805b0a96 0xc7471981c11825 0x152c0a8825f05ca) (w 0xdd4082853d0a92 0x17120a8c04700b6 0x2cd45d081a5087a 0x8c0098087059e)) (q (w 0x27bc04989388383 0x2c6c49a409394d6 0x2c6c489425f9262 0x2214092830b121e) (w 0x23bc066809704be 0x102428d85c5033a 0x13ac267840712fa 0xef43a385b906ea)))) (q (q (q (w 0x260425e84d309de 0x16c023806902a2 0x6e46ad425f820a 0x10ac21e8da70b8a) (w 0x1cfc12f426b9742 0x37a40e0826b0e86 0x134c27780130046 0x41425e8981010e)) (q (w 0x544023806900b6 0x7065a588a682a3 0x97e4538cc31225 0x20d41a8870f1245) (w 0x20d4493426b87f2 0x9ac46c4271922e 0x25b2135c2710de2 0x2374135891518da))) (q (q (w 0xb9439f874305b2 0x1a404b874702a2 0x11e02d8375008e 0x1f5474487450691) (w 0xa4c3ae87511082 0x15241e78253052a 0x20ac15582ad0a8e 0x292c17884d509ae)) (q (w 0x1d0c32e415183ee 0x1344421884904a6 0x54464688410a8e 0x12f427789810046) (w 0x37fc715425385e2 0x3afc48c426b8456 0x332403042879272 0x248c75081dd02d6))))) (q (q (q (q (w 0x249475f888b1152 0x62c09688ef1d7e 0x8f411d8379050e 0x171464d80751ab2) (w 0x9ac6ad8073035e 0x7dc06682f1166a 0x1d443f088410ffa 0x1d6011874f0f5a)) (q (w 0x24d45268e711265 0x39c4474416b9272 0x6be1c38caa8317 0x23bc0c58943118e) (w 0x39c44b9418b91d6 0x62c4bd89770e5e 0x1d40758cdb02d6 0xf9452585df06ea))) (q (q (w 0x28c3a38c8d012e 0x26040118151016e 0xf2452881f709de 0x41402d825309a6) (w 0x1d0c02384bd05e2 0x1d602d873f00b6 0x23c19387470699 0x1f6c10c80eb0582)) (q (w 0x20e4420878f0f56 0x9640118baf08d6 0x1abc2ed87430492 0x37045d482270d6a) (w 0x37a400480111bd6 0x41429f85470a96 0x1d4034804700b6 0x23e25e84ef1302)))) (q (q (q (w 0x68402a8d9d02c1 0x2d1409986b90dda 0x10c424d85db1bfe 0x6942e284651936) (w 0x204c3fe8759166a 0x230202ac0230eba 0x261c4888913035e 0x25cc73889468267)) (q (w 0x2214477813312ee 0xf9404b85df02d6 0x37a402a80eb0e8e 0x294426983cf0792) (w 0x1a404384ef011e 0xdd402d804700ea 0x4ce4c084bd020a 0x26ec396848500dd))) (q (q (w 0xaba0a8c8c1070e 0x245a0c5c30b17c6 0x2214096818b02a2 0x1cc35888dd0a5e) (w 0x19b41348d5b0586 0x2ccc10581571b12 0x4cc4bf8dff1c32 0x25c1ba805501d6)) (q (w 0x16c3a38a51019a 0xf3c3ae8de90792 0x8c023808f09a6 0x21c08284bd09de) (w 0x1d0c03a80691302 0x11e02d873f00b6 0x249202ac27112f5 0x15446c8771156e))))))) (q (q (q (q (q (q (w 0x25c1ba82d911ba 0xb9417b807500d2 0x11e02d873f008e 0x206c0fa8e410aa9) (w 0x3a421887d10eba 0x2ba4751858f01c6 0x122c6ec405b8a7a 0x27942ea887d128e)) (q (w 0x60c637406997f6 0x75457f884b10fa 0x1a40ce81df03d2 0x16c4b2889d12ee) (w 0x14f4178857b09da 0xe8c149805680b7 0xd7419b8d6d0346 0x1b6440d8b2f0aaa))) (q (q (w 0x3a8c48f87ff0fa2 0x6b203ac53d15d2 0x4b64a3808f87da 0x22744b689771d0a) (w 0xf94236807512ca 0x149c2bd805b09e6 0x135c1de84d5088a 0x233202dc2f1097a)) (q (w 0x2ba4099c91f1776 0x14f42bd88ed02a3 0x12f426a805b0b0a 0x25bc71d897880b7) (w 0x135c1de805b12f6 0x2fec43b405b897a 0x22cc20a81df0072 0x257c44b896b1d56)))) (q (q (q (w 0x163c03a843f15d2 0x134429081510b0a 0x1d605a857b0a7a 0x32b20abcbb715bd) (w 0x38ea0d0c3bf07da 0x2ba463e81ad877a 0x246a0d7c0b511ce 0x23aa10cc8c71776)) (q (w 0x6bc2c28133035a 0x15ec25e807509a6 0x13cc0748c8c80eb 0x12f41df81a10862) (w 0x14645f841af8146 0x163c2c581ae847b 0x94e07a8c74835f 0x175443e848b159d))) (q (q (w 0x6bc269853d17f6 0x8f44a3825311a6 0x22e42bd84bd03be 0x1d1c4b2426b816a) (w 0x2274492897704d6 0x11c02d82f100ea 0x4c202dc8ef020a 0xcdc41f8581103a)) (q (w 0xab4044865d173a 0x135441585271cae 0x3aca03ac1f7097a 0x2eec46542718ade) (w 0x7544504287923a 0xa1c11e8271051f 0x7471442198432 0x323407484f30583))))) (q (q (q (q (w 0x12f42c7858b0862 0x222c5dd8882863f 0xf0c1e4831f0432 0xc9605a81f70af6) (w 0xd364918bbb11a1 0x2d5c1e48325063e 0xc960fb857b097a 0xdd64618879119d)) (q (w 0xdd45dd86ff1241 0xf246b58751041a 0xbc42bd84bd16ae 0xbc419288eb0b0a) (w 0x89a192c0a3016e 0x18f430743798032 0x1d4410689730d02 0x177c1e4872f1ad6))) (q (q (w 0xcd45ce439792ca 0x134c42188490112 0x25942c0857d072e 0x24944bb86d904d6) (w 0x7dc25e8325113a 0xbc403a80a3016e 0x2c621cbc105008e 0xe762ef8b5704e2)) (q (w 0xb04279802106f1 0x16042be8e170583 0x25e445d839d12ce 0x28c1cb889f12f6) (w 0x7dc03a80b5016e 0x11c08284bd00b6 0x73c673405b85e2 0x16e39d805a80eb)))) (q (q (q (w 0xde62188089091d 0x1a21cbce3b11cd 0x25940f5823d025a 0xef41cb8937113a) (w 0x25ac5748978825b 0x5444b7439d92ee 0x94c46943f99c76 0x25ec210c89d124a)) (q (w 0xe74096858507f2 0x149c29e83bd088a 0x15ec25e84d509ae 0x277c36c8ea0825b) (w 0x23bc3648661165e 0xe7670f8ea306fe 0x3ac40abc15715d5 0x2d42bd839d035e))) (q (q (w 0x9ac4b2439d877a 0x25ec1fcc89d124a 0x2ba4473439d873a 0x134c29e83f908d7) (w 0x23bc25e88eb073a 0x134c0d6834c873b 0x12f40a881330a7a 0xe742c284210af6)) (q (w 0x66a096c12d11de 0x3d425b84a300da 0x269c46985d50706 0x2274492897712ca) (w 0x14f41de8e99126e 0x27aa036c4d509ae 0x2334450813386a6 0x3d4718434d918a)))))) (q (q (q (q (q (w 0x239c4f58ea111ba 0x24bc09988b0873b 0x2bd444b413392be 0x4cc1ce888d1102) (w 0x38ec5754133869a 0x25c27584cf0266 0x14f426983bd016a 0x12f427584cf0266)) (q (w 0x38c2099c0b5012e 0x234445b80f50ade 0x226c4b189351246 0x2aca099c0b50266) (w 0x2494469834d81ea 0x1b40998937113a 0x12f409685830b22 0x29a4744406d8af6))) (q (q (w 0xaac04483cf052a 0x4b60fb84d509ae 0x2594129858511a5 0x2274492897704d6) (w 0xb0409688ef064a 0x11c02d806d03ee 0x4ce25e810505e2 0x4cc2c4858d06f1)) (q (w 0x7dc160812d191a 0x41425e805b00da 0x259a02dc2f1008e 0x1d1402d406d850e) (w 0x1b641c28b2e825b 0x9ae48f89310267 0x1d7404780e909e5 0xaa40fa8295147a)))) (q (q (q (w 0xa1e21884bd055a 0x1bc413586c90e21 0x309a192c8ef04d7 0x24944b28385060a) (w 0xc944bd8937113a 0x15ec2c782870652 0x181a143c4450a7a 0x1ad414a8293165a)) (q (w 0xaa449081f503e2 0x1b6436a866d055a 0x9ac597872d0652 0x15ec70f837f11de) (w 0x1b6407a8e4c864b 0x24dc44e892511a6 0x14f4143832512f6 0x12f426a84d70a4e))) (q (q (w 0x1b645f58b2e850f 0x9ac2b7891c864b 0x9ae1928ea11152 0x2f6a1bcc56f0ba5) (w 0x24941cec385060a 0xfe64bd8937113a 0x2d41fc826b11dd 0x4143a1857b050e)) (q (w 0x4b402d82f1008e 0x9ae0178412825b 0x4b2143c519188d 0x1d72096c05b0e6e) (w 0xf3c6408421852a 0x135426b882b0556 0x2cd4279446f83ee 0xa5423684718b1e))))) (q (q (q (q (w 0x135c155846f079e 0x5fa237c1f7097a 0x1ae432a84858526 0x10c42ed8c530a52) (w 0x2cd4279846d1a8e 0x2dc1e183c9063e 0xb042378c8d0146 0x126e25e82f103ee)) (q (w 0x2242908d6b0aa9 0x1d4440f849b09a6 0x2d405b80a3191a 0x4b40fb82c108de) (w 0x11c08284bd00b6 0x3943a5405b85e2 0x1554314881509e6 0x39404a412d888a))) (q (q (w 0x11cc30588088937 0xd8421882030d72 0x1d7433d8c95105e 0x126c00387590d26) (w 0x3264123832f029a 0x111414882a90a4e 0x7c425e84d509ae 0x13ca1b0c2f1139e)) (q (w 0x28f43a8808f01ca 0x4b42c085831ad6 0x135c293844506c2 0xa4464c824709aa) (w 0x104a047c2f1097a 0x119c30c835f0bfe 0x20b42c9883108da 0x201435c873b0a52)))) (q (q (q (w 0x214c1cf81f10f12 0x1d443ac8c8d016a 0xa4464c808f0146 0xd861788247097a) (w 0xb1c292c20b1a8d 0x163c0d784f30b87 0x28c14884bd01d6 0x182c134867c8b8b)) (q (w 0x359c404820b1b02 0x10b429480cf0d72 0x213425e8291085e 0x1ae419088308b9b) (w 0xa44521860b100a 0xa9c41e86b88bc7 0x178c105821f100a 0x119c23986190826))) (q (q (w 0x20b4148859308da 0x17b636485f88bc7 0x25ea2ffc72d12de 0xd7433685ff0e5a) (w 0x82c6c0864d0c16 0x101c6b388090bfa 0x173406786b90d1e 0x178c217842d0a52)) (q (w 0x1d6464680b50af6 0xa442e283bd0146 0x1bac19345ff897a 0x7c4152898d06da) (w 0x1c8c30543278522 0x94230cc20b1b02 0xc6c1a4823b00d6 0x8ee30c88050d72)))))))) (q (q (q (q (q (q (q (w 0xefc21e8327054e 0x16242c681370862 0x17140e185ff1d22 0x323405a84bd0522) (w 0x1e4c3a587d30f2e 0x28c3a78773000e 0xb1c29185248bff 0x12f42f180eb09e6)) (q (w 0x1d4464680b50522 0x1c8466f45238146 0x149616382c50416 0x1494276840f0475) (w 0x70c09b8327054e 0x4c421f85230b22 0x17fc26985210aaa 0x323440f80b506c2))) (q (q (w 0x1e4c3a587d30f2e 0x28c3a78773000e 0x32641238047011e 0x16c17884bd0522) (w 0x13b42e14137820a 0x5d60ba89308477 0x2b544bc82cd12e1 0x75e0ba88e703ae)) (q (w 0xe1c193c6811b19 0x24dc4bb8b0912e6 0x87434c81d712f6 0xc8433f82a71486) (w 0x1b84418823f0636 0xa4415c88050d72 0x1d0c33e41d7909a 0x82c6c0860b04d2)))) (q (q (q (w 0x1d1c11d84f303ae 0xef41df843d088e 0x15f46b58ccf09a6 0x213409b85810b06) (w 0x2d40518c8d0ea2 0x91c023857b011e 0xbc425e82911932 0x94440b408f80b6)) (q (w 0x1d2c3cb81c30fa6 0x27744db86fc826f 0x75e1c38d5d1196 0x1c4445a856f12c1) (w 0x1bc439586bb0daa 0x2c2428c8a1a843b 0x87444e89650e5e 0x8ac0138ac103ae))) (q (q (w 0x4dc2458499050a 0x345403587490d1e 0x177c15c84bd0406 0xca414881f719b6) (w 0x2d0c1e4874f0ee6 0x291a0ebc0cd0786 0x13ca128c1f70cf2 0x204c2bd823b03ae)) (q (w 0xf0c128885d109a 0x4da0ebc4bd0522 0x75c233847508e6 0x12f414883c30b8a) (w 0x217405a809703ee 0x155209bc0a3191a 0x37120ebc0890a42 0x134c1e481370b12))))) (q (q (q (q (w 0x2d40fb84bd03ae 0x123a09bcc8d103e 0x4dc2c08d6b199e 0x32343ac8751073e) (w 0x7dc4e782a70146 0xa441238c99011e 0x11c08284bd00b6 0x11c4218405b85e2)) (q (w 0xa545d0875d195a 0x19dc305408f897a 0x208c07182070b26 0x1f3c4f6875d1002) (w 0x104a09bc4311006 0x20141e9860b043e 0x87c13641d78fe2 0x81c305423b8446))) (q (q (w 0x104c1e987e90bba 0x1f943e0837b0476 0x11cc2c6858f03ae 0x13cc09b846708ea) (w 0xcc43808af90d72 0x23c15582a903e2 0x153c3a0854915ee 0xbc426b852709aa)) (q (w 0x9cc24e408f897a 0x814209822904ea 0x27b41f6802f101a 0x24ba102ca3d0f9e) (w 0x2834736891d0fba 0x23ac42f88ef1cca 0xf4c3f58eb51cf6 0x6401084130452)))) (q (q (q (w 0x16342c784f3019a 0xa4c102846d08ce 0x8ee17882c103e2 0x182c1e987ef1011) (w 0x11cc00c80210826 0x81435c84f308ce 0xaa4198870115f2 0x23c16081f10476)) (q (w 0x1d042a4853d15ee 0x135c29384d50a9e 0x2e1a047c4bd05e2 0xa4c19f82591d1e) (w 0xab4113822b0d6a 0x40fa800b0556 0x135c293854f011e 0x23e25e82f109aa))) (q (q (w 0x2e8459a8e9509e5 0x13443848447063e 0x1d3c3d682a10d62 0x2dc25e82a30582) (w 0x2cd46f742058146 0xb043a8831f1d82 0x153c05180b7097a 0xa8c10284d30477)) (q (w 0x81604784bd05e2 0x6846b385290d71 0x2dc0d78b3509e6 0x236a128c4bd0146) (w 0x19b43968275870a 0x351c0a58b2d0c0e 0x283411e42a187ca 0x22ac49789290547)))))) (q (q (q (q (q (w 0x1a046bd431b911a 0x2cb447483218daa 0x1b641c2872a86c3 0x246c59e823c86f7) (w 0x39ec1bd888b123a 0x60418d836102f6 0x23ac15084f302ee 0x1b8435786e711de)) (q (w 0x7c415287090e7a 0x239c3a882f10af6 0x98c0bb807e8543 0xfdc112803f09e6) (w 0x1efc0bf8bb51c56 0xa841538331067e 0x1d843ac82f10b26 0x1cfc3a787ad0e96))) (q (q (w 0x10b421e84470892 0x1d0412883d30856 0x1fc43fe882d0e66 0x28c05b8af7191a) (w 0x13441de84bd040a 0xdfc46e403f811e 0x17ec35d86bd0e56 0x14a4384865111de)) (q (w 0x341a0bfc57b0b16 0x2dc51e87cf035e 0x1cac36a892084a3 0x23ac18d837f06f6) (w 0x1ae437086e71d6a 0x3ae43f487eb0bba 0x104c114860b07a6 0x13cc06680190042)))) (q (q (q (w 0x11b423384730b1e 0x2dc04b857b04a2 0xa8c48d4251897a 0xdec44588a9123a) (w 0x1b8447788eb0636 0xefc22387090e7a 0x15ec473817f04a2 0x1d0439983bd15ee)) (q (w 0x134401f82c1054a 0x16c04784bd040a 0x1cfc082804705e2 0x3bc279403f80b6) (w 0x1e2c236858f02ff 0x12f464680070862 0x1042128c0a3016e 0x61a131c3ed005e))) (q (q (w 0x4ec139825b0392 0x200435c86e713da 0x941f9801f0452 0x1e5407484f3003a) (w 0x208c70e84310f3a 0x152425e8ec10f9e 0x258200fc54f0a42 0x1a0403d8899057a)) (q (w 0x1e6c396805d0386 0xc6c400837f0eda 0x1cf437d88eb0d72 0xdec497413b8a7a) (w 0x182c09d41c9923a 0x33400c80211d72 0x11cc2c6858f09e6 0x7c236846708ea))))) (q (q (q (q (w 0x7c412882630e82 0x1524290854f0476 0x28c102803f09a6 0x4140478097016e) (w 0x16c57b80470af6 0x121200fc4bd05e2 0x176c62986b90cb2 0x10bc29484f31a8e)) (q (w 0x8ec1288b3514a2 0x11bc05b80a3063e 0x7c0fb8bcf0582 0xbc40238105097a) (w 0x1d740eb401f80b6 0x4dc072846708e6 0x1c0457c86b909e6 0x15242a781f10662))) (q (q (w 0x135c4e785270552 0x32641238af709aa 0xfe17884bd0522 0x5ea047c20b0c15) (w 0x32541018a4304b6 0x1da414881f100ba 0x1c0415341378e96 0x201435c86e7026e)) (q (w 0x103c3a081c3011e 0x119c23a84730b1e 0x13442a78ec108da 0x1d446468af70a92) (w 0xfc051874b0f2e 0x91c25e82911932 0x1cf42e6413785e2 0x1ccc12380a30eb2)))) (q (q (q (w 0xa4464c803f191a 0x164a09dc2f1097a 0x23a20ebc82d0e7e 0x23bc39582058daa) (w 0x87c64a826d06ba 0x15ec15381f10446 0x11cc23a829105e2 0x290c12d82248447)) (q (w 0xa9419f87bf0406 0x1ae437086e70446 0xf4c209808f100a 0x10ac236846708e6) (w 0x134c2e2813b03ae 0x1d643f88733026e 0x41401f80a3191a 0x3264123805b008e))) (q (q (w 0x7c17884bd0522 0x291c12d8a42807f 0xcfc3ac87bf0406 0x273c15380a30662) (w 0x91c64c803f03ee 0xbc402d801f0522 0x102c6df401f897a 0x24401fc4f31a16)) (q (w 0x241202dc3d30eba 0x2214477839d171a 0x3a14489413791ba 0xf94722890d150e) (w 0x2254673889a8277 0x52c473813b03af 0x9bc27583e50e6e 0x1ecc71585fd0456))))))) (q (q (q (q (q (q (w 0x4dc2c8817f0ffe 0x15540ae819d0742 0x1f3c3c3853d0af6 0x16ec11587d11036) (w 0x3c3de83230632 0xc00a83c50016 0x1e9c3d987e900b6 0x133c3ff87cd0862)) (q (w 0x135c22283bd0a4e 0x38aa02dc4bd09aa 0x1e2c00a800b0f62 0x181404880ef166a) (w 0x11b4239858f09e6 0x12f426b86b500b6 0x3be3d3866480b7 0xf4c236846704d5))) (q (q (w 0xb0407787ef0ffe 0x111402d80050002 0x12f426a84d70a4e 0x24bc046890c80b7) (w 0x16a09dc965123a 0x7c023810515e2 0x4bc071809480b7 0x15c5468540812b)) (q (w 0x89c115820704f2 0x54005800f1c56 0x164c0d180950eba 0x10c45d287b31046) (w 0x15e22287ff0f9e 0x1d14071cae911dd 0x163c67e812f9d46 0x8aa02bc53d00ae)))) (q (q (q (w 0x1cec02b414b849e 0x149c02d801f020a 0x12f426a84d7008e 0xf4c3f787a680af) (w 0x6401084131c6a 0x4236846709e6 0x38d401084f280b7 0x28f43d383ed005e)) (q (w 0x88e000805b0ffe 0x3d418286c105a5 0x241c364870d0706 0x243c48289a51182) (w 0x6b449a423b9112 0x24620d6c08d1262 0x6b448f89231c96 0x4dc2c887370476))) (q (q (w 0x12f426b84d50a7a 0x8ee07a8394835b 0x227449288d3126e 0x4dc2c881ad122a) (w 0x111411180570a7a 0x7c26b852709aa 0x2bc425e8105008e 0x4de2dd84d480af)) (q (w 0x15e0238057097a 0x14f40d6c74514d5 0x13cc1f98de6848f 0xb0413180e91a3a) (w 0x1fd405080b31caa 0x1ffc3e78ba50f4e 0x2a6a127c4d1097a 0x1544127426b88d6))))) (q (q (q (q (w 0x163c290853d04d6 0x3a8a123c2470e8a 0x91c09740e381c6 0x396c636412f8a7a) (w 0x28da123c91512da 0x9ae2c5858f0446 0x21c3d387b3007d 0x2c5c1118a3d007f)) (q (w 0x162c2c7801304d6 0x239c5db88de84e7 0x12f413983bf11d6 0x1d141de8097048e) (w 0x25c123812f09a6 0x1a1421c4279897a 0x1b645dd8a3311a2 0x2cd416784f28543))) (q (q (w 0x248a151c013097a 0x1b42b582a11766 0x38c75183bd0de2 0x31b2150c097048e) (w 0xa9644f89270602 0x156c03642cf812e 0x38fc07182cf0542 0x1b604b82471d46)) (q (w 0x1b2071c6ef1129 0x4bc26982790e8a 0x25c123857b097a 0x2414099890680db) (w 0x39e446e412f922e 0x91c036812f04f3 0xa8a036c0970af6 0xefc11187ff007e)))) (q (q (q (w 0x4c51e84bd0026 0xa860ea823c807f 0xb3e45088b7115a 0x3952169c23d1235) (w 0x1cec036431f8142 0x23041a689068647 0xc8c13c8889120a 0x91c0368591012e)) (q (w 0x11c0828af1012e 0x2302036c057003e 0x15ec48b89051776 0x2312123c5830b0a) (w 0x9e64468939161e 0xd446544323906a 0x230c48c830b06fe 0x1d1c191c3231116))) (q (q (w 0x160c2c28097048e 0x1b42c2858319fa 0x7c023810500ae 0xa646568d7c80af) (w 0x29bc42984f30416 0x1b625e80eb0b1e 0x135429e873b0359 0xa6404a41ad897a)) (q (w 0x19b4047409584d6 0x1b543968911150e 0x91e3788d3d070e 0x1fb41b0c7210d71) (w 0x39414c84f3058a 0x245c2c684310eba 0x4b404a88c1048e 0x311c28c8909078a)))))) (q (q (q (q (q (w 0x222411181ad120e 0x14f4293857b121a 0x12f426a84d7088a 0x29141fb412d85ca) (w 0x2543fa8003078a 0x13cc1118ba50f9e 0x111429380eb0b1e 0xb9425e84d509ae)) (q (w 0x6b631b85f2812b 0x25bc4ba89790cc2 0x23c3a286cd08d6 0xe56684846d08e6) (w 0xe521cfc0e5168d 0x23721cac3bd0e76 0x11be47783a1937e 0xa6614c8361073d))) (q (q (w 0x1c3449886611269 0x13ca1b0c6cd13de 0x2c11383f7057e 0x1ae43ae8015078a) (w 0x163425e88090532 0x54005822688e3 0xd82113cd130eba 0x54005822b04fa)) (q (w 0x1b84375875d1a92 0x82c40484710532 0x10c43fa82270406 0x12f411187ff0f9e) (w 0x4b41ca846f0b1a 0x135c222853d0a4e 0x25417284bd09aa 0xe1c5f183b4825b)))) (q (q (q (w 0x24dc1b0c30b04fb 0x34242368069160a 0x234c0ea857b12f6 0x71c0ae406992ca) (w 0x3c115824504f6 0x1d746a480150016 0xa64375852d0e76 0x80c105880908e2)) (q (w 0x1e643fa8793044e 0x1ffc3e787d10862 0x88c034858d174a 0x2540968915113a) (w 0x135c293853d088a 0x25617284bd09aa 0x245c48883211225 0x6846a3412d921e))) (q (q (w 0x2420a427b8026 0x2a6c68b8065072b 0x14f4127831f087e 0x1d14096827b09a6) (w 0x29bc1cf82090416 0x3ac27983e506ca 0x39da032c4bd05ca 0x1b3446e888506a2)) (q (w 0x163c2c5806511b2 0x25da032c0950b22 0x194476412d8642 0x93e00e8e3480cb) (w 0x93c279446f8412 0x1e843a780ed0412 0x11c600f88d8849f 0xfda242c74508d5))))) (q (q (q (q (w 0x11bc11387f30416 0x33c1e987a90fd2 0x1c2c15b448f885a 0xef4366809711ce) (w 0x2cac3964485890a 0x23c304866d0d6a 0x121447744998416 0x12761df83f6890b)) (q (w 0x146c43a81d10245 0x2520e8c8951196 0x11c00f8057090a 0x2a6a242c471020a) (w 0x1d142358d090aa2 0x146e290853d08da 0x2cc72c82811ccd 0x164c3a28823049e))) (q (q (w 0x21c290853d012e 0x194269851b09e6 0x148e04a84bd05ca 0x23544bc83991291) (w 0x1d14235889f12ce 0x146c2918467081e 0x12f424284d30a7a 0x11c00f805700ca)) (q (w 0x4b21ccc471020a 0x4b64b6897b0e8a 0x342c689848f0c95 0x4b44b9820b07e6) (w 0x4b617284bd09da 0x25dc242c6370bf1 0x25b436889730e8a 0x4b424c851b922a)))) (q (q (q (w 0x25ec03282e50af6 0x4c1de873b0732 0x11c00f8057012a 0x23c28d412d820a) (w 0xef4096846d08e6 0x7c02b873b0732 0x2b3c4a3412d808e 0x1d144bb8e6b13ca)) (q (w 0x14f42908069087e 0x25ec0ea812d09a6 0x245444e896511a6 0x19425e873b0732) (w 0x414023801f00ae 0x23a419088ea820b 0x1a62096c8ef11ce 0x1eec0968eb50296))) (q (q (w 0x38d414b82031a2a 0x1d2c402879f0d72 0x1024205875d0ea2 0x164c294848f07da) (w 0x12f41278823108a 0x1b5453689108297 0xd7410ecb2f043a 0x15ec0a580a1073e)) (q (w 0x38420a5c8ef0026 0x342c6898007091e 0x13b40a5820b07e6 0x23aa003c013097a) (w 0x52e36a8a330d02 0x92c0b0439991d2 0x3ad41128201049a 0x38d401c81c70732))))))))) (q (q (q (q (q (q (q (w 0x2e8435c8297057e 0x164c21685290a56 0x1e6441188050f3e 0x93c3ae87510e96) (w 0x126404380ed1a6a 0x15ec25e800709e6 0x1e477801309a2 0x5864608247120d)) (q (w 0x7440b087b50741 0x101c68d80270072 0x13cc06680871742 0x118c215846d00b6) (w 0x13ac26788ef000e 0x4c04b857b097a 0x244c36481ac800f 0x6b64878911134a))) (q (q (w 0x2f2473d8243174d 0x11bc6f382970f46 0x9ec0d08c990582 0x4c25e824f0fea) (w 0x1fec24e87fe838f 0x71c00282991012 0x13b42c68589097a 0xa5c3d18eb483a3)) (q (w 0x1fd464c846f1bce 0x12f4127827b0342 0x1cdc0e842018026 0xb9404a8065000e) (w 0x2d0c4df8aac83a3 0xe7c1278009082a 0x10fc411821d06ba 0x15ec68485930aa2)))) (q (q (q (w 0x134c29e852111de 0x11c04a8065000e 0x12f402b82e50062 0x86c00f86f9020a) (w 0x1d9c4df8bcc843b 0x8742368467081e 0x134c29e88ef0de2 0x2540328105000e)) (q (w 0xb940188047003e 0x12f410d86f900ae 0x1f9474e837c843b 0x10fc41682970012) (w 0xb241638d170896 0x13b472a8d090b26 0x12646898a9d08da 0x1484049821d0416))) (q (q (w 0x1c37884d30a7a 0xb942bd84bd11de 0x15c04a810500ca 0xc4023801f0df2) (w 0x10fc1ca40078436 0x2e9469a89090127 0x241c6238e550a32 0x14f437c890d1112)) (q (w 0x24d210ec0ed010e 0x27ac159889b0616 0x10fc20787371d56 0x1b3472a8ba514da) (w 0x13cc04380ed043a 0x25404b81050af6 0x16342c48031003e 0x134c29e8047000e))))) (q (q (q (q (w 0x12f410d86f900ae 0x91e14b86b8843b 0xc7c5d280931a2d 0x2cc643409384c6) (w 0x1eea15fc6cd012e 0xa5c3d18bc90486 0x3264160846f1bce 0xafc1278d470fea)) (q (w 0x1c2c685890126 0x13b425e82e509a6 0x15c04a8105043a 0xc4023801f0df2) (w 0x87c12b42bf8436 0xd1c1fb84150442 0x10fc3ed87c10ff6 0xdb4404844d0896))) (q (q (w 0xa645d285250406 0x2840458d13073e 0x25408282bf000a 0x16342c48031003e) (w 0x15c17284d3000e 0x87427684bd0df2 0xe7a10ec21b008e 0x146448480930e3a)) (q (w 0x24344448907188e 0x12f4269853d043a 0x15c04a82e50af6 0x1be40828031003e) (w 0x11c003858d0b12 0x2f740ba421d8436 0xefc39b81758d9a 0xef404b82218862)))) (q (q (q (w 0x95e00980870eba 0x3b412b87370359 0x8741de81d109e6 0x7c02b8095097a) (w 0x162437c81050062 0x86c02380070b1a 0x25c0828220835b 0xef4003858d0b12)) (q (w 0x6b41058a9d044e 0xc4023801f012a 0x86c37c805705ca 0x87611e891283a3) (w 0x10c41df89090e6e 0x74448688891416 0xc400f857b044e 0x1c2c68589020a))) (q (q (w 0x6b41058a9d008e 0x86c37c805705ca 0x2e4c18f8d1683a3 0x344c54e81d109a6) (w 0x1c2c681ad0416 0x7c02384bd012a 0x1be402b82e50062 0xa5c12e40078436)) (q (w 0xefc3a18174835b 0x15f42c0875d0862 0xef404b8047000e 0x71a0bac21b0026) (w 0x5d407684f30402 0x15c172801f097a 0x1c2be85810df2 0x24420bac21b008e)))))) (q (q (q (q (q (w 0x23044838917059a 0x7465d186b8838f 0x1fd43fe88070fca 0x1fb40db8b9a8403) (w 0x80c10083f7077e 0x22c689839f09e6 0x71c0ba800501ca 0xb942bd801f097a)) (q (w 0x16042c286f900ae 0x11c003857d0b06 0x9a416141758436 0x23c304867d0d6a) (w 0x193c0bd41b78416 0x6dc27680770592 0x11246ad81b90e86 0x1614218843d077e))) (q (q (w 0x1c2be85830b02 0x89c4268d17008e 0x38d425e824f0ee6 0x344c54e874b0f3e) (w 0x4c105801f0062 0x86c37c805705ca 0x16ec269417582ea 0x1c25e81750373)) (q (w 0x12f409b821b008e 0x5d610d8047000e 0x5d2100c2971be9 0x17e2003c0070e8e) (w 0xef41df89470c72 0x7441cf41758da2 0x89c3ae82030116 0x88c0e8c7e50026)))) (q (q (q (w 0x16142188d6b1002 0x8862be85830b02 0x24544b6817512e5 0x86c003801f0e7e) (w 0x7c02384bd0442 0x1cfc02b41758436 0x5d610d81750443 0x86c0ba82e50441)) (q (w 0x86c02384bd0372 0x196c19987b882eb 0x1e0c42086b90172 0x1ea43d282430bba) (w 0x38d4114879f0f4e 0xfb401784f30042 0x1ae2017c2c1000a 0x1fa43f785dd01de))) (q (q (w 0x14009802f07a6 0x14a401f402f8582 0x12f402d873d005e 0x15c00f80470062) (w 0x393a017c4d10436 0x22c27986b90816 0xc425e82a3010e 0x16e009821b003e)) (q (w 0x22c3f485dd0d71 0x14a402d8d1107a6 0x7c02384bd007e 0x4c10d80570062) (w 0x21c59a403f805e 0xbc01f8def00b7 0x86c0188013008e 0x6471a402f897a))))) (q (q (q (q (w 0x379c01fc4f30042 0x13ca077c2c11a3a 0x3bc02d81b987ee 0x208c41387a10ff2) (w 0x10b41df87330b26 0xc425e802f0856 0x86c02b801f008e 0x53c0c3402f8026)) (q (w 0xc2c44541498292 0x874484418785fa 0x88648688891416 0x2e41998eb50259) (w 0x8a43d387a30f06 0x13cc00e80251c6a 0x89e578800501d2 0xccc6ad8e7b00fd))) (q (q (w 0x6046b483b10ea2 0x246a03fc08702ee 0x7241bd888b1d0a 0x103435c86e111de) (w 0x239c39e880711d6 0x9ec1fb808b0fea 0x89c03f84f307ca 0x10f41df84470892)) (q (w 0x16442c7858b04e6 0xef42688013005e 0x15c023857b097a 0xc400f817515e2) (w 0x11b401f402f8436 0x1dec3c087cd0f4a 0xfe00280010172 0x35f43f686e31a11)))) (q (q (q (w 0x345c279808b08da 0x11b40bf407f80b6 0x1eb43d987cf0eb6 0xc00480111c56) (w 0xe578803f00fe 0x381203fcbfb10d1 0x38aa0bbcd170116 0x20040bb80090022)) (q (w 0xc2c78ec10f5e 0x154c290854f007e 0x15c578802f09a6 0x11c018801f097a) (w 0x482001c1750436 0x4b2017c30b136e 0x5de399803f8e7a 0xa620bfc58d007d))) (q (q (w 0x10c4401875d1002 0x25ec2c4858d0446 0x234c4d3830b04fa 0x5dc48a889d126e) (w 0x11c018801f097a 0xb940ba80070436 0x7420c0c0130006 0x1e8440387f901de)) (q (w 0x164c4118827105a 0x10b41df8aef0026 0x11c25e81810856 0x5d4003821b003e) (w 0xed20c0c00305ca 0x164401f41c9869e 0x7c0ba803f80ca 0x60410d8031008e))))))) (q (q (q (q (q (q (w 0xd844bd41818006 0x245449b88d3134e 0x34242a8854f089e 0x24c07742238a42) (w 0x1fdc05080b3063e 0x10c44018ba50f52 0x134c2908031003e 0x3be10d8047097a)) (q (w 0x3bc2a88e531229 0x1ccc44e896d126e 0x7c02380310446 0x134c0ba80070436) (w 0x12f400182e50302 0x86c023817f01df 0x2454034889c82ff 0x3bc215858d02fe))) (q (q (w 0x5d40038031003e 0x60426985210a7a 0x3be10d8047097a 0x3ba0bfc6e7048d) (w 0x5d4018801f007e 0xe10d80470006 0x245444e818b126d 0x86c018801f0e7e)) (q (w 0x246201fc097000e 0x1a842fc40ef84f2 0x1b441528a090e5a 0x11c2bd88e70772) (w 0xdfc10d8031030e 0x134c1de8097136e 0xc444284bd0aa6 0x76c44141758436)))) (q (q (q (w 0x5d20c0c9b7112a 0xc401f80ef0e7a 0x94c48b41758436 0x5d444489051182) (w 0x5d610d801f0062 0x2adc0c5c2d31245 0x61c47788e503d6 0x88446e8223910a)) (q (w 0x5d413983bf0e7a 0x11c2bd8031003e 0x154c269803f0436 0x5d639984bd15e2) (w 0x8860ee81eb1161 0x237436881870b0d 0xe7448b422791ce 0x89c4448905120e))) (q (q (w 0x7c01881750e66 0x15ec24c41758436 0xfac2478592844f 0x208c01f822708da) (w 0x134c0238733049e 0xc45c98d170aa6 0x344c54e821b003e 0x2bc40ba80030416)) (q (w 0x1dc0bd4227897a 0x10f42248179030a 0x9ac1648d0b09e6 0x345c02384bd01d6) (w 0x86c00f80311726 0x1de1058d13153a 0x4ac0668d0b13b5 0x245c4db830b005e))))) (q (q (q (q (w 0x1dc113889f1272 0x1ccc71a84d3004e 0x1d2c68b879f0aa6 0x82c6898a9d1726) (w 0xc400f84bd02ea 0xfc00180970436 0x342c4a3407795e2 0x4ac0908519019a)) (q (w 0x1d2c3cf8e35004e 0xc2c6898b93153a 0x1944d382e50416 0x245444e893712ca) (w 0xc01f807700ae 0x7c02384bd012e 0xe003821b0062 0xfe48680e312cd))) (q (q (w 0x3942032c73f11c9 0x2bb446e830b178a 0x1cf40eb40778006 0x2204095c1e501c7) (w 0x13ac2678077112a 0x86c023857b0062 0x14f4576873f11ba 0x1de00184bd09aa)) (q (w 0x1de03b821b08e1 0x1dc02b81370129 0xc400f8047097a 0x1d04001c0030436) (w 0x15c5f6810480af 0x86c00380030722 0x1e1ce88da8007 0x524279825b1bcd)))) (q (q (q (w 0x1d44033820d01d2 0x200c68489ed0fee 0x2964505821c80af 0x1a0449140679112) (w 0xf94111840c80ef 0x1d4410680e909e6 0x29445e788031a12 0x12f42698067077a)) (q (w 0x15ec00185df11ca 0x86c018801f008e 0x162c11180ee812b 0x294405980a1012a) (w 0x239425e84d300ce 0x177c39f873d0e66 0x7c023857b0006 0xee204ac21b0062))) (q (q (w 0x6040c3822904de 0x16c010801906fe 0x11b42c784f301de 0x36442698067012a) (w 0x1cfc399873d11ca 0x7c01884bd0166 0x177c10d80470af6 0x36741a240218006)) (q (w 0xc6c111806680b7 0x23ac4728a5109a6 0x8439f87330e7a 0x15ec00f8031097a) (w 0xc2ef821b008e 0x22c2010c4bd09aa 0x2254486892f1c5e 0xabc1a788a2812b)))))) (q (q (q (q (q (w 0x1a045c040ef830e 0x3be07789191266 0x1fe4448a0b00fd 0x28340e040ef81de) (w 0x173c2ea851f022e 0x101c0778acf0916 0x13cc1f2846d1afa 0x13ac2678005010e)) (q (w 0x11c290857b097a 0x23bc47580970a9e 0x17a42ed87330e7a 0x154c04a84d10e06) (w 0xc010853d0a92 0x3be10d8031003e 0x339c00c807b0579 0x1740e1818109e6))) (q (q (w 0x11b423384750b1e 0x1f343b7879b0636 0x1dec3c0877f04c6 0x7cc07780b91a2e) (w 0x23ac4778ba90bde 0x1344399873d0e06 0x15ec25e84eb099e 0x2542a780470a42)) (q (w 0x8429e85490aa6 0x86c018801f0006 0x8f471788ac8033 0x23ac18d88850442) (w 0x15ec04a873d00ce 0x6426b83c3008e 0x842a48553097a 0x86c018801f0bbe)))) (q (q (q (w 0x8f449140198006 0x3be0c5888a8043 0x1c2200cc7410031 0x7441be85e1062e) (w 0x162c29485890fca 0x80c1058d7d1c06 0xb940028d13073e 0x134c52884d5179e)) (q (w 0x11b425e80030032 0x8a2082c21b008e 0xa5c16481f30d2e 0x326410482c1003a) (w 0x41405c8d170efe 0x134c1e78d3509e6 0xc400f84bd09aa 0xc00c82e50436))) (q (q (w 0x27b41b58d08820b 0x7cc2ab41179906 0x11b46be83c3022e 0xe7c27982030416) (w 0x12f400280e51a26 0xc00c8bcf05ca 0x86c02385210a92 0x52618d8934826f)) (q (w 0x75c0bace2f059d 0x1cf403381490302 0xb043a88ec10b1e 0x15ec25e84eb099e) (w 0x25400c82e5008e 0x7c2ef85490a7a 0x41409b821b0062 0x61600183c3079e))))) (q (q (q (q (w 0x217c03381750291 0x70c0bd8e7b1d6a 0x119c23a858f0406 0x3b043dd873300ba) (w 0x15ec3a8876d0f36 0x2545e782e5008e 0x7c2ef85490a7a 0x41409b821b0062)) (q (w 0x5fc0f983c3079e 0x6400181850bca 0xdbc684405d897a 0xb242368733022e) (w 0x174076820909e6 0xb9425e818503e6 0x15240018019179e 0x86c02381050a42))) (q (q (w 0x174557810480bb 0x10a43bd40958006 0x4469a80b909e6 0x4dc02e84d7012a) (w 0x11c25e81050a42 0x2f3c10d8031003e 0x28ba008c0030032 0xb942f0865902fe)) (q (w 0xb94517405d8ea2 0xd0c38440958ea2 0xccc2f580950d5e 0x17617282c100ba) (w 0x2f24164826702f5 0xbc49740958406 0x2ff449a4105921a 0x1aec35e89331272)))) (q (q (q (w 0x41403382b7005e 0x6045ba4137910a 0x5d649789671196 0x47c49a8cc710d9) (w 0x19c08fc2af0616 0x8a41378e7b02ea 0x6dc4428137004e 0x125c04a80cd09da)) (q (w 0x1cf4194814f02aa 0x200c2c585290e12 0xb942ef857b003e 0x203c2f38733012e) (w 0x11c5e78d6b108e 0x5fc3a887bb0406 0x2cc02e81f30bca 0x29442698a8b0142))) (w 0x86c01880110aa6 0x25600c8003097a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,468429342667087913),(3,140200685805622),(6,68915449876284992429301785),(8,37782769177584394417020956),(11,179776191578188),(12,4612154440623094939689),(13,3209985700642842288135),(15,6198574430962116370473),(16,557140120477820596358422069302),(23,477899564702873655953433821214),(24,6198574430962116272153),(31,67704494910301063121977368),(34,828759099802067089),(35,6198574434810541547561),(41,3726535067654991224852),(42,76773910655343426886090804),(43,28498580927634870895356613700312381295648072632863081081045428749819449589764),(45,6409498956811092008436259306766364),(46,766325601698884063460108839158122703545773857883031748612),(47,62871706577752443885592712),(50,1835133),(51,310374907672417953715801739482271362482200),(52,23021104116323417022323089733310710429461787254814),(54,1059407913039374784234806282719525443624755206),(58,4888617854601231513186222726160536),(59,9408915964908620611638),(63,40047557464893287301120469769832824848),(64,30225949715258441121996806),(68,468429892825489444),(70,139101174423733),(71,4058752127206894788649),(73,760195619078712400817586988664681067768893816791625801746),(74,309516445102771366762360676358),(103,1010189298707624892906248667140),(106,1148550411634532553),(113,4503239690313309890966670749204504),(119,557140119776745215971941597208),(120,14290458602749181012074031122571378692),(121,4888632707463556092060594559189128),(130,4543638606210174585665045674754078),(131,21103543194168711042185921561532629017),(139,1947346557761733558664032065798188),(143,37389040541902933906264529816433197072),(149,306291020768387663752881453297077194588184),(150,69276749578340),(151,76472749255711228795732020),(152,12839492374438441771036),(153,1148557008100139191),(154,468430992672219143),(155,11450794562077599453756349866046858875357586694821812512210968),(156,10404369016175280226331),(157,8264699844156526608436),(164,549703410014553401917477978136),(165,1148557008704356464),(168,631425892784979787718278430750),(171,626470505813377841595343765532),(172,4415717707774536547631502336931785479022682120),(175,9408979023553701355727),(176,23295503695519899745353890402045631376225259036702),(177,88521290506389),(181,4624879671921226292716847602638912),(186,554653963607193671005683040280),(187,8389443684),(189,77829347495685631476593199304102107053973259459543044),(191,563003834994483255),(192,869283245211238424),(195,869296445055221784),(196,56631627014151),(198,9003002018100078477460),(202,57429843203460139597349006),(208,27204041057644087159070738),(212,3210026233589647220756),(214,3615931166055868063782),(215,235234904737074163655513464853),(220,807167736432570919158875865094),(224,47153641555681391724101660),(227,626464761902786407186028724254),(228,7121298997548305088669),(229,725165861937872926),(235,4503239690313309890966669876789272),(256,441397847553171511),(258,17114783846),(262,463926292795170823),(268,42374274412028117285104084826978500636),(272,869283249036984348),(284,8892235973168326844552),(285,5111645120290419788501247699894302),(286,8892344075503443116185),(288,220455974060076),(296,15786408082237463954542165518253727750),(303,626473226191606412872996257820),(305,3837314620635906121735),(312,9335137992515777699993),(314,140200686116918),(318,77076142272406909751648380),(323,8302034753246343995545),(327,8301759998481479745564),(333,250090185208422158063183798292),(334,42041460313227718019010626660561256596),(336,8892344075503443107993),(352,31435281412775142526058503),(359,557140118817482998941653123100),(366,391847256133115929),(373,3136252773043439837209),(379,11274821689),(398,58033014422292546810249240),(399,3431477246561202905094),(400,140203907670245),(401,626452369232543715628184485912),(402,1148557008100057152),(403,1148555360108077246),(421,77078356066327389586833432),(422,106115154305177),(442,631425893485965095007397789726),(443,2089311044680134223620899460161575),(444,9335065933273478987933),(445,1148555358832697527),(447,869299739899117598),(448,1572989),(459,139104395755620),(463,391847256200241171),(464,1148557007965823040),(480,4612154448320548937801),(483,3837377671030823256069),(485,252566065287092007151639715865),(486,463926292258414633),(488,73752887684684622807498900),(508,9297726534876679028760),(518,4016402432051002484603970919071768),(528,1842001388075270148),(531,72846082639502610793832584),(536,224306412503116),(545,119989023795468597482217497),(551,45943830283361617287807000),(558,73753219726077949579468996),(565,1148557007965257828),(572,1013430876934627488),(578,1099010815733571780),(584,9372085499665912414236),(586,4169432575156477370376),(589,26297162090371741957390355),(592,9408924972659309617328),(610,463918595274121235),(622,125359158239381),(624,990910679573102740),(625,4462664967283387205360403575185556),(628,9335115471769868869780),(638,999917878962077846),(641,1013428127551529110),(667,67708074096648892068585630),(668,14161248411),(678,1000293637481139055464473378866),(689,2515256504055548257719871319736324),(696,1148557009375371469),(699,756688307261988949),(703,9076798001593969074199),(707,1098984424299995164),(714,70126110225840184923570312),(729,1148550410023714975),(734,30226355606671311159607316),(735,9335160520959879397580),(736,3579096223052256690184),(744,68010268698602296885641361),(758,139103792046276),(776,1071984270166859976),(811,130307430351045),(837,139654084812999),(847,1835135),(854,8892393620598513279152),(895,1148557009375518942),(905,139104060407996),(906,3136216740947617554457),(918,140203706269886),(919,9298185943824139460677),(920,631423777755100336306609701014),(933,213856219611140),(934,436895898602283028),(935,216055242866692),(936,218254266122244),(937,3394583746320766631956),(938,213858904293420),(939,77078356133924276226678990),(940,222652312633348),(942,224851335888900),(943,486445941139333188),(946,3252489),(949,486445941273698340),(952,139101174431925),(955,252231819058339855),(956,3350799),(958,3219733),(962,37782769240639187515318308),(966,833250047998459944),(970,3350811),(974,3350817),(977,3252517),(981,3186983),(984,3285287),(987,216057927548972),(989,217707194990636),(991,222105241501740),(992,224854020571180),(993,3837386691975651647561),(994,106115221594236),(996,106115154485372),(997,7121271974299058536476),(998,213861052039244),(999,216060075294796),(1000,220458121805900),(1003,37479061866046405432672284),(1005,3350845),(1009,38083524784862568542208030),(1011,9335137989218249908424),(1019,3252551),(1023,222657145061452),(1025,217709342736460),(1026,224307217989731),(1040,17531416866987303042596868),(1044,3318111),(1045,32644834507256671550906388),(1048,15053110685878018850874),(1049,14905536733288342437946),(1051,106115020038268),(1053,2064481),(1057,3984965149812410720297),(1060,31435797858561011640344617),(1063,125357748199465),(1064,148569731631282299383010344964),(1065,3210026233591258038303),(1066,1040457421293019305),(1067,391847256133115935),(1068,572004985123282975),(1069,382851052867067933),(1075,756683907134595081),(1124,3800281511003225767943),(1150,126457260343401),(1190,1026937276695650388),(1192,468430992672694351),(1197,9372081014208897974367),(1214,463922444504809545),(1216,51682885672982),(1217,134703866224821),(1218,382838957366747161),(1220,1098984424098472089),(1221,9408812373322977894598),(1222,172880058922302473808577337630568917024772),(1223,3209985700643312181268),(1224,9408965508355497394334),(1225,140203706269907),(1226,2109620692289712716710386317246500),(1227,3468379733113595944982),(1228,3210012722792375951391),(1229,1148557009039884501),(1230,50583374045204),(1231,9408839395470833500310),(1232,9408812373322977501337),(1233,2213861519564692758553),(1235,9297884160865784561694),(1236,1148518522441375894),(1237,833265447134036008),(1238,15053110685878018875453),(1239,495453140528439366),(1240,1148557009576755388),(1241,8302025742199402438809),(1242,14462814868921438027822),(1244,8892344075504718643401),(1246,2066283061725316243481),(1247,1148557007965921461),(1248,106113140752436),(1249,477892612383169578471560495134),(1250,1148519072331456662),(1251,3837377677628765970468),(1252,8597047484457519939624),(1253,833250047998476328),(1254,833201119059836952),(1255,30240126828564),(1256,1108013067185873097),(1258,58035228310822711600554007),(1259,73752777004220180550230217),(1260,8006751703237483102272),(1262,8302030215556687446044),(1264,8117540287063462060180),(1265,8892199941622327484576),(1266,8892344074403931488409),(1267,8006589573650897764380),(1268,9408812373322172194966),(1269,1139543212245614780),(1270,3320765255823988736044),(1271,1139548159443738805),(1272,9408708773486836048025),(1273,9003024538847128756372),(1274,66498041337237866604101656),(1275,1148522370933645462),(1276,9408852893621573304462),(1277,100067638255673),(1278,1139548159443640477),(1279,6198831174628346757150),(1280,833250047327371304),(1281,6825997952930667626524),(1282,1148538315999994054),(1283,1148557007965823133),(1285,6641553030194527731764),(1287,139102985756733),(1288,1139534415481462938),(1289,905324691513737328),(1290,9335065933273479381197),(1291,140200082071702),(1292,3136252770294392332308),(1294,1139548159779184797),(1295,8302007725051375820960),(1296,131951596412952),(1297,8892199942722040438944),(1298,118207768879134),(1299,84122773667870),(1300,118209849516182),(1301,118209849245750),(1304,127558718496969),(1305,1148557009711120606),(1306,900803498021822473),(1308,2140029502323630850052),(1309,270246767659229220),(1310,30226466255621554296102916),(1311,1139531116677685405),(1312,139103792046285),(1313,279253966913970214),(1316,1139545962031309010),(1317,436895898602479645),(1318,8412616123095850721344),(1319,51682885673030),(1320,454914145604223049),(1321,810733700538114069),(1322,7121298999747529662621),(1323,3726571104149598183449),(1324,8412616116498780954676),(1325,680074332206211092),(1326,8412616117598292582454),(1327,1026930671908069381),(1328,445890451728687142),(1329,37782953672030785619918868),(1330,3136198723250170396697),(1331,77077470600097156624678942),(1332,200662080077828),(1334,1139514621720789020),(1335,3210026233591257939999),(1336,1148557009711120574),(1337,860218318844641302),(1338,6715326459403781218327),(1339,47833453846550),(1340,2066274044629584248837),(1341,30528070422134867198525448),(1342,68009493773195773224362132),(1343,83018967040070),(1344,68010194889103605864071327),(1345,134155989721293),(1346,68010194893611054185111712),(1348,4058752127208035762198),(1349,562996688168656916),(1351,4665518777507808689520197888180360),(1352,8523409192380991725769),(1353,9408979012007084171447),(1355,9408915964908486393908),(1356,9408965512753745215647),(1359,1013431976446263389),(1360,8302025743848334500000),(1361,9335065929974206242976),(1362,68915412937760300121620500),(1363,8302007728900270194847),(1364,118209849516185),(1365,8892344072205848141984),(1370,1148553157863211191),(1371,140200686059703),(1372,131951596920856),(1373,463926291520200745),(1374,138553901178982),(1375,98961750958101),(1377,130857387614406),(1378,9335065929974206136480),(1379,140203706351847),(1380,9408852906269715513494),(1381,127558852731081),(1382,1085494519158988998),(1383,3837283095438514528273),(1384,131956697014313),(1387,131954281259072),(1388,495453140528439334),(1389,131954281275456),(1390,9408852906269715611798),(1391,9335047906772287815708),(1392,56631627399206),(1393,463926292795432998),(1395,3837386685926861209608),(1396,1148557008570122352),(1398,562997787881611284),(1399,2064511),(1400,466985),(1401,9335065928323797557396),(1402,42041480595637321670681050607812542612),(1403,562996688168853533),(1404,1115167943809529880737083957033292312701272068),(1405,76473782561668567628742853),(1408,9408947495606926762182),(1409,17047617601),(1410,16913399873),(1411,1148519072331456665),(1412,9297978755151536250903),(1413,16040198287),(1414,1148524020133961878),(1416,139104060481732),(1417,77078356160941473930854558),(1418,232759931426677612220204130308),(1419,1824010081726464031),(1422,76473782561672415852331212),(1423,9408924968811891458255),(1424,140203907670185),(1425,9003002017000365129797),(1426,3136320334185749331972),(1427,4612140928723895689241),(1428,3579051187056251445256),(1431,1148557009710989502),(1432,454914145603756037),(1433,495452590638030889),(1435,2089241710667984255445699846520836),(1436,64987179224159199817810068),(1437,8302007728900203421856),(1439,67102983767833649421140112),(1440,123615801254320181587681288),(1441,3894534642271263144437163032281112),(1444,279253966913740819),(1446,81919321194564),(1447,725162556892848148),(1450,1148557008100319422),(1452,3136198711704023146515),(1453,3210048754887996923929),(1455,1148557007630377119),(1456,25389360799403214108672004),(1457,9335065929974743072916),(1458,139102516584605),(1459,1148557009375502556),(1460,3837386691973973729321),(1461,9408812373322977894601),(1462,1139528917520589001),(1463,3837377677628564643848),(1464,3726625152843020312601),(1465,2066283061725517496327),(1467,869283249305419806),(1468,96114251738804341434695710),(1469,3837377677628094857224),(1470,72846340934460285912662212),(1471,2287648496959042609177),(1473,132506655056073),(1474,1572991),(1476,3837377684775725842509),(1477,30224768984008543076139012),(1479,11510708177673530382704159784512483238466725920772),(1480,8892375604549595537584),(1482,1080989266169634856),(1483,9408708775685859303581),(1484,1148550411634589886),(1488,30225949719762040749342724),(1490,37480242601799905253621788),(1493,33853465129440271045066768),(1494,9408924972660920287408),(1496,25390246441303524251942918),(1500,1148557007496159389),(1501,1148557008100057247),(1502,1842020078028251140),(1503,2080865),(1504,486445941273698372),(1505,869298644079050780),(1507,1572961),(1508,252231818991230998),(1509,2066283061726054572070),(1511,563007134804648013),(1512,8449622216635707965641),(1514,1139529467276435661),(1515,72846304040972138493558980),(1516,106115019800630),(1519,139101174407316),(1521,106115557138556),(1522,1139540463198052540),(1523,3984965149813551693844),(1524,67707963335075671623598132),(1525,140200551833664),(1527,1013430876867518665),(1529,8892344075504382976160),(1530,391858252256043033),(1531,2066274044629852823574),(1532,8892344075504718635209),(1533,8892344075504718184593),(1535,1148555360108077278),(1536,1148536116774953113),(1537,1148550411231813822),(1538,7121298999747328344217),(1539,3136216739298148761629),(1540,1139540462862344349),(1541,77077913200372032386359449),(1542,65289115463598185789964436),(1543,65289410679062857111486612),(1544,9335178535359059861661),(1546,1148557009778081980),(1547,869298094323605652),(1548,1031442526463664276),(1549,1085478023464353961),(1550,1085478024068374697),(1551,131953475461172),(1552,9335065929974743187604),(1553,9335178535360469369037),(1554,9335178535360469246045),(1556,2287643992259903561750),(1557,571987392802840601),(1558,55616823417926319323906193),(1559,8302034753246813757597),(1560,1139544862318461157),(1561,382851052867067929),(1562,1139543212782321861),(1563,2693476853934591229969),(1564,77078245480486929828659406),(1565,4611938249146934468628),(1566,58336906516562834594365576),(1567,62871263855890825760325768),(1568,1148550411030487230),(1569,1139548160853319900),(1570,8302025743848468652185),(1571,8302034753247350628505),(1572,270246767659229204),(1573,869294245227503764),(1574,9408852908468268695711),(1576,9408852908469007302810),(1577,59380540940324),(1581,5645383799923615981623),(1582,9076798003793396162710),(1583,127558718480580),(1584,72846340934460285912645768),(1585,118210252169366),(1586,13503584177088541343783),(1587,1139534415213011140),(1588,1148557009039925461),(1589,117110337872025),(1590,125906430894228),(1592,65289410679062857581273238),(1593,68009493773195773224362134),(1594,140200014766230),(1595,1139544858291314836),(1596,3468379729814993813526),(1597,127006345199799),(1599,1071984270166835400),(1602,626473225859560463716573192213),(1604,2109625644049131880372248789434372),(1606,1842018980395655174),(1607,2066274044080097009686),(1608,64382716314351885700243604),(1609,15453999626669818789443533495823687686),(1611,131957436235919),(1612,3210102794784923336711),(1613,12027736547755672788998),(1614,33249297426071185527193622),(1615,3837377684775725768740),(1616,1108003718182658207),(1617,140200484135007),(1618,2066220001434055901201),(1619,1148557008301646014),(1621,1148557009375518910),(1623,77077913200372033325965472),(1624,869298092913451057),(1625,8892344070555641061533),(1626,626470203840285489743847989396),(1627,4543789653634645920312620712378516),(1628,7121298999746523029657),(1630,65289410611503914898604180),(1631,572011034853392434),(1632,8892344074404737130656),(1634,8892344075504449749137),(1636,1139543210634780829),(1637,135802304004277),(1638,544748325828042871042367258648),(1639,1837521980522930254),(1642,382843355748802585),(1643,270245118056013844),(1644,257522661737708708588855566374),(1646,1139510221459685404),(1648,3726494533608875917317),(1650,139101979844796),(1651,596755109204251893699490087064),(1653,31435871591491361701224486),(1654,4058752127208774099017),(1656,4058752127208975425609),(1657,3209985700642842378248),(1658,391843405828882440),(1659,1148557009576673463),(1660,8892344075504718618825),(1662,76166975773704256911294488),(1663,445892100794646548),(1665,139654889193569),(1666,17115717215089039464917264092310323204),(1668,38084705520614419095715870),(1669,463918595878494230),(1670,9408839397120100843670),(1673,391843957598109715),(1675,15717068780756244143063044),(1676,4543789653634535239848178455068820),(1677,3837314627233714348040),(1680,3800452665381587591193),(1681,68009936535594184767340680),(1682,2080893),(1683,604183656060510382628976263316),(1684,16913399905),(1685,17047715937),(1686,117110941851801),(1687,139653010137184),(1688,138553498525792),(1689,901257829432703996034072281156),(1690,26296165952668867930267652),(1692,869295344739147926),(1694,9408965512753745240223),(1695,140200686051497),(1696,68009493660596985775947921),(1697,2292169807269803029477903456124964),(1698,409875400349704217),(1699,30830486416546749686530052),(1700,38386900045993434027507756),(1701,3210026233589647220744),(1702,14905428604010761609222),(1703,30829305680793252013326340),(1704,9297992271997732044824),(1706,1108016365720871081),(1707,7416352309540343185424),(1711,3726494533608876089364),(1712,711654505246302225),(1713,8302025743298779947161),(1714,572004986935435337),(1715,247617931981227831982626873365),(1717,1783478785128718412),(1718,3136239257296285614109),(1719,16913006705),(1720,222854899623056136557652131844),(1722,127005942538390),(1723,8117526769666905809044),(1724,68915449876284992362192921),(1726,30830929165428868883472390),(1728,3800308533151081603113),(1729,31132127503573659687313433),(1730,2066174961589290147848),(1731,3136198723248492560392),(1732,3837386668332997222408),(1733,8302025743848535761041),(1735,26296719373020322139938838),(1736,1376313),(1737,134152566505533),(1738,1098978926540300436),(1739,1139511323186634900),(1740,117110270763161),(1741,255046176975006827276895969318),(1743,25994783138088232987705348),(1745,31435871794169839217975337),(1748,31434764786843090300469273),(1750,65289853441461269392728214),(1751,3726512549656854413353),(1752,2066283051828839088147),(1754,68010194889106355112902815),(1755,68010010412655666762342557),(1756,68725584339012),(1757,563005484866117705),(1760,3837377684775725506565),(1761,463926292795146247),(1763,3837283095438514528281),(1764,143617668984422448746939432964),(1765,140203706269759),(1766,7121267467952061677727),(1767,1842011282874712068),(1768,66498447197151379519078544),(1769,1139540463197888669),(1770,8892402629996791070865),(1773,468430992672546863),(1775,64987179224159200287596694),(1776,139104060506341),(1778,42207613812700225789323649288455594014),(1779,6612323053149102333850735174090793),(1782,1148557008301383839),(1785,123616465476733266517180420),(1787,77078356138422375543504924),(1788,9408974485313349976094),(1789,7084225333522101354526),(1790,3837386693622771343398),(1792,1080963422814216220),(1797,1080916691489570846),(1798,77077913344507011067535505),(1799,20771256490008463471853242440338161668),(1801,869295895300251801),(1802,123314160257375714595717198),(1804,17115636078020264207270655277385433092),(1807,76471642207855933670211614),(1808,623976489227750945065361915934),(1810,28110846084807848009711620),(1811,42373706457516891333603217620029603990),(1814,9408708775686396371104),(1819,4340913554746344838845198420590620),(1821,139104396026052),(1822,1148541615004565708),(1823,54406311020664021645164574),(1825,30527775274229687845625876),(1827,54406310894546189648560158),(1828,28109591580086957456465940),(1834,28110661603829374198628358),(1838,77078355872688551347273756),(1839,359351473208921209955036354238706356371460),(1852,9334921795540850491416),(1853,1783457341564592145),(1855,21103259213192929372145870189560504326),(1867,5131994383794164347669030606774326),(1872,9334903781686459678748),(1873,76472970373431441928667166),(1875,8302025743848535761049),(1878,594277715680523896082900647952),(1882,1783487578738401321),(1883,65289115526649130328965268),(1887,140200014692416),(1888,1783494178157273166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1885780 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24d2082c1051129 0xbc4998939064e 0x9c0828067110a 0xb0c1ae825b02b2) (w 0x1c2439e86b10dc2 0x154c39982e50bbe 0x47c09b402f8406 0x39ec0ba888500ce)) (q (w 0x5540bd826f1d6a 0x3340178329029e 0x11d42c783cd09e6 0x80c04a846d08ce) (w 0x7c3a88d6b0f76 0xb942ef80470af6 0x5fc0f98097179e 0x1742f387330bca))) (q (q (w 0x294454580a10166 0x12f4269821b0062 0xc00c80110aa6 0x15c2c587e2805f) (w 0x1c24114873f1792 0xb24358846d003a 0x3b464c820909e6 0x179c0bf8733005e)) (q (w 0x2cc02e81f30bca 0x2a2c52884d30142 0x11c25e80110aa6 0x2f3c172821b0062) (w 0x463a080030032 0x2cbc0978a6d1995 0xc2c18e837f19fa 0x33f402a8885025e)))) (q (q (q (w 0xc742bd85850b06 0xfe473c812e8033 0x8aa02ac31d005f 0x265412a84971cbe) (w 0x1ac0f98c531a86 0x1bac56c820706ee 0x176c0e186b90e3e 0x1d943bc879d1016)) (q (w 0x200c21887cd1afa 0x6402a85910b12 0x22c04384f308da 0x2bc426a80970142) (w 0xc400f84bd000a 0x4410d80470af6 0xc1e483c3079e 0x1561a882ae8033))) (q (q (w 0x160c67e8323025d 0x245202ec57b0b0a 0x365c48c4067825e 0xbc483888d126e) (w 0x3d4710402f8af6 0x39e444e892512b6 0x146407a8eb680d7 0x22244828a591182)) (q (w 0x4ec46e818100d6 0x16344018751041a 0xbc38b85910b12 0xf3c1e4801900ba) (w 0xc400f804709d6 0x4400185df0436 0x134c25e84d5012e 0x38640dc4019897a))))) (q (q (q (q (w 0x1efa017c00501ca 0xb240f98de704b6 0xb0410684f3052e 0x1d440768c990412) (w 0x35ac3ff87f7005e 0x17617285810afa 0x2452035cbc31809 0x6040358087838e)) (q (w 0x162c2c48b43089e 0x82c1ae846d1afa 0x344c1cf80a109e6 0x15ec25e800501ca) (w 0x2de46cd406b85ca 0x176c599820b035a 0x9f44bd409585ca 0xc2c3b8810591a6))) (q (q (w 0x237404388850302 0x21e2bd84bd012a 0x21c2c7858b1005 0x21a04ac3c90fc2) (w 0x45c3db858b0fbe 0x7cc2368de704b6 0x83427982970592 0x3b464c82090582)) (q (w 0xb9404a87f70ea2 0xf241e7805d00d6 0x12f426a8a5109a6 0x7c00880190006) (w 0x21e10d8031008e 0xb240f983711a91 0x326410482c1052e 0x200c3a8809581da)))) (q (q (q (w 0x1ac04385890b1a 0x134c1e783c900ba 0x6417284d514a2 0xc400f8047097a) (w 0x6600880030436 0x152c67e8ccd025d 0x14f42bd85850b06 0x1ae5f4892e80bb)) (q (w 0x19c46e88371109 0x11c00f80110af6 0x2272033c21b0062 0x61c3b88087906e) (w 0x22241438a58822f 0x177c46e8117121a 0x249411d88d2822f 0x47e0c38771113a))) (q (q (w 0x2224482834d1181 0x25c15a411f823e 0x1b3418084d7025f 0x241c44689371232) (w 0x19c2c88117023e 0x7c01884bd00ba 0xc10d80470af6 0x17600c853d0022)) (q (w 0x86c02385bb0031 0x45e18f84d680cf 0x14644a3872f07da 0x3ac2c785d309e6) (w 0xc2c2a8877100d2 0x177c2bd84bd13ea 0xc02e80470a42 0x1ac018888503d6)))))) (q (q (q (q (q (w 0x4400c853d00ce 0x32d2034c21b003e 0xc7c453811f86a6 0x2a942c7807f012e) (w 0x58452c8263159e 0x175428c848b1212 0x1a448a8917188e 0x15ec018888503d6)) (q (w 0xc02e85df008e 0x6429e806700d6 0x1a610d801f0022 0x8345c48dc11c31) (w 0xb9425e85db079a 0xe8449c406b8006 0x7c0348907126e 0x86c00c853d0022))) (q (q (w 0x1fe04a831e80d3 0x86c0188011010d 0x1dc41858884810f 0x86c0188087012b) (w 0x2e9410f8088810f 0x2a94049831f1a26 0x242452c8263082a 0x311c2ea85190916)) (q (w 0x604043890d1112 0x177c2bd8031003e 0x64290853d0022 0x19c001805d05ca) (w 0x11c034858d0b22 0x82411440878436 0x21b43ae82850052 0x1fdc49a84b3005e)))) (q (q (q (w 0x200c21889e50bae 0xf0c1e48a4d13b2 0x177c2bd84bd079e 0xb9400c85210a7a) (w 0x7542c6800300ba 0x11c0348591118a 0x24bc10d8031111a 0x2e92014c067010e)) (q (w 0x64290801100fe 0x1a42c6806705ca 0xa426b821b008e 0xbe001805d097a) (w 0x25c017855119b9 0x241c49b802909ae 0x7c25e8019010e 0x1d1c00cc0110436))) (q (q (w 0xbe00888ec8053 0x19a202ec34b113d 0x173c38684b1094e 0x249a033c6cd0de2) (w 0x365446d40699b2a 0xfe366803f00ba 0x13cc0a582831bcd 0x1d4410680e91242)) (q (w 0xa42bd8e5d0142 0x1fdc1e78a5109aa 0x134c1e4858f1006 0xc25e801905ee) (w 0x365410d80470b16 0x1b3425e84d5012e 0x1b3401f888500d2 0x25c0148031003e))))) (q (q (q (q (w 0xbc25e821b09aa 0x1a62588c1e807f 0xe8c19d832d00ad 0x21a445382810142) (w 0x175c0ce81e903be 0x1464597835d00d2 0x242436c858f0b16 0x222448289171c7e)) (q (w 0x7c017803f121a 0x44023857b0062 0xf3c52884d50052 0x6417b84d30792) (w 0x1cec00184bd0436 0xf0c207403f8032 0x119c0ea874501de 0x15ec68488c308da))) (q (q (w 0x297428c806680af 0x1b5449085db0bd2 0x194402b81731626 0x397437885510e1a) (w 0xe442ef857b124e 0x15e36685210a7a 0x26a408881150ba5 0x19e18086cd056a)) (q (w 0xbc472805711de 0x14f444280190006 0x11c2bd8029007e 0x244202bc21b0062) (w 0x176c3a2807f952e 0x1a42e740879712 0xc7c55240698a32 0x1a44848a5904c6)))) (q (q (q (w 0x163c5198087174a 0x241448b8e3f0db2 0x221402b890d122a 0x15ec018801f097a) (w 0x6400880030bbe 0xfc290853d0052 0x6439d821b008e 0x35f41048a6e807f)) (q (w 0xfc014806b1a12 0xbdc26983c914a2 0x11b400184bd0032 0x209a02bc21b008e) (w 0x164c1b1835f0482 0x1ad469a8853058a 0x2e240fc81f309ae 0x12f45d280890792))) (q (q (w 0xbdc0088003003e 0x148401f80290032 0x2212008c21b008e 0x28ca034c21b0062) (w 0x2392043c6d50d0e 0x1d1416740898052 0x28628c83788127 0x23544a482a112f1)) (q (w 0x19b46e58d9a81df 0x4de2bd8b330416 0x52c4a1823d12e1 0x52a09dc1d50e8a) (w 0x4dc09d88cf0e8a 0x4de10d82f70af6 0x15ec09b874501dd 0x2944017803f008e))))))) (q (q (q (q (q (q (w 0x12f404480690006 0x13ca034c21b0032 0x1a4075858b00ae 0xfc10d8047097a) (w 0x395403684d680af 0x441cf82090aa2 0x12f42c7836514de 0x148401f801905ee)) (q (w 0x4610d804700ae 0x2c7434e82051465 0x1c340ea85d508aa 0x2c4a034c6f10d9a) (w 0x1b603488cf0daa 0x1b445d80bd0921 0xc401488e5110a 0x14f4290806b0022))) (q (q (w 0xfc15c802f00ae 0xc2ef80190722 0x22610d80470af6 0x1d146f2840f01dd) (w 0x1544684846d08ce 0xae41c8806d0112 0x177c01488e5110a 0x14f4290806b0022)) (q (w 0x6401f802f00ae 0xc4023857b0006 0x1a0460f40038436 0x245c48886d51466) (w 0x15c290806b0006 0x11c2bd801f005e 0x1cec01f821b0032 0x1cfc44e40038032)))) (q (q (q (w 0xf246f984308023 0x2cc426a84d3013a 0x18fc5804019897a 0x34fc491401f8daa) (w 0x1d0c474801f126a 0x10c45de84f307ca 0x2cc426980190792 0x442be8581097a)) (q (w 0x1702014cd030aee 0x2fd41e48d7d003a 0x37c52884d30032 0x15f4014801105ce) (w 0x722008c4bd0b02 0xa60e78309070e 0xc241bf8b770391 0xa7c06681c11bf6))) (q (q (w 0x1dc396402f8152 0x31ea018c37f1a7e 0x269c082403f8712 0x11b401784f2808f) (w 0x135426983c91a12 0x8fc109402f897a 0xfcc3ac88210f66 0x15e2ed89af0c0e)) (q (w 0x8fc1328dc31041 0x37cc42680570cfa 0x1ae459884d50116 0x1ae2ed8003097a) (w 0x15e2ed80570d71 0xb42036c28b1b99 0x22636c80778712 0x1cb2035c29f00d5))))) (q (q (q (q (w 0x15c3368d6f06fe 0x1ae459884d50116 0x1ac2ed8003097a 0xbfc01f4057853e) (w 0x23a401888c51232 0x24dc18480468063 0x14a402b80310e7a 0x23bc2bd802f085e)) (q (w 0xbe0088577110a 0x234c4b280291171 0x1efc15d8dfc8063 0x16c3848659166e) (w 0x1d2c3ac82970fa6 0x37c2ed83f30d72 0xee414588ea807f 0x434164819d06ba))) (q (q (w 0xfc707801b004a 0x37c14f83090062 0x2740548bf51662 0xb9c26983c909aa) (w 0x24da023c8dd097a 0x11c39e80578062 0x23bc25e84d50152 0xf242368d090a52)) (q (w 0xbc44284d317ea 0xbe2bb84bd0022 0x278a023c0ff1619 0x331202dc34f03ca) (w 0x2a426a406b83da 0x2394475805b1c6e 0x3be0b984bd09d6 0x3bc023873d1249)))) (q (q (q (w 0x15dc442817309d6 0x294400c83ca81df 0x3bc46e4105897a 0x163c2c28885020a) (w 0xbe477802f0b16 0x13540578d3f1209 0x15dc25e888501df 0x1cf401f807e826f)) (q (w 0x34241c385290e5a 0xf2423689151182 0x2fd405780a9013a 0xb9c59884d509a6) (w 0x15ec25e8137110a 0x1352008c011005e 0x241c446803f815e 0x245c01f889e80ff))) (q (q (w 0x221408280ee807f 0xfc008858f0b16 0x12f42bb802f00fe 0xa2c4f888bc8023) (w 0xa4416f8c98805f 0x34a41878c0a81df 0xc39f890111a6 0x294446341058022)) (q (w 0xa2c4f888cb14fa 0x25c081818111d6 0x259453e8946826f 0x235c09b8a510e7a) (w 0x4140c08003097a 0x4de04b80110206 0x1cf447b823d11fd 0xc3c48088f914a2)))))) (q (q (q (q (q (w 0x6042bd8003097a 0x302c489413b8206 0x4dc26a414b9182 0x4425e81050276) (w 0x11b4233840e820b 0x41608288dc826f 0x23ba09dc0ef1919 0xc46b4105820a)) (q (w 0x5560f588e4829f 0x29f40acca5111bd 0x12f40aa816191ca 0x25c00189ab029e) (w 0x5d639e88ec82ab 0x8820aac1551339 0x161425e8a0b15ee 0x29f425e815882f7))) (q (q (w 0x5ec26a88e5012e 0x251a0acc585097a 0x259404b8a7d14a2 0x5644b281eb09aa) (w 0x16140aa814f097a 0x53c1878011020a 0x192463040118022 0xf9453f41058096)) (q (w 0x14640258427024e 0x318426e85ce82ab 0x23720acc6490962 0xd3c45b40118022) (w 0x25c44d8c170152 0x305c0548bc282f7 0x25c39f8185913a 0x62e25e84d50aee)))) (q (q (q (w 0x2ddc45881db1141 0x2a462588b0836f 0x22ca0dcc097112a 0x16c44280a918da) (w 0x25c184873d02f6 0x22ea02dc5770372 0x227c0548c17069e 0x16c0c2417b812e)) (q (w 0x62c2bb8011012e 0x221202dc4bd09aa 0x135402d8185957e 0x31b4473405b897a) (w 0x282c05a82208317 0x239c32282328373 0x53c18788eb0516 0x460ba801100b6))) (q (q (w 0x16e215842d0b25 0x2952008c01111b9 0x22a41bf88c31d42 0x6402a81c68383) (w 0x640e34055812e 0x15dc44280550612 0x3bc6468e148033 0x64057888b00ab)) (q (w 0x1354378837b097a 0x12f42c285810afa 0x161a00cc57b0022 0x70e05488d90d9a) (w 0x133c486829d14a5 0xc240e141c7812e 0x15ec2758885038e 0x22020e1c5df0aee))))) (q (q (q (q (w 0x2bc05a8895053a 0x13ac26780970386 0x6426a85df0af6 0x664778011097a) (w 0x97a0e1c3090315 0x2bc0e1890f0e86 0x15dc04b88850152 0x6425e84d50de2)) (q (w 0x2bd452941c38022 0x25c267890f121a 0xd4460b41c9815e 0x135404b88850392) (w 0x15ec25e84eb0386 0x6600c85770022 0x6401f817b09a9 0x70200cc4bd0aee))) (q (q (w 0x1dc446c80b500aa 0x6425e814f061e 0x15ec00886f106f6 0x13542be85810b0a) (w 0x6e40b04055897a 0x58618780970ee2 0x13520bdc30f0ee1 0x12f402a814f02c2)) (q (w 0x32e202ac0110032 0x228c45e8353070e 0x5ec46c8a4b02c3 0x6425e8585029e) (w 0x15bc4d841b98022 0x228c36483530383 0x236405a88e511ce 0x6e40a7817b09aa)))) (q (q (q (w 0x6400884bd00aa 0x1a7465a401191de 0x1c4c35d86c91466 0x662ea86f10e22) (w 0x15636c8beb0e55 0x222a008c01111b9 0x23020dcc905015e 0x4ea0e1c883015e)) (q (w 0x74279413b897a 0xbfc2bb41c98eba 0x1d1c00841d18602 0x3640e48d4a83f3) (w 0x72625e82f9013a 0x29bc1cf8dcf09e5 0x3424218836501d6 0x9c68d8946840b))) (q (q (w 0x3340ea812114fa 0x11b42c784f311a6 0x81e0018901097a 0x23b2106c63b0bf1) (w 0x87600882138e82 0x85210fc5191979 0xb1c1b182218c02 0x10c2111c4ed058a)) (q (w 0x24320e4cd090392 0x25ca113c895015e 0x8ee1f283eb003e 0x1b540128a731531) (w 0x2182120c8b51a8e 0x9c024810d0376 0x22b432484b10846 0x37c1f288e5143a)))))))) (q (q (q (q (q (q (q (w 0x15dc3788e5d17ea 0xef426a80a914a2 0x1d1c25e82f909a6 0x90c63b88ba8487) (w 0x25c05487471c02 0x4425e888509aa 0x17da121c21d0d9a 0x2884123c6450cc2)) (q (w 0x12f444b84d3077a 0x90c2bb821d0022 0x1b3463b88b0849f 0x33c6f9824084a7) (w 0x33e06f84bd17ea 0x33c1f5820d1169 0x94c50e88b31142 0x1bc4366842d0b16))) (q (q (w 0x37da067c4bd17ea 0x33c0d08e0102ae 0x1d1c10e8e5d17ea 0x2740548013012e) (w 0xbe426983bd09aa 0x2fd2067c4bd0022 0x124472e80cf08da 0x1d1c26a80970152)) (q (w 0x4425e8243049e 0x1352067c577043a 0x12f406781d1025e 0x1532067c21d0d9a) (w 0xe7c279822306be 0x2e469a80050116 0x22e1f684f2800b 0x2e62c7858b0409)))) (q (q (q (w 0x228445681d514f9 0x55e36682b4825f 0x816366830d0569 0x562082c5190209) (w 0x81446b41598a32 0xc25e84d5012e 0x244a067c0cf043a 0x2222121c89b015e)) (q (w 0x93e5298881016a 0x94e48780af112d 0x94c0e183c90171 0x90c6738b67039e) (w 0x89c127856f0e8a 0x133c0dc803f0e8e 0x4c10e857b09d6 0x33c4fd84d509a6))) (q (q (w 0x3a5a01fc4bd0022 0x90e2e985190e8a 0x2d445481df0ade 0x134c2bd8905123a) (w 0x12f400880cf09aa 0x94e0fc821d007e 0x2964050c1df0141 0x28447b4255921a)) (q (w 0x1bfc4b040a191f2 0x95e066821f12c6 0x11b423984f3135e 0x95c279425b8af6) (w 0x14a435c82230bb6 0x214c2bd825b1a12 0x11cc4d782148447 0x342411f81ad08da))))) (q (q (q (q (w 0x1ecc35c85291066 0x24fc56f8018835b 0xa9c19487450446 0x294405081ad0bca) (w 0x87437c857b0006 0x20b402d8147012e 0x3bc3ac87b30276 0x135405184d30026)) (q (w 0xa4442981cb097a 0x4406789fb04a6 0x954473803f03f2 0x12f406784d30af6) (w 0x4e0fc821d007e 0x22cc4588a510125 0x236414880b510a6 0x27ec26a857b0026))) (q (q (w 0xfc25e8011019e 0x1cb2009c25303f2 0x3b404540198cda 0x16e06788d8807f) (w 0x24e0e5828f1161 0x15bc5b3874511fd 0x6b600188f9114a 0x22da0e5c56f15d1)) (q (w 0x1d1447281cb048e 0x4c02d80b5035a 0x134c1de821d03f2 0x23bc25e801109aa) (w 0x16e1ba88d08027 0x13540d6c0af1109 0x7e625e88d90397 0x22b2111c6490d59)))) (q (q (q (w 0x280c45288b702aa 0x24c0d788e503be 0x2d404b82b9097a 0x8645288150847f) (w 0x54637c88d113ba 0x23fc4a2830714f9 0x26bc1f982508433 0x250c56f846b0792)) (q (w 0x6bc10c8681047a 0x8fc47281510b16 0x13542698097016a 0x2eec519866d11b2) (w 0x1b6415c8003097a 0x4c3a381f90206 0x15ec008821d019e 0x33e6f688bc8027))) (q (q (w 0x4a050c0a11149 0x4647780110e8a 0x4e4df8a071155 0x222a0a8c9ff1149) (w 0x420d7c2f905c2 0xa448c41f98b76 0x2fd2014c8c3123a 0xa44544219897a)) (q (w 0x1d042bb88850432 0x153c2908d0908da 0x2b40e440298022 0x4429081af0352) (w 0x6c3ae41a98b1e 0x263c0868b59015a 0x16f20e4c2e701d6 0x943a880ad0536)))))) (q (q (q (q (q (w 0x7240bc839f0592 0x3ac001821905ce 0x7943a0888c82f3 0x236c0bc889501c6) (w 0x14f42bd84eb099e 0x153c2c784311006 0x2202071c0110a42 0x10c407188a902f2)) (q (w 0x153c014858f1006 0x2c12014c0110a42 0xc40e7893719ce 0x14f42bd84eb11a6) (w 0x364a018c8b912ca 0x9fc4b683a30da2 0x351c35a8b371712 0x6c01b836510a6))) (q (q (w 0x78c086893710fa 0x86425e819d03ca 0x1f2a071c2e701be 0x339c4bb8d6f0612) (w 0x2b404e803101c6 0x2e9422284d7012e 0x259445c821908da 0x133c0148925113a)) (q (w 0x14f42bd84bd09d6 0xa62bb80110a42 0x424236819f1a11 0x2a410c80df05ce) (w 0x154c2a88925113a 0xa600885210052 0x1bc4008853d13f9 0x37cc01f82408063)))) (q (q (q (w 0x135c056809d0ea2 0x164c222882d104a 0x37c173846d174a 0x113c45888a10432) (w 0x1be40088521097a 0x864442403f8de2 0xfc2a88d0908da 0x4429088db0062)) (q (w 0x6a2018c1f90052 0x222c72e89190aa2 0x4429e8029137e 0x38045c48df6807f) (w 0x135c64288530d6a 0x113c5d282e7088a 0x1be40fc8521097a 0x4429e89bf0de2))) (q (q (w 0xf3c26b40e38b1e 0x2d9c05988970353 0x6bc3a2889b0172 0x200c2188179111a) (w 0x163c01f80e30aa2 0x12f401489bf0062 0x7e400885210a7a 0x4c02b89008053)) (q (w 0x251c1868a7c8063 0x22c201fc90112ca 0x284503830d025e 0x140048415007e) (w 0xc417084d7012e 0x209c414877d0f62 0x153c21f84451046 0xc25e8d090b26))))) (q (q (q (q (w 0x44290853d0af6 0x7e404988db0206 0x384c46e40058052 0x228c001878d0063) (w 0x15e68c88f8807f 0x240201fc741007d 0x281c10340a1940e 0x2f402b80a1061a)) (q (w 0x33400184eb099e 0x15e25e846d09e6 0x174c4f383c5081d 0x3943a580571162) (w 0x4c440a84f301da 0x142368467007e 0x14f42bd84bd0126 0x236c01481f90022))) (q (q (w 0x23343a28a66800b 0x2c4c36a88cf135e 0x7ac0ea88d3118a 0x15e0ab88ec807f) (w 0x81a050c3a111d9 0xc46b830d02ae 0x9bc34c88ea81c7 0x194411b82310d46)) (q (w 0x1c342ea85d30236 0x38c47686f10d9a 0x239401f88d7061a 0x3424236846708e6) (w 0xc00285530aa2 0x44290853d0af6 0x2392002c02903f2 0x1d04455403f83f2)))) (q (q (q (w 0x1d04186803081c7 0x154c4518029029e 0x1ad442940318022 0x1d1445b8df71712) (w 0x2e9445588b905c2 0x2372097c53d097a 0x2d9c43b41af83d6 0x1d1413f887d10f6)) (q (w 0x83c4f6833b0746 0x135c0d083cf1afa 0x13cc01282970166 0x29bc429839f0172) (w 0x15440d782e106ca 0x7ac0ef81e9025e 0x148429e84bd033a 0x4be075858f0022))) (q (q (w 0xc347098a07126d 0x22e44df88aa8393 0x8144a341c98392 0x25c0048a7d082a) (w 0x135c27980251a2e 0xb841b28a6f073e 0x2e9421f84450392 0x3ac081853d097a)) (q (w 0x2fec43741c9861a 0x9fc2e98ead0a32 0x27b419d83a30e8a 0x135c0d08d7d041e) (w 0x13cc01282970166 0x29bc42980b9073e 0x28417083650346 0x53c09781c90aa2))))))) (q (q (q (q (q (q (w 0xfc01888db01d6 0xa408180050b1e 0x148429e857b097a 0x2312002c1f90022) (w 0x73c07140258e82 0x442a981b7004a 0xc61a78e2c8053 0x1b6401880770049)) (q (w 0x22da012c1d10052 0xa467380250e7a 0x14f42a984eb099e 0xb52012c57b0022) (w 0x79446e402981fe 0x1de3a0803f0063 0x38c03b8ce715ad 0x140128173008e))) (q (q (w 0x14f401f855303f2 0x133c275857b0022 0x384c1c040258e82 0x154c01288a303a2) (w 0xa2012c0050022 0x74436c84eb0112 0x12c28c8126808f 0x11c03388ec80ef)) (q (w 0x4429e803f004a 0x3422002c0050af6 0x153c760843102f2 0x11b400885210a92) (w 0x1446c40258432 0xf3c00e8040800b 0x13cc08581a70786 0x1d9406c81090b7a)))) (q (q (q (w 0x15242908ec11a12 0x10625e84d70a9e 0x1d441cf81390935 0x4ec15584d7002a) (w 0x12f416f80ef0522 0x37c2de40478f2a 0x36464740678536 0xaa41958b8e8113)) (q (w 0xf3c2ed8751052a 0x354458340a189ae 0x2ce081890111a6 0x11144168c8d09ad) (w 0x2e62908d090b26 0x4c440f80471031 0x12f407785210172 0x230c7138918808f))) (q (q (w 0x73c0f288c481c7 0x339c69f8ad6824f 0x15ec27584cf024e 0x442bb803f0a7a) (w 0x22ac18189c4824f 0x33407181271142 0x12f427584cf09e6 0x11b42bb853d0af6)) (q (w 0x44290854f1a12 0x7fa071c03f0b72 0x1d0407141278f3e 0x1f4122834881c7) (w 0x1f6c3ce81c50526 0x207c08782ab055a 0x4c40058015001e 0x2e426b846708ea))))) (q (q (q (q (w 0x2bc17985630002 0x16e40028011097a 0x17444e400f807e 0x1d5410b826c80bb) (w 0xe6c1c983350f56 0x11cc40a82930c0a 0x33fc156846d08ea 0x2e942aa810f0556)) (q (w 0x111400580150002 0xbcc26b800f0ac6 0x12f4071805d015e 0x1400885210006) (w 0x158a000c03f0b72 0x3642de80410352 0xc25e80af05e6 0xfc2dc80050022))) (q (q (w 0x600088850b1e 0x387c1bd81db1185 0x3e2dc89a70de2 0x2cbc39686d5192d) (w 0x249448c838713f2 0x34e449b40419186 0x4cc70f407d91a6 0x3c673804100fa)) (q (w 0x37b44b9400f8b72 0x1cb40f786811242 0xe8c705835d19ce 0x214402c827700e6) (w 0x1e4409e815d049a 0x5430287510eda 0x6cc38a82ad0d6a 0x3c1c883371ada)))) (q (q (q (w 0x13cc06680dd01a6 0x135c684846d08e6 0x13ac267805d05e6 0x148429e857b097a) (w 0x51c2bb803f0b72 0x15442a98005016a 0x2232007c0110002 0x106445889d0266)) (q (w 0x36402cc19f0211 0x26ba03ec2f300bb 0x225c44c80a107e6 0x1d1444d8ae917fe) (w 0x1bc451982ed0cda 0x227402088030db2 0x3c2c7807d1116 0x405a85530aa2))) (q (q (w 0x148429e857b097a 0x22aa000c0050022 0x24a2007c1eb03be 0x2372020c9d918e2) (w 0x236c46b80a19a7e 0x77c45140e38006 0x4c63a080e2825f 0x1054207801d0171)) (q (w 0x14642e840b9826e 0x22e074808a826f 0x135c15483c50841 0x10c425e808b04a2) (w 0x33c05941398b1e 0x4f611d8b048167 0x11ec4748b210971 0x1cc09e8a330baa)))))) (q (q (q (q (q (w 0x1d3c1f58763007a 0x237c045840f082a 0x28c46b830714fa 0x111426b8097016e) (w 0x163c5d2843b087e 0x236c36c81310166 0x14f42bd8003097a 0x4bc08185b90a42)) (q (w 0x1401f800101c6 0x6bc01f403d8022 0x14644dc408b8002 0x4e43a288f711fe) (w 0x40c2bd8003117e 0x16a059c2ed066e 0x11b423986050e8a 0x16e42bd88d31a12))) (q (q (w 0x5640aa405b83aa 0x21bc43d83070096 0xda41d1827710d6 0x28f42ef805313da) (w 0x16c2c781390e8a 0x1ad414980150166 0xcdc42d8d6d055a 0x7540f4808b05da)) (q (w 0x14f42bd84bd033a 0x4081803f0a42 0x15442a98005016a 0x22fa029c011007a) (w 0x16e48088f31bda 0x15ec46d832511d9 0x22e008803d0aa6 0x24044798ded0165)))) (q (q (q (w 0x90c49240b38006 0x3346ba88ce81c7 0x11b423984f30c0a 0x1a044a1412f9a12) (w 0x251c4a283f31466 0x174c074851909e6 0x4e440187450ea2 0xc1c583812f0b1e)) (q (w 0x5405980e30db2 0x35b415686b5052a 0x22c176833710b6 0x2d42a9855100a6) (w 0x12f40008103007a 0x44290853d0af6 0x601f85b9000a 0x133c440812b1119))) (q (q (w 0xf62dc853d09d6 0x2e426887050551 0x342c1b78d4c80a7 0x3ac4cc8b17058e) (w 0x146424588f700a6 0x14f400185d30baa 0x12f407782df0b72 0xf4007854f0522)) (q (w 0x440028001004a 0x174a029c03f0af6 0x2c2a045c57b0a32 0xe1c4f8872d0512) (w 0x24a4463830f13f2 0x1d2c19f81268167 0xf0c1e28c93139e 0x119c16f80b909a2))))) (q (q (q (q (w 0x2cc2a785211a12 0x13cc06680e50116 0x14f40018d0908da 0x12f407785b90a42) (w 0x9401e800f0a9e 0x15ec00880050002 0xaa2012c053007e 0x163c21887050276)) (q (w 0x153c14882df0a42 0xf43a08024807b 0x9600280010022 0x20c43d682210d71) (w 0x2dc051813b0e9e 0xdbc1b5844509ae 0x26645d282c709e6 0x94023858f01d6))) (q (q (w 0x16e400885210006 0x12f407782df007e 0x9600280010522 0x1e7c35c85e503fd) (w 0x126c3ae874b1062 0x54197814d067a 0x154c4e782a909ae 0x3bc1488025016a)) (q (w 0x12f4002800105be 0x600885210006 0x23ba002c46100c1 0xc2448c40018002) (w 0xc0c03f401183a2 0x15dc25e8011120a 0x33458689d4804b 0x236446d8981007b)))) (q (q (q (w 0x963a38025110a 0x444828303120d 0x14f400988ec8023 0x9446c854b0a92) (w 0x72a009c0010e8e 0xdfc4fb4025897a 0x33406c88db13aa 0xfe00088851302)) (q (w 0xebc4e18b971151 0x1d0c0b583030756 0x20400585df1a0a 0x36416c819d021e) (w 0xf944e680d301ba 0x1652023c4bd09de 0xedc364822f045a 0x249448d83531362))) (q (q (w 0x14e1bf83031152 0x19041e78d051265 0x1fe49484bd1392 0x12408781bd10d9) (w 0x24a403f8425004e 0x6841f2804700a6 0x34c26b84ef077a 0x260405780d901ba)) (q (w 0x151c01f82d9139a 0x14f429f85490a96 0x400184bd004a 0x133c275851d0aee) (w 0x4e3a380130b72 0x2214012c0df1301 0x4e0008013007f 0x16d2023c00711b9))))))))) (q (q (q (q (q (q (q (q (w 0x1265978a710906 0x20ec029c77111b1 0x34a46058b0880ff 0x52a040c73f061e) (w 0x2043b881611496 0x12f43a1898101d6 0x1ae2040c30f0572 0x22e3ae85e5135a)) (q (w 0x11a05cc9bf11b1 0x53c00080130102 0xaa4670808a8027 0x2372040c4d70556) (w 0x15da009c7470026 0x2212045c8db0142 0x37645180a18152 0x334586803d1119))) (q (q (w 0x401f808a807b 0x23ac0bd81748117 0x260407588dd005e 0x11c0a780030f1a) (w 0xbe46c80010116 0x334071ca1711b5 0x49e00080e99302 0x36446185a500e9)) (q (w 0x1d6275888b1152 0x14ba095c0d91c8d 0x74446d412f8dca 0x4c409588888263) (w 0x4c00081271302 0x49e000803f005e 0x1b441f5820d12e5 0x55c1de872f128e)))) (q (q (q (w 0x25c46b830d00ee 0x33426a84d309de 0xc25e88e51302 0x4c01781270e82) (w 0x15a03bc8d90002 0x10e202bc0031402 0x1bc4366870d08aa 0x174c2ec859911da)) (q (w 0x15c088811508f2 0x14f40018a0101c6 0x49c3a0807711ca 0x200a02bc013005e) (w 0x228c034854507e2 0x1bc46218a1d0b4a 0x15140d040698a7a 0x1d4403488a1118e))) (q (q (w 0x14f4621810514be 0x11141de86f1143a 0x4163a288ea80d3 0x81404b84d700d2) (w 0x3b427788d711da 0x15c4c080eb01ca 0x1d0400184bd11ca 0x4009802f024e)) (q (w 0x68408b402f80ee 0x15e2a284bd07ce 0x2392017c02f11b1 0x179457c40698026) (w 0x5438085430d72 0x2bdc26a84d709de 0xa9a03bc9cf0552 0x6b4017411183f6))))) (q (q (q (q (w 0x1d603a8e0a822b 0x341449080f31c15 0x246c0878015004e 0x151402b81b3055a) (w 0x13ac2678075066e 0x14f4277802307ca 0x135c1de84d5088a 0x260406980d9097a)) (q (w 0x33c6fc407585da 0x260406c8741019a 0x22c08a888500ea 0x4009802f00d2) (w 0x237203ac001007e 0x235c39e88eb195e 0x3c00189cb11b6 0x1a403a802f016a))) (q (q (w 0x231c2d280b28117 0x359c37286b88167 0x3b042698a510342 0x235c10f80b307ce) (w 0x1d4406680eb09de 0x22c14880ef1302 0x25c0008003097a 0x2d400780b70146)) (q (w 0x22e0348075005e 0x235c46e816111d9 0x22c023898101d6 0xbc0008003016a) (w 0x272c074408b80ea 0x2ce03a80010006 0x2cc16f829100ed 0xbc0098001097a)))) (q (q (q (w 0x2045c540778116 0x135426b80150496 0x260407289cf0552 0x11c16f829101de) (w 0xc25e808b00ee 0x11e03a802f0002 0x235c46d830701c5 0x2c1203bc0cd0006)) (q (w 0x251c1f58973003e 0x7e066821f07ca 0x23a42d28bff0209 0x1bc446f83eb117a) (w 0x1d0446b821f003e 0x24c04b80cd0006 0x12f4277807701d6 0x4023898100d2))) (q (q (w 0x1d4009802f016a 0x403b89808027 0xcd45c5401f80ea 0x273c1548081002a) (w 0x135c00f829101ca 0x8c3a0801309aa 0x11c176898109de 0x400184bd005e)) (q (w 0x4e0548aec8003 0x17aa000c00111dd 0x1ce4000401f8ca2 0xbe17380668047) (w 0x1f2a023c7330001 0xaca033c0970142 0x24dc05486cd14da 0x19e04b8067111a)))))) (q (q (q (q (q (w 0xbc034c04717b1 0x11c0338003110a 0xbe001802e80cf 0x71a033c06711b9) (w 0x133c04b824f15ea 0x236203ac889121a 0xc2446e406780ce 0x245403a802e80ef)) (q (w 0x4403b89071112 0x13ac2bd804700ce 0x1a2008c023029e 0x236446e8011007e) (w 0x1e3402387c48023 0x236446e80030022 0x8e13282148023 0xf1426b80090821))) (q (q (w 0xbe1e28d708013 0xfe04e80ad0eb9 0x3552033c805197d 0x1a636e88550d16) (w 0x46000873b0021 0xc1c03acd7511d1 0x122c207407781ea 0x75403b85d507d6)) (q (w 0x160c2bd88bd11ca 0x1de29e80010b22 0x89c0e181cf03ad 0xa7c26780af049e) (w 0x13ac39b84d70103 0x160c2bd8011097a 0x14f4045c0010b22 0x27403b88da813b)))) (q (q (q (w 0x237a03bc4bd09a6 0x2d4049830714fa 0x4425e84d7012e 0x403b85910b06) (w 0x2d40498120813b 0x27447240a1812e 0x251204ec0010b06 0x22a020c04100da)) (q (w 0x2740e5853d013a 0x82036c011097a 0x24742bd81d50e6e 0x6e426b40219236) (w 0x1dc03688c30042 0x160c008829f097a 0x1752010c0010b22 0x8446b406d8946))) (q (q (w 0x91c47340218006 0x1cdc47583bd11da 0x841e18001008e 0x23ac12388ec80ef) (w 0xef41e1873711ce 0x1cec39b80408117 0x75407a8c7300ee 0x22f418380010b06)) (q (w 0x160c47280010b22 0x29e2020c8db0002 0x2ef400580151c92 0xc17981070b7a) (w 0x10c426885830022 0x42c68589088a 0x160c2228ba5110a 0x84000858d0b12))))) (q (q (q (q (w 0x440e580470082 0xc46b8041097a 0x8606689810017 0x8403a897d11bd) (w 0x25c05a800f14fa 0xc1c0058011097a 0x12f426b80010e76 0x3e46d80010d3e)) (q (w 0x4425e81ad09ad 0x12c509400f801e 0xc1c39b808b11be 0x3e00780470002) (w 0x8606c8d391179 0x2212020c28b1835 0x33446e8021001e 0x2c000873b1302))) (q (q (w 0x2e00188d711b6 0xf0c017875d00cd 0xc3c65b400f878a 0x5c2010c92f0126) (w 0x374c1a98c2d000a 0x24a44a3830f15be 0x8410f88ad118e 0x25c26788850126)) (q (w 0x15bc5518dd0800b 0xd4c0e985191a82 0x24712840e8043 0x17945d04009805e) (w 0x135c1558445002a 0x23fc4f288f8808f 0x20400288f702a2 0x14f40048047016a)))) (q (q (q (w 0x2164077800309d6 0x1ce439b87330e76 0x1ae42c685890af6 0xb741cf84bd0e32) (w 0x1c7416284ed019a 0x2c14882df0002 0x8447c40098022 0x5242bb88bf1202)) (q (w 0x2d400288f7114a 0x134c26a802f012e 0xb1416e80cd0012 0x16242c6871d073e) (w 0xb7c00184eb0af6 0x216425e80ef0522 0x1ccc39d800b0022 0x2600087390e6e))) (q (q (w 0x8652180230e49 0xed43dd83290221 0x20141ae837106da 0x2e9437486b90042) (w 0x2840138415087e 0x1d3c3d68b85061e 0x2dc09d84d10ea2 0x33439982910006)) (q (w 0x15c04983eb1aca 0x39425e80ef149e 0x1ce416f80091302 0x2c008800110b2) (w 0x3c26b888511ae 0xa440018d6507d6 0x9400084bd01de 0x244c080e5149e))))))) (q (q (q (q (q (q (w 0x12007c00b0022 0xc3c6ab4005816a 0xa2c32483bb046a 0x60403d88df1d5a) (w 0x10c206815302b6 0x83c3bb8c9b0aaa 0x1ff440f87611486 0x1d2c374871b0f76)) (q (w 0x1ae4100875d0ea2 0x111400a83290496 0xaac1548047077a 0x12f4275800509ae) (w 0x5629e83e50522 0x23e447b81d313c9 0x15dc45f88f511fe 0xc29e800f002a))) (q (q (w 0x1cec42c84bd01de 0x439c87370e66 0x3940668a4f004a 0x4416f80091302) (w 0x9c447b400f8016 0x15dc48088ff11f2 0x2d473f8005114a 0x33400784d309aa)) (q (w 0x240128a4f1302 0x1cec39987370e72 0x2c14880ef10b2 0x12f427580010022) (w 0x161c46e40018006 0x1625b85d88007 0x17d2004c5a300d9 0xf72005c6610c8a)))) (q (q (q (w 0x1f2446e400f9482 0x198c1eb85f68023 0x86016810a802b 0x27b2011c6bb0bf1) (w 0x135a021c54f0a86 0x12ac2ec40478bca 0x19e057899c80af 0x1f5a03ac13f02d9)) (q (w 0x2c47540778496 0x11f423b85d480f7 0x22e2498ace8103 0x24e2ed81f70bd5) (w 0x1bc43948483165d 0x28601d88de813b 0x2ce1568a0f1055 0x1984067c6370be9))) (q (q (w 0x235a071c6c901a7 0x1b2461840e585e2 0x235c31688e701d3 0x3ce00080ef8c2e) (w 0x23aa07acad11729 0x8ca079c0f30e6e 0x12c11b41078516 0x3cc46f830f0c2e)) (q (w 0x237a079c001110a 0x4b2088c2370096 0x3d42ef88d70c66 0xc3c088411581de) (w 0x3cc30b8115022f 0x2362079c001110a 0xc3c119411586a2 0x45c4424127910a))))) (q (q (q (q (w 0x23fc07188fa822f 0x1b24005412b91fa 0x23ac14581268263 0x18c4315812b0c2e) (w 0x407984070c6a 0x4ae08b88d681e7 0x431280010c2e 0x188c000413981e6)) (q (w 0x23aa079c0f30272 0x3be319821b01de 0x9446d41398002 0x23ac14582330606) (w 0x4ee000861711ae 0x133209ec7370272 0x1b2438886c70a66 0x23a447386f10daa))) (q (q (w 0x4ec310862711de 0x427584cf027a 0x1c7416e413b8272 0x4fe1c182d0827b) (w 0x23a446d86dd0606 0x430d813d028f 0x1ea09ec591117a 0x4f447386c90e6e)) (q (w 0xc24158413d91b2 0x235c09e86cd0293 0x1caa0a5c13b0272 0x19c1ae853d182a) (w 0x4cc46d86f105ba 0x4ec2bd88ef11b2 0x235a033c0f30296 0x4e403386cd0292)))) (q (q (q (w 0x186c012814680cf 0x1a447440258002 0x1ec46d800b0c42 0x9447389850d92) (w 0x4f4179805d117a 0x1c5c46b88d91146 0x294c19481390002 0x236a005c35106a6)) (q (w 0x23644c280259a7e 0xd4400588ef11ae 0x3cc09c80670652 0x18ac311812c8017) (w 0x1a6184877080cf 0x2372079c2df1891 0x187c3b5400b8016 0x4ee3448a708273))) (q (q (w 0x4f624f85a30b9d 0x4ea0a3c4551639 0x51c386413b813a 0x3e00785ec828f) (w 0x23820a5c1f1054d 0x1434548414d817e 0x5462d38d0c829f 0x383200ac6430029)) (q (w 0x73c6db415383b2 0x4de0f4813682ab 0x36220abc4c31a89 0x18bc6d1415b8c4a) (w 0x5861718d8282bb 0x33aa01ec7170079 0x29c03e416b841e 0x566025815880fb)))))) (q (q (q (q (q (w 0x1ea049c61f0125 0x1874678407b8d92 0x5e616d8d8082db 0x135a0bdc03b19e5) (w 0xdc08741818786 0x1dc20d1c1bb0343 0x213c47b41a98616 0x6b431588fa835b)) (q (w 0x3bc46b41ad909e 0x105c22883dc81df 0x6de0778000835f 0x23ba0dcc74711c9) (w 0x23a20dec1b71642 0x239c00081c38c36 0x70e0e188e6838b 0x2c39d81bd0389))) (q (q (w 0x6de34781b700f6 0x6f64778681158d 0x2e00581b70209 0x272059c1f70165) (w 0x15d4604409d870a 0x228c2ba88e0836f 0x199c1ed85fa838f 0xcf43df41c98d96)) (q (w 0x11441ef41cb865e 0xa609f802883a3 0x2fea09fc1d917f5 0x7dc6d441d783c6) (w 0x8161ed843883f3 0x29d2103c20916c1 0x3b45b9420d81be 0x856255843881db)))) (q (q (q (w 0x27942ec84790fce 0x2c8a10bc5150ace 0x1b2c0598849012e 0x27c05887588433) (w 0x132467b409f8396 0x27636c809c8163 0x137a0e5c74311d5 0x876365855f0992)) (q (w 0x31e210fc0191511 0xbcc4c742218416 0x1f44514227814e 0x8be442822d917a) (w 0x6d4113423b9772 0x89e10582c6836b 0x228a11fc2df0522 0x9064428bb9036a))) (q (q (w 0x192446f83eb09e9 0x23a4187828b0466 0x90c11088d68487 0x23a445e858501d6) (w 0x2aec095424585be 0x101c1de88e70d36 0x8745b3899b0e5a 0x23a42af85ab0fce)) (q (w 0x9141c385b30872 0x23742b882410206 0x236c07f8ebe8483 0x916120800709d6) (w 0x16cc46d80b10871 0x15c43658245070e 0x1002058c8dd0482 0x6f430a863d08fa))))) (q (q (q (q (w 0x1b54120c68117fe 0x1c5c37887470162 0x8e2058c1cb09d6 0xeca11cc30f0096) (w 0x2fda122c28b061e 0x882123c2f301b2 0x2c45df422181d6 0x22140d282468163)) (q (w 0x3ac1214247917a 0x23ac45e80070b0a 0x128421c4243848e 0x2ee412188a2848f) (w 0x8841f588f68487 0x1c2c280eb09ea 0x8ec28b88e9117a 0x90211dc24301ca))) (q (q (w 0x90636a86f10e2e 0x8ee275823b11d6 0x26c447383290431 0x10e42af84c916ce) (w 0x1b2c07288d701de 0x3961c385b30ae2 0x236c34d81b5024d 0x16ac4cd8cf70e5a)) (q (w 0x228c21c855f0992 0x15c42d980e50516 0x23ac1c38bb90d96 0x2c605887430476) (w 0x8fa072c0eb09e9 0x2c45df412781be 0xadc46c40b1978e 0x8ee15b8904836b)))) (q (q (q (w 0x422110c2e50441 0x88446b4243812e 0x23a446c88bd00d2 0x22f2110c4eb0482) (w 0x422110c2210b0a 0x69416c8187041a 0x230c4548ccb012e 0x61e36c89050476)) (q (w 0x8840c382750091 0x13ac08a89b10abe 0x23ac5dc85b90d96 0x1ce447787430162) (w 0x10e2024c74711ba 0x16cc08a89b10abe 0x23ac1c386cb0ae2 0x1d0c39c80b111de))) (q (q (w 0x1263a388dd0092 0x2c621c84c90d8d 0x10e20c3c65709cd 0x29c08741a58cce) (w 0x1b2c2ba8c10841b 0x8ee0f582168443 0x194427383bd1085 0x12447242418d8a)) (q (w 0x1ad400f870c849b 0x1b2c10c8daf0d8a 0x1c4200fc1f70ace 0x7c1948be50482) (w 0x159c36580b3012e 0x235c6c880ef11ce 0x1aa200fc24d11b2 0x866251806d0906)))))))) (q (q (q (q (q (w 0x86610c81db045d 0x8641d68009045d 0x1bcc2fd820511b2 0x159c11d8be50e1a) (w 0x7c33081b711ca 0x2ffa004c0490d96 0x2e1447741b78b32 0x8be0f482168433)) (q (w 0xec01c889f10fe 0xfac71d83bd0822 0x2d9c48189751292 0x2f4436580d311fa) (w 0x9062b38c430d8a 0xe4446822f10d9 0x38ec1de84110076 0x23d4499892907d6))) (q (q (w 0x34c47e82410e76 0x310c3628bd10d96 0x24126801f0ace 0x16441b989968013) (w 0x674121401f81d6 0x159c2898cc11842 0x8be0bd88de81a7 0x25c46d80df01a6)) (q (w 0x1b146c8809517be 0x159c04688d713de 0x2c204ac24d0012 0x34e2b386cb163e) (w 0x235414083650745 0xca4069893910fe 0x75436186c508b2 0x2bcc274819d03d2)))) (q (q (q (w 0x145410b89b316c6 0x22146c885670182 0x9340048b8511ae 0x36644934241812a) (w 0x1b0c362845901a6 0x14544d98b6309d2 0x30644285670182 0x1cec4468d991231)) (q (w 0x93400482410182 0x1b2c15a40c1812a 0x228c0d9810881a7 0x2d94069809711ba) (w 0x37c08183131b22 0x57c05840d38572 0x15c437886cb0db2 0x23bc06988db0483))) (q (q (w 0x2412680c1170a 0xe1c2d94009812a 0x3060d88c36812b 0x236a069c0a701e5) (w 0x29c121ccd70522 0x236445183290db2 0x1a45dc89b10162 0x159c36586f10ae2)) (q (w 0x228a128c23b110a 0xd4c66b8253814e 0xd740ed83b70652 0x216414882dd117a) (w 0x1c34062818684ab 0x1b0436186490442 0x1b2c18180290466 0x61e11d828b0ace))))) (q (q (q (q (w 0x23640c3825511b5 0x221412888ef0516 0x522110c4eb0476 0x254116414986a2) (w 0x95447740959772 0x61c11088db012a 0x13ac442814911b2 0x8ec004828b0d96)) (q (w 0x33e46934095849a 0x1b0c2cc8c5102ce 0x26c4058843906ae 0x1b2c47786f10ae2) (w 0x353c16341498ace 0xef42f486b50bb6 0x29404c801b09ce 0x37c084810d012e))) (q (q (w 0xfac1b18b5a8037 0x221446f81b30036 0x26cc47481c319f2 0x1b0c36a859905c2) (w 0x2c421c865111b6 0x1bc42b88c690482 0x237447388ef1146 0x86c365814916ca)) (q (w 0x23ba00dcb850ace 0x10142444099963e 0x1b544c8806d0322 0x57c34285a10e5a) (w 0x159c27588ef0de2 0x144c04c40a58946 0x6c5c28567014a 0x1ec1268009012a)))) (w 0x4c68f0012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,1098979476295385116),(2,8892344074404938121361),(3,140200685805622),(4,139104395894871),(5,16979255381),(6,68915449876284992429301785),(7,1139538264443224264),(8,100617461661760),(9,562997787881611289),(10,132506520756425),(11,179776191578188),(12,140202632265839),(15,572004985190408223),(16,2693476850086099189767),(17,135805257162948),(18,140200685936694),(20,9076761960700578291864),(23,27203967239142594794635270),(24,123705863938112),(30,631405037375569779219562496023),(31,1842018978516606982),(32,1085478024068399273),(33,37782363340203724858834988),(34,828759099802067089),(35,3726688205987186515988),(36,139102515896407),(41,139101174431796),(42,1148555358832615488),(43,8892344074404938490016),(44,2066174963788514770964),(45,77077322791938689929117726),(46,3209985687448971321364),(47,62871706577752443885592712),(50,1835133),(51,69276749602889),(52,139101174407337),(53,8892344075504450019473),(54,8892344075504718569632),(58,66499000473372251483439244),(59,37479061866046405432614940),(61,139103590228080),(62,391842306719981593),(63,106115220906036),(64,1013430876330582176),(67,1148557008704356559),(68,3209985699543733477401),(69,3837359656632179826705),(70,139101174423733),(71,4058752127206894788649),(73,486445391383273513),(78,1148557007093506231),(79,2250741493063529701382),(80,109953914445833),(88,9224480056517823414476),(89,626464154635858885387399536660),(92,1148557007965921332),(96,2693476852285323788305),(103,1099010816069132517),(105,270246217769000985),(106,1148550411634532553),(110,85772108210197),(113,139104396042469),(114,423386198426705951),(116,139104396050661),(118,3209985700644520271879),(119,16979918953),(120,14290458602749181012074031122571378692),(121,32989040254996),(122,131956697530473),(130,1966145),(131,1085495066498629801),(136,1044936279962361928),(138,139101174472756),(139,1044941227764023320),(143,626470203840285492492627058836),(147,3800421122591875735577),(149,1044941221254201368),(150,69276749578340),(151,4612109407376003186714),(152,139104396026025),(153,1148557008100139191),(154,468430992672219143),(155,8302034753246343667857),(156,486445391383175204),(157,9408979023553634287806),(158,8302025743848468717727),(159,8892344075504718176401),(163,76473782561672415852331217),(165,2213861519564692889641),(166,86321931657300),(167,1040455223679312073),(168,1148538315932745878),(169,9408924968811890991249),(170,8302003224201131188381),(171,50033617788953),(172,596756016009306069163171848341),(173,463901001410486280),(174,3800484189480675614761),(175,9408979023553701355727),(176,3800308532600386084889),(177,88521290506389),(181,3837386668883222863919),(182,495452590638293065),(186,2064497),(187,8389443684),(188,463904850171043881),(189,26296830053484764598575124),(191,563003834994483255),(192,454910297112125460),(194,98966247743509),(196,56631627014151),(197,101167217672292),(198,9003002018100078477460),(202,57429843203460139597349006),(208,2693476853934591213585),(209,2693517399525377081361),(210,1139541013222342862),(212,139101174407321),(214,125357748715625),(215,116562259927237),(218,134153036267572),(219,9408965510005369086171),(220,1835073),(222,132506722295934),(224,9408979022453115682973),(225,15436906601),(226,126459138728021),(227,139103052660764),(228,139103590588621),(229,1966177),(232,125358352957637),(235,8892344075504718160017),(252,257522056241781232046686150681),(256,441397847553171511),(258,1031444175731146949),(259,1703858595828610171101811505774596),(262,2066274044629852823560),(265,2064449),(266,1085491219885859022),(267,9335137992516583030937),(268,2080960),(270,1139531116745236676),(271,631416522428763731119313567766),(273,8892393616748611764393),(275,3800281511003225923606),(279,60449500966432102651469844),(284,1085478024068276377),(285,9335137992516583301273),(286,8892344075503443116185),(287,463901001746030614),(289,819688121087238164),(290,8892199942722308874393),(291,77077913376031111900635312),(294,139103255044183),(295,810733705034899477),(297,85765463941141),(366,391847256133115929),(373,3136252773043439837209),(400,140203907670245),(445,1148555358832697527),(448,1572989),(459,139104395755620),(480,4612154448320548937801),(483,3837377671030823256069),(486,463926292258414633),(488,73752887684684622807498900),(536,224306412503116),(545,119989023795468597482217497),(558,73753219726077949579468996),(572,1013430876934627488),(578,1099010815733571780),(586,4169432575156477370376),(610,463918595274121235),(624,990910679573102740),(625,4462664967283387205360403575185556),(638,999917878962077846),(641,1013428127551529110),(667,67708074096648892068585630),(668,14161248411),(703,9076798001593969074199),(735,9335160520959879397580),(776,1071984270166859976),(847,1835135),(905,139104060407996),(918,140203706269886),(920,631423777755100336306609701014),(934,436895898602283028),(936,218254266122244),(937,3394583746320766631956),(938,213858904293420),(939,77078356133924276226678990),(940,222652312633348),(942,224851335888900),(943,486445941139333188),(952,139101174431925),(962,37782769240639187515318308),(977,3252517),(989,217707194990636),(992,224854020571180),(993,3837386691975651647561),(999,216060075294796),(1000,220458121805900),(1005,3350845),(1011,9335137989218249908424),(1053,2064481),(1060,31435797858561011640344617),(1067,391847256133115935),(1075,756683907134595081),(1124,3800281511003225767943),(1190,1026937276695650388),(1192,468430992672694351),(1214,463922444504809545),(1217,134703866224821),(1218,382838957366747161),(1220,1098984424098472089),(1221,9408812373322977894598),(1222,172880058922302473808577337630568917024772),(1224,9408965508355497394334),(1225,140203706269907),(1231,9408839395470833500310),(1232,9408812373322977501337),(1233,2213861519564692758553),(1239,495453140528439366),(1240,1148557009576755388),(1241,8302025742199402438809),(1242,14462814868921438027822),(1246,2066283061725316243481),(1247,1148557007965921461),(1248,106113140752436),(1251,3837377677628765970468),(1255,30240126828564),(1256,1108013067185873097),(1259,73752777004220180550230217),(1264,8117540287063462060180),(1268,9408812373322172194966),(1269,1139543212245614780),(1270,3320765255823988736044),(1271,1139548159443738805),(1273,9003024538847128756372),(1282,1148538315999994054),(1288,1139534415481462938),(1290,9335065933273479381197),(1292,3136252770294392332308),(1295,8302007725051375820960),(1297,8892199942722040438944),(1298,118207768879134),(1299,84122773667870),(1300,118209849516182),(1301,118209849245750),(1304,127558718496969),(1305,1148557009711120606),(1306,900803498021822473),(1308,2140029502323630850052),(1309,270246767659229220),(1311,1139531116677685405),(1313,279253966913970214),(1316,1139545962031309010),(1317,436895898602479645),(1320,454914145604223049),(1321,810733700538114069),(1322,7121298999747529662621),(1323,3726571104149598183449),(1324,8412616116498780954676),(1325,680074332206211092),(1328,445890451728687142),(1329,37782953672030785619918868),(1330,3136198723250170396697),(1332,200662080077828),(1339,47833453846550),(1341,30528070422134867198525448),(1344,68010194889103605864071327),(1345,134155989721293),(1346,68010194893611054185111712),(1348,4058752127208035762198),(1351,4665518777507808689520197888180360),(1353,9408979012007084171447),(1359,1013431976446263389),(1360,8302025743848334500000),(1361,9335065929974206242976),(1363,8302007728900270194847),(1364,118209849516185),(1365,8892344072205848141984),(1370,1148553157863211191),(1371,140200686059703),(1372,131951596920856),(1373,463926291520200745),(1374,138553901178982),(1377,130857387614406),(1378,9335065929974206136480),(1380,9408852906269715513494),(1381,127558852731081),(1382,1085494519158988998),(1383,3837283095438514528273),(1389,131954281275456),(1390,9408852906269715611798),(1392,56631627399206),(1393,463926292795432998),(1395,3837386685926861209608),(1399,2064511),(1403,562996688168853533),(1405,76473782561668567628742853),(1409,17047617601),(1414,1148524020133961878),(1416,139104060481732),(1418,232759931426677612220204130308),(1422,76473782561672415852331212),(1426,3136320334185749331972),(1427,4612140928723895689241),(1428,3579051187056251445256),(1431,1148557009710989502),(1433,495452590638030889),(1436,64987179224159199817810068),(1437,8302007728900203421856),(1439,67102983767833649421140112),(1440,123615801254320181587681288),(1444,279253966913740819),(1446,81919321194564),(1447,725162556892848148),(1450,1148557008100319422),(1453,3210048754887996923929),(1455,1148557007630377119),(1458,139102516584605),(1459,1148557009375502556),(1460,3837386691973973729321),(1461,9408812373322977894601),(1462,1139528917520589001),(1463,3837377677628564643848),(1464,3726625152843020312601),(1469,3837377677628094857224),(1470,72846340934460285912662212),(1471,2287648496959042609177),(1473,132506655056073),(1474,1572991),(1480,8892375604549595537584),(1484,1148550411634589886),(1493,33853465129440271045066768),(1494,9408924972660920287408),(1496,25390246441303524251942918),(1500,1148557007496159389),(1502,1842020078028251140),(1503,2080865),(1504,486445941273698372),(1509,2066283061726054572070),(1511,563007134804648013),(1512,8449622216635707965641),(1514,1139529467276435661),(1515,72846304040972138493558980),(1519,139101174407316),(1521,106115557138556),(1522,1139540463198052540),(1523,3984965149813551693844),(1527,1013430876867518665),(1529,8892344075504382976160),(1530,391858252256043033),(1532,8892344075504718635209),(1533,8892344075504718184593),(1535,1148555360108077278),(1536,1148536116774953113),(1537,1148550411231813822),(1539,3136216739298148761629),(1540,1139540462862344349),(1542,65289115463598185789964436),(1543,65289410679062857111486612),(1548,1031442526463664276),(1550,1085478024068374697),(1552,9335065929974743187604),(1553,9335178535360469369037),(1554,9335178535360469246045),(1556,2287643992259903561750),(1557,571987392802840601),(1559,8302034753246813757597),(1561,382851052867067929),(1562,1139543212782321861),(1564,77078245480486929828659406),(1565,4611938249146934468628),(1566,58336906516562834594365576),(1567,62871263855890825760325768),(1568,1148550411030487230),(1569,1139548160853319900),(1570,8302025743848468652185),(1571,8302034753247350628505),(1574,9408852908468268695711),(1581,5645383799923615981623),(1582,9076798003793396162710),(1583,127558718480580),(1584,72846340934460285912645768),(1585,118210252169366),(1586,13503584177088541343783),(1587,1139534415213011140),(1588,1148557009039925461),(1589,117110337872025),(1593,68009493773195773224362134),(1594,140200014766230),(1595,1139544858291314836),(1599,1071984270166835400),(1604,2109625644049131880372248789434372),(1606,1842018980395655174),(1607,2066274044080097009686),(1608,64382716314351885700243604),(1614,33249297426071185527193622),(1615,3837377684775725768740),(1616,1108003718182658207),(1617,140200484135007),(1618,2066220001434055901201),(1619,1148557008301646014),(1621,1148557009375518910),(1624,869298092913451057),(1625,8892344070555641061533),(1626,626470203840285489743847989396),(1628,7121298999746523029657),(1632,8892344074404737130656),(1636,1139543210634780829),(1639,1837521980522930254),(1642,382843355748802585),(1643,270245118056013844),(1644,257522661737708708588855566374),(1650,139101979844796),(1654,4058752127208774099017),(1658,391843405828882440),(1660,8892344075504718618825),(1665,139654889193569),(1680,3800452665381587591193),(1681,68009936535594184767340680),(1682,2080893),(1685,17047715937),(1686,117110941851801),(1687,139653010137184),(1688,138553498525792),(1689,901257829432703996034072281156),(1694,9408965512753745240223),(1696,68009493660596985775947921),(1711,3726494533608876089364),(1712,711654505246302225),(1713,8302025743298779947161),(1723,8117526769666905809044),(1724,68915449876284992362192921),(1730,2066174961589290147848),(1731,3136198723248492560392),(1733,8302025743848535761041),(1735,26296719373020322139938838),(1736,1376313),(1743,25994783138088232987705348),(1750,65289853441461269392728214),(1751,3726512549656854413353),(1752,2066283051828839088147),(1754,68010194889106355112902815),(1756,68725584339012),(1757,563005484866117705),(1760,3837377684775725506565),(1763,3837283095438514528281),(1764,143617668984422448746939432964),(1769,1139540463197888669),(1770,8892402629996791070865),(1773,468430992672546863),(1775,64987179224159200287596694),(1776,139104060506341),(1785,123616465476733266517180420),(1821,139104396026052),(1822,1148541615004565708),(1825,30527775274229687845625876),(1873,76472970373431441928667166),(1875,8302025743848535761049),(1887,140200014692416),(1888,1783494178157273166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1885780 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x363a00dc29119ad 0x1454753409581be 0x229403e805a8133 0x16c0fb8ea280b7) (w 0x1f405380f3055a 0x1c5c37c88851146 0x2ee436589b10652 0x26fc46c85671b22)) (q (w 0x1b2c37881470132 0x24475405b8ace 0x2963a288dc80fb 0x24126805b00fa) (w 0x38f462340498092 0x31a433385670a2a 0x1f612980f280b7 0x26c4194888511b6))) (q (q (w 0x4cc5dc86cb0ace 0x16c0d2859911b2 0x4ce2b389bf18d2 0x2520a4c0a511d5) (w 0x5220c3c20b07d6 0x93400480490266 0x22dc0f2811e8267 0x25ac0598097014e)) (q (w 0x64639b88ee823f 0x24099822191d6 0x8b655c889e8267 0x9065818adb1271) (w 0x4f2128c5151889 0x17411788d10a26 0x22dc17e80971246 0x244c5b2877117be)))) (q (q (q (w 0x364447f889b023e 0x6442b3825101ea 0x93400480490482 0x49c46d40498266) (w 0x221446b88d911d2 0x159c4df8251013a 0xd5a04ec5a1010e 0x77c23d89931366)) (q (w 0x168428a84790b9e 0x264c5e8892881eb 0x327404a866d07d6 0x2464310820b01be) (w 0x15449988f5111a 0x27407a88eb0e8a 0x1bc44d885a1010e 0x36442b380090d96))) (q (q (w 0x8840248133049a 0x16c0a340498012 0x1bc42b386cb0132 0x2ee403e88d880ab) (w 0x159c4df89b10652 0x15444280250d96 0x12412680090442 0x236403e802480ab)) (q (w 0x2ee44df8329110a 0x159c12886cb1362 0x93400480550442 0xd7400c40258092) (w 0x6606f8b5b1512 0x2600480250291 0x9628984a70b9d 0x1260d982f50419))))) (q (q (q (q (w 0x1b2c3798afb0439 0x2c00488e080ab 0x642bd84f48013 0x82c66c401981be) (w 0x1f61ae8ca280b7 0x26ba043c2b111b1 0x35da04ac67107e2 0x8e446f409d87b2)) (q (w 0x116022886481eb 0x26d208fc517181d 0x5b457187cf04ca 0x4ce1de8b10824f) (w 0x322209ec033078d 0x3920a4c3eb098a 0x19b4301872d0af6 0x5b62bd897c81cb))) (q (q (w 0x836473862b11bd 0x27e6af809f1b5d 0x8760fb862f193d 0x8be263850709f5) (w 0x13ea120c6830c19 0x80c6e4424d8d7e 0x94e07c82d684a3 0x13fc28085af0805)) (q (w 0x95e1a08c0684ab 0x96e0c781650281 0x10d421b87e70971 0x12c45e8814684bb) (w 0x13242ad86f304ba 0x13f41f2841284bf 0xdc4a68a11031e 0x310c44888711296)))) (q (q (q (w 0x10dc25c825d1276 0x2424586f3086a 0x173c2e981d503b2 0x1d144a7425d8ab6) (w 0x12c42e981db1256 0x9762ad85cf04ba 0x256212fc6cb04bd 0x8c62e42638e8a)) (q (w 0x99627e84170836 0x994133c2631259 0x173c00484b1028e 0x156c2e981db031e) (w 0x2a40d041478de6 0x22bc449893d05f2 0x13f436d84028343 0x21ca132c43718ba))) (q (q (w 0x51c132892d0342 0x76c0ea8009031e 0x97c12e819d039e 0x156c2e785d303b2) (w 0x51c50888e2828f 0x12c413141478012 0x13fc49688730342 0x1aec35f853b031e)) (q (w 0x2412f825d028e 0x73c0ed81d503b2 0x174c0ce85cf0de6 0x19a438941478ab6) (w 0x1afc29d8165031f 0x6863798435163a 0x1c440b28a1104c5 0x2c37981a10d92)))))) (q (q (q (q (q (w 0x173c25981ef0962 0x51c2ad85d30722 0x73e0a08a108343 0x174c0ef825d828e) (w 0x68413182658ab6 0x156c2e784b10016 0x98e06b81088343 0x222a134c00b11c5)) (q (w 0x502135c2f305be 0x6841348a110062 0xc62ad81470ba6 0xbb405a83371431) (w 0x2ffc5e089568343 0x1c343288c4312aa 0x1cec4ae426d8d9a 0xf0c0d0890b04da))) (q (q (w 0x24f445789550c56 0x12e46218265125a 0x10dc62381df03d2 0x174c2e786f3086a) (w 0x686018800b0ab6 0x1a7427d86110805 0x1c4438986bb0d46 0x10dc2658a1102ca)) (q (w 0x156c37985cf0ba6 0x174c0f7826902cb 0x12dc0d08031028e 0x22120efc55b0b9e) (w 0x79412e41a18342 0x2dba0f7c55b0ba6 0x255449e80370c56 0x77c0d081ef10e6)))) (q (q (q (w 0x122c3798c43096e 0xc4005855b0b9e 0x73c00582668343 0x68425c81ed03c6) (w 0x173c21a84370062 0xc60a3855b0ba6 0x9740f181650971 0x173c2e98435086e)) (q (w 0x244a541658ab6 0x30840b1853a8343 0x6842ad86f30992 0x5942ad85d3028e) (w 0x31461041478062 0x252c56e895282c7 0x14ec12d80090e6e 0x12cc12f894f0ba6))) (q (q (w 0x173c0a384b10062 0x596379855b0e22 0x97c0b284cb0341 0x156c2e781470966) (w 0x31740d041658062 0x14ec35d85d304b6 0x97c0b286f30d7e 0x156c2e781470966)) (q (w 0x594364818f0062 0x10d42e781470962 0x141c47140318ab6 0x51e01888e10012) (w 0x238a0b2c00911c5 0x51c00580310a1e 0x6861348146831f 0x73e52c8be7121d))))) (q (q (q (q (w 0x23741e1833719a9 0x1b341c188e711b2 0x228c2df8c630d92 0x1b7c07d888511be) (w 0x68428684cb147e 0x51c0188435086e 0x75c0304147831e 0x5041a98cb502e2)) (q (w 0x1b1c06481470d92 0x1bcc2ad89ef086a 0x143c26586df1422 0x3262cb80310a0e) (w 0x3240ed81e50281 0x16641bd40c99422 0x3260648164828f 0x58a0b8c3fb09f5))) (q (q (w 0x10e20b1c4c70a0e 0xd4c0f28ce508f2 0x141c63381630ace 0x1b20b1c8e311c2) (w 0x964115406d8b36 0x63e0fb803b14f6 0x6861eb86671621 0x24064808d02c5)) (q (w 0x7be1e18bc083bf 0xbcc11880270215 0x8ac14582208457 0x236451580af019a) (w 0xae41c886f90022 0x22141818a9303be 0x460ef800b11c6 0x5c2115c26903bd)))) (q (q (q (w 0x13620b8c59b0a1a 0x7dc3a9425994a6 0x234529825914b2 0x15bc46b888511ce) (w 0x440ef8d910a7a 0x225c059888884b3 0x2cc46c425b910e 0x6b412c808d049e)) (q (w 0x239c0088d9103be 0x135c328875e84bb 0x335412fc3290e26 0x23c447b88fb0786) (w 0x96c12e8265835a 0x6b40ef8d91049e 0x9760088259011a 0x99447380b3039d))) (q (q (w 0x6b40ef8d9104b6 0x19440088259011a 0x2340c2825d1ba6 0x32421c40b383be) (w 0x5ba0c2cdd30cce 0x141407d814500c2 0x166c2ea84a508ee 0x1c4433386c5030a)) (q (w 0x3241a98dd303ca 0x516364822b0dbe 0x35844308c8f10c5 0x33407d822d0212) (w 0x1c44362816f8a0a 0x317c0b741858dbe 0x18543268a19077a 0x11ec23b81850652))))))) (q (q (q (q (q (q (w 0x364403685d5094a 0x5141278a930dbe 0x4405986c9011a 0x1b6115859b03be) (w 0x43c4338a3511ed 0x7b40ce8d91110a 0x2340a2824f00da 0x1b60ef80110166)) (q (w 0x1c4c194813319a9 0x3240368885034a 0x23446c81df0166 0x22b40cf88c680db) (w 0x3ec084810b0076 0x28408740b3819a 0x15bc1278d9111ae 0x77c008808d00da))) (q (q (w 0x4ce1c188bc8143 0x284099819f1145 0x364446b80b305ae 0x15bc127822b0dbe) (w 0x77c008808d00da 0x3294432406d910a 0x23412788d70143 0x6740ef80111b22)) (q (w 0x2cea008c1e503da 0xd46c2408d8a1a 0x2a8c04684388167 0x143406480110267) (w 0x46442822b00da 0x2382036caa911c5 0x2403640c98ace 0x28ca008c011060a)))) (q (q (q (w 0x11dc201406d8dae 0x82c1b982ca828b 0x23a446d8291144a 0x33446c88ef11ae) (w 0x175c0a284fd0022 0x228a0b7c50f03d6 0xd4c0c2c0f3016a 0xf0c47341a58652)) (q (w 0x235c4328661159e 0x1c4c56284b911be 0x3bc2458479034a 0x23840f5850f1ac6) (w 0x882077c01111b6 0x167446c80ef000a 0x133c28781eb0ba6 0x384197898c800b))) (q (q (w 0x290c16280f30412 0x1d4c0fa81f703e2 0x22f414880b506e6 0x235c46d88a311de) (w 0x442eb8aa70b3a 0x14f46c8850f03d6 0x2b0c0b740ef8ade 0x10e423b847b00da)) (q (w 0x142ad856b0b92 0x5bc07788d882df 0x3260648005800a 0x12e2077c4ad0871) (w 0x3bc470821717aa 0x358c2e984790b2e 0x143c0f580050192 0x165c01840058352))))) (q (q (q (q (w 0x12ac2ce82208063 0x143c2b58d630ba6 0x143c018843903d6 0xa4416f82c48193) (w 0x5be35d824c81df 0x22f4477837301dd 0x13f406688db11b2 0x11ec27e806d01ee)) (q (w 0x3242cd85d708ee 0x7ac008800500d2 0x143c01881330a1e 0x76c07e400583d6) (w 0x4421c808d0a06 0x3262868031000a 0x22f45ef8c2b11b1 0x31c44288db11de))) (q (q (w 0x2db455181db03ca 0x143400280110192 0x2345a785028193 0x34e1a080d281df) (w 0x52a041c1ed0105 0x30c4f94133867e 0x329c477414b8da6 0x23ba0d2c35d06ce)) (q (w 0xe2c65381a98e76 0x16244be41ad91ba 0x1acc0c041cf8986 0x2b2c4714181843a) (w 0x7c62ae843883bf 0x239446e80c911d9 0x1c5c39c873b0e66 0x4e4124822483eb)))) (q (q (q (w 0x2446cf413983e6 0x56c16482c3003a 0x82c172816b1bb6 0x2461808aa8803b) (w 0x1b1a0b5c3071551 0x175a0f9c4c70d96 0x2aa446d42178a1e 0x4163408104843b)) (q (w 0x8720f8c56d03e1 0x84a10ec2d905c2 0x8b6471822b8012 0x1bc40f9424991ba) (w 0x9362ce806c83e7 0x2e1447782130372 0x10e2127c8dd0492 0x9662eb85d308a6))) (q (q (w 0x7a628781e90062 0x93c46e81050431 0x1bd4058410591d2 0x22f451389e88163) (w 0x329c472421991c6 0x8ae11588dc849f 0x23b412dc6d703e5 0x97639d874111de)) (q (w 0x185c3118a3111bd 0x238c12e88e084cb 0x7a459f426791ba 0x9344d0847f0a72) (w 0x75427e873b11de 0x143c0d680f70b3e 0x23741ac81b911ba 0x6b41aa8212835b)))))) (q (q (q (q (q (w 0x8ac46e88e3056e 0x29820f4c8d9110a 0xf940cc860906ba 0x238c45e82190b62) (w 0x329c3a688e48433 0x87410c81730716 0x236c3a088ed11c6 0x14e446e810504ce)) (q (w 0x1b5c37886c70976 0x228c3a088ed11c6 0x46439d88ef11ba 0x6b4043811d0226) (w 0x237447181050416 0x236405e809711b6 0x57c0ac84028227 0x23ac03d859d1592))) (q (q (w 0x1b5c3a3874511ca 0x13dc1c58b5480f7 0x6e207bc8e301ee 0x3dc03d41198a1e) (w 0x17f436b86f10d8e 0x237408288e30232 0xc3404383590352 0x2f446e811311ae)) (q (w 0xc34088407b91b2 0x185c311862511ae 0x3de3668212817b 0x236405e88dd00f6) (w 0x3dc0f4407b820a 0x236411588dd00f6 0x221446c8091110a 0xe3a03dc22b11c6)))) (q (q (q (w 0xfec27e85ad0b5e 0x15ac35f8c228123 0x23942ce8add0eae 0x23b42fe86f10e8e) (w 0x41446e87410352 0x94c07c85110122 0xe3a05ec8e30dbe 0x10e462e85a70b52)) (q (w 0x94c2888091017a 0x24647180f90dbe 0x2f62d385ad0871 0x100c362847f1321) (w 0x2f408c84fd133e 0x41446e85fd071e 0x3c71d864c81ef 0x31d44778aef0223))) (q (q (w 0x133c2fe83dd01ee 0x239c36f825301f2 0x41404888df02ba 0x238c0b588d704ce) (w 0x115c5b381a881ef 0x23b400781110c9a 0x57447380f70702 0x5ac46b809111be)) (q (w 0x237447181050bfa 0x23b2007c267099e 0x1d043a388ef049e 0x15ac2e940918e76) (w 0x23b4472850f03aa 0x3c207bc7410e8e 0x28e14880a3016e 0xe341c585b101ed))))) (q (q (q (q (w 0x1ec00788dd11c6 0x23aa007c8850456 0x18840e188df002a 0xb1a03dc5fd0c46) (w 0x1d440ff82110312 0x242078c7bb0f46 0x8ac46e88e3001e 0x12042438730801f)) (q (w 0x144420140f78dae 0x1b5c21c8c5d02a2 0x3dc0cd40f9817a 0xc40af843881ef) (w 0x239447586d70a1e 0x1d1c3a288ef11da 0x238c007873b0e82 0x3e44288dd0456))) (q (q (w 0x105446b80271879 0x124c00788850116 0x16bc07b8bbe8117 0xd74007888503a6) (w 0x3dc07c8bbe81ef 0x27b207bc8850bfa 0x44635984bf1bb6 0x152466787db0691)) (q (w 0x92c0888a4b09aa 0xa4407982ab062e 0x3c66481ca8223 0x44405a88a31076) (w 0x289c07b843b00f6 0xe4445e88e3110a 0x5a4065407b801e 0x1bc2018d41026e)))) (q (q (q (w 0x66c0cc84fd0902 0x1ba07bc50f0b3e 0x1be0ca81990b5e 0xd7407b807b11c9) (w 0x22f40e9829f0bfa 0x221451388e3001e 0x32e4442407b899e 0x188c20940f7801e)) (q (w 0x2a1447284930227 0x64c27e83e50806 0x17f40b4816701ee 0x133c0658ddf11be) (w 0x74c1878129004e 0x65a07bc00f110a 0x46627e8b3f0902 0x46408ec59f0d3d))) (q (q (w 0x3dc037838711de 0x3c45e81d311c6 0x32c4328885144e 0x72a037c29f099e) (w 0x239407bc2310516 0xc3c037850f0236 0x1be442800f11c6 0x2c943cf82010ea9)) (q (w 0xf141df83c303fe 0x3cc155808b0496 0x188c24981130c02 0x484287802711ca) (w 0xa44432806f181a 0x377c46f820f0422 0x74c47188d7061e 0x2214513800f117a)))))))) (q (q (q (q (q (q (q (w 0x1cc144804480df 0x84418780a300de 0x1ec0bc8a4311ae 0x11616f800f110a) (w 0x1be2fe82650385 0x10dc2408143032d 0x10e2039c4f90806 0x28c203dc5a90b5e)) (q (w 0x13f427f8073083a 0xd0447681c900f6 0x4a445180970552 0x3c0e98dad024a) (w 0x22e442850b098e 0x66a051c6431461 0x95420184f90902 0x23c33788eb0146))) (q (q (w 0x3ce26385fd07ca 0x1ec102845d0bf5 0x3cc27e85a90b5e 0xc3c46b817906ba) (w 0x74c14886cf0116 0x3004477850b098e 0x221400785fd00de 0x1cc08e84fc80f7)) (q (w 0xc3c6ef8dad04aa 0x1ec473805b11ae 0x23bc28584c703a6 0x3c2fe806f1802) (w 0x11447082df110a 0x22f444288e3144e 0x1ce61d88a2808b 0xc3c6068dad012e)))) (q (q (q (w 0x19203dc885001e 0x16c46b807b0a2a 0x2447688850522 0x534039407b80de) (w 0x32c40ad4073812e 0x48c46b802702f2 0x1cfc4728515181a 0x3c0e9829f06b6)) (q (w 0xa4426788ed00e6 0x2b9c46f408b910a 0x138404e8027077a 0x19428a85690246) (w 0x1ec47380730116 0xa44004806f11da 0x3c44288bd03a6 0x23ba03dc2df099e))) (q (q (w 0x19b42bd87230e5a 0x237c1f58a8909ea 0xd7410588d71922 0x23b416282c700e6) (w 0xb7c26782910012 0x74c022807b019a 0x185c0078885117a 0xc3c11388d68117)) (q (w 0xb7c148808b013b 0x2214022807b019a 0x274442408b801e 0x1254432409d801e) (w 0xfac144802711d6 0x45c1198237020e 0x1bc163820b11ae 0xb7c045809d001e))))) (q (q (q (q (w 0x114148807b019a 0x3ce312812a8117 0x3c00086170c46 0x11404588e10233) (w 0xfac08f88de808b 0x39403988d71512 0xb1c1ae88ed0416 0x215c00488ef013a)) (q (w 0x238c080801f01d6 0x5cc14882b9110a 0x7e16f88e100de 0xc3c0258d2300c9) (w 0x3064473805b11ae 0xb7c007888511be 0x7cc0ba406f80de 0x100c117408b8dae))) (q (q (w 0x142c0f5859d1556 0x22c47580650dae 0x23b444285fd001e 0x1bc20386d703e6) (w 0x1cc36b81f311da 0xa4436b81f311da 0x2384442801f05be 0x23b4002869e80df)) (q (w 0x23bc442800f0e66 0x11400fc01f00de 0x1b5c09d817480df 0x17f41ae837311de) (w 0x1bc08c88e3008a 0x774065407391d6 0x3341878b391bbe 0x1cc0bc82c511ae)))) (q (q (q (w 0xa4414f800f110a 0x46447184cf05be 0x2f4620407380de 0x239c477801501f2) (w 0x16c1ae8373019a 0x82c3128179058e 0x2214039823911ae 0x11414885fd001e)) (q (w 0x1bc08c88e305be 0x1a14201850480e7 0x1b5c395872d0d8a 0x332409788ec8117) (w 0x228c5928ccf0862 0x44405a80b7191a 0x167405e88e50876 0x39c0be81830116))) (q (q (w 0x188c2fe8391019a 0x23bc1ae82df11be 0x7740c2409d86e6 0xa2c12283b90652) (w 0xb1c10588d7061e 0x3c442835d013a 0x46447180450522 0x27616f807300de)) (q (w 0x2c9441f817f0cb9 0x7ec0fe80f10eb2 0x7bc64f84150882 0x239c01385db0786) (w 0x41c14586450462 0x384073820f061e 0x5e41628a4311ae 0x3c442868f013a)))))) (q (q (q (q (q (w 0x188c03780450522 0x11616f807311be 0x2214002874311c9 0x4644718175001e) (w 0x11602288eb00de 0x1be007861701e5 0x1a2421c85350e4d 0x159424f843880e7)) (q (w 0x2762e985d70ab2 0x10e405ac5651541 0x27604e85a10b32 0x23b405bc0071a49) (w 0xc1455488e30012 0x221446d800f0197 0x3960048aee81c3 0x221402280cb11b5))) (q (q (w 0x26242bc4045801e 0x114c0a28a0502de 0x7ac2ce85d70ba6 0x3c1858c6b0a1e) (w 0x23642038065110a 0x114c03940cb91da 0x2fcc04685d300e7 0x23940f5859d0bae)) (q (w 0x32c46f85111076 0x23b439988ef0dae 0x238408c88e30bfa 0x2214007830b18d6) (w 0xc2c029804511b2 0x3c442804511b2 0x2360298aee808b 0x8c203fc07f001d)))) (q (q (q (w 0x235c0258ddf074e 0xd741628179019a 0x12e148800f110a 0x68446b805b11cd) (w 0x2cbc09d80bd01ea 0x2447186d70096 0x1fc16f873f11da 0x1c46f85fd00de)) (q (w 0x3c442873911de 0x23ac14683b88097 0x21941ae867103ce 0x235c01c8179011e) (w 0x188c089802701ee 0x11402583e9091a 0x1fe0078885000e 0x32c073c11911c5))) (q (q (w 0x14c63588e10bfa 0x3c442807f11b2 0x234007404b8096 0x12e0258bbe80ff) (w 0x23c1f881f511c5 0x316c162408d8cea 0x23ac06688e7012a 0x45c07a8c730c8e)) (q (w 0xa4416f808d11ae 0x7ac022807f01c2 0x2214007804b11ca 0x175a037c06f11be) (w 0x167411e85d300e6 0x238408c88e30dae 0x146403788ef013a 0x11423185fd11be))))) (q (q (q (q (w 0x3c02588e503d6 0x281412c406f910a 0x87a039c50f0b3a 0x22f406683870b4a) (w 0x31ac46c801f00f6 0x1cc471811911c2 0x12c47281eb000e 0x188c1f48885001e)) (q (w 0x118c03784070806 0x2bba003c5fd008a 0x23bc07288e3000a 0x221402588e5000e) (w 0xfa446f4007801e 0x11433a808f011a 0x235c312830511b6 0x22140078007061e))) (q (q (w 0x23940d0883a803f 0x238c2888ac901f2 0x118c2fe83e507e2 0x33446f801f11de) (w 0xc2c46c8291058e 0xf3447382d90416 0xc1446d830f11ae 0x114442800f000e)) (q (w 0x3e407388e08097 0x19c447580150146 0x334473804b0c16 0x118c2fe82c7079a) (w 0x189410582d9008a 0x236c148830f11ae 0x1c18588d9060a 0x7c4778885001e)))) (q (q (q (w 0x198c354401591be 0x219407c828d095e 0x104c277803911c6 0x11a423986b311d6) (w 0x334473866d0ce2 0xb1c1e6860b0c12 0x7c477801507d2 0x236c10586250522)) (q (w 0xc2c18288d711b2 0x118c00382d9061e 0x3c44285fd008a 0x562ce8216800f) (w 0x2aa200fc00902e9 0x244764045860a 0x10dc21a80b08097 0x1ce12d816480df))) (q (q (w 0x236203dc0af0301 0x25c05780dd18ee 0x5c1fa407f8206 0x23636688d8802f) (w 0x237203fc0af00fe 0xb6417c82f300a6 0x23641858052811f 0x2ac04d8a38812b)) (q (w 0x357c09982090662 0x7dc0c78a7b1476 0x1382058c2910076 0x76c55340cb8ad2) (w 0x13ec07e814501c3 0x30c1ac40e789fe 0x21e46c8087056a 0xadc063825b0441))))))) (q (q (q (q (q (q (w 0x1d1446e8be3012a 0x1b3437c829f0d1e 0x174a061c00911c6 0x5d2075c5970ab2) (w 0x6ec65240c38186 0xd540e0822081e3 0x1a3c39e88ed0d9a 0x30e061874311ca)) (q (w 0x272079c5690295 0x204200409d8a26 0x15942ac84388103 0x22f41488b7e81eb) (w 0x221446d826b06ba 0x145498ca716be 0x23643a188e502ea 0x29400f88e30186))) (q (q (w 0x11fc1c2872c803f 0x167436b840301ce 0x17ec2b583dc814b 0xb5a061c6c90e26) (w 0x39e36f80fb0706 0x2a0200fc01f0321 0xec6c340f78966 0x4061488c2881f3)) (q (w 0x3e2088c6d309bd 0x30443240f985de 0x32e28a80ca8227 0x184a08bc4b71b15) (w 0x134a08cc6370046 0xb40a4411b938e 0xffc120411d8066 0x48601d810e823f)))) (q (q (q (w 0x94202bc56500ad 0x4cc04d80ab0662 0xb9c16389cf1476 0x97c175409b8522) (w 0x4962cb8c5c8247 0x2f5a094c309020d 0x2fc065412b87fa 0x95c35b8af6817f)) (q (w 0xec59440cb85e6 0x4ce01f81a2825f 0x38209bc1e30bb1 0x1a34353413b896e) (w 0x5162548b908287 0x1c208fc6db023d 0x264c4c54149890e 0x4d609a88c88297))) (q (q (w 0x1b634285ad00d9 0x134a08fc637023d 0x3752056c0ad164a 0x158403a414d851a) (w 0xb245a4820680eb 0x7c07188ea82a3 0x56669288ec81c7 0x23aa071c0e311d9)) (q (w 0x132c524415d803e 0x21941468c3e82bf 0x103c01380390916 0x235c03883c316f6) (w 0x18fc1f283ff11be 0x1a0456180d50c2e 0x1c474812d037a 0x7c4758717110a))))) (q (q (q (q (w 0xf0c52b88d68073 0x2b0c096863f07ca 0x1c5c2fe81bd0d02 0x10a0b3c01f11d6) (w 0x7bc52883e90cb2 0x191401388e716f6 0xc2409488ed0462 0x83c46b80690516)) (q (w 0x58435b829711b2 0x188c5bf81010592 0x7c475816711d2 0x235a021c0d705ce) (w 0x4040b088d9183a 0x59e06b801f11d6 0x237c0b4c0d511d2 0x22f41ae80390086))) (q (q (w 0x236c00f88eb070e 0x5a44754039870a 0x25c02c4043803e 0x1b4c18482b50006) (w 0x4040b088d911ae 0xe06b82e70722 0x42c09e819f02a1 0x235c058803b021a)) (q (w 0x2b0c315863f07ca 0x23a409681bd0d02 0x10c47688df0006 0x7c475871704b6) (w 0x2d6a021c0d705ce 0x1b54340861507ca 0x7c475800311d2 0x18f40de400385ce)))) (q (q (q (w 0x238a02cc01f11d6 0x138a001c0430006 0x228c05e81dd0ae6 0x334194834109fe) (w 0xb1451d88ed012e 0x131c12d850b139e 0x215c46b88e303ee 0x16414882df0c7e)) (q (w 0x4b446c86d5037a 0x22140038d2d11d2 0xd7438b88e10006 0xe1c45e801f11d6) (w 0x237a001c38511b6 0x23a4003862302ce 0x238c0008617037a 0xd7438b80030072))) (q (q (w 0xe1c45e801f11d6 0x8b2001c38511b6 0x52a01cc8dd04ba 0x173c0f8868507f6) (w 0x23ac258859d0a1a 0x190c6f04043803e 0x7c47580bd8cc2 0x10e461284d48203)) (q (w 0x23ac363815f0976 0x4b600588e3003e 0x12c42ce850d153d 0x1d1c35b88e509aa) (w 0x52e00f88eb19ae 0xcdc45180430371 0x4b436688d90296 0x1fc47186d700da)))))) (q (q (q (q (q (w 0xe04476800b0de2 0x7c475803911c2 0x48a01cc00f11ba 0x8341e184d90a7a) (w 0x1b3436488d911ce 0x238403f88df025a 0x238c36b825b00da 0x7c47586f10012)) (q (w 0x19e00f80668247 0x4b65708c65135d 0x237401c81230425 0x2b426c4039801e) (w 0x52e0de815c815b 0x5720a8ce3b02b9 0x41c0ae40a38146 0x962b28024820f))) (q (q (w 0x275a0afc2e3030d 0x7ac00a41618a26 0x51e37a8146802b 0x51207bc1d901ed) (w 0x143409541458c86 0x1562af80548257 0x2dea0b3c2e91c85 0xbd407841698c56)) (q (w 0x5ae171817a81e3 0x46a09cc61f0271 0x187c02d411b8786 0x2c617780b080b7) (w 0x472061cbe50185 0x294202411d8076 0x5ce0058aee814b 0x23b20bac1eb0479)))) (q (q (q (w 0x5cc02c417b8016 0x5fe37a81b682fb 0x30ba0b9c17311dd 0x4c45141818aba) (w 0x16640ae84b10302 0x4e3a088dd02e6 0xe042cc81751109 0x23b40b9815d0026)) (q (w 0x185c0a282470016 0x4e477815d0002 0x5740bd828b0701 0x5ec39988d70026) (w 0x4c31288e88027 0xe2009c17d0002 0x4c0e241458006 0x4e0058aef00b2))) (q (q (w 0x4399806711bd 0x16600588ed0026 0xb43ae803f1b61 0x892016cb410066) (w 0xd044d140339796 0xc6418b82c4807f 0x1b6c31c89d080cf 0x1aac2f8866a82e7)) (q (w 0x130401741758d52 0xbe26c84d5097e 0x5f62a1854f1755 0xb120c0c1a70885) (w 0x5b42ea418394ee 0x33e36780ce82db 0x13d20c2c1db1981 0x15fc304418781b2))))) (q (q (q (q (w 0x1adc25d86b3058e 0xa2c31f8bac8313 0x8606d8020831f 0xca0c8c0371b09) (w 0x288c6c840338406 0x141c075419385b2 0x26e0fb809a81d7 0x6560f285690ba5)) (q (w 0xb14033826100ed 0x15944f04067858e 0x65e17e88d880ef 0x17620ccc2fd1451) (w 0x1d4a0cdc5d70a62 0x4c47141a1815e 0x164470401391c2 0x51c6018438835b))) (q (q (w 0x440ac41b7870a 0x19ac11141b7836e 0x6dc0ae41bb8516 0x66e0cd8438836f) (w 0x3492092c1250871 0x165c5fc41bd8b3a 0x131c0b8843901ea 0x7b406e80a08383)) (q (w 0x286442819d03ca 0x364405081bd17e5 0x18f40ef40a191ae 0x1061818040838b) (w 0xf5427081110189 0x23842638cb30aca 0x11447680410142 0x1da020c50d0022)))) (q (q (q (w 0x7ac07f40458a26 0x144c2b280b5030a 0x20e146808280ef 0x31203bc0770025) (w 0x6140f585b7161a 0x942b280b5008a 0x1dc00985131966 0x6dc21984350082)) (q (w 0x10646f802582ba 0x34c2005c00b1075 0x2392022c0410e72 0x11455b80411a06) (w 0xbf402988d905fa 0x15bc09b404591b2 0xcc076809e80a7 0x235a019c1f70522))) (q (q (w 0xd3c46c407785c6 0x2dac2ce8c38813f 0x17a050c6bf0d7a 0x139202fc1e1051a) (w 0x1d205ac6bd0d8a 0x18621a81cd00c2 0x1ad4359804714c9 0x3cc46c4047815e)) (q (w 0x3b635e85fa80eb 0x312079c2b511b1 0x260c46c40c5853e 0x4de36988d88223) (w 0x23620c2c6d111b1 0xa7c18a41b78612 0x72e14f83108393 0x23620e6cbdf11b1))))))))) (q (q (q (q (q (q (q (q (w 0x34b446c400d801a 0xf601e88d883a7 0x2362034c06911b1 0xa7c0b1418b8316) (w 0x4a609488d882c7 0x23620eacd7911b1 0x2fcc0ae41998332 0x15740eb41d98b3a)) (q (w 0x14245b541dd8b32 0x167467c41e1898e 0x1d045b688ec83c7 0x572012c02511ba) (w 0x9601286df0382 0x2af20a7c14f11d1 0x78c05041c196da 0x58435d81c112ea))) (q (q (w 0x10e2050c4c70a1a 0x2840a7cbef029e 0x284095815c8143 0x562050c14f07aa) (w 0x53e0ae81e316da 0x5720b0c103000d 0x3f409241c199f2 0x14ea0b8c50d02e2)) (q (w 0x140c0a084390b2e 0x131c0b886c101fa 0x7020a0c14f004a 0x2820a0c1410b3e) (w 0x32cc5c240a182c2 0x50436b815d11de 0x12c40aa41618142 0x5040b0817102ba)))) (q (q (q (w 0x53c01284c70142 0x2861458222804b 0x5062eb83ab01e5 0x23bc012856715dd) (w 0x9601280f503c2 0x53e28684b101c1 0x55616186b516d1 0x945f28c3518cd)) (q (w 0x556105815482c3 0x8fc085809701e5 0x5be27e816f019a 0x167400a8453188d) (w 0xf0c3c2811a802b 0x5c617d88d68237 0x7066958d2f12c9 0x20ea0f0c4c90871))) (q (q (w 0x298c0d041e38012 0x11940b441a1815e 0x1c1c26c4169882a 0x98c01d891a83cf) (w 0x19a0f4c19f021e 0x273c1318cd7033e 0x19e14880d705ce 0x16740368a150871)) (q (w 0x143401884b111de 0x3220f7c16502ba 0x3260b281ef0e2e 0x5920f7c30f11ad) (w 0xf740a841f3800a 0x1be403388bc83eb 0xe5a033c0af0722 0x136446f83bd0786))))) (q (q (q (q (w 0x13c11a41fb8a7a 0x1a8c35283bb0396 0x7ec38985d517f6 0xca403381db0b3e) (w 0x32415c8985015e 0x7cc4708269110a 0x30841a980c480cf 0x8ec263850702c2)) (q (w 0x574033800911c6 0x59204ac09500cf 0x2384033811502c2 0x31c0da416182ba) (w 0x1a6033806883e7 0x234267856f03e5 0x58404a8067022a 0x7343598b4c812b))) (q (q (w 0x27ac47383c30bd2 0x57408a87130ca2 0x235c31a8067012a 0x32446f816100d2) (w 0x1a608d884880cf 0x185c31a812911ad 0x1c474409582ba 0x16740018b990193)) (q (w 0x23b4692815d0206 0x1cfc47188e5000a 0x18b400040059382 0x2382000c8e711c2) (w 0x164032411b83a6 0x46c002816182f6 0xb4401c838e800b 0xe441c780908237)))) (q (q (q (w 0x14dc363409182ca 0x1bc40a28b55194e 0x1b7c046809100da 0x16c0ea406d82ca) (w 0xb94275850d11ca 0x2bc5d8405b91ce 0x273c06880db088e 0x7dc049823f1576)) (q (w 0x674087409183aa 0x2db4470807f1546 0x14c06380f28127 0xae41898a8f009a) (w 0x23402d84b1004a 0x19c46e81a502f2 0x101c0ae809111ca 0x235c47388e909d6))) (q (q (w 0xf940aa404d910a 0x19c46e81a5009a 0x13ac474809111ca 0x18b44428077080e) (w 0x22f2026c8d711ce 0x28540ce859f04c6 0x23841f1807f1546 0x24447280250962)) (q (w 0x235c473804d00b6 0x221403b840709d6 0x2f40ae8b8311d2 0x166c21c404d82ba) (w 0x10c477405b8b2e 0x1de26c873301ba 0x16c03b853d17f1 0xef40ae80a311c2)))))) (q (q (q (q (q (w 0x624619407787ae 0x17d402d86bb030a 0x2361de864307ae 0x5c3e082970269) (w 0x2b846e08431003a 0x2f3c2ed8139079a 0x18946dc808d11ce 0x23a41058407077a)) (q (w 0x2384275815d038a 0x5e6c888d7004a 0x43c45e819d1b69 0xf44451809703d2) (w 0x141c2b28075026e 0xf841ef80b1098e 0x122c01d82b911ce 0x237c31a83bd1b8e))) (q (q (w 0x3f40708312803b 0xf6c02d84fd02de 0xae46c888d70a0e 0x1e4016408d8206) (w 0x36e421d84311756 0x56c04688e107ba 0xf9400e8acd11d2 0x371c208848b08ca)) (q (w 0x5c46f803b0c6a 0xef446b801f02ba 0x5da00bcd910b72 0x214089401d8bbe) (w 0xc4c04f83a91146 0x116c09b80f3036a 0x7447383df0162 0x5ac6e380970916)))) (q (q (q (w 0x18d408688e1033a 0x1440af803b00b2 0x36441de88d711be 0xb606f81030572) (w 0x1aa4046c48301e9 0xc4c1d481411982 0x67404b80f3036a 0xae46c8810d19ea)) (q (w 0x144c25880df0206 0x1ac04681168123 0xc4c043406b829a 0x24401a886500d6) (w 0x239c335809b0222 0x4c05183d50a26 0x40c15c88d702ba 0x238c01680df0df2))) (q (q (w 0x116403b866a8027 0x40c02688ed002e 0x13ac0ae81c50192 0x14342818124805b) (w 0x37040158a68806b 0x10ec04984c11a66 0x239c1f184d70bb6 0xe04476810100fe)) (q (w 0xef400f88d70c4a 0x9447088e90a1a 0x71406488dd05f2 0x50a015c4eb02ba) (w 0x84c2198a150b3a 0x143432480a111ba 0x941f184590962 0x1de275815d038a))))) (q (q (q (q (w 0x2aec046c04511b5 0x1dc46b802b005a 0x7144748407077a 0xae47384eb02ba) (w 0xb640b88419046d 0x3342bc8109140a 0xd42e7819d01ba 0x9436b81d90086)) (q (w 0x16c08184b10a1a 0xb627581c50192 0x5c417c810711b9 0xb4692403585b2) (w 0x4041eb864311da 0x57401288e10056 0x6740578a5a8057 0x238435f81850a0a))) (q (q (w 0xf6c54184030baa 0xd4219845708a2 0xb62ce86d70056 0x141c11780a50071) (w 0x167401683dd098e 0xb6081802b0dae 0xd60ae80e902b1 0xd40ae83210059)) (q (w 0x6bc34e80ce805b 0x1b6c566860f143e 0x3c064850f03d6 0xb60ae802d110a) (w 0x236c05380cd0331 0x17c400b8121021a 0x191446b803b1b22 0x18dc01588df0192)))) (q (q (q (w 0x45201ac15d005a 0x23b4061805502c6 0x219445181b1006a 0xac275806b032a) (w 0x18dc06481030be2 0x141c267815d005a 0x237201ac3db00b6 0xd601a805584ba)) (q (w 0x36e40be81330861 0x12fc5d5406b815a 0x23b403f81a309ae 0x19c46d406b80d6) (w 0x39c45e40118022 0x5f476088db0302 0x237400888ed002e 0x11941f780ad00d6))) (q (q (w 0xf7421d8dc70822 0x23a401d803511c2 0x17c446b8d910192 0xb430b86450c6e) (w 0x16e41de801f02ba 0x173a00bc02b11be 0xf7c2b28507037a 0xac00b81d107c2)) (q (w 0x23b40088054805b 0xac00b83e1005a 0x5c07288e2802f 0xb600b82488057) (w 0x18741f5866d1511 0x63c14588e90d52 0x238c0ae801301be 0x76c6264035802e))))))) (q (q (q (q (q (q (w 0x236c75f80ff00ab 0xe4404c8885006a 0x23b401588ef005a 0xf6c46f88e70012) (w 0x115c1ea845108b2 0x228a004c01711c6 0x13c102803f03ba 0x8d416c82910d0a)) (q (w 0x191408381290d56 0xa2c004840707be 0x3fc75f88db0026 0x23b400b839100aa) (w 0x57404c88850022 0x237c05181ba8057 0x3afc46d80130056 0x15404c80ff110a))) (q (q (w 0xe44004801702ba 0x5d2015c01111da 0x300c34285d7074e 0xac26d80f50b42) (w 0xae008815d0012 0x13c14586450469 0x32446d81030026 0x10e41ef817f028e)) (q (w 0xac25184b1096e 0x23b40ae8009002e 0x4457740098022 0x2372004c00911de) (w 0xe2009c0090e6a 0x4c02540098012 0x5c471800911de 0x2600b88e3035a)))) (q (q (q (w 0x2384004800b11c9 0x2e41948cd48017 0x237447788ed19ca 0x3243a387390e7e) (w 0xf8c22b800b038a 0xef40ae88e107c2 0x2efa005c00911ca 0x238c005801384b6)) (q (w 0x2e476800911ca 0x185c10681df0385 0x2adc37b86c6802f 0x236c09b80870dbe) (w 0x131c16c82e705e6 0x239439f800a8057 0x78c472400b8012 0x192005c00b0012))) (q (q (w 0x302446e402d8012 0x4bc09088a3037e 0x235c22b817100fe 0x19840fa80c911be) (w 0x23b407181010262 0x2c00488e502ba 0x24472873f11c2 0x23b400981648017)) (q (w 0x24472800b005a 0x63404b81208013 0x133c01d8049038e 0x239400681bf0d96) (w 0x13ac46e82f518ce 0x2e0048151001e 0x72436f8ca10235 0x2c46f804d11b6))))) (q (q (q (q (w 0x13ac63388e5001a 0x237400782f50206 0x594004815111ae 0x3609181a88017) (w 0x1b2009c00f11ba 0x228c2b5816701ee 0x3bc02980310872 0x240a888e70a1a)) (q (w 0x3c443284b505ea 0x6e40ae88dd001e 0x238c009804d11b6 0x2c470817b00fe) (w 0x40c46e88ed11ae 0x24c21c400b801e 0xc420f802707f6 0x239428684b118c2))) (q (q (w 0x574324808f0e8e 0x2374005800d0012 0x23b40b2800f11da 0x2c008869e8017) (w 0x296c75f400d91da 0xe44047826311b6 0x4447281ab00fe 0x464718b5f117a)) (q (w 0x57406480031955 0x4c0bd80108027 0x23b4005800d11de 0x2c03988e08017) (w 0x2e476800d11de 0x20a006c64911ad 0x12bc02f4011896e 0x5628780148027)))) (q (q (q (w 0x5a2016c61b0259 0xa2c46b40318c56 0xe632288d6806b 0x235a024c63f11ad) (w 0x6dc46b404b8606 0x13e11988d6809b 0x722028c21b00a1 0x86c0e540538436)) (q (w 0x19e39f800a80bf 0x2a035c7410015 0x6142fc406d8e66 0x1de002838080e7) (w 0xbcc173808d11b9 0x124027407f85f2 0x1c08280c903de 0x1ac46e40078206))) (q (q (w 0x2392002c005009f 0xd4003408380ce 0x3492003c103001e 0x1c0ae4087870a) (w 0x2c0f58064811b 0x2aac0758438811f 0x574471850b002a 0x2c692800b00ca)) (q (w 0x28c46f4015811e 0x23e316863511ce 0x5600580150701 0x1b3c2fc86370191) (w 0x246081800902ba 0x23c1788033016d 0x2444738015011a 0x2405f88a3009e)))))) (q (q (q (q (q (w 0x1dc00580650016 0xe403940158016 0x198c34e819a8067 0x47c0f585f718fe) (w 0x32400781730c6e 0x239402c88e30a1e 0x240ae88e700ce 0x3e00a88e10206)) (q (w 0x4ac46f83c300d1 0x240ae800b0192 0x18b417888e10206 0x4471800503ee) (w 0x19400a800f0bbe 0x60ae80070016 0x3343998ebf11dd 0x1cfc472804101f2))) (q (q (w 0x221446e800b11b6 0x295445e40058002 0x5e402f89bd06ba 0x1415c82910416) (w 0xca4000888505de 0xd04451833911ba 0x3ec51540078016 0x1b7c1c880530236)) (q (w 0x335c14888db000a 0x444280af000e 0x1e00e800a800b 0x237c09580d50381) (w 0x1be4004815d00f6 0x221400288e90016 0x1c473400f8002 0x1caa002c005001e)))) (q (q (q (w 0x2394477805b0006 0x1d0439f873311ba 0x17dc35e86630016 0x57401c80230bf2) (w 0x5a002c0050012 0x79c66a400789d6 0xbcc05781a10bce 0x237c0218d24801f)) (q (w 0x228c39f83c311ca 0x11c00780cb0bd2 0x221400582f3000e 0x1600288e70002) (w 0x1e0ae80490295 0x2ffc0ca80c50169 0x2403688ef0b3a 0x1447085070002))) (q (q (w 0x19c472806b11ba 0x294117400f82ba 0x9426386d70b3a 0x23740078d250a0e) (w 0x238403388e500d6 0x160058001000a 0x69c45e8d3d1a49 0x1aec35e82f3021e)) (q (w 0x25c0f0803709be 0x15c23c88df10ca 0x794659811709c2 0x444280090ad2) (w 0x22f2007c15d0016 0x1ccc47785a500ba 0x2214053800511c6 0x228c179800b0002))))) (q (q (q (q (w 0x3e0008885001e 0x1ccc477837b0485 0x228c05a80a70682 0x2c0078195018a) (w 0x13c00088850012 0xd402583b8801f 0xab446d81f70706 0x4442815d0036)) (q (w 0xe0c16e88da802b 0x238c000888506ba 0x7e401a4017800a 0x5419483b704de) (w 0x2214179815d0c56 0x23ba00ac0170002 0x1a8c00bc73300aa 0x239c36785f90bf6))) (q (q (w 0x5740058009002a 0x237c03588dd03b6 0x19aa00dc00f0a26 0x52435586a90072) (w 0x4c01a84b70022 0x69c013803b10ca 0x224084810b1146 0x237400d88bd01b2)) (q (w 0x2c37c815d00d6 0x144c46f800511c6 0x4442800f05e6 0xf9c1e08b148027) (w 0x15ec27881870d66 0x55c0c8886503ae 0xbcc005815d01b2 0x144718001110a)))) (q (q (q (w 0x54c692401b8c56 0x2a00ec15d0016 0x128c10a4017802e 0x22f400e8061002e) (w 0x2ac46f88e70036 0x29c451815d012e 0x144c00088850026 0x5b44744017801e)) (q (w 0x17e42fd81190d46 0x5c36784e70976 0x240ae81e50102 0x144c46f800511c6) (w 0x29c4518097001e 0xe0400088850026 0x194407640138016 0x541bd870911ce))) (q (q (w 0xfc45e88db0d62 0x2374477808901a6 0x29c1a087410e66 0x172c2b485c71146) (w 0x237c17980130a7a 0x2214004800f0a26 0x14471800b0002 0x584471400f8106)) (q (w 0x3c47080050027 0xe1c5cc808a800b 0x1ac46e814f1a4a 0x33406b88bd0b3e) (w 0x4442815d021a 0x65c55a400f8016 0x1ccc477874111ba 0x236c36f80050016)))))))) (q (q (q (q (q (w 0x374084400f801e 0x23840f288bd01ae 0x945f9814f11b6 0x22140ae88df008a) (w 0x1d0446e80050002 0x2c39988ef0b3a 0x7b400183b8802b 0xdc026803510ca)) (q (w 0x237447780150076 0x2c00787410e66 0x14000888502ba 0x137c29a802a801f) (w 0x4dc26385070d8e 0x1b7c00586f90012 0x444282e711b6 0x154c26c4015800a))) (q (q (w 0x2c0f288a30152 0x23841e182f911ba 0xcc473807f002a 0x4442800f05f6) (w 0x560ae8009000a 0x237400a80870325 0x3c17382f911b6 0x4442815d0016)) (q (w 0xed40018d24801f 0x2c9c0c540158016 0x5404f80c71146 0x67400088850016) (w 0x5600284cf001e 0x2e6408580cd0115 0x228c47780a90b3a 0x2c04f83a50e66)))) (q (q (q (w 0x13401d840702ba 0xb640028001110a 0x117c0314017802a 0x12dc1468085027e) (w 0x6c445e88650b3e 0x67444288a3033e 0x134028815d001e 0x540028001080e)) (q (w 0x7c4231802e8037 0x25c61780210a7a 0x17e42fd81b50d46 0x824056401d830a) (w 0x30bc03c853d0452 0x2dc4018848b1756 0x16e41e18bcf1b76 0x7447340218076))) (q (q (w 0x240ae801f0042 0x3c0058001110a 0x2540cb88db009a 0x5c00a82d9000a) (w 0x5600581bd0036 0x5446f81d91a49 0xe04007819d0016 0x4ec43240158016)) (q (w 0x67c0d888dd117a 0x141c03a88a30366 0x574007801511c2 0x1940028001110a) (w 0x4e009800f8016 0x23a4003c06d000d 0x4c470808f0c36 0x130c3e18126802b))))) (q (q (q (q (w 0x60c5fa84f50e46 0x176c67683eb01be 0x130c6f9884c802f 0x13141f58127005a) (w 0x42c06080ba8037 0x1f442188781177a 0x6c39c81cf1756 0x5c08e841312a2)) (q (w 0xfac26283c1027a 0x176c0098005003e 0x221400a800711d2 0x3c471800b0002) (w 0x6e0228380802f 0xf94032851316f9 0x3400988e10012 0x2c00b815d11be))) (q (q (w 0x23a403688ef0032 0x44428015000e 0x236a003c00f11c6 0x2c00b80070036) (w 0x1b640144007800a 0x23744778197001b 0x2c46d87410e66 0x5600780050002)) (q (w 0x7b4008809d00a1 0x22f403880b310ca 0x3d421c84ab00aa 0x57403780031806) (w 0x238409b8001110a 0x1d0446e80050026 0x1ccc477873f11ca 0x239c00380038016)))) (q (q (q (w 0x3c471801501be 0xb22008c001110a 0x82c5998d2100fa 0x23bc00886d511d2) (w 0x239c003800b0e66 0x3c471801501be 0x23ba003c001110a 0x236c46e8733001a)) (q (w 0x1c16c82e705f2 0x3c00088850016 0x1b6401e8002800f 0x1ccc46e88ef032e) (w 0xcc17d800b0e82 0x5740048005000e 0x3c4718001110a 0x57c24288e88007))) (q (w 0xcc46f800311b6 0x238409b80070146 0x1400788e30026 0x5740048001110a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h58 h59 h60 h64 h81 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1885780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3663,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z908 u17 17),(R (R Z1813 u67 67) u97 97),Z2610⟩,⟨⟨(R Z379 u136 136),Z3918,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1199,(R u101 Z1997 101),Z2837⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4032,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1423,Z2220,Z3168⟩,⟨Z742,Z1579,Z2387,Z3417⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3750,(R u1 Z102 1),(R u1 Z102 1)⟩,Z995,Z1866,(R u60 Z2652 60)⟩,⟨⟨Z466,Z3940,Z466,Z466⟩,Z1294,Z2043,Z2892⟩,⟨⟨Z612,Z4058,Z612,Z612⟩,(R u21 Z1462 21),(R u37 Z2278 37),Z3227⟩,⟨Z779,(R u64 Z1626 64),Z2416,Z3489⟩⟩,⟨⟨⟨Z164,Z3817,Z164,Z164⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1908 37),Z2683⟩,⟨⟨Z501,Z3964,Z501,Z501⟩,Z1358,(R u57 Z2074 57),(R u121 Z2935 121)⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u93 93),Z4106,(R (R (R Z665 u69 69) u73 73) u93 93),(R (R (R Z665 u69 69) u73 73) u93 93)⟩,Z1519,Z2333,(R u64 (R u60 Z3277 60) 64)⟩,⟨Z798,Z1724,(R u64 Z2445 64),Z3525⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z3896,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,(R u21 Z1140 21),(R u101 Z1941 101),Z2790⟩,⟨⟨Z524,(R u81 Z3996 81),Z524,Z524⟩,(R u60 Z1401 60),Z2165,Z3105⟩,⟨⟨(R Z695 u142 142),Z4134,(R Z695 u142 142),(R Z695 u142 142)⟩,Z1556,Z2362,Z3351⟩,⟨Z817,(R (R Z1762 u66 66) u97 97),Z2547,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3670,(R u1 Z37 1),(R u1 Z37 1)⟩,Z944,Z1819,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u1 Z411 1),Z3923,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1225,Z2009,(R (R Z2855 u87 87) u117 117)⟩,⟨⟨(R (R Z588 u44 44) u140 140),Z4038,(R (R Z588 u44 44) u140 140),(R (R Z588 u44 44) u140 140)⟩,Z1431,Z2251,(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z746 u143 143),Z1598,Z2394,Z3425⟩⟩,⟨⟨⟨Z147,Z3755,Z147,Z147⟩,(R Z1014 u148 148),Z1870,Z2660⟩,⟨⟨Z472,Z3945,Z472,Z472⟩,(R (R Z1311 u58 58) u154 154),Z2049,(R Z2909 u128 128)⟩,⟨⟨Z616,Z4067,Z616,Z616⟩,Z1500,(R u37 Z2290 37),(R Z3259 u128 128)⟩,⟨Z783,Z1643,Z2421,Z3496⟩⟩,⟨⟨⟨Z186,Z3822,Z186,Z186⟩,(R u21 Z1080 21),(R u37 Z1912 37),Z2692⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3970,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R (R Z1366 u59 59) u155 155),(R u121 Z2096 121),(R u121 Z2977 121)⟩,⟨⟨Z677,Z4113,Z677,Z677⟩,Z1524,Z2341,(R u64 Z3288 64)⟩,⟨Z803,Z1729,Z2463,Z3548⟩⟩,⟨⟨⟨(R Z323 u5 5),Z3901,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1144 21),(R u37 Z1961 37),(R (R Z2802 u86 86) u117 117)⟩,⟨⟨Z530,(R u81 Z4004 81),Z530,Z530⟩,Z1405,Z2169,(R u57 Z3117 57)⟩,⟨⟨Z704,Z4141,Z704,Z704⟩,Z1561,Z2368,Z3372⟩,⟨Z821,Z1771,(R (R Z2562 u58 58) u178 178),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3694,(R u1 Z43 1),(R u1 Z43 1)⟩,Z956,(R (R Z1842 u44 44) u164 164),(R (R Z2643 u83 83) u113 113)⟩,⟨⟨(R u1 Z420 1),Z3929,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1239 57),Z2022,(R u64 Z2868 64)⟩,⟨⟨Z592,Z4043,Z592,Z592⟩,(R Z1444 u124 124),Z2258,(R Z3207 u128 128)⟩,⟨Z758,Z1606,Z2401,Z3445⟩⟩,⟨⟨⟨Z155,Z3767,Z155,Z155⟩,(R (R Z1036 u82 82) u83 83),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u60 Z2664 60)⟩,⟨⟨Z476,Z3952,Z476,Z476⟩,(R (R Z1336 u82 82) u89 89),Z2054,(R u57 Z2925 57)⟩,⟨⟨Z621,Z4071,Z621,Z621⟩,Z1507,(R u101 Z2304 101),Z3263⟩,⟨Z788,Z1653,Z2427,Z3503⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3865,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u21 Z1084 21),(R u101 Z1932 101),Z2753⟩,⟨⟨Z515,Z3977,Z515,Z515⟩,(R (R Z1389 u83 83) u89 89),Z2135,(R u121 Z2981 121)⟩,⟨⟨Z684,Z4122,Z684,Z684⟩,Z1539,Z2347,Z3321⟩,⟨Z808,(R Z1734 u33 33),Z2483,Z3560⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u87 87),Z3907,(R (R (R Z352 u67 67) u69 69) u87 87),(R (R (R Z352 u67 67) u69 69) u87 87)⟩,Z1187,(R u37 Z1971 37),Z2812⟩,⟨⟨Z534,Z4017,Z534,Z534⟩,(R u60 Z1409 60),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3132 121)⟩,⟨⟨Z723,Z4150,Z723,Z723⟩,Z1571,Z2372,Z3382⟩,⟨Z894,Z1782,Z2579,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3745,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z962 u17 17),Z1848,Z2648⟩,⟨⟨Z460,Z3933,Z460,Z460⟩,(R u57 Z1251 57),Z2033,(R Z2882 u184 184)⟩,⟨⟨Z603,Z4050,Z603,Z603⟩,(R u21 Z1452 21),Z2267,(R u64 Z3214 64)⟩,⟨Z773,(R u64 Z1616 64),Z2411,Z3470⟩⟩,⟨⟨⟨Z160,Z3810,Z160,Z160⟩,(R Z1040 u83 83),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2676⟩,⟨⟨Z480,Z3959,Z480,Z480⟩,Z1341,Z2060,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z642 u5 5),Z4078,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1513,(R u101 Z2320 101),(R u64 (R u60 Z3270 60) 64)⟩,⟨Z792,(R Z1657 u128 128),Z2435,Z3519⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3871,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1130 21),(R u101 Z1937 101),Z2771⟩,⟨⟨Z519,(R u81 Z3984 81),Z519,Z519⟩,Z1394,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3038 121)⟩,⟨⟨Z690,Z4129,Z690,Z690⟩,(R (R Z1550 u86 86) u93 93),Z2356,Z3325⟩,⟨Z812,Z1752,(R Z2487 u128 128),Z3603⟩⟩,⟨⟨⟨Z373,Z3911,Z373,Z373⟩,Z1193,(R u101 Z1986 101),(R Z2827 u53 53)⟩,⟨⟨Z548,Z4025,Z548,Z548⟩,(R u60 Z1413 60),Z2213,Z3158⟩,⟨⟨Z734,Z4164,Z734,Z734⟩,Z1575,Z2380,Z3390⟩,⟨Z899,(R Z1791 u33 33),(R (R Z2591 u82 82) u113 113),Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R u1 Z5 1),(R u1 Z5 1)⟩,Z941,(R (R Z1814 u67 67) u97 97),Z2613⟩,⟨⟨Z404,Z3919,Z404,Z404⟩,Z1200,(R u101 Z1998 101),Z2838⟩,⟨⟨Z565,Z4033,Z565,Z565⟩,Z1425,Z2221,(R u64 Z3172 64)⟩,⟨Z743,Z1585,Z2388,Z3418⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3752,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1001,Z1867,(R u60 Z2655 60)⟩,⟨⟨Z469,(R u81 Z3942 81),Z469,Z469⟩,Z1296,Z2045,Z2897⟩,⟨⟨Z613,Z4061,Z613,Z613⟩,(R u21 Z1464 21),(R u37 Z2284 37),Z3231⟩,⟨Z780,(R Z1627 u160 160),Z2417,Z3491⟩⟩,⟨⟨⟨Z165,Z3818,Z165,Z165⟩,(R u21 Z1077 21),(R u37 Z1909 37),Z2685⟩,⟨⟨Z504,Z3965,Z504,Z504⟩,(R (R Z1363 u59 59) u155 155),(R u57 Z2076 57),(R u121 Z2937 121)⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u93 93),Z4107,(R (R (R Z669 u69 69) u73 73) u93 93),(R (R (R Z669 u69 69) u73 73) u93 93)⟩,Z1520,Z2335,(R u64 (R u60 Z3281 60) 64)⟩,⟨Z800,Z1726,(R u64 Z2451 64),Z3545⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3897,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,(R u21 Z1141 21),Z1958,Z2791⟩,⟨⟨Z525,(R u81 Z3998 81),Z525,Z525⟩,Z1402,Z2166,(R u57 Z3106 57)⟩,⟨⟨Z698,Z4137,Z698,Z698⟩,Z1558,Z2365,Z3352⟩,⟨Z818,(R (R Z1763 u66 66) u97 97),Z2548,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3689,(R u1 Z39 1),(R u1 Z39 1)⟩,Z945,Z1822,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u1 Z414 1),Z3924,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1226,Z2011,(R (R Z2856 u87 87) u117 117)⟩,⟨⟨(R (R Z589 u44 44) u140 140),Z4040,(R (R Z589 u44 44) u140 140),(R (R Z589 u44 44) u140 140)⟩,Z1432,Z2253,Z3204⟩,⟨(R Z748 u143 143),(R (R Z1600 u87 87) u93 93),Z2395,Z3427⟩⟩,⟨⟨⟨Z149,Z3756,Z149,Z149⟩,(R Z1015 u148 148),(R u37 Z1873 37),(R u60 Z2661 60)⟩,⟨⟨Z473,Z3946,Z473,Z473⟩,(R (R Z1312 u58 58) u154 154),Z2051,(R Z2910 u128 128)⟩,⟨⟨Z617,Z4068,Z617,Z617⟩,Z1501,(R u37 Z2291 37),(R Z3260 u128 128)⟩,⟨Z784,Z1644,Z2424,Z3498⟩⟩,⟨⟨⟨Z187,Z3823,Z187,Z187⟩,(R u21 Z1081 21),(R u37 Z1913 37),(R Z2695 u124 124)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3972,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R (R Z1367 u59 59) u155 155),(R u121 Z2102 121),(R u121 Z2978 121)⟩,⟨⟨Z678,Z4114,Z678,Z678⟩,Z1525,Z2342,Z3317⟩,⟨Z804,Z1730,Z2474,Z3551⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3902,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1145 21),(R u37 Z1962 37),(R (R Z2804 u86 86) u117 117)⟩,⟨⟨Z531,(R u81 Z4010 81),Z531,Z531⟩,Z1406,Z2170,(R u57 Z3118 57)⟩,⟨⟨Z718,Z4144,Z718,Z718⟩,Z1565,Z2369,Z3373⟩,⟨Z822,Z1773,(R (R Z2563 u58 58) u178 178),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3696,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z957 u17 17),(R (R Z1843 u44 44) u164 164),(R (R Z2644 u83 83) u113 113)⟩,⟨⟨(R u1 Z421 1),Z3930,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1242 57),Z2029,(R u64 Z2874 64)⟩,⟨⟨Z594,Z4046,Z594,Z594⟩,(R Z1445 u124 124),Z2260,(R Z3208 u128 128)⟩,⟨Z766,Z1609,Z2406,Z3446⟩⟩,⟨⟨⟨Z156,Z3769,Z156,Z156⟩,(R (R Z1037 u82 82) u83 83),(R u101 Z1889 101),(R u60 Z2665 60)⟩,⟨⟨Z477,Z3953,Z477,Z477⟩,(R Z1337 u89 89),Z2055,(R u57 Z2926 57)⟩,⟨⟨Z622,Z4072,Z622,Z622⟩,Z1510,(R u101 Z2307 101),(R u64 (R u60 Z3265 60) 64)⟩,⟨Z789,(R Z1654 u128 128),Z2428,Z3505⟩⟩,⟨⟨⟨Z247,Z3866,Z247,Z247⟩,(R u21 Z1085 21),(R u101 Z1933 101),Z2764⟩,⟨⟨Z516,Z3979,Z516,Z516⟩,(R Z1390 u89 89),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨⟨Z687,Z4123,Z687,Z687⟩,Z1542,Z2348,Z3322⟩,⟨Z809,(R Z1735 u33 33),(R Z2484 u128 128),Z3598⟩⟩,⟨⟨⟨Z353,Z3908,Z353,Z353⟩,Z1188,(R u37 Z1972 37),Z2813⟩,⟨⟨Z538,Z4018,Z538,Z538⟩,(R u60 Z1410 60),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨⟨Z724,Z4152,Z724,Z724⟩,Z1572,Z2373,Z3384⟩,⟨Z896,Z1785,(R Z2588 u113 113),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3746,(R u1 Z91 1),(R u1 Z91 1)⟩,Z989,Z1850,(R u60 Z2649 60)⟩,⟨⟨Z462,Z3936,Z462,Z462⟩,(R u57 Z1254 57),Z2034,Z2886⟩,⟨⟨Z606,Z4053,Z606,Z606⟩,(R u21 Z1456 21),(R Z2270 u124 124),(R u64 Z3215 64)⟩,⟨Z775,Z1620,Z2413,Z3471⟩⟩,⟨⟨⟨Z161,Z3811,Z161,Z161⟩,(R u21 Z1044 21),Z1905,Z2677⟩,⟨⟨Z484,Z3960,Z484,Z484⟩,Z1352,Z2064,(R u121 Z2930 121)⟩,⟨⟨(R Z643 u5 5),Z4103,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1514,Z2325,(R u64 (R u60 Z3271 60) 64)⟩,⟨Z794,(R Z1658 u128 128),(R u64 Z2438 64),Z3521⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3872,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1131 21),(R u101 Z1938 101),(R Z2776 u53 53)⟩,⟨⟨Z520,(R u81 Z3986 81),Z520,Z520⟩,Z1396,Z2154,(R u121 Z3039 121)⟩,⟨⟨Z691,Z4131,Z691,Z691⟩,(R (R Z1551 u86 86) u93 93),Z2358,Z3326⟩,⟨Z813,Z1755,(R u57 Z2490 57),Z3604⟩⟩,⟨⟨⟨(R Z375 u136 136),Z3914,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1194,(R u101 Z1987 101),(R Z2829 u53 53)⟩,⟨⟨Z557,Z4026,Z557,Z557⟩,(R u60 Z1414 60),Z2217,(R u64 Z3161 64)⟩,⟨⟨Z735,Z4167,Z735,Z735⟩,Z1576,Z2382,Z3412⟩,⟨Z901,Z1796,(R (R Z2592 u82 82) u113 113),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R u1 Z9 1),(R u1 Z9 1)⟩,Z942,(R (R Z1815 u67 67) u97 97),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z405,(R u81 Z3921 81),Z405,Z405⟩,Z1201,(R u101 Z1999 101),Z2840⟩,⟨⟨Z566,Z4034,Z566,Z566⟩,Z1426,Z2222,(R u64 Z3174 64)⟩,⟨Z744,Z1586,Z2389,Z3422⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3753,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1011 u148 148),Z1868,(R u60 Z2656 60)⟩,⟨⟨Z470,Z3943,Z470,Z470⟩,Z1305,Z2046,Z2901⟩,⟨⟨Z614,Z4063,Z614,Z614⟩,(R u21 Z1467 21),(R u37 Z2285 37),(R (R Z3237 u59 59) u191 191)⟩,⟨Z781,Z1633,Z2418,Z3493⟩⟩,⟨⟨⟨Z184,Z3820,Z184,Z184⟩,(R u21 Z1078 21),(R u37 Z1910 37),Z2686⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3966,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R (R Z1364 u59 59) u155 155),(R u57 Z2080 57),(R u121 Z2940 121)⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u93 93),Z4110,(R (R (R Z670 u69 69) u73 73) u93 93),(R (R (R Z670 u69 69) u73 73) u93 93)⟩,Z1521,Z2336,(R u64 (R u60 Z3282 60) 64)⟩,⟨Z801,Z1727,(R (R Z2457 u44 44) u176 176),Z3546⟩⟩,⟨⟨⟨Z308,(R u81 Z3899 81),Z308,Z308⟩,(R u21 Z1142 21),(R u37 Z1959 37),Z2793⟩,⟨⟨Z528,(R u81 Z4000 81),Z528,Z528⟩,(R u60 Z1403 60),Z2167,(R u57 Z3111 57)⟩,⟨⟨Z700,Z4139,Z700,Z700⟩,Z1559,Z2366,Z3353⟩,⟨Z819,Z1765,Z2551,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3690,(R u1 Z40 1),(R u1 Z40 1)⟩,Z946,Z1825,(R Z2641 u113 113)⟩,⟨⟨(R u1 Z415 1),Z3925,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1228,Z2016,(R (R Z2858 u87 87) u117 117)⟩,⟨⟨(R (R Z590 u44 44) u140 140),Z4041,(R (R Z590 u44 44) u140 140),(R (R Z590 u44 44) u140 140)⟩,Z1434,Z2254,(R Z3205 u128 128)⟩,⟨(R Z749 u143 143),(R (R Z1601 u87 87) u93 93),Z2399,Z3428⟩⟩,⟨⟨⟨Z150,Z3757,Z150,Z150⟩,Z1032,(R u37 Z1875 37),(R u60 Z2662 60)⟩,⟨⟨Z474,Z3949,Z474,Z474⟩,(R (R Z1314 u58 58) u154 154),Z2052,(R Z2911 u128 128)⟩,⟨⟨Z618,Z4069,Z618,Z618⟩,Z1503,(R u37 Z2296 37),(R Z3261 u128 128)⟩,⟨Z785,Z1646,Z2425,Z3500⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3825,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u21 Z1082 21),(R u37 Z1914 37),(R Z2698 u124 124)⟩,⟨⟨Z512,Z3973,Z512,Z512⟩,Z1377,(R (R Z2112 u73 73) u97 97),(R u121 Z2979 121)⟩,⟨⟨Z681,Z4116,Z681,Z681⟩,Z1526,Z2344,Z3318⟩,⟨Z806,Z1731,Z2476,Z3553⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3903,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R Z1154 u151 151),(R u37 Z1969 37),Z2806⟩,⟨⟨Z532,(R u81 Z4014 81),Z532,Z532⟩,(R u60 Z1407 60),Z2188,(R u57 Z3124 57)⟩,⟨⟨Z719,Z4146,Z719,Z719⟩,Z1566,Z2370,Z3375⟩,⟨Z823,Z1774,(R (R Z2565 u58 58) u178 178),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3742,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z959 u17 17),(R (R Z1844 u44 44) u164 164),(R (R Z2646 u83 83) u113 113)⟩,⟨⟨(R Z429 u137 137),Z3931,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 Z1245 57),Z2030,Z2875⟩,⟨⟨Z595,Z4048,Z595,Z595⟩,(R Z1446 u124 124),Z2262,(R Z3210 u128 128)⟩,⟨Z771,Z1614,Z2408,Z3449⟩⟩,⟨⟨⟨Z158,Z3773,Z158,Z158⟩,(R (R Z1038 u82 82) u83 83),(R u101 Z1891 101),(R u60 Z2667 60)⟩,⟨⟨Z478,Z3954,Z478,Z478⟩,(R (R Z1338 u82 82) u89 89),Z2056,(R u57 Z2927 57)⟩,⟨⟨Z630,Z4075,Z630,Z630⟩,Z1511,(R u101 Z2310 101),(R u64 Z3268 64)⟩,⟨Z790,(R Z1655 u128 128),Z2430,Z3506⟩⟩,⟨⟨⟨Z261,Z3868,Z261,Z261⟩,(R u21 Z1086 21),(R u101 Z1934 101),Z2766⟩,⟨⟨Z517,Z3980,Z517,Z517⟩,(R (R Z1391 u83 83) u89 89),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨⟨Z688,Z4125,Z688,Z688⟩,Z1545,Z2353,Z3323⟩,⟨Z810,Z1749,(R Z2485 u128 128),Z3601⟩⟩,⟨⟨⟨Z360,Z3909,Z360,Z360⟩,Z1189,(R u37 Z1973 37),Z2823⟩,⟨⟨Z544,Z4019,Z544,Z544⟩,Z1411,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨⟨Z725,Z4153,Z725,Z725⟩,Z1573,Z2374,Z3385⟩,⟨Z897,(R Z1787 u33 33),(R (R Z2589 u82 82) u113 113),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3747,(R u1 Z92 1),(R u1 Z92 1)⟩,Z990,Z1854,Z2650⟩,⟨⟨Z463,Z3938,Z463,Z463⟩,(R Z1256 u17 17),Z2035,Z2888⟩,⟨⟨Z607,Z4056,Z607,Z607⟩,(R u21 Z1458 21),(R Z2272 u124 124),(R u64 Z3221 64)⟩,⟨Z777,(R u64 Z1621 64),Z2414,Z3475⟩⟩,⟨⟨⟨Z162,Z3813,Z162,Z162⟩,(R u21 Z1046 21),(R u37 Z1906 37),Z2679⟩,⟨⟨Z497,(R u81 Z3962 81),Z497,Z497⟩,Z1353,(R u57 Z2067 57),(R u121 Z2931 121)⟩,⟨⟨(R Z644 u5 5),Z4104,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1517,Z2329,(R u64 (R u60 Z3275 60) 64)⟩,⟨Z795,Z1712,Z2439,Z3522⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3892,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1132 21),(R u101 Z1939 101),(R Z2777 u53 53)⟩,⟨⟨Z521,(R u81 Z3988 81),Z521,Z521⟩,Z1397,Z2161,(R u121 Z3040 121)⟩,⟨⟨(R Z692 u142 142),Z4132,(R Z692 u142 142),(R Z692 u142 142)⟩,Z1553,Z2359,Z3327⟩,⟨Z815,(R (R Z1760 u66 66) u97 97),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3606⟩⟩,⟨⟨⟨(R Z376 u136 136),Z3916,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1195,(R u101 Z1995 101),(R Z2830 u53 53)⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4027,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1421,Z2218,(R u64 Z3162 64)⟩,⟨Z736,Z1577,Z2383,Z3413⟩,⟨Z903,Z1799,Z2594,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3668,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z943,Z1818,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u1 Z408 1),Z3922,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1206,(R u101 Z2000 101),Z2849⟩,⟨⟨Z567,Z4035,Z567,Z567⟩,Z1428,Z2250,Z3178⟩,⟨(R Z745 u143 143),Z1589,Z2391,Z3424⟩⟩,⟨⟨⟨Z141,Z3754,Z141,Z141⟩,(R Z1013 u148 148),Z1869,(R u60 Z2658 60)⟩,⟨⟨Z471,Z3944,Z471,Z471⟩,(R (R Z1310 u58 58) u154 154),Z2048,(R Z2906 u128 128)⟩,⟨⟨Z615,Z4064,Z615,Z615⟩,(R Z1470 u157 157),(R u37 Z2287 37),(R Z3258 u128 128)⟩,⟨Z782,Z1640,Z2420,Z3495⟩⟩,⟨⟨⟨Z185,Z3821,Z185,Z185⟩,(R u21 Z1079 21),(R u37 Z1911 37),Z2689⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3969,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R (R Z1365 u59 59) u155 155),(R u121 Z2093 121),(R u121 (R (R Z2945 u89 89) u113 113) 121)⟩,⟨⟨Z671,Z4112,Z671,Z671⟩,Z1523,Z2340,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z802,Z1728,Z2462,Z3547⟩⟩,⟨⟨⟨Z317,Z3900,Z317,Z317⟩,(R u21 Z1143 21),(R u37 Z1960 37),Z2796⟩,⟨⟨Z529,(R u81 Z4002 81),Z529,Z529⟩,(R u60 Z1404 60),Z2168,(R u57 Z3112 57)⟩,⟨⟨Z703,Z4140,Z703,Z703⟩,Z1560,Z2367,Z3359⟩,⟨Z820,Z1770,Z2560,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3691,(R u1 Z42 1),(R u1 Z42 1)⟩,Z954,(R (R Z1839 u44 44) u164 164),(R (R Z2642 u83 83) u113 113)⟩,⟨⟨(R u1 Z417 1),Z3928,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1231 u86 86) u87 87),Z2020,Z2859⟩,⟨⟨(R (R Z591 u44 44) u140 140),Z4042,(R (R Z591 u44 44) u140 140),(R (R Z591 u44 44) u140 140)⟩,Z1437,Z2256,(R Z3206 u128 128)⟩,⟨Z751,(R (R Z1603 u87 87) u93 93),Z2400,Z3441⟩⟩,⟨⟨⟨Z151,Z3765,Z151,Z151⟩,Z1033,(R u37 Z1879 37),Z2663⟩,⟨⟨Z475,Z3951,Z475,Z475⟩,(R (R Z1335 u82 82) u89 89),Z2053,(R u57 Z2923 57)⟩,⟨⟨Z619,Z4070,Z619,Z619⟩,Z1506,(R Z2299 u173 173),(R Z3262 u128 128)⟩,⟨Z786,Z1649,Z2426,Z3501⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3854,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u21 Z1083 21),(R u37 Z1915 37),(R Z2699 u124 124)⟩,⟨⟨Z513,Z3974,Z513,Z513⟩,(R (R Z1388 u83 83) u89 89),Z2117,(R u121 Z2980 121)⟩,⟨⟨Z683,Z4120,Z683,Z683⟩,Z1538,Z2346,Z3319⟩,⟨Z807,Z1732,(R Z2482 u128 128),Z3559⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),Z3906,(R (R (R Z349 u67 67) u69 69) u87 87),(R (R (R Z349 u67 67) u69 69) u87 87)⟩,Z1182,(R u37 Z1970 37),Z2811⟩,⟨⟨Z533,(R u81 Z4016 81),Z533,Z533⟩,Z1408,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3129 u53 53)⟩,⟨⟨Z721,Z4147,Z721,Z721⟩,Z1570,Z2371,Z3376⟩,⟨Z824,Z1775,(R (R Z2567 u58 58) u178 178),Z3639⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z3743,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z960 u17 17),Z1845,Z2647⟩,⟨⟨Z459,Z3932,Z459,Z459⟩,(R u57 Z1248 57),Z2032,(R u64 Z2879 64)⟩,⟨⟨Z598,Z4049,Z598,Z598⟩,(R u21 Z1449 21),Z2264,Z3211⟩,⟨Z772,(R u64 Z1615 64),Z2409,Z3469⟩⟩,⟨⟨⟨Z159,Z3774,Z159,Z159⟩,(R (R Z1039 u82 82) u83 83),(R u101 Z1895 101),Z2674⟩,⟨⟨Z479,Z3957,Z479,Z479⟩,(R (R Z1339 u82 82) u89 89),Z2057,(R u57 Z2928 57)⟩,⟨⟨(R Z640 u5 5),Z4077,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1512,(R u101 Z2313 101),(R u64 (R u60 Z3269 60) 64)⟩,⟨Z791,(R Z1656 u128 128),Z2434,Z3517⟩⟩,⟨⟨⟨Z262,Z3870,Z262,Z262⟩,(R Z1102 u150 150),(R u101 Z1936 101),Z2770⟩,⟨⟨Z518,(R u81 Z3982 81),Z518,Z518⟩,(R (R Z1393 u83 83) u89 89),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3037 121)⟩,⟨⟨Z689,Z4126,Z689,Z689⟩,(R (R Z1547 u86 86) u93 93),Z2354,Z3324⟩,⟨Z811,Z1750,(R Z2486 u128 128),Z3602⟩⟩,⟨⟨⟨Z370,Z3910,Z370,Z370⟩,Z1190,(R u101 Z1985 101),Z2824⟩,⟨⟨Z545,Z4022,Z545,Z545⟩,(R u60 Z1412 60),Z2209,(R (R Z3155 u93 93) u117 117)⟩,⟨⟨Z731,Z4163,Z731,Z731⟩,Z1574,Z2375,Z3386⟩,⟨Z898,(R Z1788 u33 33),(R (R Z2590 u82 82) u113 113),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3749,(R u1 Z101 1),(R u1 Z101 1)⟩,Z992,Z1865,Z2651⟩,⟨⟨Z465,Z3939,Z465,Z465⟩,Z1288,Z2042,Z2889⟩,⟨⟨Z611,Z4057,Z611,Z611⟩,(R u21 Z1461 21),(R Z2273 u124 124),Z3225⟩,⟨Z778,(R u64 Z1622 64),Z2415,Z3488⟩⟩,⟨⟨⟨Z163,Z3816,Z163,Z163⟩,(R u21 Z1050 21),(R u37 Z1907 37),Z2680⟩,⟨⟨Z498,Z3963,Z498,Z498⟩,Z1355,(R u57 Z2070 57),(R u121 Z2933 121)⟩,⟨⟨Z648,Z4105,Z648,Z648⟩,Z1518,Z2330,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z796,Z1723,(R u64 Z2443 64),Z3524⟩⟩,⟨⟨⟨Z288,Z3895,Z288,Z288⟩,(R u21 Z1133 21),(R u101 Z1940 101),(R Z2778 u53 53)⟩,⟨⟨Z522,(R u81 Z3994 81),Z522,Z522⟩,(R u60 Z1398 60),Z2164,(R u121 Z3041 121)⟩,⟨⟨(R Z693 u142 142),Z4133,(R Z693 u142 142),(R Z693 u142 142)⟩,Z1554,Z2361,Z3328⟩,⟨Z816,(R (R Z1761 u66 66) u97 97),Z2541,Z3608⟩⟩,⟨⟨⟨(R Z377 u136 136),Z3917,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1196,(R u101 Z1996 101),(R Z2832 u53 53)⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4030,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1422,Z2219,Z3166⟩,⟨Z741,Z1578,Z2386,Z3415⟩,⟨(R Z906 u17 17),Z1808,Z2606,Z3661⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
