import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2755213 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (lf 8707709976289488437388) (lf 12396644407632502292496) (lf 1957999)) (node (node (lf 918828892453707908) (lf 126458199326806) (lf 918828892453707908) (lf 918828892453707908)) (lf 8120705077) (lf 136903762043093) (lf 16712114405)) (node (lf 33537319477275) (lf 12819226783) (lf 69825498701903) (lf 70927023841401)) (node (lf 125905692565637) (lf 48933166964745) (lf 9003074085041039229092) (lf 3227975))) (node (node (node (lf 11074183301) (lf 1572928) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 6107619411) (lf 16040960209)) (node (lf 7674638247921714299016) (lf 68723570860061) (lf 14967087323) (lf 8658034793)) (node (lf 86441664369572614550798350) (lf 106115624206496) (lf 123710025097375) (lf 3375365)) (node (lf 15503532199) (lf 8560262142083443769480) (lf 1071984270166999206) (lf 3391829))) (node (node (node (lf 1630343) (lf 138548935098396) (lf 1630343) (lf 1630343)) (lf 106114751733905) (lf 119311307530389) (lf 974931)) (node (lf 46732801187861) (lf 139101174472885) (lf 68725987057741) (lf 17114816731)) (node (lf 53330676293663) (lf 125907571875973) (lf 106390194929471084095471648) (lf 3522845)) (node (lf 92919941079177) (lf 7315496973) (lf 128108608659657) (lf 3440993))) (node (node (node (lf 900812293645844612) (lf 138550545711156) (lf 900812293645844612) (lf 900812293645844612)) (lf 29140480991253) (lf 14564384967) (lf 1859795)) (node (lf 1761439) (lf 69823350956079) (lf 139103322218701) (lf 1139548161054572732)) (node (lf 1008911880453079196) (lf 12027736546106405347334) (lf 194620404039779) (lf 3326259)) (node (lf 4094042157) (lf 14027448519) (lf 136904835670185) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (lf 7449485359) (lf 123709085573265) (lf 1648386740299874350)) (node (node (lf 43432789811215) (lf 138553498501216) (lf 43432789811215) (lf 43432789811215)) (lf 1531963) (lf 123709622493385) (lf 16980549845)) (node (lf 85837127663781805736230924) (lf 9371810785588751483038) (lf 52232909938719) (lf 70927023808577)) (node (lf 1026915284316102788) (lf 99135754527527676485861384) (lf 9003074085041038983332) (lf 3457353))) (node (node (node (lf 1105927) (lf 1835104) (lf 1105927) (lf 1105927)) (lf 11215841098488869093392) (lf 14295916691) (lf 16040730801)) (node (lf 1204243) (lf 68723570810925) (lf 16846119067) (lf 16712106200)) (node (lf 10671579279) (lf 55530505183301) (lf 140202699579599) (lf 3514795)) (node (lf 15503515783) (lf 1794253) (lf 1908841) (lf 3539285))) (node (node (node (lf 22541129293829) (lf 139648580960286) (lf 22541129293829) (lf 22541129293829)) (lf 1466419) (lf 8117540287063797563540) (lf 1007667)) (node (lf 117110136283283) (lf 103915996946589) (lf 51132995575837) (lf 2072701)) (node (lf 53330676293649) (lf 125908377182341) (lf 123710025179345) (lf 3309861)) (node (lf 8560081976655523119240) (lf 15906513101) (lf 15638257833) (lf 3228003))) (node (node (node (lf 24740957921293) (lf 123158187999296) (lf 24740957921293) (lf 24740957921293)) (lf 103915996881045) (lf 53332287348821) (lf 2007157)) (node (lf 32437673631771) (lf 12953575611) (lf 121510330736797) (lf 115457138711704186634747998)) (node (lf 55528894341157) (lf 127008023060679) (lf 59930162520133) (lf 3522869)) (node (lf 4094009357) (lf 16040714439) (lf 68726792429613) (lf 3359091)))) (node (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (lf 11879702695) (lf 15101206733) (lf 17114718415)) (node (node (lf 96217938927759) (lf 136354877866086) (lf 96217938927759) (lf 96217938927759)) (lf 12685107379) (lf 1008925627905638600) (lf 16443416757)) (node (lf 8117288054694580748428) (lf 106115691421873) (lf 69825364418591) (lf 70926889394241)) (node (lf 25841275035655) (lf 119310502125705) (lf 108203214782563847118798918) (lf 3244363))) (node (node (node (lf 9666409167489381498887) (lf 2064508) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 12953460911) (lf 48933972254741) (lf 130857723297968)) (node (lf 12013707411) (lf 106115557187765) (lf 68725987057755) (lf 8523849851)) (node (lf 14966841503) (lf 55530505150469) (lf 9371954918371161194654) (lf 3178765)) (node (lf 22542605918217) (lf 5436448837) (lf 66527500755017) (lf 3473751))) (node (node (node (lf 110510650499207) (lf 125355600674856) (lf 110510650499207) (lf 110510650499207)) (lf 1482931) (lf 9003002018649834291348) (lf 111830139851395718072385586)) (node (lf 117110136283269) (lf 7084401006900703232156) (lf 123709890978005) (lf 114852675792889672658419772)) (node (lf 106113677910161) (lf 1026937276964839556) (lf 123709622460577) (lf 3457321)) (node (lf 385069) (lf 15906480269) (lf 15638241481) (lf 3457381))) (node (node (node (lf 95117487743109) (lf 138551351017536) (lf 95117487743109) (lf 95117487743109)) (lf 1098981675319574692) (lf 66526963769431) (lf 8121131061)) (node (lf 120407194837147) (lf 12953575583) (lf 9298167940976811278492) (lf 115457138711701987074490430)) (node (lf 99517413531813) (lf 127008023044231) (lf 107598678076773038304280612) (lf 3195197)) (node (lf 12685025453) (lf 16040714383) (lf 15906676909) (lf 3408249)))) (node (node (node (node (lf 11074084997) (lf 1277980) (lf 11074084997) (lf 11074084997)) (lf 11745419407) (lf 15101206673) (lf 140203773452463)) (node (node (lf 82209907429028706310520840) (lf 139654889193596) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 1548349) (lf 6376104027) (lf 8523800679)) (node (lf 1302559) (lf 869299194305052832) (lf 123710025195679) (lf 3260675)) (node (lf 11745435815) (lf 8560262142083443769540) (lf 131407277777063) (lf 3391821))) (node (node (node (lf 13355786375) (lf 109961632350236) (lf 13355786375) (lf 13355786375)) (lf 11879686313) (lf 102762974726248130400632852) (lf 129757943038128)) (node (lf 29139004465171) (lf 139100906021045) (lf 68725718605853) (lf 8523833403)) (node (lf 35736342749213) (lf 125907840344261) (lf 53332690051153) (lf 3227925)) (node (lf 2751766537) (lf 6241755205) (lf 66527500738601) (lf 3277149))) (node (node (node (lf 110512261111941) (lf 123157382692916) (lf 110512261111941) (lf 110512261111941)) (lf 1466515) (lf 12618104422856315822162) (lf 2007219)) (node (lf 954862087519248516) (lf 9298023808193998979228) (lf 121510733455517) (lf 114852675792886373586534460)) (node (lf 123708011454621) (lf 47833655336967) (lf 1013431976446263456) (lf 3309867)) (node (lf 1532077) (lf 7449747535) (lf 128108474212521) (lf 3424615))) (node (node (node (lf 112710479093893) (lf 126457259802696) (lf 112710479093893) (lf 112710479093893)) (lf 1098981675319459988) (lf 66526426865737) (lf 7852564565)) (node (lf 837756402579759250) (lf 140200686117023) (lf 53332690034719) (lf 140204511707326)) (node (lf 125906229469349) (lf 1035945575865442438) (lf 130307497681061) (lf 3522881)) (node (lf 15906218149) (lf 53331750395977) (lf 139104127590605) (lf 3539321))))) (node (node (node (node (node (lf 141838207991812) (lf 3416479) (lf 141838207991812) (lf 141838207991812)) (lf 1433647) (lf 123709085573321) (lf 69826438291535)) (node (node (lf 1171471) (lf 136353804124246) (lf 1171471) (lf 1171471)) (lf 8120606761) (lf 123709622509769) (lf 16712114389)) (node (lf 51129237069837) (lf 17114325167) (lf 53332689936415) (lf 70927023841377)) (node (lf 125906229436549) (lf 99135754527527676485877828) (lf 8707908163813707907236) (lf 3375433))) (node (node (node (lf 13221666949) (lf 1638472) (lf 13221666949) (lf 13221666949)) (lf 8781505959783715618958) (lf 6107586579) (lf 16040960177)) (node (lf 7674638256168252850316) (lf 35738221977645) (lf 16846135515) (lf 113643749955258445950943320)) (node (lf 10551960982613844549646) (lf 106115489988768) (lf 140202833862815) (lf 3391749)) (node (lf 127004935774343) (lf 8560262142083443753096) (lf 1044962122311188646) (lf 3424597))) (node (node (node (lf 1122313) (lf 105563719991326) (lf 1122313) (lf 1122313)) (lf 12953460905) (lf 121510599237781) (lf 974899)) (node (lf 10182836931262867980292) (lf 106115557073053) (lf 53332555702301) (lf 17114816699)) (node (lf 35736342732817) (lf 125908377247941) (lf 106390194929471083827036192) (lf 3522847)) (node (lf 97318121808009) (lf 100344827939109294114897932) (lf 128108608659625) (lf 3473761))) (node (node (node (lf 900812294115631238) (lf 139650057355316) (lf 900812294115631238) (lf 900812294115631238)) (lf 3557072917) (lf 14967038151) (lf 1859763)) (node (lf 1761415) (lf 69823350956063) (lf 123709890863261) (lf 1139548160517701820)) (node (lf 1351717) (lf 118211393167559) (lf 15504023779) (lf 3424565)) (node (lf 7315267629) (lf 14966989007) (lf 9150634525732254580904) (lf 3285391)))) (node (node (node (node (lf 9798992004) (lf 3359103) (lf 9798992004) (lf 9798992004)) (lf 4228243495) (lf 14027448465) (lf 17114718439)) (node (node (lf 9961593105864873598982) (lf 139653010145376) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 4228358203) (lf 136904298930389) (lf 16980549813)) (node (lf 103914654638235) (lf 1581121) (lf 69825364451359) (lf 70927023611969)) (node (lf 1026919682362613892) (lf 110514274869385) (lf 1892455) (lf 3490121))) (node (node (node (lf 4764803079) (lf 1867876) (lf 4764803079) (lf 4764803079)) (lf 106114751783081) (lf 14698602707) (lf 15906709713)) (node (lf 3422724115) (lf 68723570810909) (lf 9224371956933029675162) (lf 136905574121688)) (node (lf 12819095707) (lf 55531042054213) (lf 140202699579551) (lf 3547567)) (node (lf 1035923583082487942) (lf 1794255) (lf 66527500755045) (lf 3359063))) (node (node (node (lf 40133315338245) (lf 98967321215016) (lf 40133315338245) (lf 40133315338245)) (lf 3959857203) (lf 9003002018649834406036) (lf 811091)) (node (lf 99516339626117) (lf 139100905971885) (lf 68725718556701) (lf 68727732019293)) (node (lf 10625612834976808796176) (lf 1026937276964864197) (lf 123710025179297) (lf 3326245)) (node (lf 1044928033423917192) (lf 14832738501) (lf 136904835915945) (lf 3375461))) (node (node (node (lf 42333143965709) (lf 125357211287616) (lf 42333143965709) (lf 42333143965709)) (lf 134702859460757) (lf 48934106603593) (lf 8389599349)) (node (lf 50029859676187) (lf 106115691405471) (lf 139103053717661) (lf 115457138711704186634747966)) (node (lf 55528894275589) (lf 118210990497927) (lf 59930430971973) (lf 3277113)) (node (lf 7315365933) (lf 13893165199) (lf 1639370194458083372) (lf 3391859)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3506559) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12819243183) (lf 123709085556881) (lf 17114718383)) (node (node (lf 113811198713999) (lf 139653412798566) (lf 113811198713999) (lf 113811198713999)) (lf 12685107355) (lf 1117015867454570708) (lf 8523817079)) (node (lf 8117414157133615939732) (lf 106115691421857) (lf 69825364353055) (lf 70926620958785)) (node (lf 56628003282983) (lf 128106595147913) (lf 108203214782563847118798886) (lf 3260747))) (node (node (node (lf 9597689991) (lf 2080894) (lf 9597689991) (lf 9597689991)) (lf 11879702673) (lf 51132995510293) (lf 1071986469257216176)) (node (lf 1269907) (lf 106115557187741) (lf 53332555816989) (lf 8389615707)) (node (lf 8191210140627843104910) (lf 55531042021381) (lf 9371954918370892693662) (lf 3326223)) (node (lf 3288670247) (lf 6241787981) (lf 66527500754985) (lf 3490135))) (node (node (node (lf 110512261111943) (lf 126455112319016) (lf 110512261111943) (lf 110512261111943)) (lf 12550840499) (lf 1761367) (lf 2056437)) (node (lf 810733704834072708) (lf 9298023808194401697948) (lf 139103322218715) (lf 114852675792889672658288700)) (node (lf 123708011454623) (lf 1630279) (lf 1013431976714764496) (lf 3522857)) (node (lf 483375) (lf 8707854109071898083468) (lf 15638241449) (lf 3539301))) (node (node (node (lf 95118293082253) (lf 139650862661696) (lf 95118293082253) (lf 95118293082253)) (lf 1098981675319574676) (lf 66526426882121) (lf 8389566565)) (node (lf 120407060603027) (lf 17114341567) (lf 1826911) (lf 115457101795695841518534718)) (node (lf 95119098552453) (lf 963883583378350214) (lf 107598678058756990325784612) (lf 3309885)) (node (lf 15906250925) (lf 8781650092566125265038) (lf 16980484301) (lf 3424633)))) (node (node (node (node (lf 13221568645) (lf 1294366) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 1728595) (lf 140203773255855)) (node (lf 114910844559501) (lf 35738222026805) (lf 6241869907) (lf 8523800663)) (node (lf 34636831121435) (lf 106115624304816) (lf 123710025162959) (lf 3293443)) (node (lf 96218610196615) (lf 7969930299079227113608) (lf 128108608413863) (lf 3178833))) (node (node (node (lf 1171591) (lf 117658213859356) (lf 1171591) (lf 1171591)) (lf 106114751766673) (lf 102762974708232082422267924) (lf 1007733)) (node (lf 46731190509587) (lf 139100906021021) (lf 53332555767885) (lf 17114833147)) (node (lf 53328528793629) (lf 112713432342661) (lf 106390194929471084095537232) (lf 3293461)) (node (lf 3288670217) (lf 7315497029) (lf 57731139051561) (lf 3318163))) (node (node (node (lf 110512261177481) (lf 125356405981236) (lf 110512261177481) (lf 110512261177481)) (lf 1482805) (lf 12618104419557713788998) (lf 2056419)) (node (lf 1302675) (lf 1564735) (lf 123709890928845) (lf 139104127525053)) (node (lf 123708011454609) (lf 56629748359175) (lf 1013430876934635680) (lf 3326251)) (node (lf 1532079) (lf 6375989319) (lf 16712016073) (lf 3457383))) (node (node (node (lf 112711552966797) (lf 138551887888456) (lf 112711552966797) (lf 112711552966797)) (lf 1564839) (lf 66526963769417) (lf 7852564533)) (node (lf 981871590655615122) (lf 12819325087) (lf 53332690001999) (lf 140204511576254)) (node (lf 125905424130181) (lf 1646665) (lf 125909316706469) (lf 3547567)) (node (lf 12684992653) (lf 44535388905489) (lf 139104127590573) (lf 3187075))))) (node (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (lf 3288719399) (lf 14027448521) (lf 69826438291503)) (node (node (lf 17043571204103) (lf 139652339056726) (lf 17043571204103) (lf 17043571204103)) (lf 8120705065) (lf 136904298930391) (lf 16712114357)) (node (lf 33537319477269) (lf 17114325151) (lf 69825498701855) (lf 70927023841345)) (node (lf 810742502202318980) (lf 99135754527523827993837576) (lf 9003056068993060733092) (lf 3408201))) (node (node (node (lf 13221798021) (lf 1736788) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 14430150867) (lf 16040927441)) (node (lf 7674638256168252850312) (lf 68723839311925) (lf 14832853147) (lf 136905574121688)) (node (lf 10805829787) (lf 1613893) (lf 140202699612375) (lf 3416479)) (node (lf 11745419399) (lf 181425459019852) (lf 1071984270166769830) (lf 3473749))) (node (node (node (lf 22541129293831) (lf 117658348077086) (lf 22541129293831) (lf 22541129293831)) (lf 11879653521) (lf 121510330671253) (lf 1007715)) (node (lf 99516339626131) (lf 139101174472877) (lf 68725987057693) (lf 16846119099)) (node (lf 53328528777233) (lf 117111747289221) (lf 106390194929469984315408416) (lf 3244321)) (node (lf 792726454291169416) (lf 14027432133) (lf 16712016103) (lf 3490145))) (node (node (node (lf 900812294115631236) (lf 109964048269376) (lf 900812294115631236) (lf 900812294115631236)) (lf 33538661720085) (lf 999917878962176198) (lf 1728691)) (node (lf 117658348568710) (lf 69823216705567) (lf 139103322218653) (lf 1139544861982818492)) (node (lf 55528357437477) (lf 127007486189767) (lf 15436906723) (lf 3473717)) (node (lf 4094009381) (lf 16040730831) (lf 1941613) (lf 3342703)))) (node (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 123709085556937) (lf 16040911055)) (node (node (lf 96216999387271) (lf 126459138850916) (lf 96216999387271) (lf 96216999387271)) (lf 94905178124558541550665754) (lf 136903762026697) (lf 16443547861)) (node (lf 121506840682645) (lf 35738356260897) (lf 69825364418639) (lf 70926889590881)) (node (lf 1026919682631049348) (lf 119311039013063) (lf 61029942616135) (lf 3162443))) (node (node (node (lf 2617368583) (lf 1884262) (lf 2617368583) (lf 2617368583)) (lf 11879702697) (lf 14698569875) (lf 15906513073)) (node (lf 10109185075051814354963) (lf 68723570745373) (lf 1810525) (lf 16712007896)) (node (lf 14966579355) (lf 55530236715013) (lf 140202699514015) (lf 3383707)) (node (lf 1384489) (lf 14631420108) (lf 57731273498697) (lf 3408215))) (node (node (node (lf 40134926016521) (lf 105564391079976) (lf 40134926016521) (lf 40134926016521)) (lf 3557187603) (lf 9002984002601856041108) (lf 811059)) (node (lf 117108525670533) (lf 139100905971869) (lf 68725718491165) (lf 70926889492573)) (node (lf 106113677910173) (lf 954875284611965060) (lf 123710025113761) (lf 3227943)) (node (lf 1044931881915957384) (lf 15906480325) (lf 128108608430249) (lf 3391845))) (node (node (node (lf 9887797121270329483268) (lf 126456722931776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 134702322458773) (lf 66526426882133) (lf 8121131109)) (node (lf 10404369013426366930962) (lf 140200686117051) (lf 139103053652125) (lf 115457138711704186634616894)) (node (lf 10773132750418941878276) (lf 127007083520135) (lf 59930162274341) (lf 3522875)) (node (lf 7315234829) (lf 16040845519) (lf 16980484325) (lf 3252619)))) (node (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (lf 16040468655) (lf 15101206729) (lf 16040714415)) (node (node (lf 927837191354310790) (lf 138555109113976) (lf 927837191354310790) (lf 927837191354310790)) (lf 16845873339) (lf 1117012018962530504) (lf 8121147495)) (node (lf 8117414157133615939724) (lf 106115691323553) (lf 123710025195735) (lf 3227907)) (node (lf 1324083581899038726) (lf 119310502109321) (lf 108203214755541699262988326) (lf 3293515))) (node (node (node (lf 1122439) (lf 86871887822876) (lf 1122439) (lf 1122439)) (lf 106114751766697) (lf 102762974726248130400632900) (lf 130857723101360)) (node (lf 1728659) (lf 139101174472891) (lf 68725718605909) (lf 8389615675)) (node (lf 1318945) (lf 11953940561512800755716) (lf 9371950412022486253726) (lf 3522833)) (node (lf 2751782921) (lf 7315529805) (lf 57731273269289) (lf 3391835))) (node (node (node (lf 92918464454789) (lf 105565196386356) (lf 92918464454789) (lf 92918464454789)) (lf 12148170899) (lf 103367511432038939215151174) (lf 2007267)) (node (lf 954848892909928580) (lf 9298023808194401632412) (lf 123709890977949) (lf 114852675792889672121417788)) (node (lf 106113677893777) (lf 56630151028807) (lf 1013431976714764448) (lf 3162411)) (node (lf 163831125229612) (lf 1695823) (lf 136904835899593) (lf 3359079))) (node (node (node (lf 112710479126669) (lf 116561655005256) (lf 112710479126669) (lf 112710479126669)) (lf 1098977826827436180) (lf 53332287332425) (lf 8389566549)) (node (lf 120409073885339) (lf 106115691307167) (lf 53332690034775) (lf 140204578693311)) (node (lf 125905692598437) (lf 1035941177416278150) (lf 107598678076771388835266596) (lf 3326269)) (node (lf 12684992677) (lf 1712209) (lf 16980484269) (lf 3449251)))) (node (node (node (node (lf 10000375941) (lf 1376296) (lf 10000375941) (lf 10000375941)) (lf 12819226767) (lf 5839167571) (lf 1144045712428351662)) (node (lf 6493974569610265067656) (lf 68723839311931) (lf 8255152219) (lf 7986798679)) (node (lf 10551816850933027127310) (lf 106115624304800) (lf 140202833862871) (lf 3326211)) (node (lf 127005338443943) (lf 8560226109437932765320) (lf 131407143297191) (lf 3293521))) (node (node (node (lf 13355835527) (lf 123155772080156) (lf 13355835527) (lf 13355835527)) (lf 12953460909) (lf 102762974726246480931749908) (lf 958547)) (node (lf 29139004465157) (lf 106115557138605) (lf 68725987057749) (lf 16980599003)) (node (lf 35736342749201) (lf 125908377215173) (lf 106389051217826615441096736) (lf 3326229)) (node (lf 7046832169) (lf 5167947789) (lf 66527500509225) (lf 3375457))) (node (node (node (lf 756683911430455428) (lf 126455917625396) (lf 756683911430455428) (lf 756683911430455428)) (lf 4094074931) (lf 12618104422856315822150) (lf 2056403)) (node (lf 1761427) (lf 69823350956091) (lf 139103322218709) (lf 1139548161054703836)) (node (lf 864779649745649808) (lf 56630687948871) (lf 1859683) (lf 3326257)) (node (lf 12483674284) (lf 7449731143) (lf 16712016041) (lf 3506535))) (node (node (node (lf 774704907479523460) (lf 125358553464916) (lf 774704907479523460) (lf 774704907479523460)) (lf 12752142502) (lf 123709622509781) (lf 7852433461)) (node (lf 981886983952621714) (lf 17114325179) (lf 69825498701911) (lf 140203706269886)) (node (lf 99517413499013) (lf 44535120453701) (lf 130307766132901) (lf 3227973)) (node (lf 15906349229) (lf 53331750363153) (lf 139104127393965) (lf 3219847))))) (node (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (lf 3288719375) (lf 15101206735) (lf 1648378493358686254)) (node (node (lf 25840603766799) (lf 125359358771296) (lf 25840603766799) (lf 25840603766799)) (lf 171528109326376) (lf 136903762043081) (lf 16980549861)) (node (lf 85837127663781805736280084) (lf 140200551768223) (lf 69825364451415) (lf 70927023808609)) (node (lf 1026919682631073957) (lf 99135754527527676485877768) (lf 9003074083391570215076) (lf 3424585))) (node (node (node (lf 7231862348606289805445) (lf 1753174) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26941189333009) (lf 14698586323) (lf 16040927409)) (node (lf 7674638256168252833928) (lf 68723839311901) (lf 14967070931) (lf 16712106216)) (node (lf 14966595743) (lf 46734412161093) (lf 140202699612319) (lf 3449251)) (node (lf 15503581351) (lf 1695949) (lf 1071983720075411622) (lf 3490133))) (node (node (node (lf 40133315338247) (lf 138549069316126) (lf 40133315338247) (lf 40133315338247)) (lf 12953460881) (lf 9003002018649834406084) (lf 1007699)) (node (lf 117108525670547) (lf 139101174472861) (lf 68725718556749) (lf 1144052860663316666)) (node (lf 53330676293661) (lf 125907840311429) (lf 123710025212065) (lf 3326241)) (node (lf 1044931881915957412) (lf 14832771277) (lf 15638257865) (lf 3514795))) (node (node (node (lf 15944059559941) (lf 117660629778496) (lf 15944059559941) (lf 15944059559941)) (lf 93091568025196665124454420) (lf 1777753) (lf 1126034062429536434)) (node (lf 17044376608787) (lf 69823216607263) (lf 139103053717709) (lf 2089087)) (node (lf 55528894308389) (lf 113812943986823) (lf 1876069) (lf 3506485)) (node (lf 7315234853) (lf 14966972615) (lf 68726792429645) (lf 3482023)))) (node (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (lf 7449600047) (lf 14027432137) (lf 16040911023)) (node (node (lf 113809185431687) (lf 139653278580836) (lf 113809185431687) (lf 113809185431687)) (lf 12819341499) (lf 136904298930377) (lf 16443547829)) (node (lf 6936696433977169445004) (lf 96718788228421268288176160) (lf 52232641437727) (lf 70926889590849)) (node (lf 1368103) (lf 114912455614601) (lf 61029808365639) (lf 3195211))) (node (node (node (lf 4765048839) (lf 2031736) (lf 4765048839) (lf 4765048839)) (lf 106114751783057) (lf 1744981) (lf 130857723298000)) (node (lf 1220755) (lf 95507501207548606221221916) (lf 53332555817045) (lf 2056315)) (node (lf 12819095695) (lf 55531042086981) (lf 8265145767599913156766) (lf 3522823)) (node (lf 2751782949) (lf 1679437) (lf 57731273498665) (lf 3424599))) (node (node (node (lf 92918464454791) (lf 109962437656616) (lf 92918464454791) (lf 92918464454791)) (lf 1378133375302656018) (lf 9003002017000365523092) (lf 679987)) (node (lf 117110136348821) (lf 139100905906333) (lf 105181121531399715726917660) (lf 114852675792889672658419804)) (node (lf 123705863954589) (lf 1026932878649892996) (lf 123709890961569) (lf 3326247)) (node (lf 1044931881915941000) (lf 15906611405) (lf 16712016101) (lf 3424613))) (node (node (node (lf 86321394720901) (lf 136352327729216) (lf 86321394720901) (lf 86321394720901)) (lf 846776247694688404) (lf 53332287348809) (lf 8121131093)) (node (lf 102815008792731) (lf 12953575599) (lf 8265136760400524181660) (lf 115457138711704186097745982)) (node (lf 10773348927599370608644) (lf 127008023109831) (lf 107598678076773038304280644) (lf 3178813)) (node (lf 11879686309) (lf 14966972559) (lf 15906676941) (lf 3375481)))) (node (node (node (node (lf 10000343173) (lf 1179664) (lf 10000343173) (lf 10000343173)) (lf 12819226791) (lf 14027399313) (lf 140203773452495)) (node (node (lf 82208726765350394861289480) (lf 139654620758136) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 9224227824150620029082) (lf 1117015867454570696) (lf 8121147479)) (node (lf 8117414157133615890572) (lf 106115557105825) (lf 140202833862875) (lf 3252619)) (node (lf 1324114368627269638) (lf 119311039013001) (lf 108203214782563847118569510) (lf 3342667))) (node (node (node (lf 11208302727) (lf 105563585773596) (lf 11208302727) (lf 11208302727)) (lf 97318390276241) (lf 102762089264516544363790356) (lf 130857454665904)) (node (lf 1220629) (lf 103916399665309) (lf 51133398294557) (lf 8523833435)) (node (lf 18144022470673) (lf 117111747322053) (lf 1843297) (lf 3522835)) (node (lf 3288670245) (lf 5436448781) (lf 66527500738633) (lf 3440987))) (node (node (node (lf 110510650499205) (lf 109963242962996) (lf 110510650499205) (lf 110510650499205)) (lf 1532083) (lf 12617996333166656897094) (lf 2007251)) (node (lf 954862087519248530) (lf 9298010295745849426076) (lf 139103053766869) (lf 114852565098911132447113276)) (node (lf 123705863938193) (lf 56630687899719) (lf 1013431976714698912) (lf 3244331)) (node (lf 1433773) (lf 6376005711) (lf 136904835899561) (lf 3408231))) (node (node (node (lf 95118293049477) (lf 125357748158536) (lf 95118293049477) (lf 95118293049477)) (lf 9002857884217955877012) (lf 66526963769429) (lf 8389566517)) (node (lf 120409073901723) (lf 140200686117039) (lf 69825498701915) (lf 140204511707358)) (node (lf 99517145063557) (lf 1035945575462789254) (lf 107598678076773038304034852) (lf 3350935)) (node (lf 11611185293) (lf 53331750412361) (lf 15906480301) (lf 3506553)))) (node (node (node (node (lf 11074117765) (lf 1474612) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 6107603027) (lf 16040960233)) (node (lf 7674566190327676371080) (lf 68723570860085) (lf 104576584825608357357961242) (lf 2039929)) (node (lf 10551960982613844549658) (lf 869299194305052832) (lf 140202833862863) (lf 3350935)) (node (lf 11342766215) (lf 8560262138234951729288) (lf 1071984270166999238) (lf 3375445))) (node (node (node (lf 1368199) (lf 125354795368476) (lf 1368199) (lf 1368199)) (lf 11879686289) (lf 102762974726248130400518164) (lf 1007735)) (node (lf 46731190509573) (lf 106115557138589) (lf 53332555767837) (lf 16980598971)) (node (lf 53328528793617) (lf 117111478853765) (lf 106390194929471084095537184) (lf 3326235)) (node (lf 89464347790445215167578120) (lf 7315628109) (lf 15638257893) (lf 3408225))) (node (node (node (lf 900799099506311300) (lf 136351522422836) (lf 900799099506311300) (lf 900799099506311300)) (lf 33538661834773) (lf 14967054551) (lf 2056371)) (node (lf 1302663) (lf 35738356146207) (lf 123709890928797) (lf 1139548161054703804)) (node (lf 1008894837821505680) (lf 56630687883271) (lf 6913040483) (lf 3309875)) (node (lf 1417261) (lf 7449862223) (lf 15638012073) (lf 3309933))) (node (node (node (lf 918828892453732493) (lf 136353669906516) (lf 918828892453732493) (lf 918828892453732493)) (lf 4362510377) (lf 119311441764553) (lf 16980582645)) (node (lf 1286173) (lf 140200551866527) (lf 53332690001951) (lf 1148555359906676926)) (node (lf 125906229502117) (lf 40136939708425) (lf 9003074085041039229124) (lf 3211591)) (node (lf 15906218125) (lf 12396576851988690042896) (lf 1135037413527748780) (lf 3375485))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226e23d847710e9 0x22761ab846f08a9 0x9be137865904f1 0x227e065817d0592) (w 0x2286065817704dd 0x1162451c6b10dd9 0x7dc08748a5883a 0x191c21a48a783ea)) (q (w 0xbdc0ee48a98d9e 0x191c37642ed85da 0x200c3e648ab8c82 0x11743208456915b) (w 0x1b9432986e288af 0x1b8e294846488bb 0x1e0c372c80d0f55 0x2002458c457115f))) (q (q (w 0x22d63df88b39006 0x162245bc53f0d9e 0x16822c1c5830caa 0x8c1a745898cc6) (w 0x1b74223844b0bda 0x22e621386890d7a 0x44408b829301f9 0x147c28b83ac9177)) (q (w 0x114432b8448917b 0x1a2435d86dc8893 0x22fe406880a88a3 0x1b4c37688c18ffe) (w 0x230e358869b0a22 0x2316068833f0899 0xbae17582f503b9 0x209217ac55f0b21)))) (q (q (q (w 0x231e4178823091a 0x20bc411848f1051 0x202c40687ee9193 0x233635d86e09197) (w 0x233e3d5880d0f3d 0x234620e8455086e 0x154a469c7fd0f1d 0x1a2c46648d5882a)) (q (w 0x1ef246cc2c111af 0x237640588db901a 0x233c21d48df8a86 0x1cb43f4865091c3) (w 0x238e34186aa8fd3 0x1b82472c7090dd9 0x1ec2473c6bb0596 0x1be2474c7db0fce))) (q (q (w 0x178435648eb8c16 0x23be325857291db 0x1efc478c8030f41 0x236e46d87aa91e7) (w 0x6842d148f588aa 0x208c40e836911ef 0x1f1247cc82d104e 0x173447c47c58f8e)) (q (w 0x23e64168823103a 0x1e8a47dc67f0d51 0x191c37448fd8fea 0x240619b844691ff) (w 0x10f2481c6bb0dbd 0x176c35649058cde 0x24260b881dc920f 0x1122485c23503b9))))) (q (q (q (q (w 0x90c191490d866e 0x1ee03d8114921f 0x18c208ac5ed08b9 0x1eec3ca49118486) (w 0x244e0ea83a50eb2 0x9ca48ac61303b9 0x2466064891784aa 0xc6a48dc0c90015)) (q (w 0xdac005491d8486 0x247e0b8826e86d7 0x24862f686130c61 0x248e34582c10dc1) (w 0x10de21b863d087d 0x1d6e0ea871f0eb5 0x2496166868b0dc1 0xe82493c25104e5))) (q (q (w 0x772494c39f078a 0x1f9c3d2492b83de 0x23cc2a2492d8fa2 0x13a40638448925f) (w 0xb341394931866e 0x24d617e81dc9267 0x10f6133864f0879 0x1e9a49bc92f087d)) (q (w 0x12f441849398f8e 0x24f612181ce9277 0x1fca49fc5e508b9 0x23c43f849418fea) (w 0x251640687d49287 0x12aa4a3c6b70dd9 0x1d640ea49498d7a 0x17340d181cc8eb3)))) (q (q (q (w 0x252e27289248347 0xeb24a6c3e90c39 0x1b724a7c4a10796 0x3cc25549518cb2) (w 0x250c35140f3885a 0x254e1218320885b 0x17d44aac2390c71 0x256632986fa92af)) (q (w 0x1eac40588ab08b1 0x11c42a187bd0e5a 0x73c0fc863092b7 0x1a2c499495d8bbe) (w 0x13f44ad493384a2 0x257e238845692b7 0x177c4b0c2430399 0x25963fa880492c7))) (q (q (w 0x1b4a48dc0d11235 0x17943194967898a 0x11344a7844a92d3 0x25ae31f86d2929f) (w 0x25b641184751049 0x25be233859b0d59 0x16124b8c4670d59 0x1b143334973867a)) (q (w 0xcdc20783a28d8b 0x1a0c24686aa92eb 0x25e6057800a92ef 0x1f824bdc1411035) (w 0x234e30383a511a6 0x20444bec7f50f5d 0x1f043fa878692ff 0x26062a183870f0f)))))) (q (q (q (q (q (w 0x205a4c1c6bb0ded 0x1fb438a4985809a 0x7724c3c0030eae 0x115a4c4c2b90596) (w 0x1b4a4c5c7270f5e 0x1b4a4c6c7251002 0x26462a2898f916a 0x9d24c9c7ed0f21)) (q (w 0x1a0c353499584a2 0xb3c0ee49978b36 0x237437642bb8576 0x1c7638f871c9333) (w 0xe9439887fb0f19 0x10d4325856e8e3f 0x1cc639287a10f9a 0x1ffa4cdc0e11035))) (q (q (w 0x1f1c3d9499d8dca 0x245e06289168f67 0x24ca4cfc0db1035 0xc3445149a18196) (w 0x1ffc408853f0da6 0x1ebc39687270f7a 0x107434d84550f56 0xc3625e86750d62)) (q (w 0x10e23d7c6bd0ccd 0x268e33e84bf0182 0x1a9a4d2c5e50c5d 0x15a432849a78b36) (w 0x1b3c21c843504be 0x1c0c25e86b10da6 0x19fc34088311056 0x1ffc3cf867d134e)))) (q (q (q (w 0x1c943f587ab0e5a 0x25bc34d84550f5a 0x209420e835309fa 0x1a14353425f932e) (w 0x97c4d4c81f0e5b 0x68440e425f8b36 0x15ca4d6c27f1357 0x24424d7c1670b76)) (q (w 0x98c19585750bca 0x10d432589af103a 0x1c9c3d187cf086e 0x20842ce859b100a) (w 0xda4411832b135a 0x20ac25e825f104e 0x20c4342881f0d02 0x20cc4d386690cfe))) (q (q (w 0x15d64b78997104a 0x774488c2e90639 0x17943188211047a 0x15d436986cf0532) (w 0x2084358859d0b36 0x207c38184bd135a 0x19a433f88310d0a 0x265c4128833134e)) (q (w 0x1b3c1fa89a48aeb 0x1c9c3df88050a8a 0x1e8e3d087a30e4a 0x6843e689af1039) (w 0xff42a187bf0e4a 0x55440d88170a0a 0x3043258819029a 0x4d43d18437086a))))) (q (q (q (q (w 0xcac4d688210aea 0x20ac38184bd0d62 0x1a143408831103e 0x208c4d386690cfe) (w 0x20cc12f882706d2 0x20944b7859d0b36 0x9fc410425f932e 0x207c0d0881d05e6)) (q (w 0x269c32986850df2 0x97e12f85758b3a 0x14fa2cdc67f0d4d 0xcac43247a391ea) (w 0x17dc1d648f590d6 0x25be31b863107c2 0x18ba4c7c98f0a7d 0x1a924cbc63703e6))) (q (q (w 0x7724d2c6830902 0x1f1c3c549a78d86 0xc8416182ea935b 0x10d24d8c14d0646) (w 0x23f440249b38656 0x1b4c3238438936b 0x1c9c39488050f4e 0xa393c7630ece)) (q (w 0x1c9a38ac7170e2a 0x84418d47178cea 0xfd43174727842e 0x18dc1e485fe8e53) (w 0x10ac36247638c62 0x215c195885a8d8b 0x26e61dd86ce936f 0x1d4a4ddc25104e1)))) (q (q (q (w 0x6740ee49bd8e56 0x1cae3958768937f 0x26ea3b4c98703a9 0x374005498782fe) (w 0x1d5e3ab81d49383 0xe924e1c9b50871 0xac40ee47918f22 0x271e0b1826e938b)) (q (w 0xadc0ee49c98ae6 0x272e41b82b78592 0x200421a86470da5 0xe0a4e6c7250f42) (w 0x27223c3c5450f0e 0x17b42c049c98c96 0x27460108272939f 0x1e224e9c1f504e5))) (q (q (w 0x1e8421b49d58fce 0x17ec2c047258e4a 0x276632486ec93af 0x14fa4edc4bb0869) (w 0xbcc37c49dd897e 0xc3627e830c93bf 0x1be24f0c257052d 0xd242c249e38d76)) (q (w 0x279e012800a93cb 0x150a4f4c0730145 0x11224f5c45711b6 0x68442649ed8692) (w 0x12fc49789a2909b 0x4ec4c7492f883a 0x1aaa4f7c6770556 0xaf44e249f18d0a))))))) (q (q (q (q (q (q (w 0x27ce0fa82d4938b 0xb4e16981d905b1 0x113216cc5751065 0x17941004575884a) (w 0x27de40687ca93eb 0x27e628882e30dd9 0x18c24dac9b50da5 0x6224fdc6370792)) (q (w 0x9c419180cb03de 0x27f60ac82bf04e6 0x27fe24785db0d55 0x352500c48f120d) (w 0x84057817f13fa 0x27140ee82731376 0x1aa424589fd84a2 0x1642501c2e905de))) (q (q (w 0x2712502c45b0c96 0x281e190831d045e 0x352504c6850d51 0x173c3534a0b815e) (w 0x283e24286a8941b 0x1b7c32f81ef04e1 0x8c41904a1183e6 0x2856128827c9427)) (q (w 0x18d250bc4cb0871 0x3ac4894a19882a 0x10541cd4a1b81d2 0x287e3fa8810943b) (w 0x1aa2510ca0304f9 0x1a9a511c6830916 0x7641844a258b8a 0x1a14512430983ae)))) (q (q (q (w 0x1c00280e4944f 0x1a140fa89269453 0x62e514818b0312 0x2882515c65904f9) (w 0x25943e74a2184a2 0x1192517c6d1145b 0x27444dd4a318a36 0x1192519c25113a3)) (q (w 0x10341d6842b0a2a 0x28d6241839b0806 0x1bea03dc4e300f5 0xc7251bc2f30a3a) (w 0x233c21c4a3982a6 0x282c1394a3b914a 0xacc16181dc947b 0x28fe29186fa8567))) (q (q (w 0x6aa520c23d03b9 0x8f41914a43807e 0x23d433c843a948b 0x270c3694a4790d6) (w 0x148c18286fc9387 0x94c0c482709493 0x5641914a4b83b2 0x28863428a20949b)) (q (w 0x2a527c8030fad 0x15c2528c0af0042 0x1f5c3e78595035e 0x200440288030fea) (w 0x244a529c5af0abe 0x286252ac6030c0a 0x192c2ca4a198bca 0x296620a83a294af))))) (q (q (q (q (w 0x1ab252dc5c50d59 0x22bc1c24a5d890a 0xe140da8594915f 0x1f3440187850fae) (w 0x157c19581b5935e 0x1a04342882b103e 0xd5c34e86a70cd2 0x232441388250b6a)) (q (w 0x1ab423384850916 0x6d252fc69f0a6e 0x1a742af832b08d6 0xcac2ed8822836b) (w 0x10f2530c5a90ae6 0x10f606082ab0996 0xc8419182ef0565 0x774159891094c7))) (q (q (w 0x2446531823d0462 0x10f440c8a6582b2 0x1d942ed88230656 0x29843e887e70f4a) (w 0x209440f855f02ce 0x1a0c34288311056 0x297c334867f0d02 0xe140dc857294c3)) (q (w 0x1f5440687830f96 0x28840c785950373 0x19e419581b5103e 0x1a741ab81ad0abe) (w 0x299c2e7882a94cf 0x23242338a5f0b52 0x283c41385370d3e 0x2984354848b104a)))) (q (q (q (w 0x291615e8a4494bf 0x15c2530c7f50f9d 0x17a40b286d7145a 0x24b42b741658ce6) (w 0x1bcc50f87d8925b 0x1f9c3ed4a1f8b22 0x293e52787a08fb7 0x15620dac3570369)) (q (w 0x286a533c4070a36 0x21c3b44a69810e 0x48c07480e7010a 0x2082074c137023e) (w 0x9f23b4c82d14be 0x166617986f90b32 0x28b62bb8a2d0dad 0x10f63d287650879))) (q (q (w 0x1f2c21a86cd0aed 0x1f9c3e845778f3e 0x9cc14789f28d9b 0x844190476584ea) (w 0x271411d832293e7 0x56c50382f705da 0x29ae32f827294bf 0x10ec25680b70dc2)) (q (w 0xbbc5204a6d886a 0x290618e832305d2 0xe140c783530b45 0x1f9c3a88789037e) (w 0x206440b843d009a 0xcac520815902b6 0x1ab423388c90b76 0x20ac41281670b8a)))))) (q (q (q (q (q (w 0x19fc34086831062 0x14dc51286550cd2 0x1d46513881f0d3e 0x20cc2f286b11459) (w 0x206437d86390996 0x152c2a88313062e 0x99a2a8c29902b2 0x26bc3e3864d0ece)) (q (w 0x1f9c21a87d10f4e 0xcac21e84cb0182 0x8c4159464d82ce 0x193440c8a630ecf) (w 0xcac0b3841d0aa2 0x20ac41288270b76 0x119c24288c91062 0x19a433f86810d06))) (q (q (w 0x28942e28a5b0ca6 0x154614c869f0a6e 0x1d423c4c1a704f9 0x2084513881f0aa2) (w 0x1bf441945518ed2 0x1fca3b4c7010ea3 0x1a8c3d3c6d312ca 0x19ac35887010fa3)) (q (w 0x1bf42a583208fcf 0xbbc13e821b0422 0xd5c52b845a92cb 0x1eac3ea8823104e) (w 0x2094406848908fa 0x1f9c35184cb0fde 0x63c0d3882d0b66 0x119c335825104fa)))) (q (q (q (w 0x20cc513c7010d26 0x206414c825112ca 0x20c44e282ef057e 0x20bc141881f0582) (w 0x29be37287ee945b 0x11cc1ab86a308ae 0x18d42e885fe94e3 0x29ce30082310c6e)) (q (w 0x1a4c23684cb0fcd 0x54c514818894eb 0x105431b83210ba2 0x1a4c3f384731046) (w 0x2d44f34a7788a6 0x159253cc44b0892 0x1094333844d0af6 0x134453b86c7104e))) (q (q (w 0x246c13a8a79095a 0x15ee37388310d22 0x28742af83530b29 0x60c01280191056) (w 0x17442c246c7905a 0x16542ae855f1056 0x8c00b8a3506a6 0x10c4083455d84ea)) (q (w 0x17941d7856f1436 0xc8431a8a73026a 0x5942c98603082a 0x1574347882b0abe) (w 0x1f5c3a087cf0d8e 0x1dec3fa881b0016 0x38406e88231006 0x11e44008809100a))))) (q (q (q (q (w 0x29d43f386d3104e 0x16cc2bd88250996 0x86c0d28211105a 0x1c0413e818f034e) (w 0x9440d686930d62 0x206415e82b10532 0x27141778203057e 0x207c16088310cd6)) (q (w 0x596516882f0506 0x10d42f2832507a5 0x20343ff879f0dae 0x11b420e84590f56) (w 0x2bc4a788250996 0x28a4072882700fa 0x147c291851d0a8e 0x1abc279854d117a))) (q (q (w 0xc8434a86530cba 0x84441686f90dfa 0x9f40d3821b034a 0x28b40b2883314be) (w 0x20c440c82ef0cd6 0xb0415f82bd138a 0xa0c40f82510532 0x232c351407d905e)) (q (w 0x1a8c537845882cb 0x1b5e236841d0863 0x944177872704f9 0x772465c283103e) (w 0x3bc14b494f85d2 0x117426e89fc943b 0x25fc45249fd9062 0x1c04451846d145b)))) (q (q (q (w 0x1a2c3488831104a 0xcc40094a6f8d26 0x3a450d804900ce 0x48c40b8089010e) (w 0xc8c09a815b023e 0x11b441280cf1032 0x1c843f787430d46 0x202c40a880d0ef6)) (q (w 0x144434987011146 0x12633685b9016e 0x7bc0fc882b13fa 0x26ec139816302fe) (w 0x209c28881df14de 0xba4071881b03ba 0x6b413e82db05e2 0x232c141881f04a2))) (q (q (w 0x1c86179827c8663 0x1a4c38081651145 0x29bc057827293fb 0x206c229851101ca) (w 0x205c123820094df 0x1d0c36780e90bca 0x2054406877b0ffe 0x1ac40ef88a31016)) (q (w 0xda4529882c9017 0x11e4232882306a6 0x200c3f886a308ce 0x8042f286cf1002) (w 0x16e440584f3047a 0x209435887010996 0x1a4400e88311056 0x195c334868b0d1e)))))))) (q (q (q (q (q (q (q (w 0x5f440c89bb04de 0x374005800d113e 0x206c0ee8a6f104e 0x285416d82f105d2) (w 0x1c8441986930662 0x232c141881f04a2 0x20bc03e827b0663 0x5c00c826e9017)) (q (w 0x3ec14b81dc94a7 0x290418d8159047a 0x281a537c4650a2a 0xe14026881702b6) (w 0x1a8c3fb87c70f16 0x20cc23c832b0d26 0x167437f88230ed2 0x207c1a9846306d2))) (q (q (w 0x271a231c5b90506 0x13421f81bf016e 0x56c40c88170996 0x1d4c3d08a4102b2) (w 0x1fe43f8877b1006 0x16e434987010d46 0x20ac411832b105e 0x1d4c51b88328ea7)) (q (w 0x118c53784670906 0x63c12880e101ba 0x20c433486570ca6 0x20ac34888250d16) (w 0x202c01f81ab0d1e 0x232c0d68283103e 0x118e417807d0662 0x1d4e3a988eb1065)))) (q (q (q (w 0x28a42a5805d0741 0xc7451f86fb0a9a 0x16661288a5f0b32 0x206a077c0ef0225) (w 0x1eac45285111472 0x1c0435187ef101a 0x1d4a3b4c46d0d2e 0x20cc37c859d0b32)) (q (w 0x118c413846d0ed2 0x209401f85b90356 0x1a3c34888311056 0x6b432986690d16) (w 0x63c4658283103e 0x202c417807d0662 0x8401f897888c7 0xcc423189bb04e6))) (q (q (w 0xa0c40f825100fa 0x1f62a88821105e 0xcc635189430871 0x118e2de85b310f1) (w 0x1eaa2ccc5ed0dbd 0xcac22d857313ee 0x24aa2cec55f06ae 0xe42d147538426)) (q (w 0x9e412987528ed3 0x1b5a13cc32304e6 0x196c37c46d78d2e 0xbb450947ab8b4e) (w 0x195433182709017 0x23ae30586f69197 0x24ae32a866304e9 0x27de2e884150c6d))))) (q (q (q (q (w 0x286a38ec71d0005 0x4dc083810900d2 0x281e0f9858680d3 0x9f21c4c04d0711) (w 0x29024f9c2ef13e6 0x28e612889f3138a 0x27124efc65313bd 0x28fe191832105de)) (q (w 0x27e22cbc3570b2d 0xb8c4614a5f8d36 0xc0c49a4a6f8e0a 0x29ce00c8188926b) (w 0xb5253bc4cb0da5 0x60c13a4a7983b6 0x1c144da4a7b8d1e 0x86c13e4a7d8d62))) (q (q (w 0x1aec18186f914ff 0x2a0e38086d69503 0x2a0a542c55f0b25 0x10b450b4a838a22) (w 0x2a1e337841d08da 0x2a2631a85ef0311 0x23aa4e9c9d304e9 0x1a5c5434a8b8a2e)) (q (w 0x1de63bd8778950f 0x9f2546c2e3061d 0x157c2ca4a8f85b6 0x1162549c3571523) (w 0x14444fc897f92fe 0x2a5634d86b10e0a 0x1b4a549c69d1525 0x117254bc6b10e0a)))) (q (q (q (w 0x3540ee84dd03f2 0xba41778021015e 0xc6c139827102b2 0x94434582c1147e) (w 0x200c3eb86c69533 0x11e4400800b1046 0x209c3f386d301ba 0x15ec4128a750996)) (q (w 0x9f401f81a70436 0x1c04349866b04a2 0xbbc54c88310d62 0xafc15889c51032) (w 0x274c13a82730532 0x29d440c457b84a2 0xbc418c8299057e 0x19ac541881b02a6))) (q (q (w 0x1f3c50c857094eb 0x20b441187f50abe 0x69c10d8479100a 0x132c13e87e70da6) (w 0xafc4e2881905de 0x1a4c33582510532 0x18723e7c6b10e02 0x105418d863505de)) (q (w 0x20343e585710bca 0x20b4363855f0faa 0x294c51a836306d2 0x56440c46c7804a) (w 0x192c21a84cb1482 0x200c3d087cd0ae6 0x11e419586a30fe2 0x1f3c13786c71046)))))) (q (q (q (q (q (w 0x209c07180dd0016 0x1a44415882514ea 0x1a4c380857b0d1e 0x2a64418866b0dce) (w 0x22f45148a888af7 0x1bf413a851d0a9a 0xaf44e2821b13be 0x1c8451f831b02a6)) (q (w 0x6b42bd883305e6 0x15722a6c251044a 0x200441188030fae 0x209c3f386d308f2) (w 0x20b44128a750996 0xfc0d3891b0016 0x9a440c82ef04fa 0x94414c82bf138a))) (q (q (w 0x1c0434980af0cd6 0x157654c88310d62 0x77c0bf80491055 0xb6c17482ef03ba) (w 0x38c13e881b104e 0x84005803f01be 0x20c4128855d04e2 0x772024c0af1532)) (q (w 0xba417786cf13ea 0x1f54406831b0ffe 0xda4416855f0b2a 0x20ac3588a3506a6) (w 0x1a8c4a1843e8abb 0x157441184790656 0x5c00e88190996 0x38c00580cb0046)))) (q (q (q (w 0x20ac4128a75104e 0x1a3c348826b04da 0x19ac34987010092 0x2bc05b8a991062) (w 0x86c28e86fc803b 0xfc0a989c501ca 0xbcc3908a3f0636 0x1534057801d1066)) (q (w 0xc6a00ec251044a 0xbbc513426b844a 0xa6415f89c51032 0x10fe07189c084db) (w 0x2a0c0be854d904e 0xbbc412881b03ba 0x9ac34882f105d2 0x19ac128827304de))) (q (q (w 0x9b41128a991062 0x5f61128a991062 0xe14416858f0ae5 0x118441185a70656) (w 0x1bac41386010906 0x209416d827b14ea 0x1a3c348826b1056 0x1ac4024826d0caa)) (q (w 0x1f343f987f51022 0x1f1c3c587f11006 0x119c38086a30fee 0x89454c88310cd6) (w 0x12600e817d0d26 0xbcc4b289c50635 0x124419417d84a2 0x894410801d02fa))))) (q (q (q (q (w 0x6cc0de81b70376 0x2a044c4401d80fa 0x269c37c404984a2 0x173c0c5899482fb) (w 0xfc0a980e5015e 0x1214501872d0642 0x20bc3428a211412 0x1f411281ad1042)) (q (w 0xbac190401d803a 0x19e40dc407d82a6 0xd5c2af8a930656 0x28942e7882d1056) (w 0xfc13e418b8b52 0x1a7433c859c8373 0x62c416882b035e 0x10742d48a250b9e))) (q (q (w 0x119c24588c9104a 0x1a1429b872d0d52 0x6be00e8285105e 0x209a0ddc7f50fb1) (w 0x20bc34281af141e 0x1b5a00ec01d050a 0x137422541af8cde 0x7741778a1284d7)) (q (w 0x772136c2c5056a 0x27f22aec2c5056a 0x30450b457b8cd6 0x76c16b458f8cfa) (w 0x8544f146c783ae 0x197c37c46d78aba 0x1e8620e8a3a8f17 0x19323e3c35708a9)))) (q (q (q (w 0x1dec3a147cd8556 0x1f3e35886ea8e87 0x1f5640f8283105d 0x20aa3ecc01d103d) (w 0x296c2e7882d036a 0x19f42a881bd0d5a 0x28044118a23104a 0x1f6400e87d504fe)) (q (w 0x6cc0c586a6836b 0x2804411846b0aa2 0x1f5413f8a23104a 0x20aa0c5c7d9003a) (w 0x19fc34088310f9a 0x2804411846b0316 0x107433e81591032 0x9fc4108a23104a))) (q (q (w 0x6ce3ec801d0faa 0x119c340864d1055 0x28040da818b1046 0xa6440c855d1062) (w 0xc841918a6305de 0x1544112841d0366 0x208451188250cfa 0x1f6400e87d504fe)) (q (w 0x10f436689ae8317 0x208c416832b0abe 0x20640d9ca0114b6 0x6ca0dac67d02b2) (w 0x6d453188190cfa 0x19fc34088311056 0x62c4138485141e 0x8940db8a23104a))))))) (q (q (q (q (q (q (w 0x1f6413f88210aa2 0x27e200ec01d0faa 0x184c4d3418b8d62 0x1df20d9c6fd0df6) (w 0x6d619a83a51326 0x6de16082790639 0x6220dec5111145 0x26ea13cc01f03ee)) (q (w 0x1a144ca43358d0a 0x154634588e6887b 0x25ca0d1c0530345 0x1a1c4eb464d8d1a) (w 0x1f3634689e48efb 0x22723ecc5ad1525 0x1a4c47247f38d3a 0x200633a8a168feb))) (q (q (w 0x28420c5c69b0315 0x1a4c3f3480d8596 0x6f634d81bc8fcf 0xc3244ec23912b9) (w 0x11a4497430d88d2 0x239e34b895a91cb 0x29c2497c4c513dd 0x19e42bb49438d3a)) (q (w 0x256e3458a6c8aef 0xa2cec69d0b39 0x1c64001471b8e36 0x4e39180128007) (w 0x2b2018c72f0061 0x1d540ea40ad8e6e 0x1c663af824e83ab 0xa32127c761049d)))) (q (q (q (w 0x1e341d2428d8eda 0x1cbe3c783a48e47 0xe9239bc7930749 0x1e5c1d247558f2a) (w 0xf0e3cc83c2874b 0x127a3afc7b5093d 0x1f242b0449f8f6e 0x19463f586508ac3)) (q (w 0xf0a009c8030025 0x200c3af43c39006 0x194640186508ebf 0x1cd23a0c77b0e81) (w 0x1dec01847358ef6 0x2b63bd80ac8063 0x752146c77b0519 0x1fec39141d58ff6))) (q (q (w 0x1d863fe87708e47 0x1ce2397c7fd0e5d 0x1fb43a647398fda 0x1db63f687808e9b) (w 0xa2b0c7ed0ac1 0x1f8c39b40038fc6 0x1cee3dd873a8e6f 0x1c6a3b8c7bb0f39)) (q (w 0x1eec3aa471b8f76 0x1cce3bb87328eab 0x1cfa3a5c7770e95 0x1ddc3a7473f8eee) (w 0x1cf63bb873c8e9f 0x1d1a3bac7770ee9 0x1ddc3ae47478eee 0x93e3bb824e8ebb))))) (q (q (q (q (w 0x62a3bbc6851465 0x1a2c406418b8e0a 0xc36385830c8ef7 0x239a3c0c3a91171) (w 0x16c44a1478d8e0e 0xc4618886d68f1f 0xe8a2cec5ad0b39 0x1b5e20a85d1067a)) (q (w 0x1e4e13a89d314e5 0x9ca3cac1fd0dc1 0x197c36189d305aa 0x5e412a827485ab) (w 0x10542ef83a08f2f 0x1ac1fd83c28f33 0xf0e2f384cd0652 0x9441fdc17704e9))) (q (q (w 0x22623cec68b099b 0x22923dac70f0e12 0xb523dbc69708da 0x101c2a942d58ca6) (w 0x1d4a3e4c51f0f77 0x7340e5827d05fa 0x68430585c90b12 0x47c53481228ea7)) (q (w 0x1682044c1230112 0xc8208fc60b0342 0x48e2ae831105ee 0xc74117823b129d) (w 0xbbc19043118646 0xc442ae822f0fc7 0x1fb6192844e8fd7 0x9c2091c1230639)))) (q (q (q (w 0x1fee52582530042 0xc743bd821303ba 0x27220dbc1b70646 0x19e421b8435016e) (w 0x1aa23fec8f1115a 0x1bea401c6830902 0x1a2c0db480d8d76 0x7e40c441b78582)) (q (w 0x197c13882730042 0x9ca45cc45d0dc2 0x7723fdc2530ff6 0xc6211dc23b045e) (w 0x13dc4a348e785b6 0x251e1298a1c9287 0x257630084f30ded 0x13dc4a188dd0a7d))) (q (q (w 0x13dc29f44af895e 0xbc417988489287 0x25ce2b487e892cb 0x250a4c9c6bf0dc1) (w 0xd8c37144b38966 0x240627389008dc7 0xc7a4a1c0d10895 0xb94376499585f2)) (q (w 0x2726071800a935f 0x1b4a3b7c76f055d 0x279615089d78d6a 0x1e6a462c6911189) (w 0x1e6e1ff87238e46 0x6ca4f7c3051019 0x27d6179831b057a 0x1cc20f0c1e10db1)))))) (q (q (q (q (q (w 0x275a398c5e7065e 0x814542429d853a 0xb0449342098412 0x182c31b49d78d16) (w 0x27f62af856e93f3 0x26ea076c0ed0241 0xc6a090c68b0582 0x105c1ce4a0385e6)) (q (w 0x284e34a8a909423 0x1bfa0f0c1e303c1 0x1a545424a178c16 0x287630585a49433) (w 0x240a510c6111305 0x289e34582cb0bea 0x28ce3aa87df0bd5 0x1682303c7e50c0d))) (q (q (w 0x16823f2c5c70c16 0x6ca51ac60f034e 0x27d617989f5047a 0xc6a51dc2ef0635) (w 0x196c37f4a3f85e2 0x29a649a86fa9497 0x1bba536c6bb144e 0x22fc377c6f10c7e)) (q (w 0x29c617681b28de3 0x8f411882ed02f9 0xafc067892682fb 0x188c36f4a738d22) (w 0xa6416d831a94eb 0x101420783ac9507 0x11341e5834e9513 0x1c064834f8896)))) (q (q (q (w 0x2a4e35f86de9523 0x15ae21a856b0d9d 0x1a144dd87770311 0x2a6e30785a49533) (w 0x7744c485f50dbd 0x2a7e358898e953b 0x1aa2550c5050e06 0x1d52551c68508be)) (q (w 0x1ef2552c50109ee 0xafc18d46f18de2 0x8f411881dc954f 0x2aae51382ec9553) (w 0x2ab63fe82991399 0x43a557c3630759 0x28a558c27704f2 0x10944624ab38466))) (q (q (w 0x2ade19d83a2956b 0xe861d0801b0731 0x10e255cc0c90899 0x2aee29f88f391e6) (w 0xe6a55ec7c50a7d 0x23743744abf806a 0x1ac437448dd8a7e 0x2b0e30986f89583)) (q (w 0x2b162f984e708a1 0x9ca54cc0491531 0x25da563c0cf056e 0x7e419a4ac98bb6) (w 0x1aec0248a990dbe 0x179c2b74a998d0a 0x22a2194c6730652 0x23c433985e7065e))))) (q (q (q (q (w 0x1f8430448a99166 0x1f863398aac8c13 0x9f2281c5030a85 0x14942324aad8332) (w 0x5b60f3816c9597 0x1e8208fc5c9023d 0x191c3e84acd8cde 0x250435147d18c82)) (q (w 0x14fc4c787c10c7e 0x167c16c85a0959f 0xa9436842d98dce 0x2b4e05980fc95a3) (w 0x20256ac7c50fed 0x20605180a5002a 0x2524eec47713b9 0xde21f7c3ef0076))) (q (q (w 0x1a0c2264ad787ce 0x11b420e833095b3 0x2b6e2d886a28663 0x1a1c56ec5ed0db9) (w 0x48e179812295bf 0x25aa136c26d1481 0x1fc449c86a3100e 0x11e4351496b91e2)) (q (w 0x2b8e305817c95c3 0x1da2572c2f30641 0x17bc31c4769806e 0x1b941ab845695cf) (w 0x150645a854095d3 0x116245ac64708b1 0x116246dc53f11b6 0xaac5674aeb8dca)))) (q (q (q (w 0x240a576c671098a 0x184c2ae831b0c46 0x1ac44974aef93c6 0x26344074af18a0a) (w 0x131415588a30d62 0x2bce2fa845c931b 0x236a57acad50d45 0xbb418e4af78d36)) (q (w 0x277257dca4515f3 0x16c44294af595ea 0x109c227484f909e 0x295e52b87f290a7) (w 0x160257ec66b0f1d 0x168257fc5f102fe 0x26ca12fc59f04be 0x1fcc46789b38cf2))) (q (q (w 0x244108809c8fe7 0x2c0e34d88a29603 0x29fa4f3c9e7089d 0x1a744524a7f843e) (w 0x6e612881b8960b 0xfbc07280350141 0xfbe093845f02be 0x1c82583c3f50c69)) (q (w 0x2c260d386190f16 0x277c3908a7f1485 0xbcc22f86fa93bf 0x2c363408a0c9617) (w 0x2832587c9990a7d 0x1a0c2484a0d8cfe 0x1642588c6a70d5a 0x1a9a589c45711d2))))))))) (q (q (q (q (q (q (q (q (w 0x115a58ac67f0bb6 0x2c1a3eec7dd0f66 0x294c0504b078c02 0x269258bc21d0312) (w 0x121c3554b198bb6 0x85415945d58baa 0x53417c831d0dfa 0x29fc4d34b1b9362)) (q (w 0x2c7649a86fd0df6 0x2c7e244833d088d 0x281637289451409 0x18e2590c2110355) (w 0x1042324b23882a 0x1fae0ad87ea964b 0x10da593c0cb14f5 0x442594c4750656))) (q (q (w 0x199a096c127025a 0x8c2254b2b8ac6 0x51c29f4b2d888e 0x11a427e870b097e) (w 0x2cc630986fc965f 0x2cce066833f0891 0x22ea59ac4190aad 0x147c37e407980f2)) (q (w 0x1a1c2cc4b378c22 0x1e5e34787968b33 0x117259cc1f90309 0xb1c3704b3b858e) (w 0x2cfe19e844c967b 0x1bf25a0c5230df9 0x9aa5a1c6110a5a 0x10242ac426b8d12)))) (q (q (q (w 0x112c1e5844c968b 0x1c440a0853e968f 0x2d2e34282729693 0x156a352c4850d49) (w 0x182c16c4b4d8822 0x1714353865505b3 0x2cfe3468b3e969f 0x11fc480c6891201)) (q (w 0x10141d14b51884a 0x2d5609a853e96a7 0x18e25abc5230aad 0xb044874b598486) (w 0x2d76214844a96b7 0x18d2549c5ed1525 0x14544a44b5f8426 0x145c36084aa9293))) (q (q (w 0x2d8e32e86dc96c3 0x1a241e283c9088e 0xf262ee86ac878b 0x1bba5b2c4870d51) (w 0x1aec2cc48df91be 0x2da6202863696cf 0x178a5b5c6150c61 0xdd42324b6d835a)) (q (w 0x10b6216843496df 0x28da5b8c6610afd 0x2ce42bf4b738d76 0x2ce632b86610b0a) (w 0x2b825bac1a10395 0x17c42c14ae18cde 0x1a1c35d8adc96ef 0x986130865095bb))))) (q (q (q (q (w 0x9d2328c5c50b35 0x28825bcc2510d1e 0x17c42c04a218a3e 0x2df60bc8b7896f7) (w 0x2dfe2e680590395 0x4424a3c2ff128d 0x9c25c0c4e300ea 0x242a5c1c17904a6)) (q (w 0x8b40e6490b8456 0xe41bc4b85833a 0x2e1e1cc83a307d2 0xd46011844506a1) (w 0x1f641ab81b10709 0xefc24c83a48363 0x12660128184877f 0x2e260e782110395))) (q (q (w 0x16442ca820d0329 0x2e2e2b188f68b2b 0x1a0c12880cf04e9 0x2e3e25e89cc971b) (w 0x2526269842b1291 0x7725c8c93513c5 0x1b8436e81fd051e 0x1c4c238853e9727)) (q (w 0x7c00a81c4972b 0x8400b81c4802b 0x2b2e2158aca972f 0x259e35882ab12cd) (w 0x150a5ccc2a90da5 0x2e2a5cdc3fd027e 0xb1c36f4b8b8b86 0x16725cec6550cb6)))) (q (q (q (w 0x1f743ec459d883a 0xa9c4c747dd86ae 0x68413e4b9f898a 0x16941a984569743) (w 0x2e962ee86a69747 0x141429f4ba78d0a 0x1a4406883fa9753 0x2ad623f8ab487f7)) (q (w 0x2eae0bb80170395 0x2eb60cf80b301c9 0x11625d7c4f30df9 0x17cc48148ff91fe) (w 0x2ece33282749763 0x2ed6212847f167d 0x2eba5dbc60b13c5 0xf341a64baf8c02))) (q (q (w 0x1ac427e86e89773 0x1f843f88ae09777 0x15123f0c32b0b6e 0x67454d4bbd87fa) (w 0x1a3c1588b82833b 0x291440589c49537 0xbcc4a9480b95f6 0x2efe372895e95f7)) (q (w 0x2f062d083e906e5 0x2f0e346833d089d 0x73a5b4c61116d1 0x95c13e4bc582e6) (w 0x2f26309855c978f 0x2f2e20a84890ab5 0xb625e6c04106e5 0x104431c42d98b8a)))))) (q (q (q (q (q (w 0x184c4f14bcf8be6 0xd461e5835097a3 0x1b5a5e9c67f1205 0x16ac50946d78912) (w 0x28662d58a189427 0xf1258fc68d163d 0x1a1c54943c5878e 0x250e34889429527)) (q (w 0x2e025c2c5c91709 0x1a3c5c14b8182ae 0x6762e4819c9707 0xb523c0c4d70f01) (w 0x1a4454842d58d76 0x22a626388a89523 0x259a578c70315e1 0x1c0c5dd49678cee))) (q (q (w 0x1676235859c9777 0x1cc24e6c6751399 0x1a4456347318cea 0xcc634b8330958f) (w 0x1f424b5c66b12d5 0x1a5c56647d18c7a 0x22e634588b8959b 0x2a72502c69d1409)) (q (w 0x1c345764a9d8d16 0x2636381898c95db 0x2b3a47fc69b11fd 0x11e43f04acf8cd6) (w 0xfbe2a583ee8fc3 0x18e031800500c9 0x19606b800701b1 0x35e29883ab0a65)))) (q (q (q (w 0x2a4206cc2851039 0x1c0c4b345318852 0x259e34d8bba8a67 0x1cc22cec6790b39) (w 0x19bc1984731898e 0x2a462368acc8663 0x2632566c3031611 0x1c34567498d8cee)) (q (w 0x2bf63868afc959f 0x15ca584c1710241 0x2eee2af81670cf6 0x33c1668a6b1249) (w 0x213a5eac68909d6 0x2614411446388c6 0x2616130843a909f 0xd5c2c8895d08a9))) (q (q (w 0x25763eb87ad0ca6 0x11725ebc5dd0b35 0x105424a4bd9879a 0x164224ac5550aae) (w 0x1fb22abc55f06ae 0x1b9422a83830836 0x1fb63fb89ad0fde 0x11724d6c6bb0ccd)) (q (w 0x156a5edc5f50596 0x105424484df02b2 0x1a8c56a854497bb 0x1a741ab845a95ab) (w 0x131c4dc843497bf 0xfea4dcc8b311e2 0xff456a43fb84a2 0x141427f888497c3))))) (q (q (q (q (w 0x211427e8848910b 0x11c42184845910a 0x21260d087208863 0x1e5e06487970a61) (w 0x221620984090759 0x113e32a8661089d 0xece2a183b30a7d 0x244a5f1c4a10a5d)) (q (w 0x190c4ec4be587ee 0x20bc24088268c87 0x2f9e33f883093b3 0x20724ecc9d91049) (w 0x2fae13f8be98bba 0x228c2cdc59b1061 0x9fc40e85dd0e16 0xa0441782e30a0a))) (q (q (w 0x2fbe13f881c97db 0x209a4ecc69f13b1 0x169432a86ab08c2 0x20b40d085cb04be) (w 0x1a6434d86ef0c02 0xb8c385850517da 0x170c2d04bf197de 0x20ba2e1c5630342)) (q (w 0x2fb65f6869317e2 0x238e23388e312d9 0x8a42f582050fb1 0x26943ae87df104e) (w 0x20941d2875503c6 0x1ac425e84b10da2 0x2e6c1fb859b0cee 0xdec47185430766)))) (q (q (q (w 0x12f42cd42058a0a 0x8144118977104a 0x20440dd880f1166 0x9fc18788130f8a) (w 0x2fb440a877917d6 0x816385814105c6 0x1aac3348a9717cd 0x19a6385853f08ce)) (q (w 0x25dc5f384bd1049 0x1aae23388e30d56 0x74c10380a901d9 0x1d7402782290016) (w 0xff41d288170e7e 0x78c4bb882307ee 0x12f425886d1104a 0x141433b86b1125e))) (q (q (w 0x208c02d881681db 0xecc076859a83a7 0x71c00c86ab0a86 0x81441681a1039a) (w 0x2fac334827f0e86 0x1de4187822517de 0x1f1438582e3102a 0x2fb440788b31026)) (q (w 0xa0441785050282 0x78e3408ba481db 0x6563ab874d0329 0x18ba102c48511f5) (w 0x259a103c5f3081e 0x8a634d84fd145a 0x2a187c71d0749 0x9561388a5304aa))))))) (q (q (q (q (q (q (w 0xeb2334c2b31499 0x29c44f184a107da 0x1a2c48188d9079e 0xf3e5138aab0582) (w 0x18e2355c155063d 0x20c441484150bda 0x2f6239fc7010e0e 0x1af4277474d8796)) (q (w 0x278a277c6df08ba 0x16400547579792 0x17340d181cd0ebb 0x73400c81c691b3) (w 0x24be32f895091c7 0x224a3eac7d51039 0x16924a8c6930d2a 0x76c1684a2d937e))) (q (q (w 0x13d43c84a4d83ae 0x24d437f4aab89f6 0x2d2625e8b489737 0xd821b9c03906e5) (w 0xcc23b6c7910eda 0x1c0c45147918e1a 0x175634085d49793 0x1b3a521ca4304f9)) (q (w 0x181a5ecc6b10e02 0x8c1a646078eb6 0x2fae00e881c97cf 0x137434484251659) (w 0x2fb60208378965b 0x2fc60f281eb0ae1 0x1b944a2835714ad 0x1e66244879894af)))) (q (q (q (w 0x2f7a5f9c6b10da1 0x12c452a4bf58dca 0x2fe627e853a97ef 0x2bf201ec03d06e9) (w 0x5b42b74afd89fa 0x180c374416d8ae6 0x1c8c2004bfb8a02 0x1ad414f86d08803)) (q (w 0x12ee25d85448e47 0xb8617082dd0eb1 0x26e25fec2f10641 0x139459d49b9883a) (w 0x27b606689ec89cb 0xe4e1c9838b0b05 0x164a5ffc4190c69 0x632105c20b041e))) (q (q (w 0xcac4774c018ba6 0x127624e87e891df 0x133e39b87b9099d 0xe7c1ce84150925) (w 0x1ee63058a488e6f 0x2b02524c5e90da1 0x8406a4c038e02 0x22e2602c9d70242)) (q (w 0xbcc18e4c078582 0x223c604c2bf02b2 0xe9241fc83f110e 0x141c28686b11372) (w 0x171c20a83989817 0x218c56e885a981b 0x64c489486190c2 0xf3c419419386ba))))) (q (q (q (q (w 0x6ba1aec81f1062 0xf3e00e88290e0e 0x168a607c35d1041 0x13241874c118352) (w 0x2062187c0bf096e 0xe92492c6bb124a 0x1c040d74c13864e 0x26be35c89ae982b)) (q (w 0xc7260bc60f0b4d 0x275c40f4c1985e2 0x1ae414586ec9837 0x307600e88288d73) (w 0x2d9a609cc130869 0x21cc438886b0092 0x275c4314b6790aa 0x2d9e1ae8b66983f))) (q (q (w 0x303a44ccc1f1131 0xf3e06c8283079e 0xf3c60fc70d035d 0xbcc40643cf983a) (w 0x308e17986fa9843 0x2d9a612c35908b5 0xf3c60e84fd01b2 0x28841d64b678506)) (q (w 0x218c43084d309c2 0x196c2bf486190b2 0xc3e05d830e9443 0x309e2b185bf0afd) (w 0x285e4368935142d 0x20cc50b89650639 0x1dfc3b082af03be 0x13fc279845b06c2)))) (q (q (q (w 0xd8614c84fd09f6 0x1140df802d0131 0xabc0a581e103ca 0x1cec39c87730e8a) (w 0x4141b080010186 0x1b6435786b5026a 0xeec1de89b90a8a 0xa0c20e83b1064e)) (q (w 0x10cc0d683cf09fe 0x1fe439a89bd0022 0x1fbc37287f11166 0x1c3435187f70f8a) (w 0xb634b846d0cde 0x7840f4808b0131 0x5ba022c2af03a2 0x7842f5408b83ce))) (q (q (w 0x65c0e885ea8133 0x1b640458099037e 0x1ad42a2814b008a 0x116c3f4837d06fe) (w 0x107438e80bb0156 0x1cd44de84ff0506 0x1f143f786e50ff2 0x1ccc00881b50fee)) (q (w 0x1d1c3ba874f0e96 0x1f7c5558561074a 0x1fc4459802d0eaa 0x11b45b3870d0d46) (w 0x13d433784330d2e 0x30940d683cf09f6 0x1fbc372802d036a 0x445b3870d0d46)))))) (q (q (q (q (q (w 0x11b434b866f083a 0x6b41e784f509f6 0x12f4386842c805b 0xb45b380458cde) (w 0x6b42368697083a 0x2f7c0da402d983a 0x202c419408b8022 0x151409a881f1042)) (q (w 0x1b943e2808b0762 0x11435187ef0fee 0x10745b384bd0e1a 0xa0c23686970cde) (w 0x13d427e84fb005a 0xb660e81ad079e 0x22e41481531035 0x222a04cc4bd0f21))) (q (q (w 0xa0c42c814b93ea 0x20840d683cf09e6 0x6b45f5802d0132 0x28e2016c1ad16ce) (w 0x2084141881f0116 0xf3c016851109fa 0xb60d680d9035a 0x207a0b7c2270f35)) (q (w 0x6fc0b1819784de 0x6440b7845b0056 0xab408289130a8a 0x4164de80b70532) (w 0x20844b289c50631 0x2154611886283a3 0x5bc2a2813503a2 0x116c01581bf044a)))) (q (q (q (w 0x17a448982030322 0x1b4c36c86af0ada 0x1c544f289bd020a 0x13fc27d84f51556) (w 0x1fbc37287f909e6 0x1fc445987f70f8a 0x21a2015c6970d46 0x74082c8590296)) (q (w 0x13cc141802b0297 0x2fc05d81ad079e 0x10d401689b30e62 0x1a8c3f8841d11e2) (w 0xae337869708da 0x302c5ec824f12e5 0x10d44f2802b0d62 0x1fc43f788f11166))) (q (q (w 0x1a5c337841d0d46 0x6b414183cf08da 0x412015c0bb005a 0x1c34082c70117d6) (w 0xf3c27982830056 0x2fc4157402b835a 0x20844b2875082df 0x64c542860109e6)) (q (w 0x1ad40b786d90bd2 0x116c3b6855f0fd2 0x1dd406180010156 0x22cc37289450e72) (w 0x1fbc55583a5115a 0xccc195832f0fe2 0x13d438680450d46 0x107427f84fb09fa))))) (q (q (q (q (w 0xa0c23686970cde 0xac01681ad079e 0x13cc141814a8003 0x11600081ad079e) (w 0x15a406180ab0fd1 0x1ac46058bd90e7a 0x22cc21a8333008a 0x1a8c3f887ef11e2)) (q (w 0x11b434b866f083a 0xb40d68283079e 0xa0c00081050056 0x60d683cf09e6) (w 0x404c81050661 0x6b41e784f30506 0xae0ea876e8003 0x425e8beb1051))) (q (q (w 0x29fc5cd4001835a 0x6b406c8000805b 0xa0c27e8c0e8003 0x20a400081ad079e) (w 0x15445344001803a 0x207c41988310d76 0x6b406c8000808b 0x26ea061c81d0003)) (q (w 0x308c0b882bd0ca6 0x2b2082c251163a 0x41406140ad81ce 0x56448740e79042) (w 0x13cc0734105857e 0x2c6c40c40e79066 0x206c40f80990182 0x208407384f31062)))) (q (q (q (w 0x52e361890a8133 0x25940458c230642 0x26604c84f30186 0x20643eb88f10b1d) (w 0x20b40c78669150a 0x21243908a7f1216 0x1bf432f86c30c02 0x20a440f82f31846)) (q (w 0x11b441080c31062 0xaca0b7c41d0d2e 0xc8418e81918456 0x5ba0c9c15905e6) (w 0x2084419809909fe 0x26ca04cc4f301ce 0x291403e40e791e2 0xaf4176407d8486))) (q (q (w 0x2be20b7c3210646 0x5bc1158235138a 0x6fe4678bde82df 0xbb20e8c1991389) (w 0x75618e8323046a 0x194c32d81f516f5 0xbcc611831b14e2 0x30c41582430ba6)) (q (w 0x174c0ba8b7a83c3 0x13cc0f0883283cb 0x5d45bb40998132 0x26441041e18ba6) (w 0x79e59188648133 0x30820d9c9350365 0x266419809909e6 0xc820f4c2b51215)))))))) (q (q (q (q (q (q (q (w 0xb1415a82ed1216 0x242c3f141d583aa 0x89e48782b50aba 0x2cc204cc0991041) (w 0xabe4c4824f860e 0x249a183c55f0ae1 0x2eb2197c68b0092 0x95c14b827d024a)) (q (w 0x25644e9433383ba 0x94440d8b1d060a 0xcc405b84ff09e6 0x1b4a1b0c0990e26) (w 0x19bc40f8831054a 0xc1437d86af0e26 0x1a8c3f888b31036 0x1c4c236866f0d2e))) (q (q (w 0x26427f84f306c2 0xa0443143619066 0x9bc0fe8b2286fb 0x177c58e81710472) (w 0x20cc41589b31046 0x30c5be82511052 0xcc405b836109e6 0x1c3c35187f111e2)) (q (w 0x19bc20e86970132 0xa0440f436188da 0xd861b0809906ff 0x66400582b71141) (w 0xc1413e80df01b6 0xd8441843b184a2 0xeee309898886c3 0xef62e985ed0b05)))) (q (q (q (w 0xd842798a6d1065 0x10b62af8572879f 0x154640c80c1103d 0x13cc2b0c9ef1035) (w 0x293c2ab456d89fe 0x10744db8857086a 0x159c23686970cde 0x17ae2ef8b228ae7)) (q (w 0x17d411c885d0ae6 0x216443089350c16 0x180436480011096 0x15b44c1880d0502) (w 0x13cc04c8361079e 0x26604c83cf06fa 0x2102157c2af11ad 0x9f21b0c8470762))) (q (q (w 0x24941b0437d833e 0x12f427f84ad0186 0x7321b0c099097e 0x20a21d8c2450bbe) (w 0x53c40c436186c2 0x125404c84cb1036 0x12b434f8453085e 0xcca1e7c4f30132)) (q (w 0x194c0b88935005a 0xb6128892704de 0x272c2b9c9351559 0x712334c2510592) (w 0xd449a81710472 0xada35ac19f04fa 0x94401682c90ae6 0x94435a80e4805b))))) (q (q (q (q (w 0x13cc061802d018a 0x114c1b083cf0232 0xd842658819092a 0x1a7c2798099095a) (w 0x247a016c42f08a6 0xd861818935056e 0x1121e7c13d102d 0x26425684f3005a)) (q (w 0x12f4414402d903e 0x77224ac099008b 0x72435ac22d0472 0x158441841c98bbe) (w 0x125441484ff09e6 0x158606f800a892b 0x1c560a781591085 0x1cc640c81931041))) (q (q (w 0xb424a80c30502 0x20c46108820892b 0x125426582810e67 0xb6016809909e6) (w 0x26ea04cc235134d 0x77224ac68f02f2 0x301217dc30105f6 0xc065ad8159015e)) (q (w 0x1ce60ac82c7121d 0x20ca0f4c1e917f9 0x307c607402d805a 0x1cec38981ae8e77) (w 0x8d4199473b805a 0xcce179831b0456 0xccc16385511521 0x75422988310d76)))) (q (q (q (w 0x30c4108c1f1062 0xb1c199473d84b6 0x20c440c86bb0246 0x12f406184531042) (w 0xb439d873d097e 0x2152091c73b0502 0xa1a39dc871065e 0x1bda001c0030ed6)) (q (w 0xde41f3828787d2 0x278c1f6852e87cf 0x8544c4473d901a 0x103c10386df0c72) (w 0xeb2103c68b0be6 0x18d23a2c5270a5a 0xae44c486b50c26 0x17cc36e86df078e))) (q (q (w 0x20a23a3c68b0d76 0x265c49a474b8e62 0x47c305865b0df2 0x30c07f874a823f) (w 0x20fc435474b8246 0x64c42a475190b6 0xc6c0e887208ec3 0x20dc3b5c2f30486)) (q (w 0x2ec001476d84a2 0x43a585510eda 0x23c421a80110186 0x107434b88a50f5a) (w 0xb4548846d0cde 0xd841218aa68007 0x1cda3a5c85910d2 0x194c0d081c107ce)))))) (q (q (q (q (q (w 0xd84493826f04fa 0x3fc12881050cd2 0x41447a81c18bbe 0x10bc3a5876116fa) (w 0x20821f3c325016e 0xf9c2a882510ed6 0x1a7c22980030052 0x10d454880c30246)) (q (w 0x1a5c45287ad11e2 0x11b4337841d005a 0xf9e3b088588007 0x1cec33489c70aed) (w 0x30243a5457781fe 0x10cc5be87510aee 0xc6a2bbc0ff016e 0xafc48783330296))) (q (q (w 0xdf40e0414b85e6 0x1cda0e0c25106c2 0x314005804100a6 0x228452385df0382) (w 0x52c4348669092a 0x10bc2bb843b064a 0x19bc34f841d08a6 0xf9c06180ff08da)) (q (w 0x26418d414b8186 0x6640b789c50666 0x26612882f30e42 0x1aec34580490dc1) (w 0x20dc265887102df 0x52c40f84ad0132 0x22943d686e511e2 0x11b434b8453035e)))) (q (q (q (w 0x48c01680030186 0x26619788308007 0x2620a5c02d035d 0x52c3878a91016e) (w 0x2a04cc02d0006 0x52e40c80c50196 0x6bc387816f1061 0xc0168099095a)) (q (w 0x1acc3af4003903e 0x10542ef86368133 0x48e091882882df 0x712056c24d0159) (w 0x3942fc818d006a 0x2a0412c892f1452 0x157416283170332 0x1aec0ea83ad0666))) (q (q (w 0x12b4291851f0a2e 0x163c54887331062 0x208439888f10182 0x107422988a50f5a) (w 0x30c12d846d0d2e 0xb60918003005a 0x48e0d085cd1439 0xe00182810059)) (q (w 0x1e7c016c6e50f6d 0x182c11c86308383 0x28ec4a741d58b92 0xb04121824d8636) (w 0xc419432f9612 0x208460d88308007 0x1c1c27e81ae86fb 0x22c03e43e78006))))) (q (q (q (q (w 0xf9c06188291036 0x15de41080030a22 0x207a2fcc66304f9 0x66450a45778aee) (w 0x5ba334c9c505de 0x1cc612185df170e 0x37c399c0db0015 0x2e5a39dc79d0e6f)) (q (w 0x37c4bc474b845a 0x54c0f4890e8ea3 0x1d7e60a800283d3 0x1a2c1608a6b1245) (w 0x20a418088308ec3 0xf9c061837d085e 0x207c41085770ebe 0xc3c38e8c128603))) (q (q (w 0xbaa05dc0bf0176 0xbbc4a740bf846a 0x71460081cc861f 0xadc17d8aac8aef) (w 0x1dae12888a1113e 0x15a43f480ab0e31 0x10cc0da829d17b2 0x1ac4384866f0022)) (q (w 0x1dac40c40118eaa 0x10d426580ab8016 0x1a5c337841d0022 0x46286850708da) (w 0x440daca870155 0x1fbc06188b311e2 0x1c2435187f11372 0x19bc34b846d0602)))) (q (q (q (w 0x37c06d80030d62 0x6d405d80aa8023 0x30c478801106b2 0x1b9422d850d0a0e) (w 0x1a8c3f8841d0fde 0x1a5c00183010e12 0x37c06d866f08da 0x4600185111036)) (q (w 0x4440d873b1061 0x4600185110186 0x2a1c40d80df0295 0xc38480b70a22) (w 0x26240cc81c88157 0x5dc00b89d10572 0x94438e80a901aa 0x35205dc8230d16))) (q (q (w 0x6842e680af1756 0x2ee05d83a4836b 0x726217800d1415 0x2ec0da835f1059) (w 0x2ee28685071046 0xcac4168b8b1055 0x116c1a980bb17be 0x11b434b841d085e)) (q (w 0xc41881c90dca 0x1fbc05584cf01fe 0x141c19883b909fa 0x107405b843b0a1a) (w 0x1c2435187f111e2 0x19bc23686970006 0x4606183010022 0x2ae4c482130389))))))) (q (q (q (q (q (q (w 0xc043848011035d 0xa04008c81f0006 0x20c40f488208177 0x26c20dac81b0187) (w 0x163c41088190486 0x1c0435187f111e2 0x11b434b866f0006 0x72605d841d0022)) (q (w 0x20d442187151221 0x23c42c785110392 0x1a8c3f88281083a 0xc380869708da) (w 0x13f4414866f0022 0x6d441441c98006 0xc28884fd0176 0x2ee000881d0392))) (q (q (w 0x2ec0d741b58ebe 0xd5c4578454835f 0x7060e0843a8393 0x1ce414ec2811041) (w 0x23c421d85511062 0x19bc20e86a30fe2 0x4412d846d0d2e 0x1ce44104301836a)) (q (w 0xcc612d85511062 0x107418087090382 0x44001846d0cde 0xf9c41481b50176) (w 0x17b43438a208383 0x2062180cadf0ba6 0x20aa1acc8310e72 0xcac1afc8310602)))) (q (q (q (w 0x20b21dcc325095a 0xf9e0c781a11432 0x10ce471818d038d 0x159c4ab860107ce) (w 0x90c2ef841502de 0x208c410835f0fb6 0x1a5c45287b11062 0x12b4192825b08da)) (q (w 0x6bc38483b90022 0x2ec0da81c10006 0x1a8c38388288383 0xd7c01687ee86bf) (w 0x19bc34b846d0006 0x1872016c0bb0382 0xcc454841c1880a 0x6bc38487071052))) (q (q (w 0xb40da80bb0006 0x6000881d0022 0x298a001c15300f9 0x168a008c90f0322) (w 0x168a016c5cb1782 0x23b203ec02d0082 0x107454a40bb891e 0x6be000882e8323)) (q (w 0x420dac7371035 0x7ac015401182b2 0x23ca198c20f0057 0xee620e8b2f097e) (w 0x1a9a055c2690155 0x2e9c0d742698b96 0x9cc4c487648877 0x10ee21d881e891f))))) (q (q (q (q (w 0x2bc06a85d31755 0x2624166819916fa 0xde41ce40d5892a 0x15a60ba877c899f) (w 0x16821d8c05b0761 0x269c4a347158c1e 0x5245de471983ba 0x1cee2ef8b888e73)) (q (w 0x1d7e27f814111b5 0x66e116819b0399 0x18d23b5c4190ab5 0x1b6c116876d8c2a) (w 0x6fc4d9476f9312 0x174c2c041bf883a 0x17ec0ee47738bda 0x232c3be81dc8eeb))) (q (q (w 0x73c10889891706 0x1ca23bec1790396 0xd5c2ab83830c02 0x16040118bb88e53) (w 0xe440ce477f8b0a 0x94c4844791970a 0xadc3efc27304de 0x20d650088228fc7)) (q (w 0x140c648379052 0x72c0e681ef005a 0x138c1d6483f8caa 0x10d2421c4d51083) (w 0x87c5c94847925a 0x2f4a424c80d1306 0x67c00548578bea 0x1dbe203876e90b3)))) (q (q (q (w 0x157c39485e5108d 0x27543cf89450656 0x1ca620e89b30f4a 0x211e2f783390b05) (w 0x1d8a03ec1a100f9 0x217615982c30c26 0x16743d688f11309 0x11ac33e841d17be)) (q (w 0x10ec2cec55f0656 0x21a60d0802c90c3 0x22921ffc14907fd 0x12f427e8a97133a) (w 0x172c2f0887890e3 0xa9433e88709117 0x22be020800a90e3 0x239a3f9c41d0fe5))) (q (q (w 0x98c2b848cb8532 0x235e365856e919f 0x157c195859d037e 0x2f7c3d688ad0cfa) (w 0xfa41b9459d883a 0x23ce207863891cf 0x20b40d080df0059 0x20cc34d86b110c2)) (q (w 0x422988c91056 0x195434080bb0792 0xb60d78537174a 0x208447aca951035) (w 0xb60168833083a 0x257443088ad11ad 0xcac34e87290abe 0x2d3c4158823105a)))))) (q (q (q (q (q (w 0x10745d286810176 0x6bc2ee843b0cfa 0x20fa016c831005a 0x19540d088690ed2) (w 0x1ca60f185cb04d2 0x1774229837b1621 0x1a6c4384769835e 0x2c144748a84907f)) (q (w 0x9f42798601031e 0x194c18286fb0df2 0x206a430c69d0cb2 0x1a7443088698ebe) (w 0x20fc4198b4f105a 0x1da44648711097a 0x2e9421d8001083a 0x20ac0d785dd0d5a))) (q (q (w 0xb441081af03c6 0x23241e4402d9062 0x1674394882c907f 0x4229883f06f6) (w 0xdec464459d84b6 0x20b42e587290d5a 0x4229859d0d3a 0x2d3c419459d84b6)) (q (w 0x20fe1e481ae8e53 0x16760d7859d0875 0x1da62ce85370ed1 0x97c30082290e51) (w 0x222c41682690caa 0x1d8c1cb889c8e53 0x15443d047638c6e 0x308c19984f30566)))) (q (q (q (w 0x184c329845315f6 0x18041148833174a 0x19f412d82430ec6 0x1ca434e84bd0ace) (w 0x167441188ed0bc2 0x6bc01687690876 0x8a6203861c805b 0x68447b83910399)) (q (w 0x6bc0f1882a8b3b 0x20fa016c831005a 0x1bb2016c02d08ce 0x13841d641e38c8a) (w 0x17d40ee464589a6 0x1dca394c45d0ddb 0x1d8e3438adf0cb6 0x7723b4c9350e79))) (q (q (w 0x17d412647158e2a 0x1aec199424d8486 0x93422e4333844e 0xccc566855c8f43) (w 0x6bc5eb802c8667 0x26c405f831c805b 0x24e44d140bf829a 0x218632d8598907f)) (q (w 0x19fc35385c51059 0xe261fe838890e3 0x1242445cb151045 0x222c1bd86a9003a) (w 0x19fc229842f103a 0x189c0be488b97ae 0x1be41f6880c82fb 0x24d45e846278d76))))) (q (q (q (w 0x303a167c2cf0576 0xad411d48d78dce 0xbc40a883110642 0x9f43938a4291d3) (w 0x242630685a48e4f 0x190a48fc5f505d9 0xbaa321c249151e 0x249636f831b0bea)) (q (w 0x1d32496c4a10759 0x9424c834d058a 0x17b42df857f0b02 0x6ba4a3c5630d0e) (w 0x247c31841af9116 0x253e571860b176e 0x25761a081830b09 0x60c3a6c74d0699))) (q (q (w 0x222e445882e92cb 0x1af44b9c60d0759 0xb1411e85990c62 0x16042bf83390932) (w 0x20ac34385630bda 0x8f62d4881d0b72 0xc3c3c683f512ad 0x236412c827d05b6)) (w 0x90c13681350342 0x183c2ae824c8933 0x12644148b2302de 0x4998486))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,1013416031178530975),(8,123708011520157),(9,126033025614159698469126149),(10,792726454290980997),(14,1843241),(21,32945590042491546430193692),(22,92915712581717),(24,15975195640698048151559),(30,1035941177416278159),(34,123153691680853),(36,140204712632501),(49,109962438246537),(50,116560313417877),(52,47189460025189667374672626098035130385),(60,4462669916623847844076646281920645),(61,68009641365164960433545370),(62,75264192600716640456868009),(64,515044718053547161499015979150),(68,5801001902343641559859667077931025),(69,106113677393950),(76,126035128804232467466305562),(85,626455393059973521956687487112),(86,130869245478019521155596307),(93,136904298799273),(95,869298093518217373),(97,1013402835562233920),(106,1139536614034677929),(107,1144037465621446814),(108,11275280449),(115,126034243351507530727178313),(116,708130114515592901595869880324),(118,4685909879624235917343),(119,66497856896837421320347796),(121,9224371956933029240979),(130,1013416031178530973),(138,139103590645948),(143,1148545463832150185),(144,139101174407332),(145,1148544912062988457),(150,8228238736214193242252),(165,99515802632220),(178,115759370139584047006679128),(182,59156568563266547544185103954687098884),(183,1071980419862626473),(190,140203370487985),(197,14093884498192089227295),(200,38388006855147505354022943),(201,1148541612990996637),(202,2140029502325107515398),(203,103365100077108),(205,1044931332159897735),(206,127006881996969),(209,1040442026653720711),(215,139095200948309),(216,487338849888236706186831970438570788069413),(217,17114579116),(218,1081374),(219,9335079428127093751968),(220,12752167047),(221,3449191),(222,115457138711705833821421599),(223,31133566511759140646985801),(224,9372022476213258363054),(228,19608222563470349995623340293432573960),(232,869298644079419559),(233,92917927051280),(234,1148547662855119017),(240,125907236135081),(241,115457138711701986336292926),(242,1099004218327802025),(243,71335183659928803625992256),(244,1139534413736255647),(258,139104932864215),(259,9335178528760983527605),(260,108203214755541699464142895),(261,108203214755541699262930991),(275,139101174309024),(276,9372022476214332170414),(285,106115355779217),(286,626467482760945575260440174697),(294,1139541010806177961),(295,140202632143007),(298,9002857884217016131718),(303,9187550532977523703905),(304,8458066897759923964227587458506773),(308,136905574113449),(309,9335065929974743187604),(310,16980123808),(311,103366241058964),(316,125355601207437),(323,1148555358832812231),(326,130870721258093759498174490),(334,12885893173),(343,9408979010358152175775),(345,106115557081245),(347,103915996954781),(349,139100905914525),(359,140204712632477),(361,1135012671898681500),(362,9408969986663605567636),(364,140204444541154),(368,1819524072808636460),(373,106115691282591),(374,140200686117036),(378,108203214782563847118823494),(381,12819202207),(384,1139536614571671721),(387,107598678076773038438522916),(388,1144019871287582878),(390,38388006895679902000398401),(391,12953575596),(392,106115489857681),(404,107599010100150317097787465),(407,139101174407337),(408,274855634311405921422960656412),(409,9408979015305551945897),(410,136901815607460),(423,604183655912936430039030988932),(424,125359158239381),(428,1013416030372855836),(430,106111328813108),(431,930998614074522381114034421848),(432,9408699764637844086932),(437,968384434159108228),(441,963883583378350217),(446,81372182478900),(447,12080586817),(452,812120101421584147895967621137),(457,8707894637619850805385),(464,8560262142083443769477),(466,224306412503116),(472,110512261349521),(473,106390194929471083827011616),(476,2576153251072574496536709065580564),(477,1148557009240957109),(478,1139536612960837796),(479,1837528577726980174),(481,126035128835749417312296977),(482,1139529467276435661),(484,16711876777),(487,79169199546399),(499,13208629956930406563941),(503,4523514670462009017169062422265996),(509,117110136447109),(511,831925025839625061987854589985),(512,3542180230654153293840),(534,107598678058758090038738980),(536,2596448046424512667976128891904082),(537,70126110063690805182537894),(539,12544200349672429617172),(541,761165517469425716),(542,136901345706132),(543,1761412),(548,990910679573102740),(551,1022438075987951764),(552,1148557009039884501),(555,1540282755513507910),(558,139104060407996),(561,1035937876733272169),(583,604172774658078561908974387348),(586,125906699329705),(588,5132024103724983576856319186903127),(590,1022574140041488767624826994738),(591,126941712488478997090025498),(599,2596462901704283057712883156107296),(601,871548477969045275582340005917),(605,871548476862200095464049188896),(614,1098977826223325317),(615,4706088545150464936051577227116678),(626,1139540463197888669),(631,626471413061271037147977580700),(641,871548476862200092715202641951),(664,8412688192242479177875),(665,14020097521897922011165),(672,115154907121677145612091424),(678,1081430),(680,98966516178965),(683,886400735498763035597402202185),(686,139101174472878),(688,10671505540),(692,9335097462319832473769),(693,4237604393010014409053639395205983208064327762),(694,1148556999710728279),(697,1148515773259808937),(698,9002984003701568995476),(699,54408155911284314405404804),(701,38388007003775639510253630),(705,1062977070777794724),(708,1071984270166614182),(711,102763306749625409194074141),(714,7261830582517546880698291272876038),(715,886400735498763035596462563366),(716,139105000005820),(717,16712007804),(718,70126220951343372233474217),(737,130857387729065),(746,136904567349449),(757,1062973220607885481),(764,15235268774),(771,4095636594410358423596),(772,1765480330611507246),(787,140204712779966),(801,14094060140229508710451),(802,139103322218702),(806,8560320698775009566884),(808,16980582631),(820,106115557138601),(850,1121530463204942039),(853,7121298999746992775313),(858,12483698857),(860,115457138711701986000478267),(866,9003029041897000100018),(867,1135011022027219100),(870,3481957),(875,1031448024021803144),(881,9408812373322977894601),(882,3383639),(886,139104127238318),(887,14093889002892771967038),(888,13023977846617617973310),(906,8560329705972452130982),(907,765085634516693075998571724820),(908,77075957791451526288629917),(909,222652312633348),(910,224851335888900),(911,147890354372684),(912,140200686010534),(913,114852675792886373586264117),(914,15384998937023700566036),(915,8486371573100698812584),(916,1139531664621781166),(917,3547445),(918,16712007861),(919,216060075294796),(920,4665511347147453021144332090482857),(921,10671407236),(922,3547409),(923,1302660),(924,871548476862218111511356252177),(925,905319743711641736),(926,77078356061860084581908638),(927,70126147051754541890396281),(928,3547421),(929,3547423),(930,140202699489439),(931,1148557006959190185),(933,788222854663676037),(934,9335007374382420426884),(935,3350823),(936,10671530116),(937,140203236073608),(938,222657145061452),(939,1148557006153957565),(940,222105241501740),(941,224854020571180),(942,905316443633033350),(943,2596440612436530886939045869920287),(944,1139531664957284500),(945,1139536614571450532),(946,623995531359238162279860240532),(947,106115557105821),(948,77078356061860084581761182),(949,1013430876934242449),(950,1062963875161702575),(951,76472860120867794385805481),(952,3318097),(953,9335151505515360886948),(954,1139541013222080686),(955,136901815607429),(956,3547457),(957,139100369068205),(958,9335097462316812542088),(959,604184865318429938479321612437),(960,1139531116745236680),(963,21269757543345609902387198360010915872),(964,127006345150639),(965,140203706007731),(967,38690090862208159234842697),(968,1040450824424513705),(969,73752887527039391577047177),(970,9335178535360200933549),(971,7969952816526467080339),(972,8301994210404135673992),(973,3320778767723590647824),(974,1139510222869659781),(976,1139531664957341865),(977,21270041497080665636292930020198367264),(979,113945981428178700777259068),(981,9408911461310067622054),(983,9335151503865624019122),(985,3514711),(986,1144052852475240513),(987,1540297599323136085),(988,140203236532383),(989,1013431976714764495),(994,3514721),(995,846786653983331405525146026057),(996,1148541614803321039),(998,8560320698775009263749),(999,115457138711705835902189630),(1000,316950433453500798318284529724),(1002,16644473000),(1004,13208332683068834390054),(1005,3481959),(1006,31133566520766339901628454),(1007,9002857884217687482516),(1008,3671433088694405910588113621262409),(1009,9002826355171669549204),(1010,1148544913740734630),(1011,38388007003775639376035900),(1012,124826092412252981700476978),(1013,139103321989265),(1014,34439353320007497334100019086650666873569285840966),(1017,2089338282383977228402261456756809),(1018,115457101795697489711996990),(1021,9003038032051945513128),(1022,8458230324885248585012813404741700),(1024,102763306749625409193877524),(1025,16711868629),(1029,140200686035104),(1030,140204712902846),(1050,16711950408),(1051,16710893640),(1055,129660873218382780596396061),(1056,1013431426824650909),(1057,123709890871453),(1058,1144031963700273247),(1059,1044961021390299300),(1060,9408979025752925913308),(1062,1040437078246555688),(1063,109960826789897),(1065,9003002020299101733012),(1067,1148557009912037549),(1068,92919940923524),(1070,631425590922495838868389363869),(1072,139103590703292),(1076,3204937665693911745695450254688321),(1080,16980582502),(1090,123709689569425),(1093,139096274690133),(1100,9371815265544851914804),(1101,954873080286290009),(1102,1071967223843987592),(1103,99517413433477),(1104,846776247090651269),(1105,115457138711705835902058558),(1106,12618104422856315822165),(1107,6383316631413488566420),(1108,126035239624313445773123661),(1109,14093889002891698135102),(1110,3416421),(1111,13355860100),(1112,1481735960357691462),(1113,3416445),(1114,12618126954048994869335),(1115,21270183535851542844599138460688384032),(1116,9335079442970970595496),(1117,544759509646406076895413289100),(1118,140202833862860),(1119,3383679),(1120,3137917),(1121,2596462903820604222816333502840863),(1122,7969952822025367494789),(1123,119305065365576),(1124,119305065463880),(1125,869291495843684413),(1126,1148557009576755388),(1127,881448370804924729788666912789),(1128,2393557093766823631470802110021652),(1129,4095636601008770613294),(1130,1013431976714764489),(1131,140196054564916),(1132,8523301082347280318610),(1133,2596440612436604691930289309106208),(1134,21270224100671354684636769964616515616),(1135,2596462899286431431994423353262112),(1136,103669669072943054303297556),(1137,1044931881915957381),(1138,316941969718299323909473042461),(1139,1076477972109123721),(1140,139101174227089),(1141,140204511650014),(1142,136903694819497),(1143,881448370657337257603008897060),(1144,3416405),(1145,1062977069167222960),(1146,47757255910770912399081537),(1147,1044962122311188649),(1148,1017869596650700840),(1149,16980582616),(1150,3449173),(1151,945889557894546081319138033751),(1152,9335025395928628043977),(1153,1148557009576886460),(1154,102763159193687218027266068),(1155,16711876809),(1156,1044962121036120230),(1157,106115355779241),(1158,8117540287063462060180),(1159,106115489931424),(1160,12953321629),(1161,3320765255823988736044),(1162,140203773083820),(1163,1098981675319402643),(1164,1098995419684708499),(1165,117110136283270),(1166,106115624304809),(1167,1148557009106772159),(1168,9408979015856314253487),(1169,1139548159443738805),(1170,76473782561646574644363423),(1171,134153036538004),(1172,8560262140434176327816),(1173,124806717800596),(1174,122610379243724),(1175,139104060407987),(1176,7969952819276588228755),(1177,139100368904340),(1178,17114325164),(1179,21270000932260853722454807573319385108),(1180,3514709),(1181,138544975421525),(1182,1044941227764777096),(1183,139102986403949),(1184,3449209),(1185,8117540287063797440645),(1186,3383655),(1187,626467483794048822777889587368),(1188,1139534415481462938),(1189,1139548159779184797),(1190,1144045712428294318),(1191,1148557008771539137),(1192,139653412757623),(1193,106115624149152),(1194,1062977069368320169),(1195,1139538263033618601),(1196,140204176031934),(1197,6896645719727638112269359454502980),(1198,73753035317191153861173381),(1199,12618117935304868028486),(1200,1044941227764793480),(1201,905329639316308104),(1202,626466878703895672112046055589),(1203,14093884498193632993367),(1204,1071984268623085677),(1205,844313797031088026777872433212),(1206,116561655111769),(1207,8781695134059420057773),(1208,16712007769),(1209,131407143452876),(1210,8560262144832491298952),(1211,136904768659657),(1213,86867928686625),(1214,3449175),(1215,14130737436900499054674),(1216,21269757543346214365297005674597974024),(1217,140204713033950),(1219,1099004215777730733),(1220,139100905971886),(1221,1896067126075777094),(1222,314474553264218049226603929629),(1223,21270183535851542438757256940415844384),(1224,21270183535851542438748247541600976928),(1225,1139544860908814523),(1226,9408708775685859311775),(1227,130857454665901),(1228,106692426519498125117997118),(1229,1761310),(1231,1204254),(1232,139100368904325),(1233,102762273731957281459183645),(1234,136904768676053),(1235,140204578291884),(1236,16712007732),(1237,15503515688),(1238,9408979022453182972082),(1239,115457138711701986000461855),(1240,106114684543133),(1241,102762421323925919114084425),(1242,103065649051647038204903484),(1245,134153036538020),(1247,1040433780048076967),(1248,14429503620),(1249,21270183535851542254262790756862754836),(1250,106115557138606),(1252,14429601924),(1254,1032480683002335215376782622780),(1255,9335151507164830122148),(1256,1098981675319574661),(1257,1098977826827509908),(1258,3481929),(1259,139101174407316),(1260,136903760986196),(1261,841834289141892124979080306756),(1262,871548477747684348346891501597),(1263,9408942985957367759016),(1264,1126004373065261210),(1265,140204713033918),(1266,114852675792886372512522269),(1267,604181237950603200797040853126),(1268,62870636653085369849487502),(1269,316941969976567255590391824416),(1270,8449599696438547423365),(1271,140204712902815),(1272,136904768684213),(1273,106114818891936),(1274,140202632290485),(1275,1071982620496699568),(1276,1148545463832150192),(1277,130857454641328),(1278,107598678076773038438522948),(1279,136905574064329),(1280,16711950537),(1281,140200686092464),(1282,124825649627337670391423046),(1283,73752924623199418436657316),(1284,16711876789),(1286,16980582629),(1287,136905574064343),(1288,8560194582591139094664),(1289,13208413748962578186278),(1290,12752167078),(1292,13208413752811003355174),(1293,23576857594774246954082331),(1295,21103969179244283554915497800689565758),(1297,16711950549),(1298,16712106215),(1299,140204712566957),(1300,14362591365),(1301,16443228326),(1302,71939646596761015184359593),(1303,107901352330105554903859260),(1304,8302007728900404797638),(1305,4021840617514677665836),(1306,127558852821167),(1307,1148555359034204353),(1308,12953493664),(1309,106115489988783),(1310,73752297262755880201584772),(1311,106115489988767),(1312,12953551008),(1313,1035932379846656168),(1316,940873120095352198417305010221),(1317,1148548762098712766),(1318,864795044384989340),(1320,11074183302),(1321,103366240837765),(1322,38387490413869084560539692),(1323,8376927351593283010995480424947750),(1324,8560302678878136598664),(1325,16711999704),(1326,136904768757975),(1327,115457138711704184554004511),(1328,3449189),(1329,106114684551325),(1330,15101075613),(1331,1013428677844263072),(1334,140204712902837),(1335,314474553190408551085539557407),(1336,140202632290476),(1337,117110941851805),(1338,9335178535360334889137),(1339,940873120095352198416231268381),(1340,9298023808193663434908),(1341,1031423832416747653),(1342,103065612158155590640083004),(1343,16040476847),(1345,106114683756605),(1348,14631444681),(1349,1148555359436939483),(1350,792320315454636805755605614623),(1353,139103590383803),(1354,38388006855147505152696351),(1355,114852638899398225093468220),(1356,9408979025202096021672),(1357,1031430430090764457),(1358,1139548157161939118),(1359,21270224108098389977810386484313161760),(1360,2576175539736011340464119670374431),(1361,136904164696245),(1362,1824027674583752780),(1364,12953534641),(1366,104465551450281),(1367,981902929958609095),(1368,40546078726349731936860903593536077972),(1369,7674633752568625479820),(1370,968391031363379333),(1371,70125667467949770584162437),(1372,73752444949314404689027219),(1373,21270000932261458332952081026183856148),(1374,129662016957052695708631072),(1375,7969930299079227113607),(1376,115457138711705835902189662),(1377,140204511314095),(1378,140204712829133),(1379,959366238379032733),(1380,16711852233),(1381,1148538315999994054),(1383,2535600813381616266739538607964192),(1384,940873120095352198417774813237),(1385,119859250970779),(1386,21270102396309607776060446783033704480),(1387,1035950524204638342),(1388,9187451443338951557268),(1389,930969599633477189230060568649),(1390,140204712960220),(1391,139105000005852),(1392,113643749955258445145481289),(1393,140203236270257),(1394,140200685994144),(1395,1044961021591658672),(1396,15237474527328661594185),(1397,15237542081323072151634),(1398,2535600813381616266737337235669021),(1399,1148557009576534206),(1400,38388006895680449608409117),(1401,139102986404013),(1402,174244678830568306901487189053811697385501),(1403,2596462895357311828775237493342240),(1406,38388007003775089955758153),(1407,9003056068993060610221),(1408,52896666541324006669254792),(1409,115457138711705834291388478),(1411,129754184147025),(1412,1139516820744937641),(1413,1148555358497333441),(1414,2040037),(1415,21270224100671354205007912149505785888),(1416,1121523865598214344),(1417,2393596711475411674350242604179526),(1418,16980582601),(1419,2542568099300901199494519804879232591740412044),(1420,136903627808969),(1422,140202632167596),(1423,8449622216635707965641),(1424,1035925232349929606),(1425,1062977070509400240),(1426,999917878962176135),(1427,1031423832416821381),(1428,102762421346446116274118676),(1429,9224471042172816867506),(1430,9335065929974877429893),(1432,140202632265903),(1433,8117540287063193264261),(1434,1013431976714305681),(1435,140202833731774),(1436,70126147096801536703266948),(1437,1139540462862344349),(1438,9335178535359059861661),(1439,8449581680390569533588),(1440,1148548761964232863),(1441,140201625632927),(1442,8302034751047723122833),(1443,9002984002601856114836),(1444,871547570167862407739535269919),(1445,1121499673456427156),(1446,1013430876934611104),(1447,17114800359),(1448,1139528917520589001),(1449,8560262141533687939208),(1450,106391412554193186776121432),(1451,9408852908468268695711),(1452,1062977069368484009),(1454,9003002018649833898131),(1455,1071986467646464175),(1456,9408852908469007302810),(1457,1139544861982818515),(1458,136905573982409),(1460,1148545462221480112),(1461,1062977069301235887),(1462,9150634525732254580777),(1463,569519521424225367597751271558),(1464,9003074085041039106244),(1465,1148557008301646017),(1466,1044962118485704840),(1468,125906229428372),(1470,125906229469332),(1471,8523301078498788278405),(1472,8301958157414907936913),(1474,127005338443912),(1475,591805464962424588981524570308),(1477,127008962560169),(1478,1121513417351659677),(1479,8458081755156015568616188358983740),(1480,140204713033900),(1481,9335178535359059845294),(1482,871546361242042795309518037024),(1483,792726454291046533),(1484,940873120095352198416700973101),(1485,1148555359906676908),(1486,1139540463332106397),(1487,21270183535851542438757254739848855581),(1488,127006345150633),(1489,846822926517796851447824580695),(1490,16712106153),(1491,16711590057),(1492,871548477969045276132095819807),(1495,140200484135007),(1496,1148557009576632508),(1497,1098994319703179412),(1498,1031442526463664276),(1499,140204712976574),(1501,107598235332395619655786537),(1503,15237555593771624357958),(1505,8449599694789079015572),(1506,8560081978854747472005),(1507,12752216230),(1508,115457101809206639528230974),(1509,1013430876733251744),(1510,117661570236615),(1511,1139538264174731440),(1513,1148557009912430780),(1514,139102516584605),(1515,16980582569),(1516,114852638899400975483502684),(1517,139102986346669),(1518,1013427027637182621),(1519,12618036865563303231561),(1520,174244678830568306901487180046611637338129),(1521,8265145769249180598430),(1522,240187571441019956135555612716),(1523,954875284611965077),(1524,16712015912),(1525,1843368),(1526,126458200178887),(1527,11274821685),(1528,107598678058756990325727277),(1529,114852675801898521180602428),(1530,15237474524030059561033),(1531,2576175538225075449395465706487852),(1532,871548477969045276132096270416),(1533,945824880326280696911385862223),(1535,1071986468787191953),(1537,115457101809208290205089886),(1538,9335007370533055725714),(1539,9335079442971306139816),(1542,8523409190730717511876),(1543,69277554573364),(1544,1044962122311188615),(1547,1040455772025512102),(1548,106115489857695),(1549,139101174136884),(1550,786473),(1552,140204712902849),(1553,140204511576257),(1555,1099008066954502340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755213,get4 s2755213 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755213 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12623c6c25904f9 0x20b4411823d0b52 0x8f60d7888b04b6 0x20b411e894f1065) (w 0x18e211ec1af0b52 0x2aa419c83ad080a 0x207224cc57f0d7a 0x1a1c4e7494f8506)) (q (w 0x261648581cc92f3 0x1664549865b0931 0x168224cc5ed0d0e 0x16e4415499d8c32) (w 0x208c40e8499136f 0x16e442549b98b52 0x1c1c46d484b90b6 0x216e34b841d09fa))) (q (q (w 0x236e44589b9035d 0x17b4554860f0c61 0xad4160884b0aba 0x222c0d785a911b6) (w 0x52c3b0484b847a 0x1d8642d84ad097e 0xeb435f84d31245 0x255c306860f03ba)) (q (w 0x20a420a8bcf02de 0x4d441181a30ec2 0x16a440f8243121e 0x212c11e888b035e) (w 0x1d86160881e8347 0x303c416823d0346 0x25920d1c6c9047a 0x251c2c0857f0582)))) (q (q (q (w 0x214434385630bda 0x15fa11ec5a908c6 0x1dcc2f6817b0e9a 0x10bc41586870ac6) (w 0x16dc11e882d0b52 0x1d36217837b0b7a 0x183c31885ed1055 0x1d3441682430aba)) (q (w 0xdec2de85b7047a 0x6bc2d4842f0346 0x6844b141a39116 0x208c24c882a835f) (w 0x42d580010b52 0x239211ec1a31116 0x18e409a882907ea 0x17b439f826d1646))) (q (q (w 0x207441588191216 0xad400085a91046 0x16ac2d9823d058e 0x1cfe0d1888b0002) (w 0x20ac2ae890b1241 0x1d3615a881d1066 0x1a6084806b00d1 0x16a411e873f0e99)) (q (w 0x222c00085ab0b66 0x8f4160881f0346 0x222c2d8800080d7 0x2782035c1a300d6) (w 0xc3c13e41a38d7e 0x9440d08b09047b 0x12662e884988e7f 0x90c18d8b09061d))))) (q (q (q (q (w 0x17e01a805e8e9b 0x2aa2219c1990865 0xc3c18d87739526 0x212e09082c102fe) (w 0x24223abc2f30ead 0x1ac410485186ca 0x7562fa81d480d7 0x216e0ee89bf1339)) (q (w 0x1afc12f860f03b9 0x1ca212fc5f50cb6 0x1b8432d86bf146a 0xc1e2d783068e53) (w 0x24d4308892d0df5 0x1b842fa85f31722 0x27ba46dc6bb1206 0x187c5c848e58e8a))) (q (q (w 0x243e0f786389213 0x772484c5f51211 0x196c35f8921946a 0x100c2908552925b) (w 0x117435f8774928f 0x1f1a3bac2bb0dc2 0x17f422e47c78d3a 0x2cb215dc2bb03ba)) (q (w 0x174442345fd88fa 0x21462e38850908f 0x300a2d7c5af1775 0x19ac5ec49658d26) (w 0x2576347895c933b 0x155a4dcc6771731 0x1a645fd45578d3a 0x1c6615b8718937b)))) (q (q (q (w 0x2b42056c0b90159 0x11ac0df40b98cee 0x97e2e2825e837f 0x2e3a3bac6870ee9) (w 0x1a7452b49c78cea 0xee623483b89397 0x16723f9c4690fe5 0x1a74589459d8b9a)) (q (w 0x10c634b8430939f 0x6c21afc67106bd 0x4dc04441b18b5a 0x155e2d685568113) (w 0x21721afc69306bd 0x1ddc51e485d858e 0x134c2a949ef84a2 0x1c943eb4a0b8a32))) (q (q (w 0x117435f86ec8e4b 0xfa45e646ed8dc2 0x2fb22e1c5c31716 0x1dbc32247538ea6) (w 0x1d8e0bc84950ec6 0x1a2c46d83bb1721 0x51c40c43bb944e 0x1a2c15c87fa8edf)) (q (w 0x285e5868a9891b7 0x262435a81990399 0x287634589270572 0x20b23efc9890fbd) (w 0x2072510c81d0b66 0x36403549b7936e 0x24d251ec88b08da 0x216a0eacbb703aa)))))) (q (q (q (q (q (w 0x224a522c6b512de 0x2baa447c88f0b56 0xdfc035489389fa 0x1152523c88b08da) (w 0x75441944558b1a 0xfb425383ac949f 0x289c53687471722 0x293c2b2888f135a)) (q (w 0x1f7a1f6c68b04a2 0x16ac41644a78d16 0xfb400047479056 0xfb65238a3d1116) (w 0x1f7e40c814b1265 0x1bbc30085a50082 0xee422c87b31026 0x19bc34b841d09fa))) (q (q (w 0x1ac38480010b52 0x9f416d888b08da 0x20a451e82510342 0x1f7a1dcca4707da) (w 0x20a440d875f097e 0x287417d819d0072 0xee405b89d3094e 0x107412881a104fa)) (q (w 0x28f400085a90d2e 0xfb43848a470d16 0xe6445846d00d6 0xe444587470001) (w 0x291c51e842f01aa 0x2e4c3c8855a8073 0x81c0ae83ad09a6 0x255c49682fb1296)))) (q (q (q (w 0x208c20a88510762 0x1a2c2d4882b0b6e 0x40d0825104fa 0x28f452380390616) (w 0x1ae445846d00d6 0x1a2c4c4899303b9 0x4035874681ab 0x16ac43c406b9116)) (q (w 0x16c444642078b6e 0x28b2103c20710ee 0x76c3078b8506e6 0xe43b1806a86e7) (w 0x1b8201cca3d148e 0x216a035c65b0caa 0x24d413e866304ae 0x139c1d643b98342))) (q (q (w 0x308441943ed89ae 0x2062377c4f309fa 0xc7440b82c7028a 0xc7609a82f111d2) (w 0x206440b82c70621 0xc7440d813b027e 0x13ac59d431d826a 0x1d8e30786368ebf)) (q (w 0x1f343d9c0210891 0xc5c3b143498692 0x2f2c2e387290aba 0x1142428c4dd082a) (w 0x114634486bb0f2a 0x3c40948885013d 0x158c2e0864c81e3 0x1f62e5807c8253))))) (q (q (q (q (w 0x71c47181f90319 0x1e5610981dc8b83 0x1b9445f860111fd 0x150c1a987bd0b4a) (w 0x1b8242dc4fd13d6 0x93431c425f84be 0x10cc2ae48778486 0x1ca412185c3058a)) (q (w 0x2e8a394c4dd10a2 0x224c32386e90c02 0x21e645f86e509fa 0x2c17d817316e9) (w 0x772442c0df01b6 0x53c078488b83ea 0x1adc24f40f180de 0x24020a7c5070842))) (q (q (w 0x22d224fc5f316c6 0x20a235bca5f0a22 0x11cc238882310a2 0x223601c88250d12) (w 0x180416d85f90b4d 0x115c47f88ab06a6 0x224e37288bf08b2 0x1fbc35185a90e51)) (q (w 0x7a440d85111126 0xe441286890342 0x20cc40f86710d2e 0x1ca644684530666) (w 0xd7c2db85c31055 0x20a437788930fde 0x68440f837b0e52 0x114c19988330d2e)))) (q (q (q (w 0x1a2442845c3911a 0x9f44ab830e8e53 0x236442d825907ea 0x1ca44148243063a) (w 0x20942e188230b9a 0xccc41981a10072 0x2a199c88d08a6 0xd0c1d645c3818e)) (q (w 0x1a6c0d088788e53 0x1d7a42dc5c910a3 0x19fc27582c704be 0xe9c1d4852e84bf) (w 0x116621084588a5f 0x1f541bf83331041 0x1db2199c651105e 0x1b6e2ae86db062e))) (q (q (w 0xc6c31c85f5061d 0x2236238882e8edb 0x2cfa1ddc3bb10bd 0x17b419e85d116e2) (w 0x1c2c43148938d12 0x23fe5648822916b 0x2332446c46f111a 0x1574480c3ad09ae)) (q (w 0x252e34486130c22 0x90c481891f0635 0x247e344894f0eae 0x264e41787131042) (w 0xe1a4f5c25b0fa9 0x9f2458c3fd1162 0x1c1c4194a2d8cca 0x21ba4c9c993105e))))))) (q (q (q (q (q (q (w 0x21ca437c8970e16 0x21be43787130e0e 0x159416882911359 0x135c2138add08a2) (w 0x225e3088b908523 0x1cf2472cac511c9 0x1d5c46684d705e6 0x28f629b868908a6)) (q (w 0x2f6c0358c1701a9 0x28f44194a478582 0x135c06a4a4f8e0e 0x24d45c8873d0c26) (w 0x293c42a886f144e 0x1c4c4c9853708a6 0x774293824e949f 0x2d0c16282b5075a))) (q (q (w 0x135c1d64a5785f2 0x2d0c52b890094bf 0x240617c8689158a 0x197c52bc17104e1) (w 0x90c48e892505d6 0x1dcc0c442eb8582 0x28fc068877b8ef6 0xb0417588990242)) (q (w 0x1a24364890110c6 0x226652787071326 0x2a741d682ff1685 0x1d14157824f09ae) (w 0x215443786bb158a 0x264c3898a4f1132 0x93c4c983ba849f 0x28402885e2855f)))) (q (q (q (w 0xfb4205808f0eda 0xc3c5ed817f03ee 0x57c00582470636 0x48451c80c901a2) (w 0xb045ea858b13ae 0x102c3068634811f 0x291c18783ed0bea 0x91c0d480410636)) (q (w 0x324068815f0016 0x23c44889d71472 0x1d341608bd50a6e 0x217c157886f0582) (w 0x1dea047c993049e 0x4841288a3f13a2 0xabc43782c105d6 0x264c127885f011e))) (q (q (w 0x215c176408f8d12 0xa4439e41f78eae 0x2e4a127c689176e 0xb3c526824f07da) (w 0x1a2435d853708a6 0x17d426b8768849f 0x114c1278bd30dc2 0x93e35d85370d12)) (q (w 0xa462fa81f10c69 0xa3c14882cf05a1 0x18444c183e30c4e 0x225c12742af849e) (w 0x28f41578bd30bea 0xf8c148424f811e 0x239412742919306 0x9f40c787dc849f))))) (q (q (q (q (w 0xeb420586da855f 0x287a167c4d709ce 0xeb420586350c02 0x1b7c26b84e70d5e) (w 0xb6c18785f508ba 0x63c11142d18636 0xeb43e580931396 0x17942f9861f060e)) (q (w 0x197c2d4892f0956 0x96407c82cf0cca 0xad42ae8313055e 0x14dc136815f048e) (w 0xd5c0af824705a2 0x9b433d81670abe 0x20cc41588230b52 0x1a2434e8b150d4e))) (q (q (w 0x14dc22980d7108a 0x1c9a06bc871103a 0x1b842fa865f061e 0x13ac12f82c71676) (w 0x35e506868901ae 0xd5c40b884f1161 0x208c2d484fd11d2 0x2b242cd883310e2)) (q (w 0x35e06b86c9103a 0x93c047888d103e 0xb3e5f7882084bf 0x22d442a42d184be) (w 0x93e127825f05a2 0x97e34484eb1679 0x23c12786891749 0xc0435e8728849f)))) (q (q (q (w 0x123447642d195be 0xbfe50b883285d7 0x57a180c08f049e 0x2a742fa862b162e) (w 0x197c13c86df124a 0x110c18d8b4b04de 0x236c45c872d1552 0xb043548bd5036e)) (q (w 0x208450681b78d12 0x14dc180870b04df 0x23c5eb824f011e 0x18441488b90811f) (w 0x23e0478828849f 0x1574376427997d6 0xbe617c8b428523 0x15a435a8b6b03b9))) (q (q (w 0x174c2f6865b0d7e 0xc1e20886348603 0x177c514805f0aed 0x7a43f584330332) (w 0x7a614881d70486 0xeee229868909ba 0x28ea1f1c279011e 0xa4412183e30582)) (q (w 0x9e4047868909ba 0x102e239882287c7 0x24d41d685171019 0x13744198ac508a2) (w 0x15a6384882088a3 0x93c466457788a2 0x178e26e86891066 0x23c41785770ad2)))))) (q (q (q (q (q (w 0xc0416843e387c6 0x13741f1830195be 0x281213cc279011e 0x2bc06943e3975e) (w 0x122420685528ad3 0x1afe0cc855c8aef 0x23a36dc61d0c69 0xe441282791446)) (q (w 0x3565ed80d4811f 0x21ca13cc9011479 0x2021aec6c906ba 0x4ec40c40818be6) (w 0x130c2a246ed8a7e 0x9e442a44c387f2 0x35213cc94f06ba 0x1d14313861317c6))) (q (q (w 0x289c53689351722 0x9e412d835d158a 0x4d4136427988a6 0x12b460387d486bb) (w 0x13f4410835d0a7e 0x1a8c3fb87c504f2 0x23c336881d0b72 0x20a441586970d3e)) (q (w 0x11c4414427981b2 0x93c1d6427984f2 0x21ca127c6891206 0x93e2f6824f1096) (w 0x2084313c2c10fa9 0x1a7c313473d822a 0x93e12788628c4f 0xc6c29f82db1331)))) (q (q (q (w 0x13f41368aa9026a 0x2a4c48186af049e 0x1a2404786270b32 0x12b423885ed0d2e) (w 0x253c39e84e709ae 0x36413c88210d3e 0x8cc0ee424f9052 0x20640a288168467)) (q (w 0x135e45587c684f3 0x93a20dc41b0861 0x4d419044318a6e 0xf941f682d089cf) (w 0x174c1218b590c62 0x22fc26b42d18bda 0x83430443ed8dca 0x8362ab87d90e5e))) (q (q (w 0x1b24373891f181d 0x255c21944d79042 0xb4412185df0522 0x12b457488230d12) (w 0x1f142a1853f07ea 0xccc3f787f7105a 0x14dc047825b06be 0x20cc41086ef08e2)) (q (w 0x208a168c43109ae 0x19b401a878f12c6 0x1254005882b033e 0xb041fd80c9105a) (w 0x23c40f8c1b0e7e 0x10ce21888210dde 0x2084219835d05a1 0x176419e839c85a3))))) (q (q (q (q (w 0x10ce14082d086bb 0x1594336841b1359 0x106e344808f1056 0x94416585731311) (w 0x68449a827c8597 0x12544dd841b02e2 0x94421886890596 0x23c35b81b48597)) (q (w 0x6d645f86e507f6 0x10c416884710d2e 0x10cc40f82cb1066 0x10c0e488228837) (w 0xef43be8325067a 0x19b441581790ba6 0x106c3f786a30c7a 0x207c2388697011e))) (q (q (w 0x1fd2021c4310866 0x1a8c31d863d12fe 0x68413e87ef05b6 0x23c021882d10b6) (w 0x10c416884710d2e 0x207c165883304a2 0x15b441940438866 0x21aa021c04309fa)) (q (w 0x21920e4c86d0b56 0x10a165c86d0b62 0xf941d642d18e8e 0x2d643188781078a) (w 0x125c16585ed0486 0x1262165c5a90d3e 0x2084187827d0d7e 0xcf40f0857f0cc6)))) (q (q (q (w 0x114c16885ed0596 0x16a421885370d12 0x8b43b142cb8086 0xcbc41043c581aa) (w 0x10c4165808f0666 0x20b42d888228597 0x106e1bf82ca87cb 0x262435a8199038d)) (q (w 0x106c0bc84950572 0x10c2d4843105a2 0xb4604783328573 0x2874055892d14e9) (w 0xd418485a5039a 0x75400580df0082 0x2ae0d0825104fa 0xfec34484970f2e))) (q (q (w 0x6741c5844c83ab 0x32450e84a70f22 0xfec34480ab0852 0x1a7c229841b03aa) (w 0xc2c02185a90a6e 0x10e21882b90596 0x127a055cbeb049d 0x75624484dd0d12)) (q (w 0x2ab2127ca0b0759 0xae6332855d0626 0xeea021c0431051 0x10c0558821065e) (w 0xc262f184508597 0x122420a8947049d 0xdfa0eac4dd03aa 0x23c35187ef036a)))))))) (q (q (q (q (q (q (q (w 0xec20dac66d0d2e 0x2f5406a815d0332 0x102c5e581d506fe 0x2ac184882b036a) (w 0x10c26e82cb0616 0x137418041b58e8e 0x6d4055804303ab 0x352127c2d1036b)) (q (w 0x10541e241db83b6 0x101c1b942cb8b9a 0x2f6c2e480d5078a 0x10c0da845309ba) (w 0x2852168c0ab049e 0x137416543018342 0x6d412780ab05a2 0x12b455e40438086))) (q (q (w 0x6d60fb8aee8157 0x2b144a581f713c5 0x20a4411846f01ae 0x2fac40f87d5059e) (w 0x7de021882e81af 0x28a4052803500c1 0xbec10e821302c2 0xff45ed80d5102e)) (q (w 0x14fc2a184ad07ea 0x9441578ae90f7a 0x51c23782ff09fa 0x6dc414882b1032) (w 0x23c22981f704de 0x208c41680d717aa 0x19440fb40d797d6 0x11bc41140d781ae)))) (q (q (q (w 0x19c0258012836f 0x4e0b5832d017a 0x28d42cf896f03b9 0x1be432d86c10d86) (w 0x12e179860b15c6 0x2f4a033c0d114f5 0x12639680491212 0x2f6212847d08c9)) (q (w 0x5ae24283c917d5 0x263a0fbc65708c9 0xf04036424f8556 0x18342308bcc80db) (w 0x3e2137c5a10b46 0x49405982930216 0xb4620a87808597 0x21fa17fc4d311a9))) (q (q (w 0x4944a4430985a2 0x154c18480391106 0x1ab2184c4d30aaa 0x134c33f86dd0c56) (w 0x134c2a983090d7a 0xcb602188248613 0x4942aa43338072 0x2524413412589a6)) (q (w 0x4961848333024a 0xdd2184cb2506e9 0x18ac2328b251242 0x42c035845d0bea) (w 0xeac215894901ea 0x1ae26985530aaa 0x1ac085c039104d 0xbfc092855502ba))))) (q (q (q (q (w 0x1ae26985530832 0x2faa092c4791045 0xb2c17fc45d049a 0x1ac01c88271292) (w 0x2092035c4d30aaa 0x1ac269855305a2 0xb2e16587a080d7 0xd2c0c380271391)) (q (w 0xa4c03f86e10d0e 0x1af41d480f903b2 0x1fe1628af2804f 0x9e03180b3004d) (w 0x56c0ac80650596 0x2524269892302a6 0x1ac241847d0d7a 0x19401340638a2a))) (q (q (w 0x252459a86bd1246 0x134c035848308fa 0xc7a013c2270a2a 0x3d455485f5061e) (w 0x38401382c709ca 0xbfa013c0631292 0x15f40c6406389a6 0x17c035c1cd038a)) (q (w 0x6645148a2b0dba 0xb1418983170aba 0x1af4269892300c6 0x2fac0ad8153004e) (w 0x1ac02980e480bf 0x66413e8a2904b2 0xb1418983170aba 0x18e49186e10dba)))) (q (q (q (w 0x1ae41380391049 0x2fac02f80630d12 0x54c01386bd09a6 0x17e28b8c22804f) (w 0x7a2013c02704d9 0x18e34484dd065e 0x2faa07ac1d517d5 0xd8c232406380c6)) (q (w 0x17f4069826a81f3 0x18a0c3c42508fa 0x3740c3406381ea 0x2fac031832f0022) (w 0x3d606e8c0480c7 0x88a031c0631049 0x11941d683eb07d2 0x61e27085470a9e))) (q (q (w 0x68a0eac32b13f9 0x68e18a890b062e 0x5cc00a824d0401 0x7a61f48634802b) (w 0xc6c187827b0029 0x2c11380fb0346 0xc2c06180dd01c6 0x9c364835901fe)) (q (w 0x244c172811c802b 0x5a426484b71436 0x1cac3a0826700d2 0xf5404187d30e86) (w 0x20b41d6822303aa 0x17cc30f88231056 0x17942ef85d30b92 0x238c49782490b52)))))) (q (q (q (q (q (w 0x80c0cc818704fa 0xa64189855d0572 0x19bc5b98833002a 0x154440d8205105e) (w 0x207c3f58817026a 0x2c11380fb0346 0x10bc07a80dd01c6 0x3fc18580c300c6)) (q (w 0x5601386c906b2 0x2fac00a810b00c5 0x146c24180f8802b 0x3741d0800a804f) (w 0x120c201836301c6 0x20e20883ac80c7 0x2252061c51b1689 0x1b6207ac08f0e06))) (q (q (w 0xdda07cc6d50c76 0xdbc2cf40fb88c2 0x1a8c463410b8c2e 0x19945a3418788ce) (w 0x262c40841a38cb2 0x9ae12b8aa8840b 0x712149ca430642 0x2bc07242b982e6)) (q (w 0x108428387c6858b 0xb462e58b748597 0x24f2172c4850791 0x14744c142ff8bba) (w 0xc5e1ed89128627 0xdd2199c3750179 0x1f4421c434b87c2 0x1454268855486b3)))) (q (q (q (w 0xeac28a833286e7 0xd6633783588667 0x192c256893f0add 0xdde2408ad886eb) (w 0x199a1d0c691088d 0x123422343bb84a2 0x7be0f78a068783 0x1b043618a450b3d)) (q (w 0x23ac30585c90cb6 0x18fc323845a878b 0xe433a889487ab 0x106e34888528807) (w 0x1c82218c19f0389 0x1f82219c251007e 0x193c4e144398996 0x19d438b82670c92))) (q (q (w 0x116e2dc86a288a3 0x23c445688ef0869 0x13042a244618cf2 0x173c4d2449787f2) (w 0x129e01287b2893f 0xaca25bc33d1671 0x12dc59f422f845e 0x132654483a2896f)) (q (w 0x1094012802106ed 0x13a426c83ac804b 0x134e1b78a3086ef 0x2d3226bc6911571) (w 0x1d3c1df44dd89b6 0x2cc08743bf8b2a 0x129407e44e1815e 0x135e21484d689cb))))) (q (q (q (q (w 0x141e33584c517c1 0x151e262813b0a7d 0x51638681450a0d 0x71a283c7fb1551) (w 0x32422545538486 0x2a2b6c6910852 0x23ca058c0210162 0xeac27845738bee)) (q (w 0x13f454f457d874e 0x138c03c45958e06 0x88404a40798752 0x87e10f81dc812b) (w 0x34a06bcbd701ad 0x15a41a74221800a 0x138e2038082869f 0x18e431b81fd043d))) (q (q (w 0x7ec1f7421f851e 0x107455d43ef8c4a 0x241a2d2c4bd0cea 0xacc18f45cb890e) (w 0x9ae135831a863f 0x30622eec48711d9 0x178e4d8814d0ece 0x8be531822f0621)) (q (w 0x1dca2fec40f15cd 0x512304c2310aba 0x17bc613414588f6 0x189631681ce8c3f) (w 0xd6204ac3f10129 0x91c355435992d6 0x1844294898287e3 0x18ae19389da8c4f)))) (q (q (q (w 0x25044d9864115c1 0x14fc3df87c111e2 0x259231dc47b0b6e 0x22cc45f86cf0662) (w 0x1f9c3f887ef0516 0x1a4c35886a30af6 0x14c1b3835c8663 0x18fe1238bfe86bb)) (q (w 0x88227cc4f91225 0x19ac5f942218012 0xf0634183c08c83 0x140a324c6bb1091) (w 0x1a24324450387ee 0x193e48a8b9a8c93 0x13143818677049d 0x188c2c1424f8d62))) (q (q (w 0x174c00b8023039e 0x1e52311c17716fa 0x1f92328c28f03e2 0x51c5cf46658caa) (w 0xd5c27e82048d6b 0x19cc4528186840b 0x20444be894108ce 0x107425e856a830f)) (q (w 0x1ac40c385ab118e 0x13f423386730e06 0x203c45988f10d36 0x1a8a0c3c467040a) (w 0xdb460842058b6e 0xa54057892686db 0x9442b180b50cce 0x2bfc0ee456b8d1e))))))) (q (q (q (q (q (q (w 0x15ac3478563034e 0x16040fe82768ccf 0x1c542c0c68f02fe 0x158c2b58667015e) (w 0x1dfc53d456b84a2 0x199e347818312ba 0x199c4578c110015 0x1ade2b582510ac6)) (q (w 0x8c3bf836d0015 0x158c0bf85810b0a 0x5fe2b5868f04a2 0x2a2c0c60d1799) (w 0x60c005460d8f9a 0x6a4306c60d0d7b 0x15ac2c085a30353 0x16822c0c6b70ac6))) (q (q (w 0x1adc2b585630352 0xdb44ae800a8353 0x15ac2b181a90b02 0x158c2b5860c8353) (w 0xdc61b88c1086db 0x1606005834712e5 0x1b142c086bd0b09 0x167c0d3817f03ba)) (q (w 0x15ac34782510b46 0x158c0d4837106da 0xeb436289208b03 0x2c0c18585068e) (w 0x15ac347825102fe 0xdbc2b1837106da 0x1eba0bfc1a90b02 0x16fc0bf41838856)))) (q (q (q (w 0x6a6153881882ff 0x1a3c18789c5130d 0x20bc06c8820868f 0x111c26c822081b3) (w 0x2621b6c427089a 0xaa04cc41f096a 0x55c59a402b8516 0xdbe3468b2a8517)) (q (w 0x14fc2a184b117c9 0x83c56043718766 0x19bc20143b39606 0x1b60f6806c8807) (w 0x246207dc04101f5 0xaf452b41ed8d22 0x113626d8576883f 0x1c8a02fc6c100bd))) (q (q (w 0x17442fe456b8cee 0x160638086408aef 0xaea1a3c2ef068d 0x19e40ea42bb89da) (w 0x1e6003807883ab 0x116a10fc651043d 0x11d4315445b8cda 0x6d633f81b489db)) (q (w 0x11822d2c4690b49 0x1c4435a44618656 0x17f627f86ec8b7f 0x21e2306c68513dd) (w 0x4dc034462b8d36 0x107447a883280d3 0x20c428f852108da 0x1d4c49441378072))))) (q (q (q (q (w 0x48c3a345218b52 0x274a091c38b0672 0x6841dc80af0cca 0x2c091839906f2) (w 0x1034290805300b2 0x2fac2d48517075a 0x20ca091c37f04a2 0x10742298123152a)) (q (w 0x20c409b800108da 0x14c0cd41238072 0x6421c5c14b056e 0x64601c883108da) (w 0x1d1a206c179108d 0x145c1d6840d023e 0x48c2a481911066 0x4dc5f580010b52))) (q (q (w 0x4c4180411f86fe 0x14641d6840d0e8e 0x2fac000811f1036 0x20aa08fc37f026e) (w 0x16c42db882d02fe 0xdfc08f81239046 0x48c1bf411f8002 0x2c742f889548247)) (q (w 0x29f4400413797d6 0xe2c40c440d8996 0x105409b8833081a 0x2df424a80b70532) (w 0xdfc1288beb0b52 0x37c3ae8884826f 0x20cc0c8881b01b6 0x4dc3a383c50602)))) (q (q (q (w 0x47c091837f1062 0x107434f84030072 0x2fac00085a908da 0x26744608964823f) (w 0x17ac0b785e50c02 0x206c41184cb0a22 0x90c00185b71032 0x20c4000882b020a)) (q (w 0x27dc41140038072 0x26fc10d882d0b62 0x2a6c48582bd138a 0x41401b8254820b) (w 0x5e448581c7039e 0x20840018a9b0d1e 0x47c5f580010b52 0xc3c0b885528007))) (q (q (w 0x2e6a01bc1a10602 0x8c311865b03c2 0x2c0e48a7b0cce 0xc1406d80df0602) (w 0x41612885a90a46 0x7240cf82c516f9 0x48e128830104fa 0x7242d885f103cd)) (q (w 0x8e40e3884d10da 0x414091893502e2 0x2fac00e85a910e6 0xbcc1a3888e820b) (w 0xc08285a9006e 0x4229842f023e 0x19a448e412397d6 0x114c00181050246)))))) (q (q (q (q (q (w 0x47c5f58001085e 0x1bec27987b68007 0x1b9440386d30d5e 0x132c155879f1272) (w 0x154440c82f31002 0x20c4419881f0326 0x107434f84030072 0x400186a108da)) (q (w 0xaac4da410597d6 0x2064358858f0996 0xe4008881f1062 0x11b420e869f0806) (w 0x2fac00080030d42 0xe08f8821020a 0x2a2a082c3390c3d 0x1154560411f8d82))) (q (q (w 0x4de49a8bc68247 0x6464198b690759 0x23dc0ce86550fc5 0x269c10885a08327) (w 0x138c4cb419d8cb6 0x7262d4860b023e 0x10441a6801b039d 0x17c40f081750c72)) (q (w 0x72423182070472 0x131446141c98b52 0x75c53c41e78e06 0xd361fc84ba84ab) (w 0x1e003800900c1 0x295410783d90c0d 0x1c342bd89650a76 0xe2e28e8b24841f)))) (q (q (q (w 0x1a921e2c0c716b9 0x106455944038b9e 0x115628d87ba881b 0xf6e1ed83dd12c9) (w 0xf5e1ec83d712c9 0x198c12b81e503b9 0x10744708bde87b3 0xc2618481f688c7)) (q (w 0x12ee51488851741 0x138e21384d1163d 0x5e454d890b038d 0x148602c8bc48a33) (w 0x148e0d0859d04dd 0x1bea2c7c17b039d 0x2f0a2cec6c10a4e 0x2a241cd45a189b2))) (q (q (w 0xd5c27e8bbe8c0f 0x1a4c3838ae08c3f 0x12d426384008c83 0x198e0d089608803) (w 0xba4187890b0571 0x7fc1e885fe8573 0x17a45f8858083ff 0xcc21e8c8b3115a)) (q (w 0x53c29f87e70202 0x1fdc3e289410962 0xeca080c4fd08e2 0x544190414f89fa) (w 0x2b6c5fa87ee8767 0x199e1a284488ccb 0x8ca334ca7f1485 0x1a042014233847e))))) (q (q (q (q (w 0xc2632b8308847f 0xd061a080590745 0x2a24201c059156d 0x14145874657875a) (w 0x1932350c2e30282 0x1a963308b390032 0x1ad645487bf0699 0xd561fb83550f0d)) (q (w 0x19ac4ce802b0da5 0x2f2a015c7010d62 0x19641ec46b782a6 0x1af616d8b0287b3) (w 0x19bc34a847915b5 0x1b161fb85428d7f 0x199634a84730cc9 0x130429d83b50d9d))) (q (q (w 0x163e02c858e876b 0x141a01ec3eb0079 0x90c160868b0c12 0x141e08a88b887d7) (w 0x207a367c80b103d 0x119c22546d5938a 0x1b6620a87308897 0x7721b9c47d06e5)) (q (w 0x10640524295852a 0x1a8a109c2130ddb 0x21aa377c69708e6 0x199a37dc81f02fe) (w 0xb5440f466789b6 0x268c323899085ab 0x1efc47886750556 0xc8a38ac4bd0a8a)))) (q (q (q (w 0x207a38bc2c107d6 0x85c44547239472 0x87c1cb896305fe 0x23b41908323051e) (w 0x241a10bc5db0486 0x2c34415421f88ce 0x1a7c4638906851f 0x241c411472f9046)) (q (w 0xbcc36382928e63 0x20cc4888a410096 0xa4e10b85db04b6 0x29042a8829908a1) (w 0x12f414987031222 0x1cc4243806b1062 0xa3c0b3872f085e 0x208c10b881d043e))) (q (q (w 0x18c210bc72304b6 0x20da10fc6390452 0x7043184217842e 0x22742ff41c18c72) (w 0x8a620783970c42 0x14029818d05fd 0xacc093815e8527 0x2ec02d8a031846)) (q (w 0x2b5c1e6839c88a3 0x7e453885ff0526 0x18dc10d845105fe 0x176c12182290b82) (w 0x2d3c58688ed0bba 0x57a114cba50ca6 0xc6c54482b30b3a 0x280a149c41705da))))))))) (q (q (q (q (q (q (q (q (w 0x184c17f829303ea 0x8a431c8631072e 0x2ec12185db04b6 0x23b417585dd00d6) (w 0x16545418b0e8453 0x1c0c27e869b0d62 0x20c425e82291066 0x209c03584670cfa)) (q (w 0x177441488ed104a 0x4d405d824305d6 0x1c0c27e8af68177 0x277a114c4bd083a) (w 0x20cc5a786a70cb2 0x209c03588310452 0x209423384871192 0x176c34f8ac9120e))) (q (q (w 0x4d441180bb1046 0x176c39640bb842e 0x2ee05d8823103e 0x1b0429280f306d5) (w 0x56426f855481e7 0xa4e26d890c842f 0x2bd2175c3670731 0x74428c42ed88ee)) (q (w 0x22b43a4816c83a3 0x100c29085fe82db 0x90c2ef8b230b1e 0x6ca17fc41517d6) (w 0x9ac39343678a3a 0x20cc459858084d7 0x5424182fe879b 0x1a5c34a88808807)))) (q (q (q (w 0x1640d784ce88a3 0xcec1d380050bbe 0x20940018826835f 0x10540d78bea890f) (w 0xd9460641af8806 0x1564250855a8807 0xbfe00a82fe899f 0x17ac290858f0bfd)) (q (w 0x2fac00a82430bbe 0xcf436c41af835e 0x1a4420f80370bfe 0x17ac2ef801504a2) (w 0xeb228cc4890486 0x138c1cc8b8706ca 0x1f5a1b2c489067a 0x7f41f38a03079a))) (q (q (w 0xd942ff85c11056 0x207c41888190556 0x4420a80150a32 0x17940b786010bbe) (w 0x121c5f582430bd6 0x1b6a0b7c1af087e 0xc3c1778aa90bee 0xa4a1b2c3a705d2)) (q (w 0x10cc07242938912 0x1adc05785690a6a 0x2f7422684db0526 0x207a149c3a9074e) (w 0xa4c24343a993ea 0x208c0d7816f087e 0x6be48e826a82df 0x262149c2ab06b1))))) (q (q (q (q (w 0x14fc1da820f0236 0x1ac4282857b0d72 0x1fdc3e287ef117e 0x1fc4459899d03d6) (w 0x11dc349866f0d46 0x29cc40f4099897a 0xcbc16085068237 0x694046822283d7)) (q (w 0x2aa415980ee811b 0x1252077c14d0462 0x129c00541d183a2 0xdc3a342238ada) (w 0x209a01bc5a9136e 0x428283cd9336 0x19ac383830b0662 0x29cc41284bd08ee))) (q (q (w 0x2882198c81f1032 0xcc401b817f092a 0xcc640f8819057e 0x113628284fd0799) (w 0x22fc3e283b5041d 0x1fbc3fb81011166 0x1a8c15682a10fe2 0x1c1c34984710fce)) (q (w 0x40626286b10cd6 0x2c1768ab51049 0x206c07180dd0276 0x83e080882701c2) (w 0x17440bf81d11442 0x19ac38386930616 0x74640f844d0662 0x11340e88037041d)))) (q (q (q (w 0x1a4c40f830b0662 0x1f9a01bc66b0e0e 0x20c20e8c57b1196 0x5bc4148823006e) (w 0x24745718b20806f 0x15c4e0420f8636 0x7fc2ff80a10a5e 0x105c31b86350ba2)) (q (w 0x202c4fa812702be 0xac455482bd057e 0x271410d8219034a 0x94415e823d1066) (w 0x696107872080af 0x15c41982f30866 0x944411816f006e 0x171c1b24037903e))) (q (q (w 0x15e179840f0ae6 0x105c1cd80510015 0x7b4221815f115e 0x6242fa805709de) (w 0xc6c51f810d06a2 0xfac0f589d10932 0xb0409089d70e2e 0x94401b868b065e)) (q (w 0xde411816f103e 0xda028c4771049 0x2e740af4057929e 0x198c0d0838f0b46) (w 0x89c43b81c1082e 0x2aa42fa80570bbe 0xba4411816f061e 0xbbc2ae82ef05e2)))))) (q (q (q (q (q (w 0xdc48e894e8383 0x1ccc0af41c18382 0x26141d888e300a6 0x15c2ef82270332) (w 0xb1c2ae82b50462 0x15e411816f0382 0x71a0f5c4c117ed 0x1e220f8c1f103ea)) (q (w 0x53440c41f585de 0x151427f84c51036 0x43a0ffc1350a86 0x19cc43e421b89ca) (w 0x1f45f542278cea 0x289450084850caa 0x156a03ec82914b6 0x45a118c4cf1082))) (q (q (w 0x12ec0c642a1856e 0xda41c8823905a2 0x19642d1852304de 0x68413486ad0caa) (w 0x9a62e2872d161a 0x2c441bd80bb059d 0x9a4396881f0a6e 0x2442137c5c500fa)) (q (w 0x118440c87bf16aa 0x16ec0b3850515e2 0x12f440e882b1036 0xb3c05d80e10e06) (w 0x1ab423388251066 0x1cb440f807d161a 0xb6434182690b8a 0x19fc418826f0caa)))) (q (q (q (w 0x7f42ff407d944a 0x9be27a845884d3 0x1e12156ca09103d 0x1a8215ac38908c2) (w 0x129c5d942c18d62 0x14fa167c94301a2 0xa1c18442d18de2 0x14740fbc65303ee)) (q (w 0xb6626f83c4850f 0x1a6437288bf0245 0x11a425e84348247 0xafc40f42ed883a) (w 0xc264e8881e857f 0x257c137858d11a5 0x2643f3426f88e2 0xcbe23b8707097a))) (q (q (w 0x207a198c60112d1 0xa1c3544351819e 0x184c5af86f8850f 0xb0634c82c086cb) (w 0x4ce09986510139 0x207a1b4c8f109d9 0x33c15043898eee 0xa86182859c819f)) (q (w 0x207a164c2c9103d 0x9c440f417182e2 0x9d613a881e84e3 0x207a1c7c89f103d) (w 0xac440f427384e6 0xaf615e881e8563 0x207a13bc277103d 0x96c06943919142))))) (q (q (q (q (w 0x32e065881e81a7 0x207a062c0c5103d 0x34440f40c98192 0xe6e342881e81a3) (w 0x207a1d8c68b103d 0x1a3c40f43eb8d22 0x5de0bb881e886b 0xb5a128c251103d)) (q (w 0x94c40f42d784b6 0x5e60bc881e84a7 0x6320c2c25b0309 0x96c169418d84b6) (w 0xb36166881e85a7 0x207a226c933103d 0xcd440f44599376 0x129e4d0881e866b))) (q (q (w 0x207a15bc2b7103d 0x27c440f443d887a 0x13b6529881e8977 0x207a283c95b103d) (w 0x1d9440f451993a6 0x14be4c4881e8a47 0x1b1a29ac92b103d 0x1e7440f455584b6)) (q (w 0x15b63fe881e8ab7 0x207a2b9c793103d 0x14c440f41218242 0x1656551881e8a63) (w 0x207a2cec8c5103d 0x6e440f45c5958e 0x171e558881e8373 0x2ce22eecb27103d)))) (q (q (q (w 0x2ad440f45eb84b6 0x18de5be881e8bff 0x207a32acb79103d 0x2f6c40f4659971a) (w 0x1a2e5ea881e8d0b 0x192347c91b103d 0xfec40f406584b6 0x154612d855087f7)) (q (w 0x207a0a5c14b103d 0x123c40f46918e32 0x125624a881e891f 0x207a1b0c361103d) (w 0x183440f46b7922e 0x1ae64ae881e8c1b 0x207a1bfc25b06fd 0x107c40f46c78fbe))) (q (q (w 0x170612d85c0883f 0x207a180c301103d 0x35440f41db83b6 0x126024881e81ab) (w 0x207a2b4c25b0ad1 0xeec40f43a18742 0x135e26b881e8777 0xd3a0f6c1ed103d)) (q (w 0x10cc40f434f84b6 0x106e20d881e8867 0x207a0bfc17f103d 0xd1c40f46238c46) (w 0x64e0c9881e868f 0xdb236dcba7103d 0x96c110436d84b6 0x19e033881e8443))))))) (q (q (q (q (q (q (w 0x207a352c25b0d49 0x10e440f44cd899a 0x88e111881e8873 0x207a12dc25b096d) (w 0x33c40f42cf859e 0xa4e2658292819f 0x2b0225bc9fb0759 0x596380869302ca)) (q (w 0x292378c3610601 0xadc0ab82110432 0x13142a08532814b 0x135414542198e06) (w 0x11fc37144d58a2e 0x191c2df4541884a 0xbfc005463d8c7a 0xbfe06e848301c6))) (q (q (w 0x120c19b82810741 0x20bc17f8821084a 0xbfe21283370782 0x120c1d6851511a9) (w 0xbfe17f8425004e 0x136c1d68425004d 0x13b2013c2ff09a2 0xbec442800b03e2)) (q (w 0x68418080db01be 0xbfe336820483e3 0xf0636085250ded 0xe4e1c9839508c9) (w 0x29da01cc0391061 0x45a1cac6750556 0x764161821b8436 0x17bc2e8857e8587)))) (q (q (q (w 0x5e42c143398672 0x174426444838bb2 0x1456366842c8993 0x13c220fc3eb083d) (w 0x5c2b446e3878e 0x10141d68427167e 0xcf41cf8399078e 0x2c41b747178ba2)) (q (w 0x13c421384a3167e 0x15f41bc8129020a 0x1c5c34684530086 0x163c2b440b18a6e) (w 0xa044f588210486 0x2ed4082c69f0ba2 0x20a4058c0b1104e 0x2cfc00b805c86df))) (q (q (w 0x1b642ac86a502b6 0x10542e8833d15ae 0x1a9459f405d8dae 0x128e19e8059002e) (w 0xeb4201805d0539 0xcf41b784e309b6 0x9c414405d8e2e 0x2b2441780b100ba)) (q (w 0xce436b84f080bb 0x224c12d866100a6 0x14110836d167e 0x174419e868d00ba) (w 0x10a41a480d280bb 0x17422384490cc2 0x1762e8833d0d1a 0xce40298b530759))))) (q (q (q (q (w 0x198421385eb0016 0x1a3422389ed078a 0x2c602e85d1067a 0x17ac005840506b9) (w 0x174419e8429075a 0xeb420282ea8443 0x8842e18b3e84b7 0x2c427484d904b6)) (q (w 0x96e19e85d100ba 0x136412d84a30991 0x174419e805d0162 0x1ae4330859c80bb) (w 0x96e3358ad48163 0x135c2e880b1115d 0xe7a14ec33d00ba 0x2c4005829d006a))) (q (q (w 0xcf42e8805d09ae 0x2c6386883080bb 0x2c44188a2104b5 0xd442d040b188a2) (w 0x27ac1d68279084e 0x123423f84670162 0x17424689ea8163 0x2064262883084b7)) (q (w 0x96c544841b06a2 0x17419e80b1095a 0x1014207841707ea 0x96e02188268163) (w 0x2c602e847f0162 0x158c61386210b3d 0x174419e868d0162 0x2e2a058c05d071a)))) (q (q (q (w 0xa76058805d071a 0x211441d80bf10cd 0x20b205fc6e709fa 0x1ef445f86e903d6) (w 0x2082175c6b10e1a 0xbac2a181350646 0x18b422883f5017e 0x1c3405c899d0ad6)) (q (w 0xaa414c85330d62 0xa7423385e50b02 0x2c40bc805d08fe 0xc3c0ff83208173) (w 0x1f1414088271042 0x119c31680b9100e 0x11fc19e81e107ea 0x2c40bc870d00ba))) (q (q (w 0x26f4260826e8173 0x2fe427e8967029e 0x1f141af8827105a 0x201c37288bf1282) (w 0x1c3422887ff100a 0x158440d40bf8d62 0x150c227813f018e 0x205c40c84fd09b2)) (q (w 0x9be299870d104e 0x259c175c58d08ad 0xd7c413882d09fa 0x1f0437288bf1282) (w 0xeb405f826f0f7a 0x174434680b90afe 0xfd4244847f08ce 0xcf4202840f082e)))))) (q (q (q (q (q (w 0x5ec0bc805d053a 0xf6413e40b98162 0x2bc005803f0336 0x29c441040bf926a) (w 0x2fc5e184a106fe 0x101420785d1075a 0x17419e81e1072e 0x20cc058817b02f2)) (q (w 0x18942c140b98172 0x2c41cb85d10172 0x96c418805d067a 0xeb2058c05d08fe) (w 0x2c441440b9884e 0x122420784050172 0x90c2bb40b180ba 0x2fe01a839c8173))) (q (q (w 0x96e02e84891051 0x2782110c4270441 0x1294538864f05a6 0x24d436084d90942) (w 0x9bc05c819084df 0xcf40f085d10dce 0xcc445b40b98486 0x20b20c8c6b111ba)) (q (w 0x22fc428896705d6 0xa6436987ff0dca 0x64409a831903a2 0xc3c41984fd0d62) (w 0xdfc41082430172 0x1a5c02188310e1a 0x11fc23385d1104e 0x12b412d80b100ba)))) (q (q (q (w 0x2e619e81e10ce2 0x70c116894d0739 0x27aa0c8c6390c5e 0x2e602e848d0172) (w 0xdec01b863701b1 0x17422181c3891a 0x3dc32740b98172 0x3de36085270956)) (q (w 0xeb456b86111495 0x4a4423864d073a 0x1d440028021002e 0x11fc2e8833d01ee) (w 0x17422080b90162 0x243c2c140f7860a 0x2c42e8833d0be2 0x10405f40f781ee))) (q (q (w 0x2c42e8833d017f 0x3dc02e847f058a 0x1744528864c81ef 0xdfc4b188208253) (w 0x614094819f00a6 0x19342bf80210be2 0x4a62e8833d0d1a 0xcf42bc8191129d)) (q (w 0x158c07b80b10ba2 0x21642a940f78252 0xdfc0828821018e 0x31e07b85d1129e) (w 0x31e06380cd0209 0xce4110817b13d5 0x31c2278bc30c9a 0x12342e8833d0d1a))))) (q (q (q (q (w 0x70c05cc0b900ba 0x2fc00540c780ba 0x2e406380c901a2 0x2c62e8833d0162) (w 0x231a05cc9350df1 0x174058842f06f6 0x2c627e810080bb 0x2ea205fc505135d)) (q (w 0xbc0ca40c78276 0x1bc0658116805f 0xc9c1fc838281ef 0x142c28983a48203) (w 0x45e23c8824820b 0x49608b812510e9 0xcac2b683750a0d 0x1e92094c8ad11e2))) (q (q (w 0x2ca419585ad0a2a 0x15941dd41858cf2 0x2c31b82d50852 0xc0413e819f0d1e) (w 0x6461fd83eb04a2 0x5c411c80350861 0x64429189350d1e 0x24120c8c25107d6)) (q (w 0x18dc24180b7064a 0x406e8826832b 0x67c0d0800b0e8e 0x5c411c8521038e) (w 0x2220e1c5df0502 0x2e6c48984f305be 0xf9c509860107ba 0xee413e882d031e)))) (q (q (q (w 0x9442ef81c3126a 0x179c2f4882b0502 0x1acc2f281951056 0x279407c86af0c8e) (w 0x23c445989450da6 0x1fe43f887ef0e86 0x1c3c153866f0502 0x296441440898996)) (q (w 0x8120cac4770bbe 0x25043cc88230816 0x62c0f388111052 0x1c3c40d883305c6) (w 0x10401a88190322 0x1a3c1a8883101be 0xa0434f80d90086 0x70e34b866d1042))) (q (q (w 0x1d1c25e81f110d1 0x107438788290b52 0xe4001846d0002 0x6a40e141d18d2e) (w 0x20c4410828106a2 0xfac13981a98086 0x20ac12881d1104a 0xa0434f80d9092a)) (q (w 0x2dd43a341c39042 0x65409241e78b52 0x132c0f3835908ce 0x8c418870f054e) (w 0x65c40c83b1016e 0xe4418484ed104a 0x37400583fb02ee 0x12540e1882701c6)))))))) (q (q (q (q (q (q (q (w 0xa04128869f01b2 0x57426741959042 0x105412282b70cae 0x20a40e7873b00c6) (w 0x49423b85df00b2 0x384217819508ce 0x374071800b02ee 0x2084140869f01b2)) (q (w 0x205c044881880c7 0x1cec3518245056e 0x177c02c8695039e 0x20cc29a882311f2) (w 0x25ac3f380b71366 0xa6414283590fa2 0x1c3c14081770cda 0x1fc43aa816c8113))) (q (q (w 0x1a8c2af832b0a26 0x254441688230af6 0xc0c2e485df1066 0x8b451581c705b6) (w 0x52c15b82750332 0x132c26384b51032 0x38c33682850112 0x5dc0068251104e)) (q (w 0x2dfa044c70f0502 0x16dc3a388230342 0x18c044416d9056 0x364071800b032a) (w 0x38440d80dd0d3e 0x1d2a031c821104e 0x20c4297855b0332 0x2c0bb816d00c6)))) (q (q (q (w 0x74441380e301ba 0x2084140869f01b2 0x1532031c82b032a 0x22614083fb0086) (w 0x5b6128836104f9 0xd4c2d481930e8d 0x25f423384570d46 0x12b440882231282)) (q (w 0x20cc537818b0a22 0x1c3c415866d02da 0x9441f582750d2e 0x15ec23382228317) (w 0x14441718747095a 0x148c419830114de 0x20c433682990322 0x6a413a81950112))) (q (q (w 0xfac415843f104e 0x2c06d881b04a2 0xa04031882507f6 0x64e410869f01b2) (w 0x64c2e281990315 0xa6400580db1036 0x6a40ca80891062 0x9441fd843f104e)) (q (w 0x208434f80d90502 0x62e4158063104a 0x1444171840b0af5 0x66c41985a90bbe) (w 0x67c12885c502da 0x12b4225857a8327 0x29bc28882e30e8e 0x148c4198301145a))))) (q (q (q (q (w 0xd440d81930322 0x6a40c580df033e 0x224418843f104e 0x18c41283eb07f6) (w 0x1a7c06c882b0cda 0xa64410828104a2 0xd40e54063832a 0xd044114089833e)) (q (w 0xc00084930b62 0x62e412869f08a6 0x202440d87791519 0x209c418858101c2) (w 0xef441987b50286 0x91405c88170316 0x196c2f2862d044a 0x7842c28583039e))) (q (q (w 0x52c3118023002e 0x20b4044800b0d1e 0x5e40bf85d3015e 0xa6403184350c6e) (w 0xa0434f80d9032a 0x1b141d240239042 0x1d6c25984c3154a 0x1a1c14840638eb2)) (q (w 0x1c1c23d8b0e8113 0x20bc41186af0d26 0x12b458684990b32 0x14142ae813b0112) (w 0x10fa044c0151052 0x6044e4407780ee 0xb0c18a82010173 0xbc403580dd00ee)))) (q (q (q (w 0xbbc2ae830f0bf6 0x161c06e80b880ef 0x1174277865b0796 0x17ec34380150dbe) (w 0x1574187807700d6 0x13ac148407785de 0xb6c03b80891032 0x206c179883305de)) (q (w 0x2c3a03bc68705e2 0x1a4c3838051063a 0x7ba044c0151052 0x20bc2ea832317ce) (w 0x12b408686af0112 0x1dd436f82bb00d6 0xba416d875f173a 0x20a428282ef0aba))) (q (q (w 0x206c1798833002a 0xc3c2fd868705e2 0x842b4408980ee 0x117432d84450b0e) (w 0x1942fd86870dbe 0xc3c1a380770112 0x15d2010c2ef0aba 0xc7431d4065802e)) (q (w 0x1c1c03f81c1095a 0x20cc00a88290a0a 0x4a203bc82b104a 0xcac33c88ad0b5e) (w 0x14f458386f28113 0x1abc04487bf101e 0x2f5c25686df103a 0x16a4554807f0bea)))))) (q (q (q (q (q (w 0x208c34c867f0d4e 0x2d94416831d08ce 0x20bc03e867f11f6 0x1414412806b00ee) (w 0x20ac41980151052 0x23ec06b89d880ef 0x1fa044c37b085e 0x19b410287f70156)) (q (w 0x22441786930e0e 0x20ac00a88290a0a 0x20bc46388fa8113 0x20cc18e808900ae) (w 0x22621780151052 0x23ec417847b00ad 0x8403b808908ce 0xb6c00a855d1052))) (q (q (w 0xc3c17482ef05e6 0x205a010c2f11036 0x1d0c40c805501d2 0x2fac40a80110572) (w 0xbc440d82db1146 0x1c04349830f03be 0x8441882f31066 0x92c1464011801a)) (q (w 0x181419489131436 0x298441686eb0abe 0x1ffc40284d3117e 0x134436983ad1012) (w 0xaac3338449095a 0xae41fd8b970036 0x206c17482db1216 0x1ac418781df05e2)))) (q (q (q (w 0x20cc38086930ce6 0x1094010883105e6 0x9c41185b708fa 0x85c40c8beb1056) (w 0x4427985130a16 0x374071827b0016 0x20cc178881b08fa 0x11cc17f401185e6)) (q (w 0x226128841e80ef 0x20444a0807702dd 0xb6c0088827037a 0x1a4c41582f11036) (w 0x20c417988330e02 0x170431c40118042 0x16a43a383f50342 0x1f14238857b03fe))) (q (q (w 0x298c38088a31026 0x2ae349898d1032 0x68441180dd11b1 0x2e641587470b6e) (w 0x37400580590571 0x11ec41180e304f6 0x2ac41380b90af6 0xc3c174890b0112)) (q (w 0x206c00888290a0a 0x8441882db05e2 0x2722044c2f31066 0x209c36a81ed0bfe) (w 0x11ec23889eb1046 0x2504044881d08b6 0x20a428288a31022 0x20bc34987010022))))) (q (q (q (q (w 0xbcc41982ef05b6 0x8441882f11036 0x14445e440119056 0x209c4148699030e) (w 0x200c3548a23105a 0xb6c008807d0d06 0xbc440d82f31066 0x4641580211062)) (q (w 0x226282847b0af5 0x794411881d0b7a 0x20bc2b1868d00ba 0x2faa055c83300fa) (w 0x158c055882903ca 0x174c10f40ab8d1a 0x2ac55485f117d6 0x206c01088310022))) (q (q (w 0xbbc174830f05e2 0x22205cc2f305b6 0x17441788230b62 0x20b405c8829161a) (w 0xc3c16d80110156 0xbc440d82f31066 0x205a008c0211062 0x4fc159820100e6)) (q (w 0x253c587881902ea 0x20bc3498051131a 0x1ac45868aa90be2 0x209425e87030a0a) (w 0xc3c17482ef05b6 0xbcc41982f11036 0xd1c01088310022 0x29941ca88188157)))) (q (q (q (w 0x1ac4375880f1166 0x253a05cc7010d26 0x2e430086310ba6 0xd1c4188aa90be2) (w 0xc3c17988330042 0x4441282db05d2 0x20ba055c0ab1052 0x2342055c0ab161a)) (q (w 0x119c413851106ae 0x20b434c83c905ca 0xcac2a88beb00fa 0x183205cc8190996) (w 0x2ec53280b90daa 0x10e205cc82b104a 0x22cc5328819072a 0x5bc2db8ae10fe2))) (q (q (w 0x20bc3498701104a 0x2e641586b10172 0x4d409d89111031 0x20b423a8699161e) (w 0x35e282807d0176 0x16dc09f81d30cc5 0x2c3c2d489b70e8e 0x20bc3498051065e)) (q (w 0x141438184bd01ae 0x2ac41580b91052 0x20c43588011104a 0xbc4419881b0042) (w 0x4616d82f305de 0x13e2010c4951039 0x8a055c3710a06 0x7f408740b98022))))))) (q (q (w 0x25407e80170c6a 0x29c019800700c2 0x135420c807313d2 0x25ec09c88291032) (w 0x1e1198119026a 0x106424280c30461 0x107441240c382ae 0x119c24588c90f8e)) (w 0x2044256897d0ed6 0x209c28881bd1186 0x20b441481570186 0x61c82f00fa)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,123703179010133),(3,5172509681168324052430725209923615),(8,1581247),(9,126034243265919892595023877),(10,16980385985),(14,1843241),(16,125906698272808),(17,1572985),(18,1121514519010779269),(19,123709488275657),(21,63140905975324750946952262498361131036),(22,92915712581717),(23,2619698892536864374823),(24,15975195640698048151559),(27,106110992842804),(28,8322211925),(30,126457260597391),(33,139102516093015),(34,123153691680853),(36,140204713123892),(37,140203303690433),(40,116556353511513),(43,1144053406526021704),(46,15369674953),(47,140202833830081),(49,479138842848720121840842933182199016718365),(50,73752444958323253210849413),(51,1031441424602669108),(52,5760432131980570209328342092644369),(53,16980295892),(54,1207024624592855044),(59,113643749955258444944171081),(60,68009641239055924328562821),(61,68009641365164960433545370),(62,2040039),(63,139102986444973),(64,5132036476173130536090726915252366),(65,123709689569486),(68,314474553374930040516258545695),(69,106113677393950),(70,8781505959783715446919),(71,16979599447),(74,131402243891334),(76,2596462903820788744305765228453919),(82,557135888794662531743066685492),(85,3925105400284408239174863588223700058899742751),(86,15975249692141054828563),(88,2576175541247426891916886722117661),(92,1564793),(93,16711688264),(94,1013431976379195590),(95,115457138711701986201788447),(97,213721421280235860475947539830380056510495),(98,86321663205428),(99,871548477969045276132095811613),(100,117107988783156),(101,86321663090740),(103,66498779175494311507755060),(104,117107988668468),(105,702643465285042229),(106,139102986289204),(108,16644571304),(115,126034243351507530727178313),(118,4685909879624235917343),(119,8117436684477735870612),(120,68007944125088694094856325),(121,631415919036265033522105000068),(122,9150166094738910617687),(123,66497856775238581174181940),(124,14020102025498287898684),(125,126458401456327),(128,812120101421584154493641629766),(130,1837538473331490847),(133,9408884439714182652111),(138,139103590645948),(139,116556353445961),(141,117110941655092),(143,140203236532443),(144,139101174267956),(145,68623991745300102137103029644802318418),(146,116561655308377),(150,8228238736214193242252),(153,4503162921708420250694875018789000),(155,140200283308198),(162,309521584181288440345229762577),(165,81922609283100),(167,945824880326294207709865238575),(178,314474553374984090860693209176),(181,16711950551),(182,9408600677198899347508),(183,123708011126856),(184,95119098552372),(187,92919806599220),(188,125905424130100),(190,140203370487985),(191,15504023604),(193,9335151503865624060082),(194,255046177048816334215395442708),(195,948327659004351385512732008535),(198,1026915284114505781),(203,103365100077108),(206,77078282337941882249027756),(209,972894631259168916),(210,9408708776786176393350),(215,126456790761660),(216,59489605696771159777096836939048624165),(217,17114579116),(218,140204713124033),(219,109957673066583),(220,12751790132),(221,3449191),(223,3800484193329906098249),(228,77077322990138862961893481),(234,107598382910852910686052425),(237,139102986395700),(241,115457138711701986336292926),(244,1062963875161890992),(245,314474553005990655443782287404),(246,117110606028852),(250,127006546477231),(251,77078060940978702150983880),(255,7139886074004539314990523083317328),(259,1035953272043544681),(260,108203214755541699464142895),(261,108203214755541699262930991),(262,7261414630130764430353781572075593),(263,9408708776786176303238),(265,68009124797776953577947272),(268,314474552489441279634735104029),(269,465521675725584822268471689356),(275,125358553669749),(276,38388006895680451890552864),(279,106113610784913),(281,12483698833),(285,106115355779217),(286,106114818867366),(287,136904567431383),(294,1139541010806177961),(295,314474552489441284032781615133),(296,1466420),(297,12550823988),(298,1135012671898640540),(303,1139548158973976733),(304,8458066897759923964227587458506773),(308,1135037413527748797),(309,1035934029919518888),(310,16980123808),(312,1098981675118133300),(313,1098981675118002228),(314,1098976176620339252),(315,9002857882567748780084),(316,85771571437601),(323,77078208514932941094838472),(325,1013431976714281105),(327,2039908),(328,1139544860908855470),(329,2596457950851078521807337077055508),(330,138001394286764),(336,17114554527),(342,16711876660),(343,470471015927901549889426481225),(344,106115557187636),(345,106115557081245),(346,141574248110178724484604095163747841376273),(347,103915527053364),(350,106115557072948),(351,106115556941876),(352,2596462903820124629991165715292191),(354,117658348593286),(356,103915459944500),(357,103367843513966311968006217),(358,139100905775156),(359,9003002018649833775156),(360,2596462899286431431996622913388576),(362,9408969986661927780404),(363,9298010295745312423989),(364,9003024536647970824339),(368,1819524072808636460),(374,102763306875732796166021188),(378,108203214782563847118823494),(380,140201625657503),(381,12819202207),(383,113643749955258444944179273),(384,127006345076788),(387,1071986468787429552),(388,1098981675117879348),(390,38388006895679902000398401),(391,12953575596),(392,106115489857681),(393,1148557009174143191),(395,28715308972093318854197292),(398,139101173719073),(399,7121298993149788815517),(404,107599010100150317097787465),(406,139096341798996),(407,38388007003775639711555615),(409,69521536649080877033783430),(410,136901815468084),(421,1035942826683719814),(422,871548476862200095463847829536),(423,4949472509238775234879742398201909),(424,117108525670452),(426,21269757558202401678696264630700376096),(431,113647291757143844411080757),(432,9408699758039968940084),(434,1148555359772344495),(435,140202833797292),(436,126034796776346090681770057),(437,968384434159108228),(441,1013430327111753888),(443,121510330744989),(446,81372182478900),(452,136901815214132),(453,9408852906269715611783),(455,95118292983860),(456,846769649215381556),(457,4787215710103102958647505293967497),(458,114852675792889670577594397),(461,16712114228),(464,8117540287063797563444),(466,224306412503116),(468,140202632290356),(472,16980549684),(473,869299193499607185),(474,63145469524914422841368397206182887501),(477,1126034062429536308),(479,3991994021927009293503177106326372914431328262),(480,140203706245335),(481,126035128835749417312296977),(486,704542),(487,79169199546399),(488,8458079279276121550873565743300653),(490,1540298698432110662),(491,14093884498194371059791),(493,14093884498194371043399),(497,8377266573155989247415625047531590),(498,126457259958377),(501,16443416628),(502,8376952117345392167870998744997950),(503,325348661065309071465395822091572322992274),(504,869299194304897169),(509,117109330845748),(511,831925025839625061987854589985),(512,37782474056700813969571856),(517,109959283679319),(518,8301823051074750234764),(534,107598678058758090038738980),(536,792726454156722311),(537,140200685658164),(539,12544200349672429617172),(540,2596457950851595089188197442682909),(541,761165517469425716),(542,136900204724276),(543,1761412),(548,990910679573102740),(550,139098758217780),(552,126458199482487),(554,1013430876934693071),(556,134153036398644),(557,113643749955258444944179241),(560,1032473428561973812063675949092),(561,287233222201082117352451506196),(579,123709421158521),(583,604172774658065048909860995124),(587,871548477895258297637496496160),(590,1022574140041488767624826994738),(591,136904567349461),(595,139098758094900),(599,2596462901704283057712883156107296),(603,1071984269294420144),(605,136904768684084),(614,1098971227744149556),(619,972894630654926900),(622,1013428677710028960),(624,846764701413171340),(626,995397782834733202),(627,106115624206369),(630,103363288014900),(652,1098976177224319028),(663,139100905914420),(664,8412688192242478899252),(665,14020097521897922011165),(672,1148536116775346377),(675,871548477895258300936769232925),(680,85767611654165),(682,1135011021691519029),(683,13208364209366677250121),(686,139101174472878),(692,85771907268661),(697,73752887513523093794529332),(699,125907840344240),(701,38388007003775639510253630),(704,14020097521899533074492),(705,1062977070777794724),(708,1071984270166614182),(714,136904164696116),(715,886400735498763035596462563366),(717,16712007804),(722,316950432568012044034971533332),(735,309521886338924840862033125405),(738,959364588843016244),(739,40546078726348824873525280700976234548),(741,16711868617),(750,1031422181739896884),(753,12953313437),(764,15235268774),(766,871556940486676066683738316831),(767,968391031362986036),(771,8043753304171084284040),(772,139103590424753),(783,124826276893197370785456201),(787,140204712845519),(789,8377209640307959279845652187250775),(798,37782510954694210417598493),(799,1071986468787331217),(800,113643713061762600675221577),(801,14094060140229508710451),(802,139103322218702),(804,1148557008100360405),(808,12819341489),(810,125905088446516),(812,1121513416210751540),(818,38690090862208158765039689),(819,8302007727800557142149),(820,1076486767530885288),(834,139102986281012),(837,139102516387892),(839,117107988676660),(840,9408623198495705374772),(848,2596462902913983667602405120811039),(853,7121298999746992775313),(858,2596457944806191169317160880775200),(859,1098981673708707892),(862,115459463005963822914322519),(863,13872528070709252628553),(867,139097213927452),(870,3481957),(871,140200685862964),(874,106115557081140),(877,16711491636),(881,9298167940976811319452),(882,3383639),(886,8301827554674377605256),(887,113643749955257345633869897),(888,9408879902025063759924),(893,1040437073750261812),(906,2596457943596933294795655662010397),(909,222652312633348),(910,224851335888900),(911,147890354372684),(912,140200686010534),(913,12953321524),(914,13245176624473392578580),(916,1031444175731146949),(917,3547445),(919,16710795336),(922,3547409),(923,1302660),(924,871548476862218111511356252177),(928,3547421),(929,3547423),(931,126459139006569),(939,140204712665277),(940,222105241501740),(941,224854020571180),(944,139101174472756),(951,85768417058849),(952,3318097),(965,140203706007731),(966,12752044179),(967,38690090862208159234842697),(973,3320778767723590647824),(977,21270041497080665636292930020198367264),(979,113945981428178700777259068),(981,9408911461310067622054),(988,140203236532383),(994,3514721),(996,1148541614803321039),(999,115457138711705835902189630),(1000,316950433453500798318284529724),(1005,3481959),(1011,38388007003775639376035900),(1012,124826092412252981700476978),(1014,34439353320007497334100019086650666873569285840966),(1017,255046177048825345263880806473),(1025,16711868629),(1050,16711950408),(1055,129660873218382780596396061),(1057,123709890871453),(1063,109960826789897),(1070,77077581316609641717039261),(1072,139103590703292),(1076,3204937665693911745695450254688321),(1101,954873080286290009),(1107,6383316631413488566420),(1110,3416421),(1113,3416445),(1117,544759509646406076895413289100),(1118,140202833862860),(1119,3383679),(1124,119305065463880),(1127,881448370804924729788666912789),(1129,4095636601008770613294),(1131,140196054564916),(1135,2596462899286431431994423353262112),(1139,1076477972109123721),(1140,139101174227089),(1141,140204511650014),(1144,3416405),(1149,16980582616),(1150,3449173),(1151,16711852104),(1161,3320765255823988736044),(1176,7969952819276588228755),(1178,17114325164),(1179,21270000932260853722454807573319385108),(1181,138544975421525),(1184,3449209),(1186,3383655),(1193,106115624149152),(1196,140204176031934),(1202,14093884498194371297374),(1203,14093884498193632993367),(1206,116561655111769),(1208,16712007769),(1210,8560262144832491298952),(1211,136904768659657),(1212,1139538264443338916),(1213,86867928686625),(1216,21269757543346214365297005674597974024),(1222,314474553264218049226603929629),(1223,21270183535851542438757256940415844384),(1226,9408708775685859311775),(1227,130857454665901),(1229,1761310),(1230,14020097521899533074524),(1231,1204254),(1234,136904768676053),(1235,140204578291884),(1236,16712007732),(1237,15503515688),(1241,102762421323925919114084425),(1244,114852675792889671047356461),(1246,115457138711704185628008527),(1248,14429503620),(1251,1032480683002357733374919475260),(1252,14429601924),(1254,1032480683002335215376782622780),(1255,272378244514564324466952429638),(1258,3481929),(1260,136903760986196),(1262,871548477747684348346891501597),(1267,604181237950603200797040853126),(1273,106114818891936),(1276,1148545463832150192),(1277,130857454641328),(1279,136905574064329),(1280,16711950537),(1282,124825649627337670391423046),(1287,136905574064343),(1288,8560194582591139094664),(1292,13208413752811003355174),(1297,16711950549),(1300,14362591365),(1303,107901352330105554903859260),(1305,4021840617514677665836),(1307,1148555359034204353),(1313,1035932379846656168),(1316,940873120095352198417305010221),(1322,38387490413869084560539692),(1326,136904768757975),(1327,1139532216055480524),(1328,3449189),(1330,15101075613),(1331,1013428677844263072),(1336,140202632290476),(1343,16040476847),(1348,14631444681),(1354,38388006855147505152696351),(1355,114852638899398225093468220),(1360,2576175539736011340464119670374431),(1364,12953534641),(1367,981902929958609095),(1375,7969930299079227113607),(1376,115457138711705835902189662),(1377,140204511314095),(1378,140204712829133),(1380,16711852233),(1381,1148538315999994054),(1383,2535600813381616266739538607964192),(1385,119859250970779),(1391,139105000005852),(1394,140200685994144),(1396,15237474527328661594185),(1398,2535600813381616266737337235669021),(1400,38388006895680449608409117),(1406,38388007003775089955758153),(1408,52896666541324006669254792),(1409,115457138711705834291388478),(1413,1148555358497333441),(1414,2040037),(1415,21270224100671354205007912149505785888),(1416,1121523865598214344),(1420,136903627808969),(1422,140202632167596),(1426,999917878962176135),(1428,102762421346446116274118676),(1432,140202632265903),(1433,8117540287063193264261),(1435,140202833731774),(1437,1139540462862344349),(1440,1148548761964232863),(1441,140201625632927),(1443,9002984002601856114836),(1444,871547570167862407739535269919),(1448,1139528917520589001),(1451,9408852908468268695711),(1456,9408852908469007302810),(1458,136905573982409),(1460,1148545462221480112),(1462,9150634525732254580777),(1463,569519521424225367597751271558),(1472,8301958157414907936913),(1482,871546361242042795309518037024),(1485,1148555359906676908),(1495,140200484135007),(1496,1148557009576632508),(1499,140204712976574),(1515,16980582569),(1519,12618036865563303231561),(1524,16712015912),(1525,1843368),(1550,786473),(1553,140204511576257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755213 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206206bc5ad03a9 0x2f5c40e40e9897e 0x43611d83b281fb 0x207208cc1cf1039) (w 0x5e440e41298486 0x5e61bd803682af 0x24da063c4bf018d 0x19e423a832b07fa)) (q (w 0x11d419582b48303 0x94c14b418b8b76 0x64e17680388323 0x65623884fd0af5) (w 0x66e329865f04e5 0x11cc28683d70fd9 0x20d0c7ef117e 0x141410c41a98b66))) (q (q (w 0x62e0b3818a837b 0x3e615584c501f1 0x20720e0c1cb1039 0x196c47541c392a6) (w 0x9aa0e5c5290216 0xa44126830f03ea 0x66415b407f80fe 0x2c020e7c25104fa)) (q (w 0x2c348806f0032 0x52c06d843d0a32 0x9441cd81b904fa 0xfac2b941d1860a) (w 0x844000809d104a 0x1a443a380910332 0x2c1c785dd00de 0x209c06f80db0296)))) (q (q (q (w 0xc1412880e104fa 0x4b204ec1d1105e 0x1dba096c52d06ee 0x5244bd8817013a) (w 0x19a204ec135028e 0x1a9c5a085a9005a 0x944001882f0736 0x954521402d860a)) (q (w 0x2faa0e8c2510612 0x2c016882507f6 0x38406f80db104e 0x2e6a016c09d1052) (w 0x22f40eb82150952 0x104c06781111176 0xd4426f80090136 0x1d445e828a8013))) (q (q (w 0x137c3768009013e 0x24d417e80068013 0x20bc1cd81b913fe 0x209c00488250006) (w 0x2064071803b006a 0x206c09c813d102e 0x4d404e8829005a 0x1cc270821a800f)) (q (w 0x292004c1d90592 0x9f41398b1d0a92 0x1ce49a82510d52 0xfca04dc419013d) (w 0x3ec204851f0c36 0x2d8424482b7075a 0x209426f82d90226 0x2d4039882f0006))))) (q (q (q (q (w 0x1ce06e88270166 0xfac41780031049 0x37441380730736 0x26c03a806f0016) (w 0xfac243882e8007 0x122416c40738736 0x20bc46486a880eb 0xdec0398075090e)) (q (w 0x20a4005806101ba 0x9dc20682b680c3 0x1bc00c851d12b2 0x94400180611452) (w 0xe00489351052 0x1b044d380930759 0x1e428e8b9b00c3 0x22f45cd40739452))) (q (q (w 0x2c0598b8100c2 0x24001809500e6 0x20a409a80070296 0x205c09c8819013a) (w 0xe016881b027a 0x77400580b30321 0x66400483910336 0x52c1b0816d039e)) (q (w 0x5c421840079032 0x13c13e8935046e 0x205c0018007033e 0xb440d8139027a) (w 0xaba001c13504a2 0x1ee4001400789e6 0x2b4c03d88bc8013 0x24d417e86f70592)))) (q (q (q (w 0x1042d387ab0cb6 0x182c08f80e5007e 0xb60048003026a 0x24d415b88a7032d) (w 0x147c37f40418606 0x44c32988430c2e 0xf3c40d40618b8e 0x145c28f83ad1702)) (q (w 0x18415b86190dfa 0x2bc05986f10082 0x5fc09a8251005a 0x206a016c0090006) (w 0x18640c80418272 0x1bfa016c009005a 0x210c27286170d86 0x1ce03780f7021e))) (q (q (w 0x1cc15b86190df9 0x2c0a588170172 0x1f409a813d105e 0x38c06e851d0006) (w 0x2401680610082 0x20a2004c0091036 0xc0406c402d92f6 0x1f4185802d060a)) (q (w 0x20a2001c0090006 0x3c408740098ede 0x8a020c06f09da 0x52441440738616) (w 0x64580827c80eb 0x9d403782fb056e 0x2c1cd851904e6 0x3fc128882f0296)))))) (q (q (q (q (q (w 0x1d440b80df01b6 0xb60398135005a 0x1cdc048806f0819 0x1cdc065804080df) (w 0x20d2020c06f056e 0xe420e8a9508d6 0x9cc0a580e3104e 0x206c41988250736)) (q (w 0x9442e280ff105e 0x1cc0168041056e 0x89a037c1350006 0x1c140618a23161a) (w 0x1b1c13988310532 0x14dc07f82510296 0x1ba03cc2e30736 0xec01a81b90426))) (q (q (w 0x206c419882f00f2 0xc039802d0082 0x13345f54003826a 0x37c06d814b0016) (w 0x205c1cd813d1036 0xb403980ff105e 0x37c03040038006 0x5c099402d8006)) (q (w 0x4c4095812f00e2 0x74412a82fb091e 0xc2436d8a2300d6 0x205c07080db0016) (w 0xc2c12888190286 0xb40048061026a 0x1cc417839b00fa 0x54c5ab40038006)))) (q (q (q (w 0x5e2ef881c8013 0x3d2016c08f104d 0x1d440b40358e0e 0x10618680388077) (w 0x1da030c3eb059d 0xbdc561406b8d2e 0x1d6013833280df 0xe203bc155045d)) (q (w 0x11d41a640798b4a 0x246128823c80f7 0x402049c69b029d 0x19ac0b2409b88ea) (w 0x27e2358462813b 0x1a82052c4750d69 0x19b41e840af8e16 0x2d638882c08167))) (q (q (w 0x1002061c0cd0259 0x1c3404c40cd897a 0x33e11480388133 0x194c28c82950335) (w 0x11a441f40d98cbe 0x1c0c1ca8807083a 0x98206fc0390d62 0x1a740df80d70d96)) (q (w 0x6c440e843b0abe 0x27c3d887db13aa 0x2f7c3d688ad085a 0x19d42d6841d08d6) (w 0x207204fc32b0072 0x8e440e40f1846a 0x3de0b9881c81eb 0x207207dc1711039))))) (q (q (q (q (w 0x90440e41018456 0x4462eb881c821f 0x2072089c5e11039 0x176440e412b8ba6) (w 0x4be2e4881c825b 0x2072098c5cd1039 0x8b440e4133848a 0x16e02d881c8273)) (q (w 0x207202ac0551039 0x14c40e404f809e 0x4f60bb881c80a7 0x20720a1c1991039) (w 0x5ec40e414b82ea 0x16602c881c829f 0x20720a9c19f1039 0x71440e4155838e))) (q (q (w 0x5b60e6881c82cb 0x6220b8c1ad0355 0x1a5c0d04173835a 0x5de094816c82eb) (w 0x28420bdc9ab0b45 0x6ba0c4c01700b6 0x1e2c13e419185e6 0x271c1328b288333)) (q (w 0xcac25e88f108c2 0x67e5f486ac8337 0x269204dc09b0419 0x50c15941a197d2) (w 0x6b635787a68357 0xc3a00cc0191381 0x3de0e0827d01ee 0x20b20d7c60305e9)))) (q (q (q (w 0x4e40ee41b180fa 0x26ac390413981ea 0x17bc1a18582837f 0x4a40958638838b) (w 0x28a0e3c4110bde 0x20c2019c0a70066 0xddc59940a7865a 0x2b2c26c80f2839b)) (q (w 0xf02079c541039a 0x95c07b41cf8c52 0x3c4080818d03ba 0x4c44d5816d0382) (w 0x344012843c81e3 0x19600d8064804b 0x5b207bc1570ca9 0x25da080c9ab025e))) (q (q (w 0x19440aa41138226 0x82c18b413184fa 0x295437582f51582 0x63635886990abe) (w 0x19dc2f481690ae1 0xaa42f48a2f0383 0xf840f441d18cee 0x94421981a483a7)) (q (w 0x50c04841a585e6 0xd92048c2bd0daa 0x2ec436e852f078e 0x7561d886bb0be6) (w 0x20840ecc7570321 0x12da0efc8290e26 0xbf4141812f0272 0x189c0ea8bb70c16))))))) (q (q (q (q (q (q (w 0xf041d6860b0782 0x209c31381df0c16 0x54c0bb41df811e 0x5520f0c053002e) (w 0x3ec13841e581f6 0x29c40fb865f057a 0x3ee30885290dee 0x66630981430331)) (q (w 0x20c20f3c12f0095 0x77e414870d03be 0x20ca0f4c7610635 0x77e414870703be) (w 0xc4c309828101a9 0x209c0ef86270c8a 0x1c24419408f811e 0x77c00a8821011e))) (q (q (w 0x7be4308978811f 0x18e20e9c1d308c9 0x3d609585f101ea 0x7c6047870f1061) (w 0x3ac007871f00d9 0x2082007c1070212 0x55c2c1406d83e2 0xe2c5b741f18256)) (q (w 0x17bc0f842018a3a 0x265c0ce41f18e52 0x8020cec60b13f2 0x11f405e86fd07d2) (w 0xc7a102c51d084a 0x101c1d6420b82b2 0x4bc09489f913f6 0x83600e860b023e)))) (q (q (q (w 0x84620885f70c69 0x1c92109c2830251 0x20642a88a190996 0xc94412882d1056) (w 0x20c42a7818f07a6 0x7ec300820104fa 0x1bf432e865f0bee 0x104428e8a3706ce)) (q (w 0x2cdc1d681c7024a 0x1b40ef805f05e6 0xc841058487011e 0x77c17981990636) (w 0x1b4109828300da 0x18d42f78b6c824b 0x1b54554861313f6 0x82e0d282b10122))) (q (q (w 0xe941c280470e39 0x142428787830026 0x165c1578a050fae 0x205c045882b06ae) (w 0x394054882d1032 0x63c054c3250027 0x7ec39083d3007e 0x29c432f86010bee)) (q (w 0x5bc29b8c230dfa 0xeb42088009075e 0x1144413805f166e 0x1b40ad82f314ca) (w 0x2a4224403f83be 0x4dc2b4818f02a6 0x14dc16b8a2904ae 0xbcc2288827011e))))) (q (q (q (q (w 0x2a60ef806d02b6 0x34e12c80d30345 0x1c840c781530025 0xf4c192834501a6) (w 0x14dc05485f703f6 0x104400483af02de 0x56c5328451104e 0x136c0e3803f0a96)) (q (w 0x17c1798b37075a 0x269a004c1df00da 0x2430086f90422 0x66418d8321040e) (w 0x814413840b038e 0xeb4208820b024a 0xbcc34f805f166e 0x82c14181df00da))) (q (q (w 0x17c59b83ad0822 0x77c03682f30d3e 0x2400e81288013 0x77c10681df00da) (w 0x1c04419400980da 0xeb2009c08f1062 0x24009403f89ba 0x299c1b9803e8013)) (q (w 0x5bc0ef401388fa 0x26004837b00da 0xfe0f981f90231 0x127202fc89b1051) (w 0x304149406d8936 0x764418408f8012 0x6440cc82b28153 0x23c060c81905e6)))) (q (q (q (w 0x49641685b101a7 0x2a409280910349 0x17e411802300be 0x2a200ac0151061) (w 0x29c40e480a981a6 0x8c02f84790a3a 0x4961d4802281a7 0x147409280d302dd)) (q (w 0x17e412802300be 0x17c41383e50001 0x11dc414405f904a 0x4de08786aa81a7) (w 0x16c09b81ab02d9 0x23c418410f821e 0xe4c2c141a39032 0x29c40a585f10232))) (q (q (w 0x15dc1d685250856 0x52e00b812916d2 0x2a60a587470151 0x13cc1fa80f514e1) (w 0x1d1c41480790e2a 0x20c400085510182 0x34c00480a9104e 0x664159875700be)) (q (w 0xbcc19081350322 0xdec0b780230252 0x5e4412802300be 0x20a02fc05f0046) (w 0x23ac32d819d0216 0xeb203cc11f0a3a 0x20e30583c10396 0x17e01181e700bd)))))) (q (q (q (q (q (w 0x14e02980590015 0x182c09789fb0105 0x4e40f240838252 0x26ac13e82fd126a) (w 0x2aa054c12f04a2 0xa1402f40ab892e 0x47e141805e8217 0x2b3a0a5c28311ad)) (q (w 0x83c27981350532 0x38c41083a90d9e 0x17a0bcc25104fa 0xa0c0bc414b8296) (w 0x34c41484bd00be 0x209c05c810b0296 0x52e02f801d0002 0x16cc4368283006d))) (q (q (w 0x1bea0bcc05f0b7a 0x42c0bc811f0096 0x17c0a585b90b52 0x924036404b904a) (w 0x189c52f864880bf 0x53c08c406d958a 0x208a085c059025a 0x24c4557411f88f6)) (q (w 0x11fc0e680f306d6 0x1743a340f38a82 0x20c20a5c3e50096 0x6b2036c04b00da) (w 0x1a8c61182ab098a 0x20b441086950182 0x1b414086710012 0x8a036c829023e)))) (q (q (q (w 0x2a240e7815f15ca 0xcfc02c83a3082e 0x119406e800b01e6 0x5c23f80e1164a) (w 0x1b6025842500da 0x1b40bcc0830045 0x10fa036c1790296 0xfac3478275027a)) (q (w 0x12c03680e304a2 0x1e6097807880db 0xd3c03880550141 0xbcc09c80f502ba) (w 0x4c17e8935060a 0xd2c01e820503ee 0x1f2426f80bd0716 0x9c21280790402))) (q (q (w 0x1a3c16a403d88fa 0x1bdc26f803d01f6 0x1e410086110f92 0x1b4013847d0716) (w 0x494141804b084a 0xeb4562804a804f 0x20c401385290a4a 0x9c28e8828807b)) (q (w 0x3041f28aec80db 0x2b94036813508f6 0x13cc01181290106 0xf601e837b004e) (w 0x37406c80d10015 0x15941dd86f50332 0x10940f880e30152 0x9c2948525075a))))) (q (q (q (q (w 0xf6025803d07d6 0x10cc22f868f168d 0x14a429283ad084a 0xa0c01e406d87d6) (w 0xf40368022807b 0x2b9201ec04b004e 0xe6402d80f302be 0x11fc19b840f12ea)) (q (w 0x8c0948823002e 0xeb4295851d0096 0xf401385290a4a 0x1b8c55f405b8506) (w 0xe841a8868f06d6 0x2d4419b8b4709ae 0xfac411847f0bfe 0x1474025842500b6))) (q (q (w 0x9c2948525075a 0x26e45194027807a 0x9c419403d933a 0x16c282899a80b7) (w 0xcac0f1856e80db 0xfc42f2882b05b6 0x20c41638b3b022a 0x3341408821102e)) (q (w 0x14fc1fe83f7095a 0x1fc4456806d0a86 0x1fdc3e287ef117e 0x2402d86930d46) (w 0x208c412889b0ce2 0x1f14074854480db 0x1c600486410fee 0x24358819b0079)))) (q (q (q (w 0x140432087f11166 0x23a440b403d89ee 0xf4418881b1042 0x1c41fe85390502) (w 0x19043fb87c500f6 0x1b402d85050012 0x277440c403d9136 0x19043fb87c5007a)) (q (w 0x2094036800900b6 0xa0402b8864807b 0x21d441c808f10f6 0x226c013806d007a) (w 0x205c09f899a807b 0x1b64108011026e 0x208425e8831058e 0xb1c3f3883080e3))) (q (q (w 0x1c4036c06d0532 0x226c02d82811042 0x208202dc825007a 0x4d414081a304da) (w 0x209444d803d00b6 0x40400c8154807b 0xf9407181291356 0xf42d482811042)) (q (w 0x180c46f403d8506 0x20ba02dc50107ee 0x444353407181fa 0x276435640798d02) (w 0x12f44178be908a6 0x20a413f80711062 0x9fc242819e80e3 0x2092038c82f00e2)))))))) (q (q (q (q (q (q (q (w 0x114418407b9006 0x1ee47d807b008b 0x2cec370865f00fd 0x276203fc67f058e) (w 0x12b4229807f01d2 0x1ec03888211052 0x11422989d880e3 0x2092022c07b00e2)) (q (w 0x11441740719276 0x1140b5882e808b 0xedc034879a808b 0x41c08489bd01d6) (w 0x26343a088bf05ce 0x141440487ff0432 0x1c0c29986b10d32 0x38c00c407b8556))) (q (q (w 0xd8c303401982aa 0x73402c833f0756 0x53c032811880ff 0x18fa032c12b0d1a) (w 0x7f401980a3012a 0xc84178830f03f6 0xce20c815b0622 0x244a041c13b0379)) (q (w 0x191c3df860506d2 0xb44151829b00b6 0xb8c05784af0a7e 0x1a640a0850501da) (w 0x2fa42cd405b8cfa 0x1efc273853e811f 0x206c0cd85050022 0x16b4233870313b2)))) (q (q (q (w 0x2ec070882b1066 0x20842298129033e 0x20bc586808f0362 0x12144144095808a) (w 0x2564178095033e 0x67c35386531615 0x20bc04a882117d2 0x286401882e812b)) (q (w 0x61440b80770aa1 0x20ac0b388250316 0x173c05080a38362 0x20bc05d8095008a) (w 0x269458680a28143 0x2ec04a80450142 0x208404a8c1d105e 0x25b402d899a812b))) (q (q (w 0x20a4385849f104a 0x1f441688231066 0x98c216405b847e 0x201447e8a61086e) (w 0x3f441882a5152e 0x684412896d0656 0x20b441185ad0cf6 0x297441440a180fa)) (q (w 0x2fa4419882b0142 0x20bc022827f00b6 0x1214143405b812a 0x13c02a800a8143) (w 0x6cc31c803f01ba 0x2d242a284f307ea 0x4cc070881b12f6 0x27343df8739102e))))) (q (q (q (q (w 0x3f441882a50e22 0x2fa4586882b0656 0x200c4b688251046 0x284414403f84fe) (w 0x11404a805b007e 0x20bc2e5882f00fa 0x96402980f0807f 0x17e40bd4045837e)) (q (w 0xc7a027c9ab025e 0x16240fa405b829a 0x256159860f034e 0x2fc52a82a91491) (w 0x28633b86b112ce 0x28e1ab85b51301 0x265417c837701dd 0x1341fe80a28153))) (q (q (w 0x1e8a051c149009b 0x2be0a384c50c7a 0x1dc40b813f0099 0x1de410807d105a) (w 0x25e205ec2db09cd 0xe72060cadf0cb6 0x1641d683790676 0x1cdc5448b43000a)) (q (w 0x2fa403e82a1060a 0x93c05e898c800b 0xdec5f48b1080b3 0x2f601f882f0a6e) (w 0x205c418802d0099 0x2aa4086805904f2 0x206441582af04ae 0x20842f18011161a)))) (q (q (q (w 0x13f441781b10d3a 0xb6419803f104e 0x273c300808d01c9 0x97c0af855f06ae) (w 0x197c2da85370aba 0xc6c27e82af04b2 0x2062026c0110642 0x20c43818af100ee)) (q (w 0xabc12b8aa9009a 0x20840088b0d1056 0xfc41381b109fa 0x20cc016882f1036) (w 0x2f413f80bd104a 0x155c5d7853c805b 0x1e0c4ea89450f86 0x205c26283fd070e))) (q (q (w 0x178c0a88819109e 0x4d41ab85b506f6 0x77415983ee809b 0x964611806f0df2) (w 0x13fc157865f04ae 0x20c4190804d1036 0x6440da882b02fa 0x1aa40088b0d0d4e)) (q (w 0xfc413807d1042 0x209441781b10d06 0x2f413f80bd005a 0x208c02e882a805b) (w 0x1660898822809b 0x1be412802d105e 0x20bc13f80bb1041 0x67a016c06f005a)))))) (q (q (q (q (q (w 0x7441788290916 0xb6412802d1052 0x13ec4a289d50135 0x1fcc3cf87a509ea) (w 0x20ac1ab85ad1366 0xe425e841d0362 0x1de147882e80df 0x159c3f984fd00dd)) (q (w 0x12f441781b100ee 0xb401f88270072 0x1de03c882e80df 0x20b403b809f1055) (w 0xfc413802d00fa 0x1bc414801d105e 0x23f4192819280df 0xd4c01d88050312))) (q (q (w 0x12f402080cf152e 0xa94411867d1052 0x20bc03780bb1042 0xfc413802d0072) (w 0x1bc41188331402 0xffc29d403b905e 0x1c4400288688083 0x208c20e8829097a)) (q (w 0x208403e882d0d3a 0xb401c806f0176 0x20bc01d803f104e 0x20bc03788231402) (w 0x1bc05d882104fe 0x11bc60e4005905e 0x209c41080bb033e 0x20bc0028467007e)))) (q (q (q (w 0x2fa44b88004805b 0x16016827f105e 0x12016c47b1051 0xf8c3c7403b807a) (w 0xd5c00286710012 0x16440178592807b 0x4a400c8176805f 0x7ba00cc9ab025e)) (q (w 0x564009403f8256 0x20b400c88208027 0x1be0028281104e 0x9f402788e70b11) (w 0x4bc4d580110202 0x20b422988210252 0x14140806f06f6 0x20641018062809f))) (q (q (w 0x206c163855d017e 0x44070831d0636 0x1fbc3fb88bf0f8a 0x54016835f1052) (w 0x1a542d880091062 0x209c0138833009e 0x18e4108129000a 0x259405581eb00d9)) (q (w 0x2fc044850505ce 0x14cc40c80e11036 0x22cc41080271066 0x1f143f788bf0fe2) (w 0x19c400486a30fee 0x1402786950b62 0xeb430e830680db 0x1d425685e508aa))))) (q (q (q (q (w 0x15543f3858108fa 0x68c18d82ab104a 0x1b44148a651032 0x2435187f11166) (w 0x1a542d8858b0ce2 0x140138833009e 0x4407186c90252 0x29544b2406d9042)) (q (w 0x1b4c2f384b9020a 0x1433880090b02 0x632037c2ab0d62 0x251453084230652) (w 0x20243ff8805015a 0x142d8800900de 0x295401740778abe 0x2b41e181bb0846))) (q (q (w 0x1dc40a880f1022 0x157c00286950b62 0x17c03440778eb6 0x6bc194827d14aa) (w 0x2514530818f005e 0x1ffc40287410062 0x2141ad855f1012 0x6ec0d7402f808e)) (q (w 0x179c25c88111226 0xbc2c086d300de 0x1d6c03b871b06b6 0x16c433880090eb2) (w 0xaac35880050d2a 0x40c1c08096805f 0x47436982f50412 0x1d0c39a88b30376)))) (q (q (q (w 0x1f3c40a880f1022 0x2430282e7010e 0x1434a85b10ce2 0x74a018c2ab0d62) (w 0x11e1d682690a36 0x844017828903b9 0xe9c333861d016e 0x1944158031008e)) (q (w 0x2c09a8555001a 0x20640e1831b102e 0x1d4019881b01ba 0xb407084250026) (w 0x38c0368467022e 0x4a403186c90022 0x20cc027858b1042 0x360028827004e))) (q (q (w 0x32009c2810009 0x297a006c0050502 0x304318855d0c2a 0x4ac2f6803f038a) (w 0x4a40b181691056 0x59405b89e6805f 0x190c02a84ad04ce 0x14140af81430a7e)) (q (w 0x2c14c82c70aba 0xc7418d899b01ba 0x4407081c301c6 0x1f142128689005e) (w 0x1fdc01d872b117e 0xd7c41487f90fde 0x244188015005a 0x13c2d8837b0ce2))))))) (q (q (q (q (q (q (w 0x1441380271066 0x564108129001a 0x14004855f03a1 0x20942338064805f) (w 0x20144a086bf0d46 0x6c2c185e50b02 0x20ac095814f0232 0x38c06e800b005e)) (q (w 0x4a400a86b10552 0x16c433880091042 0x9c419804f0d2a 0xa040068005104e) (w 0x22c0e1400d800a 0x2ba4008861f0a22 0x3437787ef08e6 0x2402785b10ce2))) (q (q (w 0xf200ac821000a 0x11cc00a88330022 0x19c400686ef0fde 0x14004804f0b62) (w 0xa0c00282811042 0x50c0b6400d800a 0xbc406d805b00a6 0x140b78022802b)) (q (w 0x1794467401b801a 0x1d1c319855f00f6 0x2b0400c8601105a 0x20141fa88bf14c2) (w 0x1314041813b0ffe 0x1a4c33880090a66 0x4c4108129002e 0x20a4070881b0a0a)))) (q (q (q (w 0x1401388330036 0x34411805d009a 0x206403f843e805f 0x34411847f005e) (w 0x2e40878816805f 0x263c578813f1032 0x1414017807100a2 0x4c41080e11036)) (q (w 0x208c00b86710012 0x20cc35886c9001a 0x6c4148005004e 0x1fc0f089c0805f) (w 0x209c006882308fe 0xaac40c82a51042 0x1d1c08589c08063 0xf3404c801903c2))) (q (q (w 0x20840948031104a 0x6c414802f054a 0x9c419800d1046 0x208200cc005104e) (w 0x14013801300ae 0x209c00c8831001a 0x6600883188027 0x3e200dc9ab0c55)) (q (w 0xfd440c86390bca 0xbe0c881ff10ba 0x14a018c039014d 0xce07889ab0f1a) (w 0x8c006816f1051 0xcc3a3403b800a 0x2e4011800d1046 0x48c3ff4033800a))))) (q (q (q (q (w 0xa6404a86d3105a 0x1ac409a88190032 0x33c20e80df09fa 0x12c41280711066) (w 0x19c4004803300ba 0x5c01d84710d92 0x8c094800d1046 0x6600280130062)) (q (w 0x8c022801b1065 0x2435187ef002e 0xec23886970ce2 0x64000882500ba) (w 0x344118013000a 0x28400a881a8037 0x1f9c1da88190962 0x5c27e86b10a66))) (q (q (w 0xc401181291046 0x340008825009a 0x1fbc45f87f11166 0x6435187f70f8a) (w 0x11c434b86710012 0x20b400980050076 0xbc57240158036 0xc40118129002e)) (q (w 0x208c000882500ba 0x1f143f888b3001a 0x2400c86a30fee 0xec23886970ce2) (w 0x5e00d8013000a 0xa7c3f484210319 0x1ac400a83b504ba 0x70400b883309fa)))) (q (q (q (w 0x1f1400d882d0abe 0x22b44598945117e 0x1fc43f787f7009a 0x6400086a3104a) (w 0x1a5c00686710012 0x1401d84710062 0x1600282830026 0x2952006c4ff1035)) (q (w 0x2a009c5570596 0x38c07b80670192 0x4c200ac00504a2 0x841288157025a) (w 0x18240f44017800a 0x8c00cc0050022 0x6e586882f1062 0x1fbc45f83db02e9))) (q (q (w 0xd4425684b111a6 0x259c1da88190056 0x13f40ca80b10126 0x22cc33580090d62) (w 0x1f143f788bf0fe2 0x5a015c0050fee 0x3dc411868f02a6 0xefc3684017800a)) (q (w 0xf5432587d107be 0xd5c3328029140a 0xf9414c868f0f1e 0x5fc01080f7105a) (w 0x1fbc45986e5128a 0x6c33580090fe2 0x5c239837b0d2e 0xa60028015104e)))))) (q (q (q (q (q (w 0xa4377817f07c9 0x54413801706f6 0x1400d866b0012 0x944033843e802b) (w 0x2a00bc005104e 0x1f1421985fd133e 0x131405887f71066 0x46c2d988190d46)) (q (w 0x19c2388023105a 0x740bf82511052 0x5400b8697050a 0x1400d866b0012) (w 0x209a00acb0d105e 0x1416440178072 0xa600282748037 0x65a017c00504e5))) (q (q (w 0x141a84033800a 0xee002839a8073 0xfaa01ec0050761 0x14128403f800a) (w 0x11e0028760808b 0x1132026c0050599 0x1422c404f800a 0x14e002833480a3)) (q (w 0xe2202ac005094d 0x144d44057800a 0x176002872280b7 0x48202fc0050a31) (w 0x142984063800a 0x19e002859480cb 0x1712034c0050751 0x140dc406d800a)))) (q (q (q (w 0x1d600286ce80df 0x17fa03bc0050611 0x1432c4079800a 0x1fe002868480f7) (w 0xdf2041c0050d15 0x1435b4085800a 0x22600286c6810f 0x352045c00503b5)) (q (w 0x14024408d800a 0x24e00282ac8093 0x10ca04ac00503d9 0x143474097800a) (w 0x26e002817e8133 0x12ea04fc0050871 0x1401b40a1800a 0x29e002811a806f))) (q (q (w 0x182055c0050189 0x1415f4061800a 0x2c600280ca815b 0xa05ec0050279) (w 0x140ea4003800a 0x860028020817f 0x92048c0050121 0x2c40054005800a)) (q (w 0x20bc0258832804b 0x2c600a88248097 0xc2c060c023105d 0x2d605a899a818b) (w 0x2082062cb0d0189 0x8606280210122 0x6a441740c9803a 0x32e010809b105a))))) (q (q (q (q (w 0x20c2066c25502e1 0x20a400c85b3065e 0x2084416881b105e 0x2c406280210136) (w 0x32c05840198192 0x5600a804a8043 0x209c00a80e10031 0x2a00acb0d0042)) (q (w 0x6601f809500ee 0x14fc3df864701cd 0x2702010c475161e 0xda03bc0e3017a) (w 0x47c55040958b6e 0x21414c8079098a 0x37404c80190016 0x206c40c813b01c6))) (q (q (w 0x19b402280e1014e 0x30418588251056 0xcba005c829002a 0x18c4d588310e8e) (w 0x4403b881b04fa 0x1e600a804501c2 0x2a012c0ab0049 0xda03cc0c100f2)) (q (w 0x2224012883d013e 0x24403b80630066 0x30403c888701c6 0x5400586930012) (w 0x20c406380888067 0x38440d832f01c6 0x16e422d87f70f8a 0x34c34980091056)))) (q (q (q (w 0x2c0198829002a 0xba005c82f104e 0xb6c14c806f004a 0x1ac401d8b0f131e) (w 0x2fa402d4025808a 0x82019c00b005f 0x2a010c50505c6 0x2722031c8231632)) (q (w 0x2c2408065000a 0x16031837b002a 0x18e41185cb0015 0x25b403880b51061) (w 0x19603e882d06f6 0x5cc0c284ad00fd 0x15402880b702c6 0x20b4032804d009e))) (q (q (w 0xec03e88251056 0x1403180330016 0x82019c821002a 0x1a6425f899b0e16) (w 0x2094415882d1032 0xcc41080150ede 0x14005807d00c6 0x21c02b89c88043)) (q (w 0x20c2019c03b015a 0xc6c14c80471542 0x206c0af8135048e 0x12fc070801100ba) (w 0x209441588190cf2 0xcc05d837b12da 0x5400580050042 0x20ba002c8271052))))))))) (q (q (q (q (q (w 0x2e52005c0050062 0x7ac00987710082 0x25143e283b505c2 0x180c45980b30dca) (w 0x1fc43f787f705ba 0x157c351857b013a 0x1ac427e869b0b56 0x54415866b08e2)) (q (w 0x11405c827c8027 0x2084009882d1356 0x1401a800b105e 0x25c2010c08f0027) (w 0x61c35e403197d2 0x16402280a1055e 0x1f427e882b105a 0x2fa401880150e06))) (q (q (w 0xc60108013000a 0x1c0c00180251031 0x13f434d86b10b7e 0x209423484bd044e) (w 0xc40028821002a 0x20ba009c0130042 0x860098821050a 0x23fa018c05f02e5)) (q (w 0x20431a403388de 0x8cc53f821d02c2 0x1fc045808d05f6 0x14fc2a184ad07ea) (w 0xabc16d83ed0f7a 0x20c0018817008a 0x208c415882d0146 0x13f441880331592)))) (q (q (q (w 0x8403e8013000a 0xce41080150e16 0x5ca020cac90041 0x17c256818700c2) (w 0xe403d80251606 0x16fc157881905b6 0xc4118673008a 0x1040db882b105a)) (q (w 0x4c00284fd0d36 0x1ac4010803b00fa 0x208400a80330e06 0x862ed805a8027) (w 0x5e22980171049 0x8a2012c4691049 0x5c01288250006 0x4e4108013000a))) (q (q (w 0x2bf42db802b05fd 0x20bc4158471006e 0xfc01a830b0d36 0x14009800b002a) (w 0x209404a80008017 0x2c00a882f1056 0xaba000c013000a 0x6c441580450022)) (q (w 0x5405d846f09fa 0x600280130002 0x20a2002c4910125 0x24418d40018002) (w 0x20bc01180110252 0xbc000801d0017 0xa2000c001003a 0x62008c0150062))))) (q (q (q (q (w 0x1f4037827d019a 0x29c4104013808a 0x60a00bc8251032 0x189c05f83ad008a) (w 0x44194019807a 0x205c0a8881a804b 0x1d426281450bfa 0x209c23d80091032)) (q (w 0xbc0054029804e 0xe40a680a88017 0xdc011402b815a 0x28a2011c72f105e) (w 0xc0c598801f0186 0x1ec01c806d0022 0x7e0058045007e 0x4c05783050019))) (q (q (w 0x1c4434e83571032 0x20c423389d9003e 0x12441680931006 0x1cc414882f00fa) (w 0x2c18580250046 0x4e07f8016801b 0x13fc00985471031 0x208401580288027)) (q (w 0x1fdc3e280131036 0x10c34b806b1062 0x9c0168829104e 0x20ac2dd80250012) (w 0x540058023001a 0xbcc00380688013 0x24c410846713b2 0x20ac004882f0362)))) (q (q (q (w 0x94022800d0046 0x2c00e8825002a 0x20c2004c42f000f 0x2062006c8290e22) (w 0xa6400d80d7001e 0x1e9402987410d9a 0xd5459481630f52 0x29419581850302)) (q (w 0x20c4006881b00e2 0x20a4415882d1046 0x6cc2d4805f016e 0x384033805b08ce) (w 0x6402280030126 0x1f42b2803b16ca 0x2400380250182 0xec5078821002a))) (q (q (w 0x8406040038182 0x3040018004800f 0x2c00e8009000e 0x28a416280108007) (w 0x27cc58e845f024e 0x24c390817103ae 0x1f401d8045012e 0xc00580250096)) (w 0x90002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h75 h76 h81 h91 h120 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2755213 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1128,(R Z2035 u56 56),Z2806⟩,⟨⟨(R Z298 u69 69),Z4126,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u28 Z1407 28),Z2252,(R u121 Z2974 121)⟩,⟨Z674,(R u91 Z1596 91),Z2390,Z3265⟩,⟨Z928,Z1827,Z2589,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3925 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),(R u57 Z2076 57),(R u120 Z2888 120)⟩,⟨Z402,Z1510,(R u101 Z2304 101),(R u28 Z3070 28)⟩,⟨Z748,(R (R Z1657 u92 92) u128 128),Z2417,Z3329⟩,⟨(R u91 Z971 91),Z1869,(R Z2642 u123 123),Z3708⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3959,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1225,Z2147,(R u57 Z2921 57)⟩,⟨Z478,Z1539,Z2343,(R u121 Z3143 121)⟩,⟨Z787,Z1754,Z2459,Z3458⟩,⟨Z1018,(R u37 Z1915 37),Z2676,Z3760⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4048,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1296,(R u75 Z2205 75),(R u121 Z2942 121)⟩,⟨(R u91 (R u75 Z557 75) 91),Z1562,Z2369,(R Z3207 u128 128)⟩,⟨(R Z826 u76 76),(R Z1788 u33 33),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3561⟩,⟨(R u21 Z1078 21),(R u101 Z1985 101),Z2693,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1133 21),Z2046,(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z309,Z4139,Z309,Z309⟩,Z1447,Z2260,(R u121 Z2978 121)⟩,⟨Z697,Z1603,Z2395,Z3271⟩,⟨(R Z932 u81 81),Z1844,Z2593,Z3656⟩⟩,⟨⟨⟨Z88,(R (R Z3931 u12 12) u76 76),Z88,Z88⟩,(R Z1205 u56 56),(R u121 Z2100 121),(R u120 Z2895 120)⟩,⟨Z406,Z1518,(R u101 Z2322 101),(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨(R u75 Z761 75),Z1724,Z2425,Z3337⟩,⟨(R u91 Z982 91),(R u101 Z1891 101),Z2647,Z3715⟩⟩,⟨⟨⟨Z153,Z3980,Z153,Z153⟩,Z1235,Z2165,(R u57 Z2925 57)⟩,⟨Z495,Z1543,Z2347,Z3158⟩,⟨Z797,Z1758,Z2466,Z3495⟩,⟨Z1038,(R u101 Z1934 101),(R u120 Z2680 120),Z3769⟩⟩,⟨⟨⟨Z261,Z4070,Z261,Z261⟩,Z1331,Z2224,Z2946⟩,⟨Z621,(R u91 Z1580 91),Z2373,Z3232⟩,⟨Z901,Z1799,Z2547,Z3570⟩,⟨(R u21 Z1084 21),(R u101 Z1996 101),Z2771,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1156 85),(R u120 Z2051 120),(R u120 Z2840 120)⟩,⟨⟨Z334,Z4151,Z334,Z334⟩,(R u85 Z1478 85),(R Z2271 u76 76),(R u121 Z2982 121)⟩,⟨Z719,Z1634,Z2401,Z3280⟩,⟨Z942,Z1853,Z2615,Z3665⟩⟩,⟨⟨⟨(R Z113 u11 11),(R (R Z3938 u12 12) u76 76),(R Z113 u11 11),(R Z113 u11 11)⟩,(R u120 Z1217 120),Z2132,(R (R u120 Z2907 120) u128 128)⟩,⟨(R u65 Z440 65),Z1527,Z2332,(R u57 Z3106 57)⟩,⟨(R u75 Z769 75),Z1731,Z2431,Z3372⟩,⟨Z992,(R u37 Z1906 37),Z2655,Z3721⟩⟩,⟨⟨⟨Z174,Z4026,Z174,Z174⟩,(R u121 (R u91 Z1265 91) 121),Z2169,(R u57 Z2929 57)⟩,⟨Z505,Z1547,Z2356,Z3180⟩,⟨Z811,(R Z1763 u97 97),Z2479,Z3512⟩,⟨(R u21 Z1044 21),(R u101 Z1941 101),(R u120 Z2685 120),Z3780⟩⟩,⟨⟨⟨Z285,Z4077,Z285,Z285⟩,(R Z1336 u92 92),Z2229,(R u57 Z2950 57)⟩,⟨Z648,(R u91 Z1585 91),Z2379,Z3236⟩,⟨Z920,Z1811,Z2563,Z3599⟩,⟨(R u85 Z1104 85),(R u101 Z2000 101),(R u120 Z2792 120),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z3918 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1167 85),(R u120 Z2057 120),Z2850⟩,⟨⟨Z376,Z4167,Z376,Z376⟩,Z1500,(R u37 Z2278 37),(R u57 Z3010 57)⟩,⟨Z724,(R Z1653 u92 92),Z2412,Z3323⟩,⟨(R u91 Z967 91),Z1865,Z2627,Z3672⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3949,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1221 120),Z2140,(R (R u120 Z2911 120) u128 128)⟩,⟨Z465,Z1533,Z2339,(R u57 Z3118 57)⟩,⟨Z780,Z1750,Z2437,Z3415⟩,⟨(R u28 Z1003 28),(R u37 Z1910 37),Z2662,Z3746⟩⟩,⟨⟨⟨Z183,Z4041,Z183,Z183⟩,(R u121 (R u91 Z1277 91) 121),(R Z2193 u11 11),(R u121 Z2934 121)⟩,⟨(R Z511 u76 76),Z1552,Z2362,Z3184⟩,⟨Z819,Z1774,(R Z2486 u128 128),Z3524⟩,⟨(R u85 Z1062 85),(R u37 Z1961 37),Z2689,Z3787⟩⟩,⟨⟨⟨Z291,Z4107,Z291,Z291⟩,(R Z1340 u92 92),Z2237,(R u57 Z2954 57)⟩,⟨(R Z665 u69 69),Z1589,Z2386,(R (R Z3259 u123 123) u128 128)⟩,⟨Z924,(R Z1817 u97 97),Z2574,Z3619⟩,⟨(R u85 Z1109 85),Z2022,Z2796,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3875,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1129,Z2042,Z2823⟩,⟨⟨Z300,Z4130,Z300,Z300⟩,(R u28 Z1409 28),Z2254,(R u121 Z2975 121)⟩,⟨Z680,(R u91 Z1597 91),Z2391,Z3267⟩,⟨Z929,Z1839,Z2590,Z3652⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3928 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1180,(R u57 Z2083 57),(R u120 Z2889 120)⟩,⟨Z403,Z1511,(R u101 Z2310 101),Z3073⟩,⟨(R Z749 u11 11),(R (R Z1658 u92 92) u128 128),Z2418,Z3330⟩,⟨Z972,Z1870,(R Z2644 u123 123),Z3710⟩⟩,⟨⟨⟨Z141,Z3966,Z141,Z141⟩,(R u120 Z1226 120),Z2156,(R u57 Z2922 57)⟩,⟨(R Z480 u12 12),Z1540,Z2344,(R u121 Z3144 121)⟩,⟨Z791,Z1755,Z2460,Z3467⟩,⟨Z1027,Z1931,Z2677,Z3761⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4049,(R Z192 u76 76),(R Z192 u76 76)⟩,(R u28 Z1302 28),(R u75 Z2214 75),(R u121 Z2943 121)⟩,⟨(R u91 (R u75 Z558 75) 91),Z1563,Z2370,(R Z3208 u128 128)⟩,⟨Z883,Z1796,(R u121 Z2516 121),Z3566⟩,⟨(R u21 Z1080 21),(R u101 Z1986 101),Z2697,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3880,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1140 21),(R u120 Z2047 120),(R u120 Z2837 120)⟩,⟨⟨(R Z326 u5 5),Z4140,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1449 21),Z2261,(R u121 Z2979 121)⟩,⟨Z700,Z1606,Z2398,Z3274⟩,⟨(R Z933 u81 81),Z1848,Z2594,Z3658⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3932 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1213,(R u121 Z2102 121),(R u120 Z2897 120)⟩,⟨(R u1 Z414 1),Z1519,Z2325,(R (R Z3102 u92 92) u123 123)⟩,⟨(R u75 Z762 75),Z1726,Z2427,Z3339⟩,⟨(R Z985 u81 81),(R u101 Z1895 101),Z2649,Z3716⟩⟩,⟨⟨⟨Z154,Z4017,Z154,Z154⟩,(R u57 Z1242 57),Z2166,(R u57 Z2926 57)⟩,⟨Z502,Z1544,Z2348,Z3166⟩,⟨(R Z798 u12 12),(R Z1759 u97 97),Z2468,Z3496⟩,⟨(R Z1039 u92 92),(R u101 Z1936 101),Z2682,Z3775⟩⟩,⟨⟨⟨Z262,Z4071,Z262,Z262⟩,Z1333,Z2225,(R u57 Z2947 57)⟩,⟨Z622,Z1582,Z2374,Z3233⟩,⟨Z903,Z1800,Z2553,Z3585⟩,⟨(R u21 Z1085 21),(R u101 Z1997 101),(R (R Z2776 u53 53) u56 56),Z3835⟩⟩⟩,⟨⟨⟨⟨Z61,Z3885,Z61,Z61⟩,(R u85 Z1157 85),Z2052,(R u120 Z2841 120)⟩,⟨⟨Z336,Z4153,Z336,Z336⟩,(R u85 Z1481 85),(R Z2272 u76 76),(R u57 Z3000 57)⟩,⟨Z720,Z1635,Z2402,Z3283⟩,⟨Z943,Z1854,Z2616,Z3666⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3939 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u120 Z1218 120),Z2135,(R u120 Z2908 120)⟩,⟨(R u75 (R u65 Z443 65) 75),Z1529,Z2333,(R u57 Z3111 57)⟩,⟨Z774,Z1732,Z2433,Z3390⟩,⟨(R u28 Z994 28),(R u37 Z1907 37),Z2656,Z3722⟩⟩,⟨⟨⟨Z177,Z4027,Z177,Z177⟩,(R u121 Z1268 121),Z2170,(R u121 Z2931 121)⟩,⟨(R Z506 u76 76),Z1549,Z2358,Z3181⟩,⟨Z813,Z1765,(R Z2482 u128 128),Z3515⟩,⟨(R u21 Z1050 21),Z1957,(R u120 Z2686 120),Z3783⟩⟩,⟨⟨⟨Z287,Z4078,Z287,Z287⟩,(R Z1337 u92 92),Z2231,(R u57 Z2951 57)⟩,⟨Z651,(R u91 Z1586 91),Z2382,Z3237⟩,⟨Z921,(R Z1813 u97 97),Z2565,Z3603⟩,⟨(R u85 Z1106 85),Z2009,(R u120 Z2793 120),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z3919 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1168 85),Z2064,Z2852⟩,⟨Z395,Z1501,(R u37 Z2281 37),(R u57 Z3011 57)⟩,⟨Z727,(R (R Z1654 u92 92) u128 128),Z2413,Z3325⟩,⟨Z968,Z1866,Z2630,Z3689⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3951,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1222,Z2141,(R u57 Z2915 57)⟩,⟨Z466,Z1536,Z2340,(R u121 Z3132 121)⟩,⟨Z781,Z1751,Z2456,Z3418⟩,⟨(R u28 Z1006 28),(R u37 Z1911 37),Z2663,Z3756⟩⟩,⟨⟨⟨Z186,Z4042,Z186,Z186⟩,Z1288,(R Z2194 u11 11),(R u121 Z2939 121)⟩,⟨(R u91 (R u75 Z550 75) 91),Z1553,Z2366,Z3204⟩,⟨Z823,Z1775,(R Z2487 u128 128),Z3525⟩,⟨(R u85 Z1066 85),(R u37 Z1969 37),(R u120 Z2690 120),Z3789⟩⟩,⟨⟨⟨Z293,Z4112,Z293,Z293⟩,(R u91 (R u75 Z1384 75) 91),Z2240,(R u57 Z2955 57)⟩,⟨(R Z666 u69 69),(R u91 Z1591 91),Z2387,(R (R Z3260 u123 123) u128 128)⟩,⟨Z925,Z1818,Z2577,Z3620⟩,⟨(R u85 Z1110 85),Z2024,Z2797,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1130 21),(R u120 Z2043 120),Z2824⟩,⟨⟨Z305,Z4132,Z305,Z305⟩,(R u28 Z1412 28),Z2255,(R u121 Z2976 121)⟩,⟨Z683,(R u91 Z1598 91),Z2392,Z3268⟩,⟨(R Z930 u81 81),Z1842,Z2591,Z3653⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3929 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R u121 Z2093 121),(R u120 Z2891 120)⟩,⟨Z404,Z1513,(R u101 Z2311 101),(R (R Z3099 u123 123) u128 128)⟩,⟨(R u75 Z751 75),Z1712,Z2420,Z3331⟩,⟨(R u91 Z979 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2645 u123 123),Z3712⟩⟩,⟨⟨⟨Z147,Z3971,Z147,Z147⟩,(R u120 Z1227 120),Z2161,(R u57 Z2923 57)⟩,⟨Z491,Z1541,Z2345,(R u121 Z3150 121)⟩,⟨Z792,Z1756,Z2461,Z3471⟩,⟨(R Z1036 u92 92),(R u101 Z1932 101),(R u120 Z2678 120),Z3762⟩⟩,⟨⟨⟨(R Z193 u76 76),Z4067,(R Z193 u76 76),(R Z193 u76 76)⟩,Z1305,(R Z2217 u123 123),(R u121 Z2944 121)⟩,⟨(R (R u75 Z560 75) u76 76),Z1569,Z2371,(R Z3210 u128 128)⟩,⟨Z896,Z1797,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3568⟩,⟨(R u21 Z1081 21),(R u101 Z1987 101),Z2753,Z3825⟩⟩⟩,⟨⟨⟨⟨Z35,Z3881,Z35,Z35⟩,(R u21 Z1142 21),Z2048,(R u120 Z2838 120)⟩,⟨⟨Z332,Z4141,Z332,Z332⟩,Z1470,Z2263,(R u121 Z2980 121)⟩,⟨Z710,Z1609,Z2399,Z3276⟩,⟨(R Z934 u81 81),Z1849,Z2600,Z3661⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z3933 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u120 Z1215 120),(R u121 Z2109 121),(R u120 Z2901 120)⟩,⟨(R Z429 u11 11),Z1520,Z2329,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨(R u75 Z763 75),Z1728,Z2428,Z3341⟩,⟨Z989,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2650,Z3718⟩⟩,⟨⟨⟨Z160,Z4019,Z160,Z160⟩,(R u57 Z1245 57),Z2167,(R u57 Z2927 57)⟩,⟨Z503,Z1545,Z2349,Z3172⟩,⟨Z806,(R Z1760 u97 97),Z2470,Z3501⟩,⟨(R Z1040 u92 92),(R u101 Z1937 101),Z2683,Z3776⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4072,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1334,Z2226,(R u57 Z2948 57)⟩,⟨(R Z643 u5 5),Z1583,Z2375,Z3234⟩,⟨(R Z904 u17 17),Z1801,Z2560,Z3596⟩,⟨(R u21 Z1086 21),(R u101 Z1998 101),(R u120 Z2790 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1159 85),(R u120 Z2054 120),(R u120 Z2842 120)⟩,⟨⟨(R Z352 u69 69),Z4165,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1482 85),(R Z2273 u76 76),(R u57 Z3001 57)⟩,⟨Z721,Z1640,Z2409,Z3321⟩,⟨(R (R Z957 u17 17) u27 27),Z1859,Z2618,Z3668⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3940,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1219,Z2138,(R (R u120 Z2909 120) u128 128)⟩,⟨(R u75 (R u65 Z447 65) 75),Z1530,Z2335,(R u57 Z3112 57)⟩,⟨Z777,(R Z1735 u33 33),Z2434,Z3399⟩,⟨(R u28 Z997 28),(R u37 Z1908 37),Z2657,Z3735⟩⟩,⟨⟨⟨Z179,Z4035,Z179,Z179⟩,(R u121 Z1271 121),Z2191,(R u121 Z2932 121)⟩,⟨(R Z507 u76 76),Z1550,Z2359,Z3182⟩,⟨Z817,Z1771,(R Z2484 u128 128),Z3517⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1958,Z2687,Z3784⟩⟩,⟨⟨⟨Z288,Z4103,Z288,Z288⟩,(R Z1338 u92 92),Z2234,(R u57 Z2952 57)⟩,⟨Z654,Z1587,Z2383,Z3253⟩,⟨Z922,(R Z1814 u97 97),Z2566,Z3604⟩,⟨(R u85 Z1107 85),Z2011,(R u120 Z2794 120),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z3922 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1169 85),(R u57 Z2067 57),(R Z2858 u117 117)⟩,⟨Z400,Z1504,(R u37 Z2284 37),(R u57 Z3013 57)⟩,⟨(R Z745 u11 11),(R (R Z1655 u92 92) u128 128),Z2414,Z3327⟩,⟨Z969,Z1867,Z2639,Z3694⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3952,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1223 120),Z2142,(R u57 Z2917 57)⟩,⟨Z476,Z1537,Z2341,(R u121 Z3137 121)⟩,⟨Z785,Z1752,Z2457,Z3420⟩,⟨(R u28 Z1007 28),(R u37 Z1912 37),Z2667,Z3758⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4043,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u28 Z1289 28),(R Z2195 u11 11),(R u121 Z2940 121)⟩,⟨(R u91 (R u75 Z554 75) 91),Z1557,Z2367,(R Z3205 u128 128)⟩,⟨(R Z824 u76 76),Z1782,Z2488,Z3551⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1970 37),(R u120 Z2691 120),Z3791⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4116,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2250,(R u57 Z2956 57)⟩,⟨(R Z670 u69 69),(R u91 Z1592 91),Z2388,(R (R Z3262 u123 123) u128 128)⟩,⟨Z926,Z1819,Z2580,Z3635⟩,⟨(R u85 Z1111 85),Z2029,Z2799,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1132 21),(R u120 Z2045 120),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z308,Z4133,Z308,Z308⟩,(R u28 (R (R Z1415 u12 12) u27 27) 28),Z2257,(R u121 Z2977 121)⟩,⟨Z694,Z1599,Z2394,Z3270⟩,⟨(R Z931 u81 81),Z1843,Z2592,Z3654⟩⟩,⟨⟨⟨Z87,(R (R Z3930 u12 12) u76 76),Z87,Z87⟩,Z1188,(R u121 Z2096 121),(R u120 Z2892 120)⟩,⟨Z405,Z1516,(R u101 Z2313 101),(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨(R u75 Z757 75),Z1723,Z2424,Z3333⟩,⟨(R u91 Z980 91),(R u101 Z1889 101),(R Z2646 u123 123),Z3713⟩⟩,⟨⟨⟨Z148,Z3979,Z148,Z148⟩,(R u120 Z1228 120),Z2164,(R u57 Z2924 57)⟩,⟨Z492,Z1542,Z2346,(R Z3155 u117 117)⟩,⟨Z793,Z1757,Z2465,Z3475⟩,⟨(R Z1037 u92 92),(R u101 Z1933 101),(R u120 Z2679 120),Z3763⟩⟩,⟨⟨⟨Z258,Z4069,Z258,Z258⟩,Z1313,Z2223,(R (R u121 Z2945 121) u123 123)⟩,⟨Z619,Z1573,Z2372,Z3211⟩,⟨Z898,Z1798,Z2541,Z3569⟩,⟨(R u21 Z1083 21),(R u101 Z1995 101),Z2770,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1144 21),(R u120 Z2049 120),(R u120 Z2839 120)⟩,⟨⟨Z333,Z4147,Z333,Z333⟩,(R u85 Z1475 85),Z2266,(R u121 Z2981 121)⟩,⟨Z718,Z1630,Z2400,Z3277⟩,⟨Z936,Z1851,Z2606,Z3663⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3937 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1216,Z2117,(R (R u120 Z2906 120) u128 128)⟩,⟨(R u75 (R u65 Z434 65) 75),Z1521,Z2330,Z3105⟩,⟨(R u75 Z767 75),Z1729,Z2430,Z3349⟩,⟨(R u28 Z991 28),Z1905,Z2651,Z3719⟩⟩,⟨⟨⟨Z173,Z4022,Z173,Z173⟩,(R (R Z1256 u17 17) u27 27),Z2168,(R u57 Z2928 57)⟩,⟨Z504,Z1546,Z2353,Z3179⟩,⟨Z807,(R Z1761 u97 97),Z2474,Z3506⟩,⟨(R Z1041 u92 92),(R u101 Z1939 101),(R u120 Z2684 120),Z3778⟩⟩,⟨⟨⟨Z284,Z4076,Z284,Z284⟩,(R Z1335 u92 92),Z2228,(R u57 Z2949 57)⟩,⟨Z647,(R u91 Z1584 91),Z2377,Z3235⟩,⟨(R Z908 u17 17),Z1808,Z2562,Z3598⟩,⟨(R u85 Z1103 85),(R u101 Z1999 101),(R u120 Z2791 120),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z3895 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1166 85),(R u120 Z2056 120),Z2849⟩,⟨⟨Z374,Z4166,Z374,Z374⟩,Z1496,(R Z2274 u76 76),(R u57 Z3002 57)⟩,⟨Z723,Z1646,Z2411,Z3322⟩,⟨(R (R Z962 u17 17) u27 27),Z1862,Z2619,Z3670⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3946,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1220,Z2139,(R (R u120 Z2910 120) u128 128)⟩,⟨Z459,Z1532,Z2336,(R u57 Z3117 57)⟩,⟨Z779,Z1749,Z2435,Z3410⟩,⟨(R u28 Z1000 28),(R u37 Z1909 37),Z2661,Z3737⟩⟩,⟨⟨⟨Z180,Z4038,Z180,Z180⟩,(R u121 (R u91 Z1274 91) 121),(R Z2192 u11 11),(R u121 Z2933 121)⟩,⟨(R Z508 u76 76),Z1551,Z2361,Z3183⟩,⟨Z818,Z1773,(R Z2485 u128 128),Z3521⟩,⟨(R u85 Z1060 85),(R u37 Z1960 37),Z2688,Z3786⟩⟩,⟨⟨⟨Z290,Z4106,Z290,Z290⟩,Z1339,Z2235,(R u57 Z2953 57)⟩,⟨Z660,Z1588,Z2385,(R (R Z3258 u123 123) u128 128)⟩,⟨Z923,(R Z1815 u97 97),Z2567,Z3613⟩,⟨(R u85 Z1108 85),Z2016,(R u120 Z2795 120),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z3923 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1170 85),(R u57 Z2070 57),(R u120 Z2886 120)⟩,⟨Z401,Z1507,Z2299,Z3052⟩,⟨(R Z747 u11 11),(R Z1656 u128 128),Z2416,Z3328⟩,⟨(R u91 Z970 91),Z1868,(R Z2641 u123 123),Z3707⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3953,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u120 Z1224 120),Z2143,(R u57 Z2919 57)⟩,⟨Z477,Z1538,Z2342,(R u121 Z3138 121)⟩,⟨Z786,Z1753,Z2458,Z3449⟩,⟨Z1012,(R u37 Z1913 37),(R u120 Z2674 120),Z3759⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4047,(R Z189 u76 76),(R Z189 u76 76)⟩,Z1294,(R u75 Z2203 75),(R u121 Z2941 121)⟩,⟨(R u91 (R u75 Z555 75) 91),Z1561,Z2368,(R Z3206 u128 128)⟩,⟨(R Z825 u76 76),Z1785,(R u57 Z2490 57),Z3560⟩,⟨Z1076,(R u37 Z1972 37),(R u120 Z2692 120),Z3816⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4121,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u28 Z1405 28),Z2251,(R u121 Z2973 121)⟩,⟨Z671,Z1595,Z2389,(R Z3263 u123 123)⟩,⟨Z927,Z1822,Z2588,Z3644⟩,⟨(R u85 Z1112 85),(R Z2034 u56 56),(R Z2804 u117 117),Z3873⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
