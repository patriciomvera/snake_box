import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2692074 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 131956831289446) (lf 141838207991812) (lf 141838207991812)) (lf 127005875298439) (lf 123709085556881) (lf 1153060609606910172)) (node (lf 97317584773257) (lf 62126769446953) (lf 105181121517887267174711324) (lf 3350935)) (node (lf 100615985488007) (lf 9224227824150620029082) (lf 61029808136231) (lf 83572547584016)) (node (lf 53328528793617) (lf 1153027620096835744) (lf 1974385) (lf 125355600674856))) (node (node (lf 7231862348606289805445) (lf 1044931881915941000) (lf 121510330671253) (lf 141304224555201)) (node (lf 15944596496403) (lf 106114751733905) (lf 1826911) (lf 3342667)) (node (lf 1261025489527668744) (lf 106115557138589) (lf 66527500755045) (lf 86871619387416)) (node (lf 88521357598865) (lf 126458200178887) (lf 8892402629997261095088) (lf 1490998))) (node (node (lf 22541666230281) (lf 12684992677) (lf 14430150809) (lf 3383707)) (node (lf 117108525703317) (lf 1387141674136010772) (lf 123710025097375) (lf 3514795)) (node (lf 86322065875085) (lf 4362592303) (lf 132506789388457) (lf 98966515908636)) (node (lf 1351717) (lf 14832738501) (lf 991333) (lf 136352327729216))) (node (node (lf 918828891648401540) (lf 11879702671) (lf 14832853147) (lf 3244331)) (node (lf 30238247673863) (lf 105015642742935) (lf 15101304993) (lf 3375481)) (node (lf 105014166282383) (lf 35738356260913) (lf 130307497500845) (lf 1294366)) (node (lf 1026915284316102788) (lf 16040714439) (lf 25233924200) (lf 138552693194836)))) (node (node (node (node (lf 9798992004) (lf 138554572243056) (lf 9798992004) (lf 9798992004)) (lf 57727649128487) (lf 14430150867) (lf 1153060608667254972)) (node (lf 7674638256168252850316) (lf 106114751783081) (lf 121510733455517) (lf 3473729)) (node (lf 7895918115861830975622) (lf 35738221977645) (lf 131407277777063) (lf 100065222246416)) (node (lf 53328528777241) (lf 125908377182341) (lf 62129454063665) (lf 138549740404776))) (node (node (lf 11208302727) (lf 1532077) (lf 188022797295686) (lf 141303419248833)) (node (lf 29139004497941) (lf 8855234388183685070992) (lf 53332690001999) (lf 3359063)) (node (lf 10805780617) (lf 139101174472861) (lf 66527500754985) (lf 105563317338136)) (node (lf 123708011454623) (lf 647245) (lf 2056439) (lf 125356540198966))) (node (node (lf 84122371432581) (lf 15906349229) (lf 16711950549) (lf 3473689)) (node (lf 99516339626117) (lf 103366241173668) (lf 1008928926708973726) (lf 3457383)) (node (lf 8117288054694580748428) (lf 4228309023) (lf 1080992019110461608) (lf 116558702215196)) (node (lf 55528894308389) (lf 14832738445) (lf 1024085) (lf 1835104))) (node (node (lf 96217938927759) (lf 16040452263) (lf 9224371956933029675162) (lf 3178801)) (node (lf 47832446984199) (lf 1107989974220161174) (lf 15504023779) (lf 3506553)) (node (lf 8191075032088930599054) (lf 1441187618913386528) (lf 1135037413527748780) (lf 125354929586206)) (node (lf 56628540153895) (lf 16040714383) (lf 16980598971) (lf 131955757547606)))) (node (node (node (lf 10000343173) (lf 10920940892388331929608) (lf 14430134419) (lf 25636356158)) (node (lf 10403094675) (lf 132504104607919) (lf 139103322218701) (lf 3227975)) (node (lf 1253401) (lf 95509714816837451367415836) (lf 9076870068535266394310) (lf 117657408552976)) (node (lf 35736342700049) (lf 1630279) (lf 13577312605488242360368) (lf 116560312827956))) (node (node (lf 11208417415) (lf 4094042157) (lf 1540282755446259734) (lf 3227907)) (node (lf 46732801155093) (lf 12148170899) (lf 53332689936415) (lf 3539287)) (node (lf 102815008792731) (lf 139100905906333) (lf 66528037642281) (lf 123155503644696)) (node (lf 123705863938193) (lf 1794255) (lf 2056419) (lf 138550679928886))) (node (node (lf 684626317392527492) (lf 3288719399) (lf 136354475983060) (lf 3309863)) (node (lf 7822122132367603810436) (lf 103366241058964) (lf 1585320401457348688) (lf 3244399)) (node (lf 8117414157133615890572) (lf 106115691372703) (lf 13429788191944442740780) (lf 126454307012636)) (node (lf 99517145063557) (lf 5436465223) (lf 696373) (lf 2031736))) (node (node (lf 113811198828687) (lf 8781505959783715618958) (lf 53332555816989) (lf 3506485)) (node (lf 87421443301511) (lf 12819341499) (lf 130307497435301) (lf 3391869)) (node (lf 8191210140077751713934) (lf 141300197744801) (lf 7584210991) (lf 138549069316126)) (node (lf 96218610196615) (lf 62128917192781) (lf 1711436585126035516) (lf 126458870415456)))) (node (node (node (lf 13221601413) (lf 1044931881915957412) (lf 1531274456545656852) (lf 141304224751841)) (node (lf 12013756563) (lf 132503030833321) (lf 121510330736797) (lf 3195211)) (node (lf 18143619751945) (lf 103916399665309) (lf 9076870068535266164902) (lf 131951059927056)) (node (lf 88521357631641) (lf 127008023109831) (lf 132507057856721) (lf 126455917625396))) (node (node (lf 1122313) (lf 7315365933) (lf 14430036119) (lf 3350935)) (node (lf 99516339626131) (lf 837769598330101906) (lf 6376054863) (lf 3375457)) (node (lf 981886983952629915) (lf 4362592315) (lf 136905372803303) (lf 136349643374616)) (node (lf 123708011454609) (lf 7315529805) (lf 1859763) (lf 123158187999296))) (node (node (lf 112710479126669) (lf 7449468967) (lf 136354475966616) (lf 3457321)) (node (lf 47830433718291) (lf 170427993604118) (lf 15101321437) (lf 3375473)) (node (lf 86441664369572614550765582) (lf 864796144299327662) (lf 139104396091597) (lf 92369580261406)) (node (lf 125906229502117) (lf 14027448519) (lf 16577781975) (lf 125358553464916))) (node (node (lf 88520417992841) (lf 35737416605737) (lf 68725987057741) (lf 3473719)) (node (lf 118209782161559) (lf 12819325083) (lf 1062975421309026468) (lf 3408255)) (node (lf 53328528793629) (lf 1153027620231151792) (lf 132507191861423) (lf 1376296)) (node (lf 127004935774343) (lf 132506252353743) (lf 141304224653533) (lf 126459138850916))))) (node (node (node (node (node (lf 1106053) (lf 136354877866086) (lf 1106053) (lf 1106053)) (lf 819750800968704134) (lf 132506252353681) (lf 1153060609606910140)) (node (lf 6493974569610265067656) (lf 62125695639569) (lf 139103322218715) (lf 3375425)) (node (lf 118208171532423) (lf 1548349) (lf 1612349146718330950) (lf 85771570872336)) (node (lf 53330676293663) (lf 1613893) (lf 62129856946257) (lf 126455112319016))) (node (node (lf 4764803079) (lf 385069) (lf 990909030104334484) (lf 141303956250849)) (node (lf 29138736029715) (lf 132504104607913) (lf 53332690034775) (lf 3178833)) (node (lf 10805780631) (lf 139101174472885) (lf 57731273498665) (lf 92369177608216)) (node (lf 106113677910169) (lf 117661570228358) (lf 9445818464107209818288) (lf 116560447045686))) (node (node (lf 84122371432583) (lf 11611185293) (lf 16711950551) (lf 3375385)) (node (lf 99516071190661) (lf 103915996995749) (lf 122610245099679) (lf 3539297)) (node (lf 121506840682645) (lf 4362592287) (lf 136904835899561) (lf 100066027552796)) (node (lf 29140078370853) (lf 15906480325) (lf 991317) (lf 138551351017536))) (node (node (lf 918828892453707908) (lf 16040468655) (lf 14967070875) (lf 3260715)) (node (lf 47830433718279) (lf 135802505322663) (lf 15101206689) (lf 3424633)) (node (lf 87421577519247) (lf 1441187619047702576) (lf 139104127393965) (lf 116558836432926)) (node (lf 1026919682631049348) (lf 13893165199) (lf 17249018089) (lf 123159664394326)))) (node (node (node (node (lf 1089541) (lf 138555109113976) (lf 1089541) (lf 1089541)) (lf 10920688686960707141640) (lf 14698586323) (lf 7449862207)) (node (lf 7674638256168252850312) (lf 97318524493969) (lf 139103053766813) (lf 3506497)) (node (lf 7896026205551489900690) (lf 35738221977629) (lf 128108608413863) (lf 105562780467216)) (node (lf 35736342732817) (lf 125358554316997) (lf 13577312605488510992464) (lf 100067638165556))) (node (node (lf 13355786375) (lf 1532079) (lf 188022797295638) (lf 1157563659344281824)) (node (lf 46731190542357) (lf 8855301943827497320592) (lf 6510338135) (lf 3424599)) (node (lf 720660063086346376) (lf 103915996946589) (lf 66528037642341) (lf 1245208)) (node (lf 88521223381137) (lf 181425459019852) (lf 2023651) (lf 126456051843126))) (node (node (lf 92918464454789) (lf 15906218125) (lf 15101239449) (lf 3490073)) (node (lf 117108525670533) (lf 103366241173652) (lf 1008928926440472734) (lf 3539303)) (node (lf 8117414157133615939732) (lf 106115691405495) (lf 1117020816129425576) (lf 117658213859356)) (node (lf 99517413531813) (lf 15906480269) (lf 1024053) (lf 1867876))) (node (node (lf 113810124972175) (lf 12819226767) (lf 1810525) (lf 3375413)) (node (lf 87421443301523) (lf 1107986125593821334) (lf 15436906723) (lf 3539321)) (node (lf 8191210140627843104918) (lf 106115691421873) (lf 1957999) (lf 126454441230366)) (node (lf 10846928735012546469894) (lf 8781650092566125265038) (lf 16846119099) (lf 136353804124246)))) (node (node (node (lf 11074084997) (lf 10920940892388331913224) (lf 14698569875) (lf 210014103650366)) (node (lf 14161191059) (lf 132503030849681) (lf 123709890863261) (lf 3293511)) (node (lf 18143619768341) (lf 106115557187765) (lf 9076870068535266394278) (lf 123154966773776)) (node (lf 53328528744465) (lf 56630687948871) (lf 141303419363565) (lf 117659824472116))) (node (node (lf 13355901063) (lf 7315267629) (lf 14430134471) (lf 3252619)) (node (lf 86321931657363) (lf 12550856883) (lf 6510338079) (lf 3440987)) (node (lf 120407194837147) (lf 9298023808194401632412) (lf 132506789404901) (lf 125354526933016)) (node (lf 123708011454621) (lf 14631420108) (lf 2056403) (lf 1572928))) (node (node (lf 756688309476966532) (lf 4228259887) (lf 123159665344664) (lf 3326247)) (node (lf 1237015) (lf 1499191) (lf 1585320401457348640) (lf 3285391)) (node (lf 1302559) (lf 106115691307167) (lf 139104396091621) (lf 131951865233436)) (node (lf 125906229469349) (lf 6376005711) (lf 16712130791) (lf 2064508))) (node (node (lf 927837190414786694) (lf 1450033) (lf 53332555767885) (lf 3522869)) (node (lf 100615985504407) (lf 12685107355) (lf 1062977070778040516) (lf 3416479)) (node (lf 1318945) (lf 106115557105825) (lf 13503521126143398363182) (lf 98967321215016)) (node (lf 127005338443943) (lf 62128917192721) (lf 141304224768237) (lf 131956428636256)))) (node (node (node (lf 11074183301) (lf 8560081976655523119240) (lf 14832804037) (lf 141304224751809)) (node (lf 14161240211) (lf 106114751766673) (lf 139103053717661) (lf 3244363)) (node (lf 1261025489527685140) (lf 139100906021045) (lf 9076870067985174806694) (lf 136349106503696)) (node (lf 88521357631633) (lf 118211393151111) (lf 141303419347121) (lf 131953475846196))) (node (node (lf 22541666164743) (lf 11879686309) (lf 9076798001593970114710) (lf 3449251)) (node (lf 117108525670547) (lf 1482805) (lf 6376054815) (lf 3440993)) (node (lf 981886983818403986) (lf 35738356211759) (lf 132506789404841) (lf 138548666662936)) (node (lf 8264866511433774596240) (lf 14027432133) (lf 1728691) (lf 125357211287616))) (node (node (lf 112711552868493) (lf 7449600047) (lf 1794139) (lf 3506473)) (node (lf 17044108140551) (lf 1396149973036613654) (lf 17248821471) (lf 3457393)) (node (lf 88521357615255) (lf 864796144299262110) (lf 139104396091565) (lf 98966650126366)) (node (lf 125905692565637) (lf 14966989007) (lf 16577781943) (lf 126458065109076))) (node (node (lf 97317584773263) (lf 35737416605713) (lf 53332555702301) (lf 3506487)) (node (lf 100615985488019) (lf 16845889723) (lf 1062977070777794724) (lf 3441023)) (node (lf 35736342749209) (lf 1153027620231151776) (lf 131407143362735) (lf 116559507521576)) (node (lf 100617059360903) (lf 123709085573265) (lf 141304224653501) (lf 131956697071716))))) (node (node (node (node (node (lf 1204357) (lf 138553901154406) (lf 1204357) (lf 1204357)) (lf 1035923583082487942) (lf 1080987069898670284) (lf 1153060609606779068)) (node (lf 7674566190327676371080) (lf 62126769446929) (lf 123709890977949) (lf 3408193)) (node (lf 118209782210711) (lf 35738222026805) (lf 1612349146718330918) (lf 86871082516496)) (node (lf 18143888220177) (lf 125908377247941) (lf 62129856913489) (lf 131952670539816))) (node (node (lf 4764917767) (lf 163831125229612) (lf 1761367) (lf 141303956250817)) (node (lf 46730922074131) (lf 132504104607889) (lf 6510338139) (lf 3211601)) (node (lf 10268893321) (lf 106115557073053) (lf 66528037642343) (lf 98966247473176)) (node (lf 106113677910161) (lf 126457663250566) (lf 9445818464106941382832) (lf 117659958689846))) (node (node (lf 92918464454791) (lf 15906218149) (lf 15101255833) (lf 3408153)) (node (lf 117108257235077) (lf 99517816152213) (lf 122609976598687) (lf 3359079)) (node (lf 121508719730829) (lf 4228341791) (lf 136905372803241) (lf 105563585773596)) (node (lf 55528357437477) (lf 13758931085) (lf 991285) (lf 1736788))) (node (node (lf 87420906365063) (lf 12819226791) (lf 14698569883) (lf 3309867)) (node (lf 47832447000599) (lf 855784546461073558) (lf 17248821409) (lf 3449251)) (node (lf 105014032031895) (lf 1441187619047702560) (lf 1080994217999302828) (lf 117658348077086)) (node (lf 1368103) (lf 16040845519) (lf 140754200477928) (lf 125358687682646)))) (node (node (node (lf 2483101701) (lf 10920940892388331929636) (lf 14295916691) (lf 25636487262)) (node (lf 7674638256168252833928) (lf 132503030849705) (lf 139103322218709) (lf 3522881)) (node (lf 7896026205551489900678) (lf 35738221912093) (lf 127008828350631) (lf 1179664)) (node (lf 53328528777233) (lf 116561924366468) (lf 13577312605488510992432) (lf 105565196386356))) (node (node (lf 11208351879) (lf 12483674284) (lf 188022327394326) (lf 1157563658807279808)) (node (lf 29138736029701) (lf 12282405043) (lf 53332690001951) (lf 3473751)) (node (lf 1269787) (lf 139100905971885) (lf 62129454227497) (lf 116558433779736)) (node (lf 106113677893785) (lf 1695949) (lf 2023635) (lf 131953610063926))) (node (node (lf 92919001325701) (lf 8707709976289488437388) (lf 16711852185) (lf 3522841)) (node (lf 117110136348821) (lf 99517749035156) (lf 1843297) (lf 3309933)) (node (lf 8117414157133615939724) (lf 106115691405471) (lf 1117024664621449384) (lf 123155772080156)) (node (lf 95119098552453) (lf 8707854109071898083468) (lf 827477) (lf 1884262))) (node (node (lf 113811198713999) (lf 16040583343) (lf 53332555817045) (lf 3391797)) (node (lf 100615582834835) (lf 1107989974220062870) (lf 1876069) (lf 3187075)) (node (lf 8191210140627843104910) (lf 141300197744829) (lf 7584211047) (lf 131951999451166)) (node (lf 10847144912193109417990) (lf 1712209) (lf 138555311210682) (lf 138552827412566)))) (node (node (node (lf 13221568645) (lf 128104447385737) (lf 981902380739747986) (lf 210014103650366)) (node (lf 10403111059) (lf 106114751766697) (lf 139103322218653) (lf 3342663)) (node (lf 13745439023113) (lf 106115557187741) (lf 8781695141208057757862) (lf 125353990062096)) (node (lf 53330676293657) (lf 56630687883271) (lf 141303419363537) (lf 123157382692916))) (node (node (lf 13356032135) (lf 4094009381) (lf 14430134423) (lf 3293443)) (node (lf 99516071190675) (lf 12282388627) (lf 6376087639) (lf 3277149)) (node (lf 120407060603027) (lf 1564735) (lf 136904835916005) (lf 126454038577176)) (node (lf 106113677861009) (lf 1679437) (lf 2056371) (lf 116561118134336))) (node (node (lf 86321394720901) (lf 7449485359) (lf 136353804877976) (lf 3408169)) (node (lf 17044108140563) (lf 170428463505446) (lf 1585320401457250336) (lf 3309935)) (node (lf 52229017165847) (lf 105015911309471) (lf 132507057823949) (lf 136349911810076)) (node (lf 125905424130181) (lf 7449747535) (lf 16712130775) (lf 117661971955796))) (node (node (lf 927837191354310790) (lf 35737416622121) (lf 68725987057749) (lf 3359031)) (node (lf 100615582834823) (lf 16845873339) (lf 1062977070778040484) (lf 3359103)) (node (lf 18144022470681) (lf 141300197728417) (lf 132507192058063) (lf 100066832859176)) (node (lf 100616656707719) (lf 12396644407632502292496) (lf 141304224768189) (lf 136354475212896)))) (node (node (node (lf 13221666949) (lf 1044928033423917192) (lf 14832803989) (lf 141304224686305)) (node (lf 7748434236364146507923) (lf 132504104607917) (lf 139103053652125) (lf 3260747)) (node (lf 1261021641035644936) (lf 139100906021021) (lf 1908841) (lf 138548129792016)) (node (lf 106113677910173) (lf 127007486173319) (lf 9445818464107210014928) (lf 136351522422836))) (node (node (lf 13745036271621) (lf 12685025453) (lf 15101255893) (lf 3514795)) (node (lf 117110136283283) (lf 33538661720085) (lf 123710025195679) (lf 3473761)) (node (lf 981886983952621714) (lf 35738356211743) (lf 136904835915945) (lf 86871887822876)) (node (lf 8265006124671624773784) (lf 15906513101) (lf 1126035161941164210) (lf 126456722931776))) (node (node (lf 95118293049477) (lf 11879702695) (lf 1558297154291458074) (lf 3522857)) (node (lf 30238650343447) (lf 105015642841255) (lf 15101305041) (lf 3482023)) (node (lf 105014166282395) (lf 860289795624386718) (lf 139104127590605) (lf 100066161770526)) (node (lf 125906229436549) (lf 16040730831) (lf 16577650871) (lf 131955623329876))) (node (node (lf 114910844559503) (lf 62126769446957) (lf 68725987057693) (lf 3522871)) (node (lf 118208171532435) (lf 12550824091) (lf 1892455) (lf 3506559)) (node (lf 53328528793625) (lf 9445602264933595480224) (lf 131957436039342) (lf 117659019165736)) (node (lf 127005875364007) (lf 132505178595473) (lf 141304224522429) (lf 136354743648356))))) (node (node (node (node (node (lf 1204359) (lf 136355548954736) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 1080978823360118928) (lf 1139548160517701820)) (node (lf 7674638247921714299016) (lf 91882494582086001678942224) (lf 139103053766869) (lf 3440961)) (node (lf 118209782145159) (lf 35738222026781) (lf 1612345848116068390) (lf 92368640737296)) (node (lf 35736342732825) (lf 125907840311429) (lf 62129856716849) (lf 136350717116456))) (node (node (lf 10134560903) (lf 1433773) (lf 52232641372183) (lf 141303956119745)) (node (lf 15944596496389) (lf 8855301943827497320616) (lf 53332690034719) (lf 3391829)) (node (lf 10805780629) (lf 139101174472877) (lf 62129454243881) (lf 100065759117336)) (node (lf 123705863954577) (lf 126458200121478) (lf 9445818463007429755056) (lf 123157516910646))) (node (node (lf 92919001325703) (lf 12684992653) (lf 16711868569) (lf 3424537)) (node (lf 117110136316053) (lf 103915996881045) (lf 1008928926708973774) (lf 3424615)) (node (lf 6936696433977169445004) (lf 4228309039) (lf 1117024664621465828) (lf 1277980)) (node (lf 29139809902597) (lf 15906611405) (lf 1024101) (lf 1753174))) (node (node (lf 113809185431687) (lf 11745419407) (lf 16846119067) (lf 3326251)) (node (lf 47832447049751) (lf 1107989974220161190) (lf 9445746397716005126304) (lf 3473785)) (node (lf 7010483411371519295630) (lf 1441187619047604256) (lf 1135039063399170220) (lf 123155906297886)) (node (lf 30239321546759) (lf 14966972559) (lf 16980599003) (lf 126458199326806)))) (node (node (node (lf 9463472261) (lf 10920940888539839889416) (lf 14698602707) (lf 25636487230)) (node (lf 10134659219) (lf 106114751783057) (lf 123709890928797) (lf 3547567)) (node (lf 7896026205551422750854) (lf 68723839311901) (lf 131407143297191) (lf 116557896908816)) (node (lf 53330676293661) (lf 125358017388676) (lf 13577312605488510795824) (lf 1474612))) (node (node (lf 13355835527) (lf 1417261) (lf 1540282755446259734) (lf 1157561459784024256)) (node (lf 46730922074117) (lf 12550840499) (lf 6510338127) (lf 3490135)) (node (lf 87421711769747) (lf 139100905971869) (lf 66527500738601) (lf 117657945423896)) (node (lf 106113677893777) (lf 1794253) (lf 2023603) (lf 136351656640566))) (node (node (lf 92919001391241) (lf 1433647) (lf 16711950489) (lf 3522847)) (node (lf 117110136283269) (lf 846776247694688404) (lf 53332690051153) (lf 3342701)) (node (lf 8117414155484147122316) (lf 106115691372719) (lf 1941613) (lf 125354795368476)) (node (lf 125905692598437) (lf 1695823) (lf 827445) (lf 1966192))) (node (node (lf 96217938911367) (lf 16040452239) (lf 68725987057755) (lf 3473717)) (node (lf 118207768879251) (lf 9076653868811560468630) (lf 130307766132901) (lf 3219847)) (node (lf 8191210140627843072142) (lf 141300197744817) (lf 7584211023) (lf 136350046027806)) (node (lf 100617059377319) (lf 62128917192783) (lf 2072701) (lf 125359358771296)))) (node (node (node (lf 11074117765) (lf 792726454291169416) (lf 1744981) (lf 141304224751857)) (node (lf 14161207443) (lf 97318390276241) (lf 139103053717709) (lf 3162443)) (node (lf 18143619768329) (lf 139101174472891) (lf 9076843046387410583718) (lf 126453501706256)) (node (lf 53330676293649) (lf 1468229558850871302) (lf 141303419347177) (lf 125356405981236))) (node (node (lf 7305658333200028598407) (lf 7315234853) (lf 14967038151) (lf 3326211)) (node (lf 117108257235091) (lf 12550824083) (lf 52232909938719) (lf 3318163)) (node (lf 102815008776339) (lf 35738356244535) (lf 128108608659625) (lf 131951596797976)) (node (lf 123708011454617) (lf 6241787981) (lf 1859795) (lf 117660629778496))) (node (node (lf 95118293082253) (lf 3154436111) (lf 136354475983000) (lf 3424553)) (node (lf 30238247673875) (lf 170428463505430) (lf 1585320401323032608) (lf 3342703)) (node (lf 86441664369572614550798358) (lf 105015642808479) (lf 132507057823917) (lf 138548935098396)) (node (lf 99517413499013) (lf 7449731143) (lf 16712130743) (lf 123159530176596))) (node (node (lf 44532435656713) (lf 62126769446959) (lf 53332555767837) (lf 3424567)) (node (lf 118207768879239) (lf 12819325107) (lf 1044961022799544484) (lf 3383707)) (node (lf 35736342749213) (lf 869299194305052832) (lf 132507192058031) (lf 105564391079976)) (node (lf 127005875314855) (lf 12396716465226540220432) (lf 139105067180221) (lf 138553498501216)))) (node (node (node (lf 13221798021) (lf 1044931881915957384) (lf 14295802005) (lf 141304224686273)) (node (lf 1220629) (lf 132503030833297) (lf 9298167940976811278492) (lf 3293515)) (node (lf 1261025489527685128) (lf 106115557138605) (lf 62129454243941) (lf 85772107743256)) (node (lf 123705863954589) (lf 127008023044231) (lf 9445818464107210014896) (lf 105565330604086))) (node (node (lf 22541666164741) (lf 15906250925) (lf 16711868629) (lf 3547567)) (node (lf 99516339658901) (lf 4094074901) (lf 123710025162959) (lf 3490145)) (node (lf 1286173) (lf 4362592311) (lf 136905372803301) (lf 92369446043676)) (node (lf 8265006124671490523280) (lf 14027432077) (lf 1024121) (lf 131954281152576))) (node (node (lf 112711552835717) (lf 12819243183) (lf 16846135515) (lf 3162411)) (node (lf 47830836387863) (lf 100617327796375) (lf 17248821469) (lf 3252619)) (node (lf 105014166282391) (lf 1581121) (lf 139104127590573) (lf 105563719991326)) (node (lf 810742502202318980) (lf 14966972615) (lf 2039929) (lf 136353669906516))) (node (node (lf 97316510998665) (lf 35737416572945) (lf 68725718556701) (lf 3277117)) (node (lf 118209782145171) (lf 16845856923) (lf 61029942616103) (lf 3539327)) (node (lf 35736342749201) (lf 1153027620231053472) (lf 131407076245678) (lf 123156577386536)) (node (lf 127005338427527) (lf 132506252353741) (lf 139104127525053) (lf 138553766936676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb9617285af05d9 0x191c176c6e50d75 0x75c19582d0901b 0xab4174480f8192) (w 0x3240e882d09023 0x20561a486109027 0x190c32086a9085d 0x12b42174817823e)) (q (w 0x206e19082ca9033 0x19d240ec6f70d51 0xb5c321881f8dee 0x205625988149043) (w 0x208e2d785b90a25 0x183a412c0e50235 0x19c04348278ada 0x4f2033c3b300c6))) (q (q (w 0xbce0a4815105e6 0x10ac414c81d0c85 0x1842416c11f1057 0x20be355863b0df6) (w 0x22418c0e705ad 0x1bd2419c0b50186 0x3c400448358dee 0x20bc215483781d6)) (q (w 0x20ee07384bb1073 0x184a40cc0df1031 0x1ee241ec6410dea 0x1f0a41fc61b0c32) (w 0x20fe41f87f70c4e 0x8b2420c5a90c01 0x1f121a6c34d06a6 0x21163e88843889a)))) (q (q (q (w 0x113c3e448478e56 0x212e39588498fa2 0x213637a86f70dc1 0x1ae2427c6f30d09) (w 0x214e37a88518dee 0x1bd4308485589aa 0x1ab242bc6830c82 0x1852356c6c90dba)) (q (w 0x1856363863b0df6 0x1aa2353c6f30d4d 0x2166214885190a2 0x1a2c42dc6c10d7d) (w 0x1bf242fc4d510bb 0xcfc30848618c7a 0x219637b868290c7 0x1bd4320868306cd))) (q (q (w 0xb5440f868290cf 0x72c116486986ce 0x1d04063874890d7 0x21be2d782ca90db) (w 0xd9a438c2950459 0xa8c1c04873867e 0x21de0cc816890eb 0x21e63bd80c70ee5)) (q (w 0x1f1443dc0c70f1d 0x21fe37b86d890fb 0x1f72440c5530c11 0x1a7a441c79b018e) (w 0x8941d586650d6e 0x221e15882ca910b 0x2f40044889817a 0x223619186049117))))) (q (q (q (q (w 0x199e11286390ccd 0xd44447c1f505c9 0x224e19786049123 0x1e4244ac5e90459) (w 0x21b643680bf0182 0x21ca44bc56d0c25 0x2266371863b0d0e 0x19b244dc23b0459)) (q (w 0x111c3e3489d8de6 0x14ac399489f8fa2 0x176c28c48a18e6e 0xcbc16548a383ee) (w 0x229e0f782e4914b 0x1bd2454c2ad1149 0x219c309486590ca 0x1842456c56d1157))) (q (q (w 0x1b9437148af90ce 0xe02458c6870dc7 0x1b12459c2a30c3e 0x16ec17546c58dee) (w 0x122c1d946f78b5a 0x19963328224916b 0x224a37ac87f0de9 0x4d4234487f892a)) (q (w 0x219c41341358826 0x1904354842a8827 0x135445bc6b910cf 0x3dc07780089173) (w 0x3bc41b876481df 0x3de2ee82ea81df 0x1f2a45cc4ab1171 0x33c44548bb8b9e)))) (q (q (q (w 0x22fe2e387ca917b 0x21a2460c33f06c9 0x1682461c33f0502 0xcfc43448c58ad2) (w 0x232619f82d4918f 0xdda465c6410cea 0x1bc2466c26504ba 0x1bcc32a46f1909e)) (q (w 0x1b9434346558cda 0xf0c2b3484f8cae 0x118e23184c6919f 0x23460b7816707be) (w 0x16f2465c8cb0d05 0x12ac21445eb8bd6 0x190446ac6a911a7 0x23660c1872091af))) (q (q (w 0x19ec31e86af0851 0x236e19f84ab05aa 0x1bec355c6e50d55 0x60c1a1836691bb) (w 0x1904354842891bf 0x1bec372867691c3 0x238e30882d50cef 0x159a472c6df0c61)) (q (w 0x239e27984f7048a 0x159c11f82450441 0x23ae196822c91d3 0x23aa476c6e50cad) (w 0x23c616588ef8636 0xeac00088e50d35 0x23ce43582cc91cb 0x1cca47ac2ad0599)))))) (q (q (q (q (q (w 0x122c23448f78b9a 0xabc11648f98266 0x23f62ae84f491f7 0xadc47fc5e90b79) (w 0x73c004822d1203 0x157427984f5070e 0x24160cd816e9207 0xc7618e83310459)) (q (w 0xf3224ec49d1169 0x8b40048563003a 0x4cc09880910766 0x127418e8151029a) (w 0x242f38134879b 0xf3402c80550766 0x6c1264135893a 0x17a4048822d0012))) (q (q (w 0x1f43038151029a 0x4d420283bd077e 0x99c0398075063a 0x214c308407d893a) (w 0x5a417c8358826b 0x18e431b414d82de 0xefe158809c85f3 0x13dc11f859b119d)) (q (w 0xf360e984f50442 0xb2c1aa82410459 0x12761568811059a 0x16f231bc0b90011) (w 0xd7c31646398566 0x1b0435748b5899a 0x221a483c67b119f 0xcd430848878172)))) (q (q (q (w 0x832485c2e91213 0x8b20e4c52d0392 0x324454490d8566 0x24462f385bc921f) (w 0x142c489c5d30bc9 0x12cc1a488e2922b 0x134c42e8364922f 0x216642c84d29233)) (q (w 0xb6248dc28106cd 0x3942178907920e 0x18fc326491d8f3e 0xdfc192834c8c9b) (w 0x47a48fc19d0702 0xfcc26a492181a6 0x249605587409247 0x18c631986310001))) (q (q (w 0x18ce132825d06f1 0x1f3c0ca833f1235 0x246e3bc87b30f42 0x1d92493c041023d) (w 0x17aa494c4ab0966 0x199c36b45eb881e 0x243648682e89257 0xab4164492d83fa)) (q (w 0xbb61768656925f 0x24b415982fb0b79 0x1972498c1fd045a 0x18fc33e465d8c7e) (w 0x24ce15880088cfb 0x8b249ac2cb1026 0xcd4307493783e6 0x18fe31f86729273))))) (q (q (q (q (w 0xe32339c1d9125d 0x1984112493b8786 0x1a6e34d83aa8cc3 0x1d8249ec3130459) (w 0x8b248bc7a1122e 0x24d418cc32b0632 0xb2c0e88932926b 0xbd4479493f85a2)) (q (w 0x1b7436d48f38b6a 0x240235ec6bd0db7 0x73c004822d0822 0x1bcc322490183aa) (w 0x17343e5466d8cda 0x1f2c14081c88de7 0x7263bc87cf0f1e 0x1e824a0c5d10f1d))) (q (q (w 0x230e3bc87cf1186 0xeec1e28053010d 0x2ac3a34943803e 0x1e84465891a928b) (w 0x79412289311197 0x232c3d9491b8f66 0x232c15689409197 0x584046494783ca)) (q (w 0x1f2c27983bb1286 0xe4020852d0e1a 0x18ec32b820b041a 0xcd41ad83670d0e) (w 0x24c4174823b0486 0x7040f285d303fa 0x232c3d987790502 0x16f42f385e90766)))) (q (q (q (w 0x1ecc0ca891b128e 0x185c30d81e50ba6 0x82e00d82ca82c3 0x58248dc01300a5) (w 0xe6448a84390866 0xd4285850d0e56 0x24c612082ca82c3 0x245430b81610f9d)) (q (w 0xac447f822c82c3 0x17443cb48ff8396 0x240447f89438b9a 0x143401a85d30012) (w 0x7544a148ff83e6 0x10cc0b088ff03a2 0x23fe30b85e482c3 0x1f3a480c61b0bc9))) (q (q (w 0x174c28585e50c2e 0xb242fa85bc9287 0x252646387a0928f 0x44110494b83ca) (w 0x23ac4a5893f04e6 0x8b2475c0350f66 0x6540c48745101e 0xac4157800911d6)) (q (w 0x532475c035128e 0x1d143af807d80fa 0x5cc0ca818902fa 0x66c03e494b899a) (w 0x1ec03c822080fb 0x19d446487a080f3 0x249203dc6430c82 0x1ec09040b18162))))))) (q (q (q (q (q (q (w 0xbdc0b5407b8162 0x8b42f485bd05fa 0x1ec01c8221052e 0x1334039807d00f2) (w 0x16044a587b303ca 0xbdc0b84073806a 0x1e62f485bd05fa 0x93203ec0990571)) (q (w 0xecc386829700b6 0x16f42f985f50bce 0xd64116817100fa 0x16e475807300f2) (w 0x1ec18e80570499 0x1ce14b82210072 0x88419f827310d1 0xadc004804b0f42))) (q (q (w 0x1cc11685e90b7a 0x231c2e8878a80e7 0xef4025808704e6 0xadc2b280090796) (w 0x16040fb81e50452 0x158c23483b280f3 0x16f403c822d00fa 0x79403985f90be6)) (q (w 0x1d40fb850d0a16 0x8b2039c03503e6 0x157c23485bd05fa 0x13d41d985f90be6) (w 0x1cc38640759206 0x252c3d9805b00ea 0x7cc47580350b02 0x16e285850d03ee)))) (q (q (q (w 0x1ecc02d82851291 0x10dc21c84331296 0x7dc1cc803503ca 0x174c285890103e6) (w 0xfcc386405b8b02 0x250c0b0805a80e7 0x142c2e985e50e56 0x1d62c088ca80b7)) (q (w 0x250203cc55f09e9 0x7942e980751022 0x142c395805b1202 0x41446140758ba6) (w 0x251c0e4407b83ca 0x8b432b843300f2 0xb741aa863b0bca 0x9941b382030d0e))) (q (q (w 0x1d401a81e5066a 0x16040b0850d00f6 0x24043d98281032a 0x1de42e9850b0e56) (w 0x37416d407580b6 0x1ec49787a080f7 0x11dc3a38941065e 0x18f433a86bf09a6)) (q (w 0xd9c341868b0c82 0x1d43b083430966 0x24043d981950502 0x142c0f285d30ef2) (w 0x16e02d81610e56 0x1d60ca81890e89 0xdda02dc05b1285 0x16c3e9407b86a2))))) (q (q (q (q (w 0x6c31b405b8b92 0xab418c892f0596 0x105c266845280fb 0x1b7432c405b80b6) (w 0x234a058c6490133 0x218430641618722 0x11dc26941c98d5e 0xae60c484d2856f)) (q (w 0x1f216ec0d3085d 0x24d4101407d83fa 0xd66070811e85ef 0x191a21bc1330765) (w 0x17d634385638dca 0x12ac42c45f98236 0x18f607d80088c77 0x1d72323c5d10f25))) (q (q (w 0x12ac48e465781be 0xce449546598f6e 0x1834308825b0ae6 0x1d8448287468d5f) (w 0xd9c1b483430616 0xf7c3bc870d0502 0x16c3e246bf87c6 0x218625587c690b3)) (q (w 0x10fc3e34869887e 0xcd41f986be9187 0x1a0c35c836709aa 0x1e3c0ca839111ae) (w 0x1afe0fb87790502 0x1a0c08d82bf06d1 0x10bc35486410c86 0x1de414086bf01a6)))) (q (q (q (w 0x7dc1c881950f1e 0x18e215fc0350746 0x1eca354c22d0be6 0xafc3e746bf8c36) (w 0x185c21f87c70d7e 0x1cac48a885910d2 0x21a62c384d4857f 0xe443d088db0f8d)) (q (w 0xafc21f8659118f 0x186c39581e50722 0x24fa15fc859122a 0xe8a32cc1f311de) (w 0xab447848cb887e 0x236c3d048d78406 0x235c0fe87b311b7 0xe4446583990f8e))) (q (q (w 0xd445e861b03ca 0x81c48a8859057e 0x232c32c87789197 0xd442c82bf117a) (w 0x108c00a8008857f 0xb3411085bb0562 0x22f449f81cb047a 0x744206800890b3)) (q (w 0x23ec45e82cd0b7a 0xec417b849f10b2 0x23cc21f83a3075a 0x174c0fb81f3127e) (w 0xd445e850d0a16 0x21661c484f685ef 0xdd409d816d122d 0x15a42d0862d0642)))))) (q (q (q (q (q (w 0xb34158800910b2 0xec41d688bd099a 0x17941d183df07b2 0x77445f87d286eb) (w 0xb0c2de840d0012 0x99412e81fd06ea 0xafc113822b04ce 0xd4285850f0a1a)) (q (w 0xafc2f685d303ca 0xd41d183b10456 0x7744624375887e 0xb4415880090c5a) (w 0x142c2e985e50596 0x133415f88bd0a1e 0xeb41ba825d044e 0xd421f83a307b2))) (q (q (w 0x127c0ce891687bf 0xac4004801f0846 0xddc16582d10b76 0xe8c1d683b107be) (w 0x9740fe8375087e 0xd445e81e504ca 0x1eca1bac4cd057e 0x2354320868306d2)) (q (w 0x15a42d082730f8e 0x18b4206800903ba 0xc4c17a80750b7a 0xeb41ec807d045a) (w 0x90421f83030746 0xab447a85e50596 0x22f417b83750406 0xd426685d30722)))) (q (q (q (w 0x1cac286850f0a16 0x12ac269407d857e 0x92417a833285ef 0xf7e2e387d886eb) (w 0x16e02d807d0f89 0x48203ec42508a5 0x19d416c4569815a 0x4bc0a546418c82)) (q (w 0x232e02b80888ceb 0x2146217885109a9 0x1f4a46ac0df0ec1 0xafe15f88eb8b96) (w 0x23c620682b50b79 0x2ec479c12f0139 0x240e20682b511f7 0x16e02d82bf0f1d))) (q (q (w 0x101215fc6b905ed 0x6ac041808b00b2 0x177c46d889e85ef 0x196446b81fd0f66) (w 0x20cc1c881e50c36 0x1e3c3e9805b006a 0x196628585d30bca 0x16a46dc5d10fc1)) (q (w 0x1240424905888e 0x245e2e88658922b 0x13d403c84150d51 0xe2c1c6801f000a) (w 0x1420a85bc8717 0x157c11681df0566 0x1aa627984f70be6 0x1aa448ec5cf0fb1))))) (q (q (q (q (w 0xec448b87e10716 0xd448283a3075a 0x19640fb81fd0576 0x17942e9850b0a1a) (w 0x16c226850b0ba6 0xe2c0f288c68717 0xd2441d438b920a 0x186c2e887b48a1b)) (q (w 0x174c1c5844d0bca 0xe2e32c805b0a16 0x52a354c5d10fa9 0x113446d483b8266) (w 0xe2e1c5865900b6 0xe2a32cc09102d1 0xbf42de438b8b92 0x15448a42fd85fe))) (q (q (w 0x231e069842c85ff 0xcca46dc31f1279 0xe2c3e249058482 0x163202dc05b089a) (w 0x13d21c5c60d0dea 0x17e41b446f58786 0x12ec1a18610922f 0xdec14788da924b)) (q (w 0x13bc164492b86fe 0x23c06849358c06 0x16d411d82c8927b 0x22a49fc23f0c06) (w 0x15b4306494380d2 0x1b9637286fa928f 0x174c29c86230bc9 0x89c114835a9293)))) (q (q (q (w 0x14d427485169297 0xc084494d8ba6 0x82c497494f800a 0x3fc004420b855a) (w 0x254e020870c92a3 0xc9618a83250459 0x8a415781e10591 0xcc01a82ea92ab)) (q (w 0x25661f0857c92af 0x140a4adc4e90a25 0xd3c192495d8ada 0x16324afc37f0702) (w 0x185428249618ada 0x1b1e37286c68c2b 0xdec1c0829d0699 0x1b2636e86c88dcb))) (q (q (w 0xb3416582f11209 0x2416019851a8dbb 0xd344b1c25d06fd 0xd324b2c31f11b6) (w 0x259e1bd83810536 0xd34147806904e1 0x259c18f88db12ca 0x25a62da82ca92cb)) (q (w 0xd2c1a7829d0459 0xb9a4b5c37b0702 0x2074370496d83fa 0x141e1c8850692df) (w 0x3424b7c96f0855 0x1884302848d092a 0x25ce1a5822c92e3 0x10aa4bac1310601)))))))) (q (q (q (q (q (q (q (w 0x4c168497791ba 0x14a43e649798022 0x16fc2e187e092f7 0x25fe2a9860292fb) (w 0x26063ee856d0fb5 0x226a4c1c62110fd 0xac28b489b84be 0xb44157889a930b)) (q (w 0xb224c3c3810596 0x16e416649898b72 0x26361e580629317 0x1f7a17cc2f90001) (w 0xa4446d498f8b92 0x14c429787fa9323 0x265610082ea9327 0xdfc4cbc34f11b5))) (q (q (w 0x14343b749998702 0xd6e178835a9337 0xb324cec22b0665 0x9a4173499f83ba) (w 0x204413282ea9343 0x17a411689a3855a 0x176c40849a58b52 0x20444d1835a934f)) (q (w 0x24c649882cc86b7 0x26a6140827f0e31 0x2492346c68f0d19 0xa9a4d5c4bb12ee) (w 0x12741ad49ad8476 0x26be15682cb1346 0x20a4d8c2450c11 0x1c324d9c029005a)))) (q (q (q (w 0x42a4dac7cf0506 0xdfa085c10d000e 0x342086c1a9069a 0xb9a4dbc0070006) (w 0xc5c11649b98062 0x13a428849bb864e 0x193e347864e937b 0x1a3e3e9830f0e8d)) (q (w 0x25aa4dfc5310f9d 0xe024ccc9991322 0x13e24e0c31f053a 0x271630089c38b62) (w 0x261e191898706f5 0x7824e3c4bb0c21 0x20424e4c0170486 0x175c2f249cb8bae))) (q (q (w 0xdd62fb8374939b 0x224240dc0bf1035 0x6ac17f48918202 0x24fe196893e85ff) (w 0x259a496c5db1259 0x6944b24967834a 0x12764d1849c92cb 0x892000c6350001)) (q (w 0x198c11246358cbe 0x197e34b83aa844b 0xeaa331c6990755 0x1a7c1d546978d3a) (w 0xeae35083aa8d33 0x192a22ec6b308b9 0x1bb431a464b8d82 0x197e376865e8c6b))))) (q (q (q (q (w 0x1a42331c6ef0cc5 0x1b4c11246918dbe 0x1a5e3698696844b 0x2349c6b70d25) (w 0x1adc34c40018d6e 0x194e34086528d33 0xf32340c92d05c9 0xc03343cd8a86)) (q (w 0x1a7629787ca80cf 0xb34498801303c1 0x3d407680088d3f 0x1ace2ed85168d43) (w 0x19f416b46b783ee 0x97c15546c18dfe 0x1b4e15882cc8557 0x1f6236fc8b106c9))) (q (q (w 0xb32376c5c30b82 0x24b615686ef83a2 0x273e3d4852b0f59 0x1ffa4e8c52b0f95) (w 0x1e5a4e9c5bf0b82 0x275e2e089d58b8a 0x25ca4ecc49b0c11 0xe041bd828f0536)) (q (w 0x276e1a7837e92e7 0x27764b989bb051e 0x177408389b305d5 0x278600d82c893bf) (w 0x8b44aac955055e 0xe041bd893f04be 0x27240a849e3930e 0x9142b249e585a2)))) (q (q (q (w 0x181416483c713cf 0x27a62d485af0c06 0x1824302823f1129 0x278e19189e2912b) (w 0xb2c00d824503c1 0x182430285b50592 0xabc4aa82ca93d7 0xa6c147822c92ab)) (q (w 0x27be06b863093db 0x27c62b681e90a09 0xeaa4f9c4a50c21 0x4824fac3ef07e2) (w 0x129c26949f7814e 0x27e61408368894f 0x179c261840f11f1 0x104407e809c91f3))) (q (q (w 0x27605c812f0562 0x27ee3b481a50e29 0x1b3634c86cd0aa1 0x27cc4fec85309a5) (w 0xb5a4ffc46d094a 0xd441744a0181ae 0x17741568a03820a 0x281e25284d2940b)) (q (w 0x129a0f6c1ed0419 0x35408d44a788da 0x17a430240d5814a 0xc44112867e9413) (w 0xc462388a06844b 0x18a33fc23b03c1 0x17043d44a07878a 0x28362e087ba9417)))))) (q (q (q (q (q (w 0x283e1e1801f071d 0x28461a484b30c25 0x2509c5c10fc9 0x15bc3064a158142) (w 0x19402b8082942f 0x286e1f884d69433 0x47a1a2c3450c21 0x27ba06dc03b01b6)) (q (w 0xd2416b49ef81c2 0x641c74a1d81ba 0x171c3fe4a1f878a 0x254608389509443) (w 0x94e12982550c25 0x9561fb865f0d45 0x23ba1fbc2ad0595 0x2bc090465f84d2))) (q (q (w 0xc8c1fb46a3807e 0x289632686ea9447 0x1eb2513c323125d 0x28a63d8879f0c3e) (w 0x1ad405280a10901 0x28ae34d86970c62 0x28b616785b50c09 0x1782517c3390c21)) (q (w 0x10242114a25944a 0x13541ea860c9463 0x7c0044a33895e 0x28de2ad81e0946b) (w 0x1f2a1acc03b06b1 0x12cc2694a398b82 0x28f62ee88109477 0x84251fca250235)))) (q (q (q (w 0x84a520c6490132 0xbba521c1210162 0x3342114a458402 0x22c42f04a478812) (w 0xbba525c3691493 0x126c38e4a4d820a 0x9e4332471d8e06 0xcbc1684a4f84ea)) (q (w 0x7f42894a51819a 0x213c1084a538aee 0x1a341b2484f86ce 0x215e42b836494ab) (w 0x221252bc1e5041d 0x1a1c1b24a59945e 0x28e43e84a5b8ac6 0x17d62fa812094bb))) (q (q (w 0xd9c341881f05ad 0xc8406683f694bf 0xa940d2837c94c3 0x298e2b5860c854b) (w 0x1f12532c6771029 0x180a533c43f0b9a 0x27f43084a698bd2 0x1f2c5338a5c93fb)) (q (w 0x299e53387ca94bb 0x29ae497820b03c1 0xd9a536c5770a31 0x2c410745f58bea) (w 0x23bc2ad86028163 0x1a8c3184a6f845a 0x29aa06ac0db01aa 0x36e4e5835b1296))))) (q (q (q (q (w 0xb5a1adc5c70f61 0x190c16bc81f067e 0x12bc252869a94e3 0x29ce33e82d4894b) (w 0x1f4a53ac43f0f89 0x21742694a778b8e 0x158c49082ea90bb 0xd9c427868703ca)) (q (w 0x24ac13688da909f 0x24860d2896712ca 0xa7614e82910459 0x342495ca5705d5) (w 0x203426a49658286 0x10ec2db851694af 0x29ee19082d094f3 0x29f641a890906ed))) (q (q (w 0x29fe3b089210e19 0x222540c5cd0ed1 0x17343d44a838526 0x80a543c7a3150b) (w 0x2a2628b851104d2 0x22aa52fc33f14bd 0xb2a545c3430966 0x19f446449e193c2)) (q (w 0x1b2e0f489f10d96 0x214e26988530c19 0x1640a84a8d8ada 0xa4c0348088951f) (w 0x25b61ab896c9523 0x2a4e06683190595 0xb3a52eca5d0f8d 0x28dc1644a958842)))) (q (q (q (w 0x16a42d7860313c2 0x2a5e1ee857c946f 0x22254cc3c3071d 0xda254dc08b001e) (w 0x12c426a4a9d84f6 0x2a7e17d85ec8963 0x1ba2550c0970829 0x3c0314aa390b6)) (q (w 0xada552c0890116 0x18844c342b7831e 0x2aa630e8600954f 0xaa2555c5530c01) (w 0x2ab61c08609047e 0xc5c4dd829d13b5 0x176c4ca496b92d6 0x271e4e38758932b))) (q (q (w 0x134a4c2c0291309 0x14ac3c24aaf916e 0x7ec172452b8f02 0x9a428782049563) (w 0x187c4b54ab3806a 0x2ad6073842a92d7 0x78251bca3713d1 0x1dca55bc2cd1262)) (q (w 0x76427a4ab98b8a 0x14e42f24abb8aae 0x16c2894abd8ba6 0x13a427a405b8a22) (w 0x2b0629f85e4957f 0x2b0e29a84e909e5 0x2b16034825d0105 0x224d0c26d1341))))))) (q (q (q (q (q (q (w 0x2b2607d8ac78202 0x272a565c2011299 0x26e615685d71372 0x247a566c6171581) (w 0x27f218ac31513da 0x13a402d491f88d6 0x10aa567c5d30a6a 0x14d42f24ad181ca)) (q (w 0x1ab42814ad38ba6 0x210456646ad885e 0x25e404348418aa6 0x259a56ac26b03c2) (w 0x27b41bb4315862a 0xd2c44d4967834a 0x2b6612e820495af 0x182256bcad7125d))) (q (q (w 0x23744a34adb891a 0x183a56ec42b11bb 0x6e44ee4adf8d8e 0x2b86195867293bb) (w 0x10b2571c0c9133d 0x13a42de4ae581ca 0x193c1a4815695cf 0x55e40a84b30dfe)) (q (w 0xb4416582b11469 0x2ba6054811a902b 0x108a575c1950235 0x11dc20c4815902a) (w 0xcfc41744198156 0x12ac15b4aed8956 0x2bbe30d888c856f 0xb42460c18f1181)))) (q (q (q (w 0xca43044af183a6 0x2bd6278842295e7 0x2b9257bc49b0c0d 0x21fa57cc6e1103a) (w 0x20a408d487f8c32 0x13c0954829885a 0x1a9c20c4afb8342 0x60c26944198d0a)) (q (w 0x2bf613f83668d4f 0x10ea218c0e50861 0x154c27a4aff8206 0x2c0e25588629603) (w 0x248a582c047043d 0xe6c21d4b078326 0x2c261a683768737 0xd92585c17d09a5))) (q (q (w 0xc840a54b0d830e 0x2c460bd8364961f 0x29a2589c2a30b4d 0x92c2b34a698aa6) (w 0x2c5e27484f6962b 0xd8a58cc6211119 0x147c4ae4b1b867e 0x2c76124856692bb)) (q (w 0x183a58fc2810b21 0x741684b21867e 0x13d447e838d0bf6 0x23f60e9843f09ee) (w 0x167a591c8550c25 0x63c1b24b258af2 0x2ca625684d2964f 0x2cae0d680bf0295))))) (q (q (q (q (w 0x22b2596c1f70439 0xab44cf48ad8502 0x2cc630e8880965f 0xbaa599c5dd05dd) (w 0xcd45224b3583ee 0x2cde0638a22948b 0xb3259cc53911fd 0x77a59dc1d3016a)) (q (w 0x74c47a4b3d8486 0x2d0620f84f6967f 0xb225a1c2630af9 0x21c25a2c1d3055e) (w 0xa3410f48718512 0x176c1734b4783e6 0x18e62ed86389693 0x9045a5c01f03bd))) (q (q (w 0x16c427a8b4d89e6 0x185c2a988810c02 0x2d3e19787448c03 0xb325a8c4e90d6d) (w 0x1c125a9c2ad019a 0x23625aac1970306 0x2f41df48d9832a 0x23c32c4b57881a)) (q (w 0x2d66178822c8cb3 0x261a5adc17515d1 0x158427c4b5d8c36 0x2d4629b8b5096bf) (w 0x10aa5b0c3d1072d 0x233c2154b638956 0x19ee41880e70cf6 0x20c634188351249)))) (q (q (q (w 0x46a5b2c0c3133d 0x9fc2fa4a5b94b6 0x33c37745f58082 0x744008821c8ddf) (w 0x2da606f89aa96cf 0x1b424adc1fd12b5 0x10409046d18d22 0x19e4364850496d7)) (q (w 0x12442b286028cf3 0x241e483842a8d93 0xdea5b6c1d900f1 0xfa42be4b6f8346) (w 0x29b60f98a6c96e3 0x2d12584c1a31611 0xf841d14b738626 0x2ca25bbc51316eb))) (q (q (w 0xacc1734b2982fa 0xf2c125856496f3 0x286e2398a1a96f7 0x2b0a5bec4950c09) (w 0xa2c4a14b7f8836 0xd0c1b24943809e 0x2e0e1db84809703 0x25d24adc5db12b5)) (q (w 0xfb426a4b858566 0xb94069842a970f 0x7c1c64b898956 0x15641ff85a69717) (w 0x1b1e3638946971b 0x16a58ac3cb1629 0x176c4b6405b8ba6 0x2e3e2e98ae692db)))))) (q (q (q (q (q (w 0x2d1a420c6171081 0xc845954b478a76 0x29b629d8a6c9657 0x2a2a4f8c52713e1) (w 0x18844ee4a8b8306 0x17d60c885f493bb 0x132a47ec54311f9 0x1462264c4c90762)) (q (w 0x2cea265c5150b56 0x14fc30045158562 0x36e2eb80da8a33 0x14be294852f0ff1) (w 0x2592300c1cb144d 0xeaa4b2c003000e 0x285259dc46d08e6 0x16cc57a4a15814e))) (q (q (w 0x28b63028609145a 0x33419789691125 0x25ec3bc4af58936 0x2e4e4a9872a9723) (w 0x18245bdcb7b02a1 0x179c2458892972b 0x2e5e2a288fe9127 0x154c4bf85b109e9)) (q (w 0x2e6e1e186089733 0x13d45c5c3c11715 0x2e762a9884109e6 0x46a5cfc5451399) (w 0x25bc2f0482b9056 0x156c196860892df 0x2e8e06c842a9743 0x2e9602381f50439)))) (q (q (q (w 0x4ea5d3c39311c9 0x5c60b781710332 0x1ff20ccc9d31015 0xc8c0cc85c713a6) (w 0x2eae0e882d11753 0x13e401085411629 0x11345d5838910b2 0x744168898b0646)) (q (w 0x108a010c0c7009a 0x11345d4449f893e 0x27464e887ce962b 0x240188871042d) (w 0x49458a851503a6 0x236a5d4c3130042 0x4ac1b9821703e2 0x14540e98009008e))) (q (q (w 0x2c545d48021018e 0x127e1c7849e86e7 0xb2c1588b050011 0x2258ac289018e) (w 0x31c16582b103e2 0x1da40738aae9753 0x2eae2e087a90fca 0x1dbc3d78ab50fd5)) (q (w 0x134c35c881d1756 0x24125d7c929175b 0x4ac1bb810f04da 0xf0c303862a920b) (w 0x2ebc2358423071e 0x151c584890502e6 0xa245d48b15042a 0x2bc422684410042))))) (q (q (q (q (w 0x16e42da85af07ee 0x72c16582b10b76 0x8b4063837305a2 0xb440e582cb055e) (w 0xe0210ac0c706e6 0x11f4405454790e2 0x11ac44689d30eaa 0x6b40d18929175a)) (q (w 0x16d4578854702e6 0xdcc1fb82cb055e 0x854220844d018e 0x21142df8198842b) (w 0x11340638af1082e 0x6661b982150c3e 0xe841d683b1093d 0x2eaa1d0c009006e))) (q (q (w 0x223423588451252 0x4a41358b470742 0x18cc0b981ad0246 0x2c240cc887506f2) (w 0x72c10a82a3045a 0x16d42dd82b1055e 0x2bc416583f705a2 0x84063841706e6)) (q (w 0x12ec21540218882 0x17043f7412981ce 0x840638af10fea 0x16fc3fb4199889a) (w 0x1fd40cc8323042b 0x1fd2010c44d0042 0x63439e41998b7e 0x60438143738e0a)))) (q (q (q (w 0x1f3a1b9c37302f2 0x8cc36643a187e6 0x251a119c58b0b22 0x64454e449f90aa) (w 0x9ac1238b588a8f 0x5ac43b81490296 0x215625a860c8b17 0x10aa0b4c1a702d1)) (q (w 0xe5a25bc0df096e 0xfec1d946958d2a 0x108a482c40110ef 0xedc26949d38b6e) (w 0xd0c58843b789aa 0x1ce422087ea953b 0x10fc226872e95e3 0x78a578caf11623))) (q (q (w 0x111c3964b159296 0x185c3ee4b598faa 0x11343ee4ba98fc2 0x1a5c35a4bad8e6e) (w 0x221235acb830d2f 0x23fa13dc25504f6 0x1c9e393873b0bae 0x23fe2ef8af116b1)) (q (w 0x144a578c82305d5 0x2d6627481f70a6e 0x1bfa2bfc57f0b41 0x7bc1164a5594aa) (w 0x16a42da85e905d6 0x15b428f86149707 0x2ebe25586128a3f 0x293a5d8c0e51055))))))))) (q (q (q (q (q (q (q (q (w 0x2ece1b28369066e 0x8621e0c3c11735 0x5425cdc21f0026 0x132a5dac24b0492) (w 0x37c4154bb7926e 0x145a5ddc17b1773 0x2ef62ec81f9073e 0x2efe25484a30d35)) (q (w 0x2d6259ac5db1669 0xac1d14bc18bb6 0x2f1629b84f49787 0x1a4634d8691072d) (w 0xb5257fc39f15fd 0x193408e4bc783d2 0x84602082109793 0xb7234ac2f90d29))) (q (q (w 0x176c28d82ef0722 0x13d45a584f285bb 0xcc01781709797 0x39452f4171800e) (w 0x2bb42174a5f832a 0x29cc3754bcd8956 0x2f3e22183a294e7 0x23225e8c2ad05cd)) (q (w 0x2326375867d03d2 0x10ea5e9c19506cd 0xb2237bc1050dee 0x23242f04bd58b5e) (w 0xaf615e836897af 0x184a5ecc0c70595 0x12ac072833f0d82 0x2f3428088e28d83)))) (q (q (q (w 0x39419f86c10956 0x217642e8368979b 0xd8a5edc4ab1519 0xe92432c82710ca) (w 0x6c0ef4bdd805e 0x10c6255843097bf 0x84a5f0c001149d 0x23ea0e2c1c504f2)) (q (w 0x23ee20682b501f6 0x183a5f1c9ef0235 0xf442144be58672 0x160e2c1860c97cf) (w 0x134c26a846f13e9 0x36407182f888df 0x2fae0f482da97d3 0x251a5f6c9f509a9))) (q (q (w 0x17843708bef906a 0x2b4640e8ad097e3 0xae25f9c5e10dc2 0xcd41b242b988fa) (w 0xd0419c866497eb 0x188424a8af297ef 0x2fee34f812a97f3 0x17825fec3d51109)) (q (w 0x541c646df8dbe 0x23ce15a88f297ff 0x2d8a57ec19715f9 0x300e3708c01903a) (w 0x2fda31bc0c90c6d 0xe542164c05861a 0x1832603cbe905f2 0x10a2604c42907ae))))) (q (q (q (q (w 0xc8c5a74b6196c2 0x289c00d80d0969f 0x1041094c0b9446 0x303e13c8660981b) (w 0x3046307850105b5 0x304e05f832113c9 0xe0260ac0bf1151 0x304a60bc3230c42)) (q (w 0x80428b4c13835a 0x306e484837a9833 0x8b2485c5a91215 0xba460ec34b069e) (w 0x70c18482c0983f 0x308e1a8837a9843 0xda612c55f09f1 0xca43cf4c2780ca))) (q (q (w 0x12543a34c298e86 0x187c3dc4c2b8f92 0x5c59e4c2d8c3a 0x30be07a8008967b) (w 0x13ca618c5b109e5 0x157c0ef4c338a66 0x30ce2748c32986b 0xb920f6c23503d9)) (q (w 0xcec33242358202 0x30e62a08218986f 0x30ee1a6887106ed 0x88261ec87106fd) (w 0x1b2261fcb09039e 0x21c444a8b730bd2 0x305c43a8289127e 0xd2c43846c98646)))) (q (q (q (w 0x276a620c38106f6 0x310418b89bb10e2 0x2c5e29b8b1693b7 0x310e18283090cc9) (w 0x223a58bc1d3162d 0xa64116488f81ea 0x4c41164c45851a 0x5440a58057188f)) (q (w 0x74c4974c49863a 0xd5c1aa822c9897 0x162e097858a989b 0x2cd2627c6370e3d) (w 0xab459a4c51856a 0x31560fb8b4898a7 0x1b2261dc1311875 0x2b2417246c98c42))) (q (q (w 0xfdc47781ef06ae 0x7d411a4c57925a 0xc8c4b4888c846b 0x244180822c98b3) (w 0x8d4172800903de 0x27840e58c4d1706 0x24662b82ad125e 0xcb44778c4d114d)) (q (w 0x3c409540918122 0x3ac2c54301808e 0xe0414a834c81d7 0x23bc497429596de) (w 0x29405782f88b17 0x2be1ab88a6814b 0x176c5a8895916b1 0x18741fc84e696b3)))))) (q (q (q (q (q (w 0x2e0e2b8858c96df 0x2aac2a085531861 0x315e0c2870a9863 0x2ab2023c0470011) (w 0xa241924aad9376 0x145a192cc4112be 0x144a4afc53d16ee 0x1af42c84b7792b2)) (q (w 0x10ac19a882e8b23 0x24c460f89ae8d7b 0x188c5cf482f855a 0xb2c47786dc9883) (w 0x2df630c8b7c98b7 0x8b414c8bc3043d 0x1adc136895907c2 0x16e4172853d1046))) (q (q (w 0x31762eb82eb0566 0x186462fc53d1225 0x318e0e7807898c3 0x2dba632c5770a25) (w 0x15e42d14c678982 0x31ae2558aae98d3 0x2bb62558aed0855 0x11450c4c6d81ca)) (q (w 0x31be30e8aaa9433 0x31c62a9854109e9 0x8b2639c55f0459 0x23bc5a2898900f2) (w 0x2d1610e822104ba 0x13d263ac5c30fa1 0x31e627b8c779276 0x1f4a5dfc631177d)))) (q (q (q (w 0x74c5a24c7b8b92 0x2d140268046968b 0x150c63fc51518fb 0x320663d8c750de6) (w 0x25a25e4cbc90d61 0x2ac3a3887f065e 0x61c52d487f813e 0x320e0c3836692d3)) (q (w 0x13dc27a801d1275 0x32162e487b09277 0x16ac2d7893b0599 0x114c30c8c7a990f) (w 0x150c0e98c870bca 0x31d421284170de6 0xabc4354c759902 0x1fda435c2cb05a2))) (q (q (w 0xa5c50c4c818b92 0xfbc1c988509433 0x17343f748518952 0x2bbc2d485e49913) (w 0x124c1d94aef8c36 0x17343cb4493890a 0x323663a878e9917 0x239a647c27706cd)) (q (w 0x6cc1924c91871a 0x74c64385e48367 0x150463e43258a86 0x13a46384c7d8a2a) (w 0xdec2af834c9927 0x17446464c958c06 0x2e0e13b8b82991b 0x1ab264bc56b0995))))) (q (q (q (q (w 0x257a1c9c4b90726 0x2b7c28244b983ee 0x2b7e4ab80088d5b 0x32660c983f309ad) (w 0xdbe438836f16f1 0x1eba5bcc35705dd 0x175c25c4c9b9336 0x32762a189cc8973)) (q (w 0x179264fc0ed05d5 0x12b45dd4ca18a86 0x257e2e9895e9947 0x325a5d3c395174d) (w 0xa141b34c978722 0xa2c1164ca5832e 0x217c6524ca7852e 0x18ba42fc3f3032e))) (q (q (w 0xa8403d4ca58b02 0x32ae1d1851a9953 0x30f219bc337186d 0xa541938317069a) (w 0xa2444a42958346 0x2eee25d8bba986f 0x16e41598c650459 0x30f62ed8c4d05de)) (q (w 0x1644656c1971245 0x2842657c3f3050a 0x25de25580e712ee 0x2252658ca6300b5) (w 0xfa40a64cb384be 0x25320a6c57b07ca 0x9a4136826f11a2 0x30a45be4cb58afa)))) (q (q (q (w 0x16a42eb87a70e86 0x19f45f587cc96fb 0x10ac2b286b10a72 0x39c27783c7048a) (w 0x16d43b086030692 0x12ac16581a30f42 0x261c5118c5905a2 0x1e3c42487790646)) (q (w 0x1e3a358c5df0bca 0x25dc3b04beb8596 0xd343d0856d12ef 0x24fc56b87cf0f9a) (w 0xdec1c08acd0a6a 0x2124093832313c6 0x177c2f286b10f1e 0x30a651b8c8a8d63))) (q (q (w 0x21240938c9512ed 0x1f343d087cf0ada 0x16a42ef8c2912fe 0x16bc5f585d70ba6) (w 0xc8c3c746b18d62 0x323439586b112ef 0x13844f546b18ba2 0x24d2614c32313c6)) (q (w 0x24fc11685e9055e 0x1ac635887b2926b 0x2a2265ac14d1969 0x1afc3584b7596ea) (w 0x249e0c989268d63 0x32de06f817d1055 0x32e6212841708a5 0x20345b5c19316d5))))))) (q (q (q (q (q (q (w 0x241a406c1931246 0x1e2c483c0e503d2 0x23c1754cbb8f32 0x34465fc205197b) (w 0x27ac0a18965044e 0x288c4f18a6b0416 0x50e30d8323055a 0x25324b2cbc90855)) (q (w 0x27b25e4c39103ca 0x6944b9837f062e 0x14d46144cc186a2 0x330e30d878f0bca) (w 0x1e3c5ae84e118b1 0x24d25aec61b013e 0xc8c0dc8c17051e 0x26d4520811c926b))) (q (q (w 0x1e843e680e503d2 0x2b3449a81111726 0x2d743c785e51852 0x109420b84531986) (w 0x1de42e8861b0222 0x14d46148c8a926b 0x24f2520c61b0bca 0x7642778c1f17f2)) (q (w 0x288c51381430416 0x29043c78323055a 0x186c2f28111082e 0x105c2e8893508a6) (w 0x1ac40888c8d084a 0x24d62558cba8287 0x1dac5d881731929 0x24843844a418f56)))) (q (q (q (w 0x241c3d6875d101a 0x27c4bf8cb71482 0x24d419182cb146e 0x174c2d785a90c36) (w 0x1ac464684ab0bae 0x1d62384c5d10286 0x20ac65b8173192a 0xb2c0728a37013e)) (q (w 0x1c243b987750646 0x1ac464684ab0ba2 0x175c2d785a90c36 0x5d441547098286) (w 0x28da0bac0df0976 0x322c406c61b0646 0x1040588824926b 0x248464a871302e6))) (q (q (w 0x70448384bb0ece 0xc8c16582c9013e 0x186c3f8879503d2 0x325425d87608163) (w 0xc8c44684e1120e 0x24d405887cd0f1e 0x174c2d785a90c36 0x138464a875c8163)) (q (w 0x223440680ab02ea 0x1e2c5be87a70646 0x186c3588c8d0162 0x1c240a185d70b52) (w 0x5d43ac40b18ba2 0x138439f809f192a 0x22344c182cb101a 0x2c43b9877f0646))))) (q (q (q (q (w 0x16a42d787090ba2 0x186c3588c8d0286 0xfbc51540b18f66 0x2c428e89008287) (w 0x25d411644bb8f66 0xde42ad834c8d63 0x174c3e647098c06 0xc9c1918b4a8ebb)) (q (w 0x1f2a483c4f309ea 0x16ac29387cf173a 0xc944a049218a3a 0x1d7449087790f96) (w 0x186c25d80b1082e 0x1e72058c7b30b9a 0x68c61143258ba2 0x13cc61a84f68977))) (q (q (w 0xc601885168ebb 0x14aa3cec56b0b3d 0x26fc3bc452b9326 0x24d628687a69243) (w 0x87a4bac2b31691 0x74c649498390e2 0x21c449b82189327 0x13a45b981d318c6)) (q (w 0x1ccc58283a2946f 0x167c5db855307b2 0xa8c4dd85770b4a 0x290618b8327126e) (w 0x2d2e3c185311001 0x290a5aec6ff128d 0x145a0c2c041030a 0x12ac41c4b7396ee)))) (q (q (q (w 0x180460e8b4896ef 0x1ac25bec2ad03ee 0x1ac62ed82ef03fa 0x2dda5d8c5650c0d) (w 0x19e416c4b7781ca 0x2fe63008c1c8cf3 0xdf2058c0b10fa1 0x170c0584c17986e)) (q (w 0x19b633682c08163 0x1ac2611ca690539 0x156c11646b1989a 0x2bc62ed8af0986b) (w 0x319461bc25d0b3d 0x2e165c2822c98b3 0x30da2cec5790b39 0x61c3a64c3784d2))) (q (q (w 0x179c24586069917 0x324e0f28c968917 0x16c42f48a530459 0x2afe2998abe992b) (w 0xe2a64bc5b11961 0x1a021c5c6090a9e 0x17a46394cb1989a 0x157c6268b8498e7)) (q (w 0xec4b24b858c0e 0x19dc44b496581c6 0x32d45674677978e 0x2fb63338bec978f) (w 0x2dd265ac03b023d 0x18fc6104cb78006 0x181463986088c7f 0x7f45bc4c73863a)))))) (q (q (q (q (q (w 0x32ee1c6875c96f3 0x4aa120c24109f1 0x9dc6214cc38356 0x2de62ed8b7884ef) (w 0x26e04d84650829 0x1c4037826f1955 0x119600c8a0684df 0x2d92377c2ad0ddd)) (q (w 0x18745c64a07855a 0x294e2ed8a5296cb 0x25821b5c36b15ad 0x176453c4ad78a4a) (w 0x1bde2ee86f694f3 0x28da5c6c53f1739 0x99c1374a378a6e 0x242e2da890a84df))) (q (q (w 0x30a25cec19d1875 0xf4c5f34c298c42 0x2f9e197888687a7 0x13c440a80031531) (w 0x16d430385bb0846 0x334168849b0596 0x66c50c4a99865e 0x2ce05980ea9433)) (q (w 0x2e12075c0ab02e9 0x174c59c4175863a 0x2ce619a8bd2863b 0x344626808f05d1) (w 0x24bc10582cb03b2 0x268a5c2c2ad0bae 0xc0c477891701a6 0x2b342d58b8c9877)))) (q (q (q (w 0x13541e88694971b 0x1aac42d86a311a6 0x1bfc37d86fd0c9a 0x24c0044cab8956) (w 0x8b410585e90c72 0x2b2c4a688d70cbe 0x2b3c5b689a112b2 0x175c379853509d2)) (q (w 0x196231cc31d055a 0x3441d9870d00d6 0x124461584e1030a 0x70426c84950906) (w 0x24bc10582cb13d6 0x1d84140896d11de 0x2734229851d0f9e 0x616088831d055a))) (q (q (w 0x2e43448c830e99 0x80410680090132 0x269c175833503ca 0x82c16581c11592) (w 0x14b44b688ef125e 0x1fcc3b387ef0502 0xab42eb81850c32 0x18643e44185863a)) (q (w 0x2eec0c28535139a 0x18e40588425082e 0x6164a086391096 0x1a8c46983b7174d) (w 0x32ac32686ab10b6 0x242c37f86fb0dfa 0x91424584150b7a 0x12ac21284eb14d6))))) (q (q (q (q (w 0x6544e5833513fe 0x1c06888ef125e 0xd7c4d784170222 0xbac10280030162) (w 0x13662eb89a3055a 0x31343b588ad0ed9 0x24bc26c8acd03b2 0x268c4e5833511de)) (q (w 0x259441580d301b2 0x12ac2eb81951946 0x1ae415b44d98162 0x30543e7874717de) (w 0x1bcc56687cd0e56 0x175c05884ab09b2 0xcbc24a89ea89b3 0x89c0038cbe89d7))) (q (q (w 0x82c1658a6b01a2 0x296a31cc2ad0bae 0x190c36285050c16 0x34c0f2811b1056) (w 0x23bc62689a305ce 0x61c31c8303065a 0x148c30c84eb0e8e 0x105c3e587c90ec2)) (q (w 0x175c26c87cd055a 0x14160588bbb0222 0x2b845648c4d1395 0x61c61d460b921e) (w 0x182c3a68b850c73 0x4443f987670502 0x1822305c5d7159a 0xcbc24a892f09de)))) (q (q (q (w 0x2e1431c8746892b 0x1d843e78281092a 0x2b343058619139a 0x105c0888bbb0a0a) (w 0x212c26c85d70162 0x6164a0818509b2 0x21da24ac2630459 0x1c3425084e7077a)) (q (w 0x67c30485f51072 0x1d1c615832f1126 0x18645dd8761067e 0x2c40728aed0f92) (w 0x13664108824877b 0xcfc07283bd030e 0x18521dec0b10f42 0x13be2b685270956))) (q (q (w 0x1bca282c1e91096 0x222fac417171a 0x1bca305c0490086 0x1f3230ac9130a6a) (w 0xef419f86150a0a 0x1e8405885f50f9e 0x1bca282c941030a 0x34c1af8425178e)) (q (w 0x217c38681a115da 0x18643e484ab067e 0x2c43e7850d0ec2 0x1f340f484ee8c2b) (w 0x141430c87c90c2a 0xef439585f50f9e 0x2c40c287a1067e 0x30d20c2c7791282)))))))) (q (q (q (q (q (q (q (w 0xef630286090bd2 0x16c42f48c630459 0x1aac46944ef82ea 0x32340c245058df6) (w 0x16a42da82ee830b 0x18e62d886068c2b 0x19662b7856d0d29 0x19e22c6c2390b19)) (q (w 0x7a433cc56d0a4e 0x39419f84d89043 0x1b46368857289b3 0x1f420f3c1e70d29) (w 0x61c08d4185830a 0x63c0ca871e8d2b 0x1ae415b8746904b 0x1094494842b103a))) (q (q (w 0x26bc07980d3182a 0x27c2eb80b106be 0x245038c88856f 0x26bc07680f5056e) (w 0x27c058894106be 0xade65c85d7030a 0x6845e386770f99 0x1d843e7885f0e1a)) (q (w 0x1434069833f06be 0x10943d0833f1072 0x1bcc3bc80b10956 0x32e415b87c90bea) (w 0xc6c4aa40b18fa2 0x17d643f872a856f 0x61233bc9450e55 0x113c4a080b10bea)))) (q (q (q (w 0x15c445540b18162 0xab40798bfa830b 0x2c605887d08ae3 0x329a2fac5db135d) (w 0xace173821f0566 0x2c241ccc6d0f91 0x21aa058c94118ea 0x14843c1485f91de)) (q (w 0x1fc2297c52f0f02 0x1e123c1c77f0a52 0x184a43bc5250a52 0x12ac4698a731926) (w 0x21fe3708835103a 0x2c2449c3bb0719 0x16a463240b18b86 0x16ac2dc82e8915b))) (q (q (w 0x13a45a68abe85d3 0x1e5c2908798928b 0xcd430949558b8a 0x132c2dc856b05de) (w 0x10ac1c880d30a2e 0x176c40e883511a6 0x282411649658956 0x14843e64a0991de)) (q (w 0x2f0c5db45218f96 0x296e1158577168e 0x1f32539c26d16b1 0x1e3a565c7cf0a4a) (w 0x11243e448bb9176 0x1f445a6c7c5168f 0x2fdc0c2866496b3 0x2e1606c882a830b))))) (q (q (q (q (w 0xc1618283090309 0xc12349c69316c1 0x38c215430584ee 0x19644704b618d26) (w 0x6545e988ab0d06 0x11243f746598956 0x23862e787fd0fb2 0x18345fb863f0dfd)) (q (w 0x12ac5c288ab0002 0xfc01d8281032a 0x308442a8bec8c7f 0x193444e88350d86) (w 0xce41a086450c86 0x12ac31f88ab0242 0x14645bf84528c7f 0x65431f45198aa6))) (q (q (w 0x15ac28c87cf0502 0x2d6421284cd159e 0x1de43e888bb0162 0x244a28cc72b0f1e) (w 0x164426a463f8c36 0x17bc41f89128b23 0x14d448087b28c8b 0x14662e985191176)) (q (w 0x115a41fc49b15e5 0xa3c44a4af3884a 0x14643e8428f86fa 0x2256255890a8a33) (w 0x2894090490b8c0a 0x1e2e2e2878a944b 0x1e325bfc5c50f1d 0x12b45dc4ba78b8a)))) (q (q (q (w 0x14665bf8518976f 0x1e6a5dcc5c50f21 0x7f41164bbb8b8a 0x2fb62e28724978f) (w 0x2fdc1b2827706cd 0x154065815084ef 0x58c482808497f7 0x1ac0b741638266)) (q (w 0xeca61ac4c11857 0x22a241c4830922 0x1246035816f07b6 0x30ee2ae838509f1) (w 0x31d6310848d051d 0x320e1bd8cb30701 0x1ada62ec1f718b9 0x12e629e84b90066))) (q (q (w 0x8645cd824503c5 0x1a2c5e987b2848b 0x1d7a646c11b0c96 0x313464688d902fa) (w 0xcd41228273047e 0x16e4274860705ce 0x317406984b90b62 0x7dc2ed84250a7a)) (q (w 0x15ac0e48428847f 0x1ff45a88bc10722 0x31aa122c4ab18be 0x34c235849b00ea) (w 0x8fe2128c5d047e 0x37c3b78c3d0c5d 0xe4441481f701a6 0x13a429b8b5118c6)))))) (q (q (q (q (q (w 0x8fc3e087fd032a 0x146403e85cf048a 0x2f0c5a1821a80fb 0x2d445e08c7107c2) (w 0x173c3fe84e90a6e 0x7040fb842518be 0x97c116423f8582 0x16e45a482f104bf)) (q (w 0x317410c84b9047a 0x2f12414c1f70a7a 0x20a42e787fd09d2 0xb040e0823f0bf6) (w 0x1464212807d0606 0x8fe2e7824480fb 0x9160fb853d12c9 0x7dc317853b12c9))) (q (q (w 0x1f4335823f048a 0x1e3c0588b590a32 0x8fe600864280fb 0x1f43d042458236) (w 0x19ae63087d080fb 0x1f2414c8311539 0x317a03ec5190cd6 0x1f43e8866b8c36)) (q (w 0x125c1d9407d8a32 0x9f45fb4519890e 0x13a40ea88589063 0x1f65bf807c953b) (w 0x2462681cd1659 0x2f020e6c10101f6 0x67c0b14a7394e6 0xc34332416380aa)))) (q (q (q (w 0x20c41b4419f860e 0x12d422e466586ca 0x19941118c4288bb 0x9de000822384ee) (w 0x88e25586930445 0x2fb225ac045184d 0x2c403e884700fa 0x20c607282d680fb)) (q (w 0x2d6233ac0bb0ce9 0x2bac5accb7f0162 0x394538807d01ca 0x12ac5684bc580fa) (w 0x2f165e287b295a3 0x2fb63108c5f0fa1 0xf6c1388c4702d9 0x16430f840507ba))) (q (q (w 0xd34041808b182e 0x240fc8a1900ca 0x126c5fd86750542 0x1d5438d876f0652) (w 0x5cc0c4819302fa 0x39408e811b0072 0x2fb43fa80b10fbe 0x2fee568864284e3)) (q (w 0x19ac5f687f504e2 0x9c603e8b7f178a 0x2472538ca7115d5 0x186422489130a6a) (w 0x39453887c89227 0x2dfc03e87d11226 0x1f42489c7b30162 0x13345ac491d96fe))))) (q (q (q (q (w 0x1d1c18a876094e3 0x6240be861b12a6 0x8fc072811d0236 0x9c43bc87c901ca) (w 0x29c4489891d00fa 0x1124396407d8f1e 0x5860b0894c823b 0xeca03ec07d0e55)) (q (w 0xe1428b851307c2 0x17a42f38423126e 0x14dc27485a90b66 0x9c62e287f4847f) (w 0x16c42da8a6305b9 0xb7640e88351212 0xeca18ac5e70765 0xec13b4909870a))) (q (q (w 0x46605180ad0232 0x2592489c5c50fbd 0x7f46394a6383ee 0x2bae0ca86de94e3) (w 0x2b4071811304ed 0x38c65a42778146 0x2fb616b86e0978b 0x298e3a18a630e99)) (q (w 0x274c5a480150399 0x2b24080895f0b72 0x249462e81f70ece 0x112421286450f4e) (w 0x20745b188350a7a 0x34c62e87a08c8b 0x191604f84250c8a 0x317425c84e911c1)))) (q (q (q (w 0x238622485df0f4e 0x734596894f1629 0x16e427480391692 0x31740ca84b9023e) (w 0x14f421287b303ee 0x3174069891d0cd6 0x191432188e10f42 0x247403e80b1084a)) (q (w 0x1d453182be8c8b 0x1914235849b0e9a 0x14f403e80a90892 0x2ce215fc91d0cd6) (w 0x1c3c10f82b304e6 0x1ae408f8cad0072 0x12ac0ca86830c86 0x2ea43eb896501a6))) (q (q (w 0x273463081f718ba 0x109415f87a30f6a 0x14f42e980b10bde 0x84a159c91d0cd6) (w 0x14b43e542bd857a 0x23b40e242bf8f9e 0x45fb8687038b 0x14d432c87cb04ee)) (q (w 0x38c05180ad0a3a 0x1f2a296c281022a 0x2fdc34382bf038a 0x9dc000849b02ea) (w 0x7f43a386590ec2 0xa042968965192e 0x20d405180ad0152 0x45407180df0956))))))) (q (q (q (q (q (q (w 0x30043bc87b30f9e 0x1f3c08c877882eb 0x190c3418195023e 0x32c208cc1750f66) (w 0x1c640cd8c49044e 0x1eca0e2c7530eda 0x11ac1d081c504ee 0x37c08984d309aa)) (q (w 0x1a0c35c811901a6 0x12ac054809f02ea 0xacc48e807d0f42 0x44e48e831d16b2) (w 0x306a08ccc01168d 0x1d1c3b08329033a 0x20d408c80df0c36 0x4660548b470956))) (q (q (w 0x6bc0b989230e19 0x1d1c194849b1906 0x12ac08c86b90f9e 0xc7430d80a9168e) (w 0x44e03e891d0226 0x44c08cc0b10f89 0x5d65a3891c8227 0x394576866b0f65)) (q (w 0x19040f38430838b 0x2b3a0f3c0e5103a 0x2ed41a6835d04da 0x1c340d7828f172a) (w 0xf3c0f38643124e 0x179c21183c10766 0x20fc30285b30bd2 0x1de43a3849b0652)))) (q (q (q (w 0x2bb40e287b30c36 0x247404f84fd02ea 0x1f405180ad0152 0xc7408980e505a6) (w 0x61203ec119123a 0x1994140830d060e 0x5d61a9828e8227 0x293a03ec07d0f1d)) (q (w 0x6161b483650672 0x50a0e2c0e50cad 0x47c26a83b70046 0x12b440c84b71652) (w 0xaf2011c0df02fa 0x31220a1c68d0cba 0x1f439541e78336 0x9dc225827084ef))) (q (q (w 0xa04142870684e3 0xace0768c50850b 0x9c43ca844b04ed 0xaae4a582aa84e3) (w 0x19ea15ec0650109 0x1034211435d8692 0x84c32a82c0879f 0x9dc22682708863)) (q (w 0x12de26d816e84e3 0x2c413889130f21 0x2c413887d7089e 0x29c416e427184ee) (w 0x12ac3a3849b0c0a 0x14b6151837885bb 0x131a320c0a91055 0xf9e0b5816707ce))))) (q (q (q (q (w 0x19160728bfb0235 0x19562d685bb05cd 0x12440b3846302dd 0x106c279446380d2) (w 0x195e0e582c88923 0x76432cca9509f1 0xd342da86568e0f 0xc8c151852d0e12)) (q (w 0xae01580668caf 0x19e0d180c7130d 0x191605481890c89 0x2102336c66d0241) (w 0x24223cac5530922 0x20665558c310bce 0x106c48485e71555 0x154c5678ac30aea))) (q (q (w 0x20ae4f386028837 0x156c2cc8ad50375 0x2724301870914de 0xde416582d10b6a) (w 0x27ac2f2829d083a 0x2bd44f1880d056e 0x1e522ccc323089a 0x14fc384cacd0b56)) (q (w 0x20363d985990f2b 0xb2c16885b51055 0xc8c4f58497083a 0x2dbc1f285a29057) (w 0x2f7c21148e187f2 0xa7463448ed89f2 0x78218bc3171376 0xc8c1568a2713c2)))) (q (q (q (w 0x1e062e08780923b 0x8b21dec9bb0779 0x17a46318c45164a 0x257e2a085530b62) (w 0x1b41f5802b074d 0x2062015c3b1075a 0x17043fd406d92be 0x5b404a813a874f)) (q (w 0xe7428d413b82de 0xb220b6c57b03fe 0xc8c44681d30b6a 0x1f3c29387cc873b) (w 0x274e0db896a92cb 0xe324f3cba11411 0x2a923aec75d075a 0x1cd2527c2270526))) (q (q (w 0x2eca531c7510312 0x11ec26b4a6f833e 0x9d613a836694e3 0x15c2537ca6f0676) (w 0x2fa2063c0c70342 0x27aa2b8cb6b014e 0x5cc4f14a958646 0xf5c368839693c7)) (q (w 0xb54469850104b2 0x2d8c19f80e90c26 0xc342a340e98956 0x28cc12cc255110a) (w 0x207441a80e8872f 0x82447143d7903e 0x22bc1eb86e10bc2 0xe5a104c4ab067e)))))) (q (q (q (q (q (w 0x216c26a83b70622 0x28bc37586e90d1a 0x9d21cbc4ab106a 0xc8c55c42758682) (w 0x308c3ce45019102 0x1dcc28e832310a6 0x1aec37185c50bc2 0x2ae22a3c55309a6)) (q (w 0x5e4391875900ce 0x140423585470312 0x1ddc41f873f0956 0x2202280ca390aa6) (w 0x151e2e287b312ee 0x91e04482471549 0x168a18bc3170765 0xc5c306856b1846))) (q (q (w 0x1b4624b84870aa6 0x16c42da87070459 0x293c477897f14d2 0x5e4385875f00d6) (w 0x1e343a283b3031a 0x5cc1f685c50da2 0x121c24b84d309a2 0x216c2a3846b0936)) (q (w 0x178437086e9106a 0x241a2a3c4ab0aa6 0x154c55588810b62 0xc8c4a287988da3) (w 0x15d42cf47078aa6 0x1c1c6118b910766 0x1b4424384970b8a 0x151c28e85290f66)))) (q (q (q (w 0x140651c85530a02 0xb1e4e282c70845 0x9cc42d8b870b45 0x151e2f08a4b0dd2) (w 0x1c7c41b89a313cd 0x6540c787430e7a 0x1834431856b0a8e 0x17843708835124a)) (q (w 0x15d462c45478956 0x151c28e8b9113ce 0x2bd416383891212 0x16cc2f3830316fe) (w 0x2aac44085a90b62 0x1e7430645478aa6 0x20d437185e10a3a 0x217435c86bb04e6))) (q (q (w 0x91a383c4ab09a6 0x23bc03883fd0526 0x1d0428c873d0e3a 0x5cc0c1818f032e) (w 0x11ac2f783030e0e 0x2e42123c4970936 0x147431d83910a22 0x1aec2b586e30bc2)) (q (w 0x18ee25584d310a6 0x1ac0ec8a4f0459 0x1cf438e865907fa 0x63c0cb87410a32) (w 0x16d431d81730306 0x25fc53485a90b62 0x126c24b85c5048e 0x17bc280854708d6))))) (q (q (q (q (w 0x1ae3e48a390aa6 0x28aa123cac905dd 0x3941ac811b014e 0x275c1918a0c8a03) (w 0x18ee0da828e8a8f 0x1c0232cc0e50f41 0x275a383c7371246 0x1c022a3c54713d6)) (q (w 0x134a385c71f031a 0x1784374885b13c6 0x14ac2a3846b13ae 0x151e506806b0956) (w 0x19942c388550d31 0x28cc1d3858786d2 0x1bac34684d5076e 0x20d425586e910b6))) (q (q (w 0x199629585e10dc2 0x1c7639f8af51571 0x1c7c39e80c70e05 0x31e4eb8af50e86) (w 0xedc08983110d31 0x89432881ec8227 0x10ac01282230d26 0x251c08981ed91a6)) (q (w 0x18444318361074e 0x199413a84d51466 0x1bac32e868d0bde 0x20743c086e910b6) (w 0x1b8441a84ab145e 0x31a111c52b0bc2 0x1784370883510c6 0x63c0c181950956)))) (q (q (q (w 0x126c3a340c7832e 0x151c0638222844b 0x2dfa063c06b0a56 0x7f45c442238646) (w 0x2edc053802286c3 0x29e11187b28047 0x1f3a111c3a10e31 0x18ec386454780d6)) (q (w 0x11ac308833508ae 0x20d442d84d31246 0x14c42f086e10dd2 0x177c21287790a8e) (w 0x2d222a3c0a70956 0x126c1b946118402 0x5cc64189730976 0x1db4033879a86e7))) (q (q (w 0xdcc3d6835d0b8a 0x5d463940678956 0x1db43a987190936 0x1cdc0be81890326) (w 0x261a033c17300ce 0x306a0bac77310f2 0x14c42f086e1106a 0x12ac05885c502ea)) (q (w 0x177c579417582e6 0x1ac033817506e7 0x1ecc2a380c7014e 0xc44519869880cf) (w 0x1ba441a885b076e 0x178413c8bf70dc2 0x29e2558a4b0dbe 0x2d2c2ed89a112b5)))))))))) (q (q (q (q (q (w 0x1d4c053851d10ee 0x1e6c57a88ef055a 0xc0c10487ad0b8a 0x2bd45dd41758f0a) (w 0x5d425dc18f0ea6 0x5d603380c700d6 0x151e14085311495 0x5d403383030ef2)) (q (w 0x2de45f787508c77 0x1d0c47782ad01e6 0x1b845bf8af50e7a 0x1bac3468b1b0956) (w 0x1c7414085310bc2 0xc0c31d8183031e 0x1cd2328c06702ea 0x1c7c57a8277128e))) (q (q (w 0x1b8441a84ab0ca2 0x63c38e85310bc2 0x19c0ba863b032a 0x2d8c069889482eb) (w 0x11ac30288630f5a 0x1ac0ba84ab09a6 0x216c3708835103a 0x12ec03385e10dd2)) (q (w 0x1ac490806b00ce 0x44c56b81ec8977 0x135419f83ef0b06 0x17bc2a38275115e) (w 0x1bac32e868d0502 0x1b9c36d86e910b6 0x1b8441a8a2f103a 0x7b625585310bc2)))) (q (q (q (w 0x218c3d082dd0f99 0x1b8441a838b0ada 0x12ac29885e10502 0x63c11281ed031e) (w 0x5d425d877903da 0x19e3e480c700ce 0xdb44dd881d06c1 0x247414d807a818f)) (q (w 0x16cc50f842280f7 0x6b45bd815115ee 0x5d6194849b0182 0xda41b2827d066d) (w 0x292c6028bd283db 0xfc4538427d831e 0xb7634b84808537 0xeac5b1857104a9))) (q (q (w 0xc441db84d51466 0x283219bc4ab0312 0xd8626680670c3e 0x16ec3038a0f0845) (w 0xc8c5ec82d10b6a 0x173c058879b1106 0x2321b2c46b0ff6 0x27243e68815130a)) (q (w 0x27c42dc85bb13da 0x2f6415b82d110de 0x288c0da83230f42 0x153443e870d0f1e) (w 0x1b8436285df0162 0x11ac2e7852b0bc2 0xd941f987cb07da 0x216c26a84d30f02))))) (w 0xd8429585e10dd2 0x133403385df0c5e 0x36586c2 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222652312633348),(16,8265100717857529208985),(17,479174402800882894017942042323497655705625),(21,323987033116837066767743952338959075606673),(24,74357498236005667501695111),(35,761192459464155268),(45,9187550532977523703905),(51,77380587516760990008942679),(53,633901773564544892997450276951),(54,633901773933556344464890044585),(57,79172421296209),(58,864776896871931929),(60,9335097462319832473764),(61,42041460233989278491441806816897654929),(62,9335092931777203462169),(72,9334876759545986932886),(76,3481897),(77,117661972979867),(78,968373436358566035),(82,1842018978516606982),(83,2454429082889684632285343251693597),(87,824254950418931862),(88,16979255381),(89,67103500276667713489936531),(99,8377271543961413926237506257035351),(106,119996218156261733401092121),(109,616563055420211393316076634262),(116,945889564609093363007708733495),(117,391859898906026009),(119,689133764974657566),(123,968374537145335958),(133,963870386419859607),(134,9445746381770133438623),(137,58492522465413235740263973022645616669),(140,16980279383),(142,1121520012474613784),(148,188022327271455),(154,23690199102),(157,549711270910478344857154977934),(161,8782540869556344792471200375939080),(166,591805161882311353947127013526),(171,3578916065873425022998),(176,103372345096056920938913879),(177,557121078272726585324201902213),(180,68010268423848631332905102),(182,9076838540037728886919),(184,549711271242537766876087525511),(186,76473413554718501867069593),(194,14906410399176231034912),(204,136354475253856),(207,1819489987679600669),(217,9445746381770603176093),(226,819741999438700567),(228,23019241566),(230,574474000741979680196294533256),(243,76472675441731484377055377),(246,122113314206227216806109216),(260,299615343009071435347533307936),(261,103366375415941),(264,89464347790445215167488017),(266,138553498476640),(273,1080943082923106385),(274,139103053717532),(281,61147003104704681136616215439278194764),(282,855784545857036423),(287,5132071145447509560596275303620756),(288,8707894651363545030829),(290,3579060181061098192916),(291,74355948493304303359090820),(297,210013029539887),(298,4132476041012858945552),(300,435580040676359656247212400921630971502617),(303,105015844151468),(311,74357461319992923332534415),(312,1139537711398125655),(314,1441187618040913952),(315,1139537711398584407),(317,2271852729299684337512623165022254),(318,8194885798074260897645390284955673),(322,756683909819277361),(327,633901772789642017670159401105),(330,9445872482559229943961),(333,12987016787980898795549),(334,132504104681649),(338,77380144655278989489987729),(341,8855301951524279926928),(345,1040432130579177619),(347,1139536062601142440),(348,12987070831177568067609),(350,62870046294216368882516103),(351,131956697014313),(355,42540427899123949468938286470893379765),(363,227053513662486),(366,37480131907821365579317276),(370,104465886920854),(372,124807321936022),(374,2892073),(377,544759509646406076895413289100),(379,4868332964280174423327107244474504),(380,224851335888900),(382,1108009767241474203),(383,7674552683927042113669),(384,6235720160275651002503),(386,122105677168612308198793248),(392,1585320401255530525),(394,139105066926284),(395,5192923329041194507832875638333629),(396,103915996954781),(398,139104932995303),(402,136351522422869),(411,63477777053745834130226718140371542041),(418,210013029621791),(422,106115691282591),(428,10330424401798990340103),(429,138550679740470),(430,51682885427231),(432,5132046385739438958231683542474816),(434,344403642642438834804195698521548433915936),(437,869299743725363377),(439,77682560577619534850367654),(441,123155503849559),(442,1130533811484336284),(457,4058752127208035835926),(459,68629042028144747079485932027754291225),(461,74357129229057803783684231),(462,77380587539282838114705577),(464,131947905556497),(467,131956697145456),(469,224306412503116),(475,1585320401457225760),(478,9445872508950931841198),(479,7748447747163028619411),(480,1153060606586691772),(486,636377351706831180215142916232),(487,990909029164417171),(489,188022327484495),(491,15237515061374508081207),(495,125358553669716),(499,554663031953081595893319418006),(507,103366375415956),(521,4169428067158266871840),(524,11843246591219194896409),(525,633901773859769369270167445601),(536,257509664014224383754369138696),(539,927853684095951003),(558,1891562427138105370),(561,37222724788103240020365959704943403144),(562,108313439338637),(567,123323420671532149682978848),(577,139103322218702),(581,1139540462795194525),(584,8707908163813708112085),(585,123709890871453),(586,131404123218092),(590,9076622342513382047892),(591,4169428084752600662048),(594,217709812637772),(595,12986944727088862855199),(600,12986944721041146249247),(602,59848063818106017361830023),(603,77681785800844994575253646),(604,75264155684703895750516887),(612,123160269340830),(613,1071984270166769830),(620,3210026233039958515732),(629,77380587534781986460991645),(631,5132024103121221598290560886759581),(640,3122273123302381108581997758112441923092586521),(642,210562986991686),(643,1612398074985766950),(646,5838921759),(650,1031423831812808851),(652,139103053717710),(655,4169428086951623770150),(656,126459139006569),(661,1080989266169765993),(662,9445818439365111021737),(663,1035953269896061033),(675,4464621008333759127584),(689,3449113),(692,10330415389651463372805),(703,596758434119235748101247860910),(705,1720437187378135121),(707,63477127449603647469488873058236596256),(709,1139511323186806948),(710,111225344864159680141066285),(712,279807698175895012607363776544),(716,42540427931314017563014463930114678952),(718,77380144848956864553672879),(757,9076816018191838306482),(762,8523260553799729856660),(764,1445673074249875476),(768,9334921796642577686697),(773,84122438606985),(776,1040435979809603719),(778,1130507972356915350),(792,218254266122244),(793,1153027620096827559),(794,213858904293420),(795,99516339626118),(796,1139540463332327612),(798,824246153117745284),(799,1139547610493542593),(800,28412966733120985450618902),(802,3579060193707361017881),(803,117659824472149),(805,3514649),(806,3547417),(807,3547423),(809,3350823),(810,116011228913830),(811,77380587593311189430771871),(812,100061396803607),(814,3547433),(815,1139542110049312935),(816,217707194990636),(817,216060075294796),(819,224854020571180),(821,1139547610426122409),(822,18135842811238431282331656),(825,1031427681043259565),(826,66498779238544706425299091),(827,85772108210197),(828,4169428061659299364886),(829,423386197889835039),(830,3547447),(831,1026918033095172228),(832,1040435979809554582),(838,3547457),(839,138548934615101),(840,3763541157889266212870),(842,10330469431197724491796),(844,222657145061452),(845,217709342736460),(846,125352446599209),(847,8412530547011919970441),(848,100615582834820),(849,10330559509787811454981),(851,12986944728738600329247),(852,117661971955765),(853,3449175),(854,495453140528119846),(855,115456548303288441397321772),(856,5071174386037333283627667467509910),(857,8560329705973257527462),(858,307037240588872628475169177628),(859,8560329705973257527465),(862,105009669398550),(863,141304224751680),(864,4058720593213074628633),(866,3383655),(867,197369921331294),(868,9335065917328211648672),(869,4169432591648816554025),(870,37480722248671019093557292),(872,633901773564580930594052513960),(873,99516809379987),(877,3481969),(878,76169411045732989051043988),(879,4464580475937247166496),(881,3449209),(882,9445818439364976574623),(886,15302557817),(887,959367338091946117),(888,3121473),(889,1867861),(890,8560320698774472663204),(891,8191322751510859006111),(899,871582328814543361366133309464),(900,9335174030110970650837),(901,5756068777312087449624),(915,75264524646572878884945944),(942,5132024103121443089841977275252868),(960,125355600846888),(961,8486511172590022500448),(965,100067638714422),(970,1139547611097506005),(1030,5192923331459230641527216082845760),(1031,99517413433477),(1032,1107989974220185750),(1033,846776247090651269),(1035,28412966809682178847457288),(1036,633901773564567414846898421929),(1037,869294245831483545),(1038,3383639),(1039,3383607),(1040,508963386433019926),(1041,1071984270166614182),(1042,702645111263600673),(1043,210014305050686),(1044,391848905735921689),(1045,633901773527669419250218868904),(1046,3468379716618840883208),(1047,1107986125795016852),(1048,1860034479222349849),(1049,99516071190662),(1050,3383679),(1052,1008854149649326105),(1053,66499000599473590939918484),(1054,227056533880894),(1055,9445872506201683009693),(1056,1139547611097506012),(1057,16711360596),(1058,10268639316),(1059,8053751832),(1060,10268639328),(1061,8053850136),(1062,3137913),(1063,334868258751133448624054164057341902921736),(1064,34155954870289456265691158),(1065,495449291633688608),(1066,210014103625815),(1067,423374103261970464),(1068,8560320698775009263749),(1069,3514721),(1070,29319919527907518755242016),(1071,1139510223205376148),(1072,14362091615),(1073,210013029670967),(1074,4169428067158266970160),(1075,227055460081686),(1076,106389641590200916993515552),(1077,846776247426293908),(1078,689132662241525788),(1079,135802303979668),(1080,106115355779241),(1081,1441187618577842208),(1082,9445818439364976648352),(1085,117108257234996),(1086,84122639433780),(1087,113949818828313847023517751),(1088,9445872508951536042172),(1091,103366241001619),(1092,117110606307475),(1093,959366236432547972),(1094,9445872513898734166197),(1095,855784545856987271),(1096,869295344739147911),(1097,116562259910788),(1099,1720437186975481918),(1100,1697892797337960480),(1101,105015844151461),(1102,3416373),(1103,10268639318),(1104,8855464059666629992472),(1105,8781695141206178586793),(1106,1139510223473713300),(1107,855784546259771542),(1108,1139511323186667668),(1109,4058707070319363227680),(1110,75868987556423631027691686),(1111,423374103261872160),(1112,3088705),(1113,9335137974922719338656),(1114,1157563658806239297),(1115,194070111248406),(1116,436896997979717654),(1117,1867956),(1118,117110136283270),(1119,1867901),(1120,11806353092076122857501),(1121,16711852118),(1122,5111763979158803083382923770331308),(1123,188026622500934),(1124,1697913688730034217),(1125,62870636653085369849487502),(1126,869298093920936096),(1127,3514711),(1128,554661822473859659052858130574),(1130,86867257270295),(1131,76471236595698683505442950),(1132,711652310518341665),(1133,106115557138606),(1134,188573828309086),(1135,1441205211434975263),(1136,5192923329041194539364670300881056),(1137,51681207705638),(1138,3320765255821304053764),(1139,76171182117838041390874820),(1140,76171182140357687318487176),(1141,2064437),(1142,39216871107069651019518920144064970920),(1143,139100905971886),(1144,9224480046622218576019),(1145,63475357754257671850197139),(1146,100617461989524),(1147,125354526810136),(1148,1139531116677685405),(1149,959367336615452819),(1150,636377653938286083874718392489),(1151,136894969708568),(1152,1139547611433074881),(1153,7859137221553789517971),(1154,123709689569425),(1156,1031444175731146949),(1157,7748514370367727721443671172456535),(1158,9076653868811292082326),(1159,1139511323186667653),(1160,9335160511064878760114),(1161,136353669611573),(1162,62870046267194771252543621),(1163,19647258394216945212899348),(1164,29319919527907518889558048),(1165,756695457309204614),(1166,76472970675218252400263336),(1167,995348850271567904),(1168,131952670613609),(1169,12987016787982039646225),(1170,210012559908895),(1171,10330613552982870114321),(1172,117658348167263),(1173,6004202364495146816440283554938888),(1174,824258248953725061),(1175,103366375415972),(1176,99517749108884),(1177,99517815898244),(1178,1008906378532282399),(1179,1040433780048076967),(1180,25637150830),(1181,8560320698774942154901),(1182,7822122132367738052740),(1183,1153060604975915181),(1184,1474645),(1185,62870599741582824055185553),(1187,210014305050718),(1188,136905372786913),(1189,105565935476894),(1190,1121523316177813670),(1191,963857191877664901),(1192,118209782145156),(1193,79167588868105),(1194,1035953270701367401),(1195,1107994922022486151),(1196,131957435981998),(1197,8781695141208258961583),(1198,1612350795918647366),(1199,77380587638373577205080233),(1200,13577312604388730921008),(1201,9445602264932722991264),(1202,131956831232041),(1203,7121298999747663880337),(1204,19647332235234786312110100),(1205,1139543209829392544),(1206,1040432131183337631),(1207,544992735825420310),(1208,5132068667752713950691749931401348),(1210,1040435980078080166),(1211,139101174472756),(1212,103366240837765),(1213,126451958226985),(1214,16913170553),(1215,9445872513900143747260),(1216,1080990368634101844),(1217,8560158547195238596744),(1218,9076843046387410083975),(1219,9445872482560035258516),(1220,124807187701924),(1221,124806717800596),(1222,1067447680156934276),(1223,136353669947512),(1224,1085473625753428145),(1225,9335137995816191828137),(1226,1040432131183132807),(1227,869299744128032949),(1228,9445818439364641202336),(1229,1116979577060253751),(1230,9298023808193663434908),(1231,1031423832416747653),(1232,1108016912255041711),(1233,1107986125795221654),(1234,9335183005420965167254),(1235,1040435979809628310),(1236,1080943079768596521),(1237,47833118138390),(1238,8855301943827497287845),(1239,9076662876011016405140),(1240,9445872497403912102053),(1241,6494006103054195196039),(1242,131951059410985),(1243,954848893111279751),(1244,1121500773102297223),(1245,139101174472878),(1246,9076870068535266418886),(1247,131949516365865),(1248,9445818439364506919072),(1249,1130533264211607716),(1251,14094069163918753251368),(1252,125355601207437),(1253,1121500773102297238),(1254,140754200363191),(1255,8855464076159304409142),(1256,131956697145449),(1257,9335137992515241042073),(1258,125356406153316),(1259,15302295673),(1260,9445872506201682968733),(1261,9445872482560169549984),(1262,1139534413736370321),(1263,532369531816794499237045960839),(1264,103366241173637),(1266,564567155771003225575670390932),(1267,9445872508950931742894),(1268,77380587620358628872519861),(1269,77380587534779238151790760),(1271,1787959290313760772),(1273,210013231210558),(1274,1837530776884428881),(1275,10330320812410021150725),(1276,11806425149670160670752),(1277,8412584580857035210768),(1278,436900847075967008),(1279,436899197338763296),(1280,1396149973036507155),(1281,9076766464300138512543),(1282,968380035039142047),(1283,1031424932129742981),(1284,9445872497403442348204),(1285,125356540370998),(1286,125357211459648),(1288,1720435537305067551),(1289,125358687854678),(1290,1823973793681547270),(1291,210014304976975),(1292,6383334645262242160775),(1293,12987016787981436035104),(1294,170427993546777),(1296,136354743689336),(1297,1139516820879220884),(1298,4464580457792821952520),(1299,1139516820879220900),(1300,9482446177196128600118),(1302,633901773121805020831254225044),(1304,990910129817288852),(1305,1720568578212225056),(1306,108312969494662),(1307,9335092958717990576297),(1308,1867897),(1309,1585320401322639391),(1310,968378385771700374),(1311,4464580457792821968916),(1312,348491185451042873032619328034278568919064),(1313,257506036793989633953746812936),(1314,74357461126318346468384831),(1315,8117535783463230546077),(1316,21542936680),(1318,74356870862035935812698271),(1320,1139527815861141661),(1321,8892375605650314944687),(1322,1724914395572043808),(1323,1265564827913945120),(1324,945814603091556729632995000364),(1325,596757225156450586629024088233),(1326,1867862),(1327,3579060199205053530137),(1328,959372835784401053),(1329,8486204919017993150497),(1330,170980568129567),(1331,16711975127),(1332,9445872508951535780027),(1333,8412562074958963245224),(1334,9076883578782177681577),(1335,122113313990048935858929693),(1337,8855477612801408032937),(1338,16711868500),(1339,2064485),(1340,70126220933327874010955926),(1341,869294244891959444),(1342,15237879902978077622366),(1343,1153027619625877520),(1344,125354929463326),(1345,72845455265533976401526924),(1346,125356540076086),(1347,125358554136630),(1348,609136625549358428175966994566),(1349,495449289687171103),(1350,4169428084752600760352),(1351,66498484090639526938181777),(1352,72845455265533977341075596),(1353,959366238379032733),(1354,77380587534779238487335080),(1355,131957436063918),(1356,139102516584605),(1357,7674638256168252850309),(1358,8560329707623531487365),(1359,138555311210687),(1360,981902380739747991),(1361,3088737),(1362,515044718053547161499015979150),(1363,9335065917328211574932),(1364,9335178533710866424028),(1365,9445872513900143747292),(1366,5192923328738372644510174840881296),(1367,3579091739247999451158),(1368,855784546259615879),(1369,131404995559591),(1370,1540282755446136863),(1371,8412530547011919970436),(1373,8892375604550803300525),(1374,140754200436967),(1375,1085497268072390820),(1376,1153058410315260133),(1377,1121526065091354820),(1378,52896666541324006669254792),(1379,824246153117843588),(1380,100615985488004),(1381,131956831363177),(1382,1139547611433148645),(1383,1121527164602982497),(1384,1860039978256883737),(1385,140754200355045),(1387,13577348635934797389872),(1388,1035925232349929606),(1389,9445872506202488479932),(1390,508963389050642454),(1391,9076694401208206639236),(1392,1031424932129906845),(1393,1031423832416821381),(1394,1540278906014588953),(1395,9224480049372071608498),(1396,10330415389651731947542),(1397,36573843402994766265679897),(1399,9335174025162362724533),(1400,8781695141205171814550),(1401,136354475475031),(1402,1153060607123431581),(1403,9335178530960543547549),(1404,1697904892972556313),(1405,6235715653377287422097),(1406,11806353092076256960529),(1407,74357461301979076927676551),(1408,9335137996365948010660),(1409,1720428389808480311),(1410,8560081976655523029127),(1411,12987016787982039588881),(1412,7121289985950399848601),(1413,12986944728738600050713),(1414,11806208975238779346969),(1415,66498041337256560517398676),(1416,136903492550680),(1417,77380144848956864553558185),(1419,1040457421158785193),(1420,9335178524913699397813),(1421,1441187618913443888),(1422,1135039063399170237),(1423,111225344864159681416273961),(1424,210014103412791),(1425,4058720597062372016160),(1427,11806353092076257116189),(1429,8117436686676624883865),(1430,8560329682331811217544),(1431,1031424932129702021),(1432,9335137994716412084412),(1433,7932955736241568268438),(1434,1040432131183288470),(1435,9335011874132817518745),(1437,1837521980522930254),(1438,98967322140813),(1439,1031424932129874068),(1440,8560320698775009263765),(1441,131957436039345),(1442,9335097462316812542088),(1443,16711852128),(1444,1040435979809603750),(1446,16710893652),(1447,1139514621720789020),(1448,1040457421293019305),(1449,959367338091905181),(1450,711647912471830561),(1451,959366236768223379),(1453,10330415389101976133654),(1454,237502095745118),(1455,8449626711987856973988),(1456,122416357268346466149736473),(1458,9335137996365679403184),(1459,8560104494653659848837),(1460,47833118138393),(1461,10330613552982870097937),(1462,9335097462319832539309),(1464,131957435777167),(1465,74357793388417197140197542),(1466,4990064567963310287404147288637574),(1467,436896996771946521),(1468,8523220018653901873302),(1470,9335092938926110187689),(1471,1474681),(1472,1441187618913255455),(1473,13577312604388730609711),(1474,3468379716618840866835),(1477,121510263562405),(1478,1139547611097506004),(1479,9224493560170953719986),(1480,126455112474729),(1481,83572547723273),(1483,1139547611433148585),(1484,77380587593332633128894628),(1485,1044931881915957381),(1486,58337607546889627782848667),(1487,1153058409979240617),(1488,9445872508950931742893),(1489,1540282755445891091),(1490,8560113501852780404871),(1491,105565196853312),(1493,4624919282981349507999437320585248),(1494,1121528256127467544),(1495,1720435537305329726),(1496,626473226597592430477972045996),(1500,116560313131092),(1502,8560329705974398263431),(1503,29319956398883712532529156),(1504,1071983720276615337),(1505,117661570228361),(1506,10330568516987066195975),(1507,1040433780786299047),(1508,1121523316176773159),(1509,71335183677961894102401192),(1510,3800466176181140906009),(1511,1121520016099434630),(1512,1107989974220185766),(1513,11806353092076257017881),(1514,135802303979684),(1515,4464580496828169379881),(1516,959370086871089305),(1517,4169428084752466501664),(1518,126457663250575),(1520,19647184611749197334495236),(1521,119996218021148796307800068),(1522,210014103412795),(1523,139100368904339),(1524,1842020078028251140),(1525,103366039601204),(1526,207262304362518),(1527,227056735281246),(1528,544997684298965086),(1529,4464580491881843449881),(1530,1441256888481579040),(1531,222105711403052),(1532,9334921801040758481065),(1534,33551012273072582468943916),(1535,116561924366473),(1536,227055661408278),(1537,207264452108310),(1539,123625283092460842499850244),(1540,1720563080452825167),(1541,626461740068109465145184551058),(1542,89464347790445215033270289),(1543,14610114072242869878825),(1544,115463853218432584549589014),(1545,68916889154720540321357977),(1546,1139511323186667673),(1548,74357498236005667501957255),(1550,106115691372716),(1551,9076667379610442629270),(1552,11363487112520941248532),(1553,77380587593330981445533873),(1554,9335083949869669654692),(1556,9335079445720085209256),(1557,67103020796430335752716433),(1558,1157564208629153856),(1559,824242854582960260),(1561,1085497268072390852),(1562,68009715161141307633746065),(1563,9445818463007429484711),(1564,8892362064611037724836),(1565,9335083949870810767524),(1567,4706086062922787807425692389548168),(1568,1121528813467394217),(1569,1819489987679658030),(1570,132503634845865),(1572,626464157218668824716580651153),(1573,1031427681043259561),(1574,105015642783903),(1575,6678405983748827086872),(1577,1040432131384615062),(1578,1040435979809603753),(1579,7084198277837396090905),(1581,58035486812987758201766036),(1582,9187518997881305768086),(1583,140754200354985),(1585,9335097462319832473769),(1586,74357830281905344559308966),(1587,76473450434699699634307231),(1589,436899747228549142),(1590,436896996973273113),(1591,9335178533710396661980),(1594,626465669814938016584607989905),(1595,70126147164364328347664516),(1596,8560320698774942154884),(1597,2064469),(1598,9335137994713458876569),(1599,9335097462316812542105),(1600,138553498271829),(1601,9445872497404247769248),(1602,138550679609398),(1603,9113736533434378395812),(1604,125359358738517),(1605,8264843959344669401113),(1607,11806425149670294937632),(1608,623994323909329235074583462020),(1610,626473529050466816413817823404),(1612,12987016787981905371153),(1613,1116992773750194263),(1614,1153058409173934249),(1615,9076622340864584392851),(1616,1153058410315161769),(1618,1157561458710020209),(1620,58337607596429223751049361),(1623,34156213156237184156049425),(1624,1040432130780553366),(1627,4990064567963310287404147288637573),(1629,5132024103121443089840328007811204),(1630,9076622340864584360083),(1632,9445872482560169468049),(1633,5792966772361092276360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692074,get4 s2692074 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692074 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x259a1b6c361074d 0x1fe434080c70452 0x31e1a880f317de 0x259c2a6833510fd) (w 0x1e5c3fc8323056e 0x31c3d485c517de 0x17043dd87150ed2 0xd940c6817906da)) (q (w 0x1b8426680670bbe 0x12ac1b0852b0bc2 0x1eec0ba874e818f 0x31e1b080c70b82) (w 0x2fa20bac3370e6d 0xc8c03d42b7807e 0xfc423d84d080f7 0xdb601f89f686cb))) (q (q (w 0x275a1c5c03f0ad1 0x27ec28087a900f6 0x248c3b48a330e2a 0x62401184d30622) (w 0xd942e087bb0e66 0x1bac32685ef02ea 0x216c3708835103a 0x12ac29585e10dd2)) (q (w 0x1ee41a8a328047 0x5d6374885b0dc2 0x2a6413b8bef0ff1 0x1b842e087fb0e9e) (w 0x31c011852b0bc2 0x8e255878106c2 0x2792063c27f1819 0xd8624d80cd065e)))) (q (q (q (w 0x216c13a831114b1 0x5d4186868d106a 0x29c37586e10dd2 0x29e0c784ab0bc2) (w 0x120601187810d3a 0x218c3d48c1513a9 0x12043a784ab0046 0x120637088350b82)) (q (w 0x10c1c783cf0011 0x2a4417f808b00b2 0x16603482930182 0x1e0434e84810bc1) (w 0x20d42b18336879f 0x9643418687103a 0x9fc45783390682 0x12ac18884d504aa))) (q (q (w 0x2fa436b4259832a 0xdb4306842b0ae6 0x193440e883504ea 0x96436186b90d1a) (w 0x29c29481950956 0x28cc1e8850484b3 0x302219bc4ab09aa 0xcdc35c881d106a)) (q (w 0x65412c83378956 0x704063871484b3 0xcbc1b082d10336 0x19742e28797019a) (w 0x2da43b485e10dd6 0xf3c39982590e9e 0x17043c080230b02 0x8040eb8008818f))))) (q (q (q (q (w 0x4bc1778b79045a 0x53c0ae815b0262 0xb442ed82ad1392 0x33419783610f52) (w 0x31c29782770412 0x1da412c874f0936 0xf3c399819516d2 0x17042c080230f02)) (q (w 0xc3413c8368818f 0x178429486af0263 0x1aec34688350dc6 0x63c1db86c30d72) (w 0xe3a0a7c3a90956 0x4cc211814900aa 0x1641fe83b30816 0x1da438a80c11892))) (q (q (w 0x6540c181970e66 0x1ac202cc49b02e6 0x34c2ed82ad192a 0x10ac3d48769045e) (w 0xcbc10489250d5e 0x1e5c28e852f0a52 0x20d437185c50bc2 0xedc35c86bb103a)) (q (w 0xed40a7874f00b2 0x160425580c70752 0x18bc2e080230f02 0x19c2ef802306be) (w 0x187c3d94023899a 0x31e266806700b3 0x10a421580250d21 0x1f3c1f78bf1004b)))) (q (q (q (w 0x207426984d508e2 0x1784374885b0dc2 0x2a645bf414f8956 0x31c0a7815b8e8e) (w 0x31c25583b6818f 0x31e2f086e910b6 0x19c06380591241 0x13341b940c7899a)) (q (w 0x1ecc30f87ce829f 0x920aec4cd00ce 0x20d440e8471142e 0x1ba442d83650dc2) (w 0x4b41f3419b8bc2 0x116c4f9845d066a 0x109426883ef004a 0x66c21580d3099a))) (q (q (w 0x1b8c0b9876117de 0x1b8441a8179103a 0x1784374885b06ca 0x56c25580c702ba) (w 0x19c30f8920804b 0x1643df40c7899a 0x9406387770a62 0x134a012c4cd00ce)) (q (w 0x29a02cc4a308e2 0x1784374885b076e 0x29e01287790956 0xf5c3d08c1516fd) (w 0x29c2f086e10e8e 0x19c2ef8ca5004a 0x53c012835f099a 0x10ac069812a814f)))))) (q (q (q (q (q (w 0x31343058462818f 0x89c14980f31206 0x126c06081e70f42 0x1d1c3b0870d07ae) (w 0x5cc2f086e1084a 0x29c0cb818f0306 0x177c31784cd004a 0x941af84cd00ce)) (q (w 0x133403385df194a 0x1caa0aec02506be 0x94053815d032a 0xe2435085f4814f) (w 0x13cc43e878f0f42 0x2e4427485c50412 0x94058851d06be 0x1de401185530b02))) (q (q (w 0x63c3a3415d814e 0x75e012815d0337 0xcbc1fe848b0765 0xa4c2bb8bcb0b42) (w 0x1d8438681e7044e 0xe140ae8183032e 0x3045c884e909e6 0x8c2a981d70936)) (q (w 0x2484053851d004a 0xef2011c14f014e 0xfb423585a50aee 0x9630f84d509a6) (w 0x1354269847113e9 0x53e14a875a814f 0x275a0aec56d10a9 0x75e01184cd0042)))) (q (q (q (w 0x82606089431891 0x237c4f9825304f5 0x2bea117c3450686 0x3cc38687470182) (w 0x63c0cb87610f42 0x75c50642598306 0x1c34104874683af 0x67c19d8c8e8413)) (q (w 0xfbc0f6c69903da 0xedc26a80590f9e 0x1d1c0278cc284f3 0x10ac069827b8e1a) (w 0x1d840798afa8527 0x1eca19dc7a10e1a 0x187c5894361831e 0x187c2e2814e86cb))) (q (q (w 0x53e0118a3918fa 0x30fc10f81f31375 0x7e404a810e86e7 0x154c1b287b2821f) (w 0x845bf43a98a82 0x8c3d984cd076b 0xf462c080e8879f 0x19f434683cf04f2)) (q (w 0x1b8441a881d0dd6 0x9e62f086e910b6 0x133413c83b506c1 0xf441d442798046) (w 0x2ad43b043618046 0xe8438681ab0412 0xfb4235874706c2 0xd8601184d509a6))))) (q (q (q (q (w 0xd740a780e90f65 0x1b8440e88350b02 0x3a62f086eb0cfa 0x19d45ce805d0011) (w 0xca418081510296 0x1763b087470182 0x2407881f10969 0xf6c1ec80550166)) (q (w 0x1a414582f70106 0x824386804f03ce 0x1ecc0cb87470182 0xd74112876100ba) (w 0x9e41b0817301d2 0x1bac33e8023099a 0x216c3708835103a 0x2ce51c85e10dd2))) (q (q (w 0x223c10b81cf1839 0x31405b800903ea 0x13c0da82a1018e 0xea43d983a10e1a) (w 0x2fd444740c787da 0x2dc43e80090616 0x2cfc5bf40e9818a 0x1bac34680b101d2)) (q (w 0x135405987a1018e 0x207451c86e910b6 0x3a601185e10dc2 0x1a342c08175045d) (w 0x135437088350dd6 0x53e374885b076e 0x1d1c06083a10525 0x3cc05784ee82eb)))) (q (q (q (w 0x5d42a0814f0ec2 0x1e8406380e90e8e 0x8c26a84d308d6 0x1ba442d86e1103a) (w 0x31e0598a390bc2 0x224406280b70011 0x1e843d987610676 0x1a8205bc179031a)) (q (w 0x5443d0870d00aa 0x1d1c060832904f6 0x2dc112805d0302 0x31c12c81730f66) (w 0x206202ec0230166 0x2ce2cf83dd0a32 0x14dc02782a106e5 0x31601087b2816f))) (q (q (w 0x2cfc3d040c78f1e 0x53e55185e081d3 0x1d1a0bac29b03d9 0x1720c0c78f1532) (w 0x394574405d8956 0x2b405182f8836b 0x79e30f86568147 0x6940f6c2a114f9)) (q (w 0x1c9419181e70e0e 0x1ba4390885b0b8a 0x8c2f0835d0dc2 0x82602e84ab0e52) (w 0x8240728c030bc1 0x2a640f6870a8413 0x1b842e287250646 0x8240b980230bc2))))))) (q (q (q (q (q (q (w 0x2fcc02e84ab0e52 0x20d458141ed8956 0x7b60f685e10dc2 0x9f2104c05d0e55) (w 0x1641cb869904a6 0x1b8441a86eb0d1a 0x1784374885b076e 0xac1d94059866e)) (q (w 0x18242f3826d0ab2 0xa8c44683bd1742 0x25fa015c3230a5a 0x125c5d583b312be) (w 0xfb4015846b090e 0x13240e281bb1172 0xc8c0f3887515ea 0x17bc3cf87ad1452))) (q (q (w 0x17401184cd084a 0xae5bf820903da 0xc8c5fc861f0a59 0x37c048875e8377) (w 0x74c61c409181a6 0x31140f785c10f76 0x37e0dd831b11de 0x6ec06f8c4b1419)) (q (w 0xe9a06fc02316fe 0x37c3df83231896 0x2dfc27e802b0046 0x37e0f687a08057) (w 0xb94112c1f50011 0x2fe405e8add01a6 0x8c5bf86ef1446 0xae06f802b0f66)))) (q (q (q (w 0x2bac19a88a711dd 0x89410f422f8606 0xe431785970b36 0x269409086050c0e) (w 0x24bc04f80bd0396 0x177c377822f07ee 0x1bac326835f099a 0x11ac06980df0bc2)) (q (w 0x1ba442d84d312de 0x824011802b0bc2 0x313411a402b96fe 0xae255802a844b) (w 0x282a12cc1d3144d 0x1eac5bf8023146e 0x1b5213cc02b03da 0x215412d857316c2))) (q (q (w 0x17bc02c86b513e6 0x207419b802b0162 0x134c26a86e1106a 0x1784374885b076e) (w 0x8240f682790f3e 0x1d0c5c1819e84b7 0x18bc5b08af50b06 0xedc12d85810b0e)) (q (w 0x20d442d86db09aa 0x1ba4373868d103a 0xcdc2f086eb0dc2 0x13342ef82790f3e) (w 0x7b40158b7f0412 0x6ec40041ed8956 0x34c0488c5304b7 0x96e12d87bc8123))))) (q (q (q (q (w 0x96c0fb86bd1691 0x8c01582090122 0x1fe2048cb7f055a 0xc8c625825b8b82) (w 0x8c5bf802b0f7a 0x2d245398a0c84f3 0x160413c81f716fa 0x2dfc15680230122)) (q (w 0x314c02c87508123 0x242a02cc96f01a6 0x18bc4b780d3045e 0x134c23580590b02) (w 0x1b84374883510b6 0x177c048835f0bc2 0x2a640158209099a 0x12ac0118b7f03da))) (q (q (w 0x5cc4b587528057 0x1db4654871880b3 0x5cc02c83291166 0x6240ca80230f66) (w 0x824015819302fa 0x32a202ccbf101be 0x1ef438b876b0652 0x9dc255805914c6)) (q (w 0x6540b9805d0046 0x824015819302fa 0x224445e405981be 0x2a641fb80750e7a) (w 0x5f406f8059169e 0x82401581950312 0xd743b0402b8046 0x148463e872a80b3)))) (q (q (q (w 0x17601584fd0046 0x79c02cc4ab00b1 0x1e84048c0230f66 0x2dfc02e8bcd01bf) (w 0x843de405d8f42 0x31c39540218e6a 0xaec01184cd018f 0x22dc01241ed96fe)) (q (w 0x79c15184ab038a 0x7b4048879f0f56 0x2dfc015851d0046 0x31f412d402580ba) (w 0x264c51c40918e6a 0x1745bf80230122 0x17044c987a88123 0x940488c6d0f56))) (q (q (w 0x965bf802300ba 0x228202ec4fd1595 0x840628729146e 0x16140e4402180ba) (w 0x13542e087fb0856 0x3942558ad10d72 0x1334011802b0042 0x2b2c51b87b28043)) (q (w 0x17401089ce80bb 0x945bf802b0046 0x2464e8802a8043 0x2d12062cacb0055) (w 0x14743958515008e 0x31454e8c6d008f 0xac28e80230122 0x2dfc01280210f42)))))) (q (q (q (q (q (w 0x964aa802a8043 0x1cac30f829500b1 0x20fa02cc0230f66 0x6243d987470c3e) (w 0x37c012855300b2 0x31a012c7a10042 0xe0202cc4cd0576 0x2e9c151861f1482)) (q (w 0x147421289d709da 0xac010805902e6 0x1eea02cc0250046 0x264c2e0876903ce) (w 0x164088807d02fa 0x960108023004a 0x84012818f02b5 0x1d3a02cc0c5004b))) (q (q (w 0x22840c485c11532 0x8401581d704ee 0x1d82063c059004a 0x5e40c6870d016e) (w 0x30fc087821e816f 0x18402782a10256 0x5440a58af70aba 0x126c0608329047e)) (q (w 0x318c3d980b70e8e 0x1742748a9d04ee 0x8c2128059018e 0x840b9802b0a3a) (w 0x11c5bf404f804a 0x2b2c28e89d1153a 0x94010804f032a 0xaa010c0230056)))) (q (q (q (w 0x7bc10c40258a42 0x312c18d88ef188a 0x8c0128b7f03a6 0x96010802b0a3a) (w 0x314c22b82b3185d 0x177c2128b7f0dde 0x8c0108025099a 0x25d2015c0c5004b)) (q (w 0x242023c9830696 0x29cc447404f804a 0xe8c0198c5304ee 0x13c5e08b5107c2) (w 0x8c01080250056 0x15e418a4021884a 0xa445b284e30b4a 0x16941fc83b28047))) (q (q (w 0x2d94011837d04da 0xc8c44682910bce 0x275c4f387b3091a 0x84616806b091a) (w 0x1dfc5eb87a68047 0x1b7a012c0210fe2 0x232419f8751030e 0xc0c3bc8a0b0bc2)) (q (w 0x123422589eb0e56 0x14bc012861d15ea 0x177c2a5802313ae 0x1e9c5eb8c2c8047) (w 0x1fc4033877f0f06 0x319c48440258042 0x2e9c19381a911da 0x1b8440e81290ec2))))) (q (q (q (q (w 0x179c2d88adb0bc2 0x154c55485b31722 0x9430e8023091a 0xc8c3d9402b8f16) (w 0x187456d802b009f 0xae01280230aa6 0x238427383ff0765 0x2c6c43182730942)) (q (w 0x1b840b9868d106a 0xcfc2f086df0dd6 0x179c30e8adb0606 0x1e2c24685531552) (w 0xac01280231722 0x9cc0b988e080b3 0x187419f8b1b0dbe 0x1e842f086eb0d1a))) (q (q (w 0xac02c82c71212 0xc0c2d985e71722 0x123430e8adb1552 0x8e0118553004a) (w 0xc5a012c0210f91 0x23b41c2890907f2 0x2cc42a9861d064e 0x31bc2f385b30b62)) (q (w 0x944eb87b3091a 0x2e8448e8a0c8057 0x8c015848d0c3a 0x13c5984059804a) (w 0x94246802b00b2 0xda413f870c8057 0x1d846338173034e 0x179c59883031212)))) (q (q (q (w 0x23b2027c48d18de 0x24943bc804f0482 0x2cc463785b10b66 0x1a3441a89d70aa6) (w 0x12342f086eb0dc2 0x1660158b91004a 0x18542bc825d0b45 0x1d6456489e7189a)) (q (w 0x24241fc804f1742 0x179c16389250712 0x154c5988c6f0b66 0x1b8434688351472) (w 0xac02c85e10dd6 0x187424680231722 0x17043b44023804a 0x13e31087b28057))) (q (q (w 0x26d419a81b918e9 0x1de42b68ad70c1e 0xc8c56d854f0f9e 0x1b9c36d86e1106a) (w 0x24840128b7f0bc2 0x13c3d987cd0046 0x1dc109404f804a 0x8e411b83f506d2)) (q (w 0xf4c33186cd0d4a 0x215456b8b1f0772 0x197440e88350db6 0x1bac37086e70d1a) (w 0x1f3c2b682810bc2 0x17bc51c84ed0ef2 0x13c01189210042 0x304457c40238f9a)))))))) (q (q (q (q (q (q (q (w 0x1bac33e80e5067e 0x229a027c6e1106a 0x1bbc50482350c7a 0x1d8462687a10ec2) (w 0x2da43b440598f42 0x38c1ca842e80bb 0x72c112800880c3 0xc0c1fb892f017a)) (q (w 0x2a643a981870dbe 0x1eb43cd876d0dde 0x12340368c6e80cf 0x112c012406b8c3a) (w 0x1de310839c80db 0x1e3a036c06d0e55 0x12342e287b300ee 0x2460118a39004a))) (q (q (w 0x2205bc0e90f1d 0x1bbc59f80bd046a 0x1eb43b6879b066a 0x3343a3406780ce) (w 0x30604f86950f1e 0x304281842717dd 0x13c033856d016e 0x193436285c516d2)) (q (w 0x1ac2f086eb0dc2 0x2440118a39004a 0x940358acb00da 0x1f34011c0231472) (w 0x19e1418c0c809f 0x860108271009d 0x1ae47789b11411 0x1d1c3e7818713f1)))) (q (q (q (w 0x2462ed8bd080db 0x30630384f1059d 0x2822062c38909f1 0x157c00483b302da) (w 0x179c05e80cf0aba 0x2c6451686090b52 0x843d986210646 0x12340278a3909d2)) (q (w 0x30dc45640c7804a 0x13a463785330aa6 0x77406240df8c3a 0x2484524806c818b) (w 0x1de418188ef01be 0x1784140889880db 0x1b459889210f9e 0x123454c8747030e))) (q (q (w 0x37e225872b0ef2 0x91a036c32f00d9 0x7741068c4d03ca 0x3a615681c103b2) (w 0x241b380d31489 0x2f406781870d2a 0x29441688747013e 0x1a34326865d01d2)) (q (w 0xa045b486eb0ec2 0x2cc449087cf0bc2 0x1e842ed82ad00da 0x112c3bc872b01be) (w 0x28e402780c70042 0x86a036c025091a 0x8b44c2882304c6 0xac41578009126e))))) (q (q (q (q (w 0x2c343a340c78b5e 0x20c4181832f0d06 0x8fc05b80c1067e 0x112c3958a9d018e) (w 0x123403b82bb0f66 0x14dc631802503a6 0x13a40368021162e 0x245a05bc04f1472)) (q (w 0x16410c80e504e6 0x61c04f83030bf6 0x1e8202cc0cd0e8e 0x61c02c8c4b09b2) (w 0x334004874703f2 0x2da405b809f017a 0x13d4225872b0f66 0x318c01081d300ee))) (q (q (w 0x12340368537153a 0x13c51c84e9004a 0x9635f87d08043 0x38c01d8395102d) (w 0x16620e89e6809f 0x1b625581891059 0x1664d18059135d 0xedc12a83d50725)) (q (w 0x10445b831109aa 0x175c02c80d300da 0x16642558bcd0f42 0x1f2c2918581101a) (w 0x2bd43a381890ef2 0x843e8844d0e56 0x2f343d040418f92 0x20ac4e687b300b3)))) (q (q (q (w 0x113439580410a92 0x1f2401087d11176 0x1ae408940418f9a 0x2a645f787470d06) (w 0x1cac0ca859107de 0x12ac2b6844d0502 0x10401286170f9e 0x1f243e587790a46)) (q (w 0x22ec01087d10f9a 0x10601087d0804b 0x96012806d8892 0x1c0a03bc041063a) (w 0x9da05bc18f032e 0x297c3d040c1889a 0x31e3e782810e56 0x23bc46b820b1115))) (q (q (w 0xab44dc82e703fa 0x1dd206fc2770ba6 0xcd406f80c7067e 0x31c3bc40df804a) (w 0x3a617c80a6818f 0x1a2c40e885b1746 0x2f4c01f803b0d06 0xafc2558281109e)) (q (w 0x1de43a3872b0f9e 0x37c06382ad104a 0x942e982771532 0x10403b87c9089a) (w 0xec35f80408077 0x9dc41587b280ef 0x113401280770076 0x203406040778082)))))) (q (q (q (q (q (w 0x10401d80770c2e 0x960208449004a 0x26f201dc0cf133d 0x185c20d40778aea) (w 0x1fdc31188088183 0x144401a8202818f 0x9944b140df8a26 0x44e2e687e4821f)) (q (w 0x4a63da80210f6d 0x1f120a5c5c50f25 0x5ec3824151887a 0xd4177415b8322) (w 0x1e440588792806b 0x63622486a882db 0x4620e2c4490fa1 0x23c4b8406d80da))) (q (q (w 0x18cc17382e50b52 0x30741bc8c230552 0xab4191862103b2 0x27745118a270036) (w 0x1f7a0e4cc290037 0x79e5dc81d78886 0x7b603681c90faa 0x52c101c43d0fd5)) (q (w 0x7240f6843d0892 0x9640a541c980da 0x7240368203087a 0x17043f5414b8892) (w 0x52c03687e50892 0x3fc60f414b887a 0x7b615686011816 0x1f542ee81b303ce)))) (q (q (q (w 0x188403681c90296 0x52e2ee81ec80db 0x7265cd8051043d 0x6cc0a585c30649) (w 0x110c03684170c42 0x6ce1f085a28297 0x2c43108c9d0225 0x7b62e187ea83cf)) (q (w 0x52c03680b103ce 0x52c00d81128297 0x2c4323806d0162 0x110c3e8401b80da) (w 0x146a00dc01b0297 0x6a0f3c4e9178e 0x7b200dc06d0b86 0x113c489406d8162))) (q (q (w 0x5b42e8816d0036 0x2ab41a7837b0646 0x274c4ed89dd088a 0x112c00d81b70c42) (w 0x113c036416d8036 0x123408c87d50036 0x6e00d844502da 0x1eba036c84d0c1d)) (q (w 0x17443ef416d8b86 0x12bc2b7861283db 0x8a411582a88407 0x7744c588588413) (w 0x89612882d4841b 0x8a63d280b10f45 0x8be33386cf0aa1 0x211a11bc6251331))))) (q (q (q (q (w 0x14d427b42398bbe 0x1a041368af0847f 0x422120c22703fa 0x27c24e4247811e) (w 0x94608f812101a6 0x23a212ac53d1659 0xeec2bf4259802a 0x134004425b875a)) (q (w 0xacc0fb821d174a 0x2c401087d6809b 0x9e62a98abe84e3 0x178213dc30f0dbd) (w 0x157427c406d80da 0x9fe1ec83a484fb 0x290a145c56d1515 0x15f2149c1950502))) (q (q (w 0x9a628b851104d2 0xe0214ac67d16b9 0xeca15fc37b1136 0x13a41cc85bd08ce) (w 0xbde1ba84f8858f 0xbe65ab840d05f9 0x1cea180c5c91015 0x1bc44fc43118b7e)) (q (w 0xc5618781870be2 0x1da18bc47909ad 0x189456040778732 0x155427943258bae) (w 0xc60188a88866f 0x2560478095028d 0x8fa19dc4610279 0x130c484423f89d2)))) (q (q (q (w 0x2c8c2c488aa8697 0x7a414a82d886bb 0x9044ac8af0852b 0xd0c20942d98872) (w 0xc5623f831486c3 0x13d427b83c304b1 0xfcc52b425983aa 0xbf21b4c193124e)) (q (w 0xa0c108409b8136 0xa0e2eb8a028423 0xa4614889bb1845 0x10ea03bc5d900ed) (w 0x135a17ec1050bba 0xd0c309414f829e 0x187c14843738966 0x16ec16f843a8523))) (q (q (w 0x1de299807685bf 0xbaa1bac0430579 0xad62ee82b501fe 0x5e4259834913f9) (w 0x12cc09a86a68727 0xe5e2598b0a872b 0x17821cec33f15d5 0xe2451843a197da)) (q (w 0xe9e19f8afc874b 0x21c04581ab00c5 0x6ae136857c80c7 0xea600c83c50719) (w 0x23c00880270011 0xbc411e825e876b 0x97e2df87e0847b 0x7dc29e8b6711e9))))))) (q (q (q (q (q (q (w 0x2a43a543b983a2 0x23121dec7930e5e 0x29b452d83ad07b2 0x16c2dc8a93051a) (w 0xa362e98545087e 0xf3e27481d918f1 0x256c1e8c26d05dd 0xfda1e9c5db03fa)) (q (w 0x25c4d343d585e2 0x269a049c09307aa 0xbd417d83f7011e 0x13a42ed80930b7a) (w 0xc544034093855a 0x1d543e087390f0e 0x2f41e740978fbe 0x76427a8249059e))) (q (q (w 0xab427481fd045a 0x32f218ac093000a 0xf3e2ed8315055a 0x76427a8249059d) (w 0xf562df898e8493 0xf3c12489a10459 0x176c04983150a26 0x267a049c2ad09d2)) (q (w 0x1dba18ac1dd1276 0x9221e7c7630b86 0xab427481d91276 0x8044ab86b28493) (w 0x2415684e90bb6 0xab427483150126 0x242419b83b2862b 0xbbc17d85bd0816)))) (q (q (q (w 0xab428783a30066 0x13a45298abb045a 0xcde2ba85db062a 0x8041ebc1dd0011) (w 0xfce42c800887cf 0x145c1f3c20107ce 0xc542748093066e 0x7741f943378bb6)) (q (w 0xf9c28943f38012 0x176c18a809309d2 0xcc1e9895887cf 0x13a41f982010d66) (w 0xf9c18a8093055a 0xfca18ac3e7066e 0x306219bc4e90126 0x159a1e9c5db073e))) (q (q (w 0x13d41d9831b0aea 0x7451a8387059e 0x13da1f3c4e90012 0x8b42f583e707ae) (w 0x145c28881fd0492 0xcdc04982ad0bb6 0xf5e274831507a6 0x7f463285f70acd)) (q (w 0x17ac207822d0b7a 0x24ec1c382cf0766 0x240ee84f709ea 0x24c15685db0492) (w 0xe6427483d3066e 0x2022049c31507ae 0x15742f642498b7e 0x244218ac3af05f6))))) (q (q (q (q (w 0xe1c13e4337881e 0x2213ec1dd0766 0xcdc13e83d7856a 0x142c15684e90bb6) (w 0xf9e1cc839f0126 0xab415a8ae315bd 0xfd62df87c287e7 0x24c28585db07e5)) (q (w 0x170c04b880a87e7 0x142c04840978a9e 0x14d404b40918126 0xfcc04985330a6e) (w 0xe1c27c409787ce 0x2a7c2de438783ba 0x25c1c380090822 0xe7c15684e90bb6))) (q (q (w 0x25e04883e7075e 0x7642b0805f0499 0xdac15a8adf11b6 0x25c156834f183a) (w 0x24c28585db0122 0x7458e84f880bf 0x2b7c0ee899f13c2 0xab427485db056a)) (q (w 0x17c049850b0a66 0x281c1eb405f87ce 0x25c02f87c4812f 0x17e049850b073e) (w 0x255c17583510211 0x25e15685db1692 0xab45038c9f15bd 0x1edc0558968856b)))) (q (q (q (w 0x22a4058874b0e5e 0xb2c60e83030bda 0xbec19a82ad1262 0x278400e82f68157) (w 0x25c00481dd0192 0x2a842de80ab011e 0xbac1d180d30762 0xab42748b4912ae)) (q (w 0x176c049850b056a 0x12f40b4401d80be 0x743e2405f8266 0xbbc019863c803b) (w 0xab40ee81d9189a 0x7401082488157 0x24c2998535100e 0x22244cb8b4882d3))) (q (q (w 0x1fa204bc2ad012e 0x5a6049853302d2 0x20d41b18281138d 0x178437586e10d1a) (w 0xb9c19a83570fa2 0x14dc29a851d055a 0x5a4049850b0bb6 0x22c41b142498606)) (q (w 0xd8e3e882f78bc2 0x1c8c39f818704f5 0xd8c14087870f12 0xc644778091066a) (w 0x14d428e83030492 0x142c2ed82b50a6e 0x1e22048c1690126 0x1e1c124c0210b7e)))))) (q (q (q (q (q (w 0x24c29b85350502 0x231a0b4c169003a 0x1784370881d0722 0x1c8213dc0930a3a) (w 0x7040558213022e 0x55434780cd059e 0xd9c17b842d0852 0x92413d82ef066a)) (q (w 0x1b84346865d103a 0xab401085e10dd6 0xad41c885370a3a 0x742ed80930a16) (w 0x14d43e881690122 0xfd2048c7c70126 0x25c04887c10252 0x24c28582b50a6a))) (q (q (w 0x24600e84170bb6 0x31422f83c70765 0x2ac09c4097874a 0xc5421184f90932) (w 0x2ccc1638467070a 0x2407f8b5705f2 0x102445e85bd012e 0x74048839f0732)) (q (w 0xab427485db0a16 0xcb4167401d8126 0x7f41e8409183b2 0xab42ed822d03ce) (w 0x26840f34097803a 0x24c418988db0157 0x7415685db07ee 0xbd4055822c8253)))) (q (q (q (w 0x7415688891262 0x13a42ed88f1017a 0x5560ec8b5e8273 0x5a660e88db0ce5) (w 0x79e04985350fa1 0x15ac28e833500da 0x13a42ed82010a36 0x1cf2036c093003a)) (q (w 0x1b4173424982f6 0x1b62ed8201055a 0x2cba13dc0f51329 0x4e40368009019e) (w 0x18444d0816880db 0x176c100851b055a 0x5a209cc01d09d2 0xad62ed89a71346))) (q (q (w 0xc4c46d831f0155 0xad4047800913c2 0xab42ed81290272 0x170c3ee40ab803a) (w 0x281c13d80088253 0x1b44be4139855a 0xad62df87d284f7 0x24aa09cc0b50271)) (q (w 0x26ba163c2ad0382 0x9ec3e841398272 0x162a13dc0930a6a 0x23bc16442f783fa) (w 0x9f417b851b0af6 0xcdc083800903ba 0x7415684e90bb6 0x2c4397427d84f6))))) (q (q (q (q (w 0x2c43e342f78e5a 0x1df218ac7c505f3 0xc521b1c77b0162 0x9f613d806d04fa) (w 0x1b413e80ff0629 0x176c09c40ff84f6 0x552055c0ff0156 0x25c1d9832d0782)) (q (w 0x11642f484db097e 0xcdc20885bd0876 0x1b407f80ab08aa 0x9ec0498535003a) (w 0x1b62ed84e9055a 0xbba04bc1d91849 0xab42b585091272 0x178437088350bb6))) (q (q (w 0x79c049851d01fe 0x23bc4f080088127 0x24c28d81fd0402 0x13a4156827b003a) (w 0x202200ec06d0bb6 0x2c43f5406d8b92 0xf1456140938fbe 0x8ac2f640ab8796)) (q (w 0x14343b140ff92b2 0xaa4130813a8273 0xebc263413b8412 0x2f143184155875a) (w 0x2e2c13c41e786da 0xb2a100c5531866 0x82616881dd1266 0x30d2011c4fd0045)))) (q (q (q (w 0x33c10641a7834e 0x9862ee8a4c841b 0x1b420b4c34f02d1 0xf0c12d427b8c3e) (w 0x8961a3822484b7 0x31520bac18f02e9 0x97406f427d983a 0x31da154c5a10a26)) (q (w 0xbbe2748b1703a6 0x1e8419bc01d0f1d 0xd3e113899c868f 0x1f621b5c6250bc9) (w 0xb9a1c3c7e50162 0x30c16843c1983a 0xf162e487c48187 0x1f141e3c0b118f5))) (q (q (w 0xcfc52a8b208797 0x224c15443d1830e 0x13a42ec81dd03a6 0xaa62998c33157e) (w 0x1ea21ebc50d0ec1 0x100c54143e78b8e 0x2c422487da87e7 0x1f6a1fac4430fce)) (q (w 0x170c40143fd887a 0xffe05887e70886 0xfd440143fd87fa 0x1f6c1fe87e70042) (w 0x187c05943f587fe 0x148428e855306ca 0x2ce5658b910546 0x8e3a480230ead))))))))) (q (q (q (q (q (q (q (q (w 0x25821b2c5270d95 0x121423443fd8a4e 0x1a341d343ff8266 0x1934361807a881b) (w 0xcc468440f8c86 0xf84137826d0746 0xc648426f92b2 0x13a41348a89075a)) (q (w 0x104e1d18a888823 0xa5220dc6250dc9 0x3da14ac0e50956 0x35c51f40f7855a) (w 0x1a345378001142a 0x1784375864d06da 0x80c0ba4427830e 0x19a4512803d050e))) (q (q (w 0x67c31a8001142a 0x216c43989f3044a 0x35c346867d106a 0x1ba4183830d01c2) (w 0xe741d086eb0dc2 0x109c19f81950bc2 0x291a01ec3a101c2 0x7dc02340d78936)) (q (w 0x46c15b8120808f 0xeac4fa831681c3 0x46e23784a90946 0xe520bac1e90d59) (w 0xf240a3419f8686 0xa1e20686fe844b 0x1a0c345885b00f5 0x2f0c4c28a8880f7)))) (q (q (q (w 0xa1e1438b02856f 0x263206ac0d50d35 0xf8c5ee424b8496 0xac405a82ca860f) (w 0xc5e2e487d4861b 0xdfa1cac92913f9 0xdfe312837b1322 0x1f521cec88113d5)) (q (w 0x8c45fe43a18226 0x27cc1a283b709aa 0x216c5c0837304a6 0x1b84374868d106a) (w 0xd0c0c188af0dd6 0xd1646d878e84a7 0x1e3a0bac33f02e9 0x76416843738b9e))) (q (q (w 0xd4e1a9834d11b6 0xeae27485331575 0xf264c48b4105a1 0xc8c4c3841d1905) (w 0x109e23b87e0881b 0x10a601085c30fb1 0x108a216c5ad135d 0x122441d438f871e)) (q (w 0x177c1e3889e885f 0xf1c3ee44559086 0x8de11b87ce88af 0x10942ea8ac114b9) (w 0x1f1a22cc62508a6 0x1164221845b878e 0x334587445d8f8a 0x4b4235847d0e8e))))) (q (q (q (q (w 0x1f4c0be815713fa 0x10fc20687c91252 0x37419a845d0892 0x27041bf834d0ec2) (w 0x1f3c3d0872b0c4a 0x37622a878f046e 0x2ee06580bb0011 0x372065c96b11d5)) (q (w 0x174453a412d8b96 0x1f1c322874682af 0x2e5c1c085d50652 0xeca11bc6250546) (w 0x125c2cf85a707ba 0x9ec1488553090e 0xf1c3e280250a7e 0x55c3e3427b8c4a))) (q (q (w 0x129213dc27b06ff 0x8dc13d440d93de 0x32c3d0812d0fa6 0x372065c0dd0f9e) (w 0x32c2ef88470ba2 0x37617b8c7a8197 0x3202096c5d10fad 0x1f1211bc7d70162)) (q (w 0x1176224844308b6 0x1242065c0cb0f92 0x1f4c5558b8d0aa6 0x32842d485ab0b96) (w 0x18942a285cf0f96 0x11865328a1c88bf 0x117c2e5827b0fa5 0x117e2e487d684f7)))) (q (q (q (w 0x11ac1ce854515dd 0x118e312832318d6 0x2aba1ebc19d07ad 0x1f4c1eb874708fa) (w 0x12ac0b980e508c6 0x29da1ebc4490f92 0x2e7c231c7cb004a 0x18941eb87a1064a)) (q (w 0x9ec3c7872b0796 0x1162065c4550196 0x32c3e38443087e 0x9ee3e780cb88aa) (w 0x2efa1ebc4bd07fd 0x131417e43ff8142 0x119e2e1872c88b3 0x1e3a234c5c30e91))) (q (q (w 0x9c172446f8b96 0x170c3ed44798052 0x120600d82b488ff 0x17143c78b370569) (w 0x1e3a242c5c30f8a 0x1d1c2e2848994c2 0x27f423a847d0f8a 0x1d84259817d066a)) (q (w 0x247c304448b86a2 0x1f4c30f855b064e 0x1d840be84b30916 0xc9e19a8c1d06a2) (w 0x1d8438683290549 0x6240be81930e8e 0x7405941938c3e 0x170c3c787cb0f8a)))))) (q (q (q (q (q (w 0x2ce2e285e10b82 0x12ac3e38a0516fd 0x216c1cb84d30ec2 0xc9c0c980b30dd2) (w 0xe72059c7c90e56 0x2dfc30f81bb0646 0x1f3c15a80b308d6 0x1d22059c4850902)) (q (w 0x1f5a0c9c47508fa 0x9c43f141bb8b86 0x8061008840854b 0xe3427a81dd1795) (w 0xe8c1d688e70ace 0x144c288822703fe 0xbba0ffc4e901be 0x30410043238a6a))) (q (q (w 0x9d462181848403 0xc9e421872c830b 0x1e3a1a8c4b918b9 0x16a1cbc01d11d6) (w 0x120629a84e916e2 0x21a242c3dd0809 0x13a402d84850902 0xd42240c4cd0a6a)) (q (w 0x13a40fb8b5105b2 0x2acc16c448b8a6a 0x1b6c039858e85b3 0x236419a83670d12) (w 0x10d41428cb10d02 0xa9c142cb8f0902 0x13d403c854f0be6 0x15ac51a80150032)))) (q (q (q (w 0xf4c569835f00b6 0x32ec00284cd08a6 0x14d41cb848b003a 0x26b4142400589d2) (w 0x157c2f98b3d0026 0x14561823f0a9e 0xeb41f28cbb05be 0xb6428b826903fa)) (q (w 0x13342e98ad308a6 0x14d4274805b0ad6 0x74245839706be 0x6600e8940800b) (w 0x163d080050fba 0x1e42be81db0eb9 0x1d940798cb10482 0x2c43f482811516))) (q (q (w 0x111c421848b06c6 0x16c2b5801d000a 0x1e841cb853509d2 0x16e13b87c6800b) (w 0x113421f801d072e 0xe5c10087a1000a 0x643da40058f42 0x1f0a0edc3250033)) (q (w 0x76c06081fd8b96 0xc94002801d0f1e 0x9dc0fe40c18f42 0x76e00e878f0222) (w 0x210c56980b10c59 0x76e26681db0e52 0x10fc00280190f41 0x143d081db0f6e))))) (q (q (q (q (w 0x186c1cb40058182 0x1600287a115a6 0x1e3c221843f0259 0x663d08005003a) (w 0x3063f182770c59 0x1e82096c3e1179d 0x6343f141db872e 0x7f605887e2831b)) (q (w 0x632100c44f1086 0x640ed820104ee 0x1e84002801d0f1e 0x1edc0758744800b) (w 0x6639487b50ebe 0x16e435b843906a1 0x7dc2e982e705ca 0x17e45e9401d8a7a))) (q (q (w 0x1ed4545876281d7 0x9cc1b787c90ba2 0x25441dc8b9b0f1e 0x174c21f84430dee) (w 0xf942b589cd03ee 0x1adc2dc8b350356 0x14f400e826d12b2 0x16e02d862c83b7)) (q (w 0xb2420e823b1761 0x114c316805b10be 0x171c02e87e480b7 0x8ec62687b31096) (w 0x1f4c26685df0592 0xdbc11e805b0c32 0x16e40ed85d303ee 0xeb44ac86b70b62)))) (q (q (q (w 0x273400e826d0356 0x23aa02ec53d000a 0x1e3c29e89cd0c32 0x8f402d805d0403) (w 0x27340fb85d306de 0x16e42d881ab075a 0x7413689590d6e 0x16e0ed853d000a)) (q (w 0x252c12183710111 0x78c178886a80bb 0x3ec047805d045a 0x87c01380510012) (w 0x7dc02d8b9b0432 0x6ac1f48a97139a 0x256435b85b9166a 0x14f4002801d04da))) (q (q (w 0xaac00b891480a3 0x3d4023821f0012 0xacc0798123024a 0x16e459a8051009a) (w 0x256454b83e90d6e 0x14f40fb826d0356 0x2141554051803a 0x2b7c023821f002e)) (q (w 0xacc0798123024a 0x3aa023c1f7009a 0x2364026c72f077a 0x80431680c104ee) (w 0xdbc139801d066a 0x174c0fb853d139a 0x20403f80950f66 0x23c1fb81e304aa))))))) (q (q (q (q (q (q (w 0x253c08482ab1296 0x14f44e6836f01a6 0x7411e85d303ee 0x9dc05b804c80b7) (w 0x1ecc100862d0182 0x12c0078931028e 0x7346268adf0022 0x16c07d816502be)) (q (w 0x7dc139836f047a 0x11c0698335139a 0x10e41d183d907c6 0x174c29e801d0066) (w 0x1362e48762801f 0x1ecc02689ab062d 0x2f9c0a287d3071e 0x18b2026caa50112))) (q (q (w 0x13427281bd17ce 0x17413e81e30596 0x72400480fb011e 0x11c0078b9b0432) (w 0x744e681f70ba6 0xf641d680d30b6e 0x14f421c83a307c6 0x144c57888230066)) (q (w 0x174c0fb80511146 0xf9a007c53d000a 0x204c004401d800a 0x2a12023cbe7065e) (w 0x3c3d0404d800a 0x1465d181e6801f 0x1e943d4802506b5 0x1e8c002800f087e)))) (q (q (q (w 0x1724193404d809a 0x17606d878e80b7 0x1d3a03fc5c70f75 0x11241e240818b8e) (w 0xdcc22187e48113 0x14227809584ee 0x1d2a05bc0890fa6 0x110c27587490162)) (q (w 0x18640078005016e 0x315a05bc0890fa6 0x196c3258251030e 0x23406d8b93058e) (w 0x26dc068891b011e 0x272411d84e109ba 0x82c4f582cb14d6 0xab409f801b125e))) (q (q (w 0xd8c30c89cd0a3a 0x236227844305ee 0x25b44a7893d156d 0x110c04688ef1346) (w 0x4fc22785d3055a 0x3c00280b7012a 0x2243e9804d089e 0x38408d404d8892)) (q (w 0x2362e688fe8113 0x2972047c00514cd 0x941934095800a 0x118c52e40b78162) (w 0x210c05b8c7a8183 0x114c06083a10222 0x17241ef40b78182 0x1404780b68183))))) (q (q (q (q (w 0x1f5a007c04d001e 0x171c063404d9912 0x1e9c3f789cd063a 0x3c29c8581000a) (w 0x23c31189cc811f 0x1124543800f0a72 0xa32047c005011e 0xc7400740b78aee)) (q (w 0x3a00ec01d0f62 0x25b44a740c7957a 0x33454989af156e 0x1403f40d1855a) (w 0x31c31286170f86 0x185c3e9407f801e 0x38600780c701b7 0x113402d40eb8b96))) (q (q (w 0x2a4c0e580b680b7 0x1422980d116a6 0x189430b808f099a 0x174c00e82ad018e) (w 0x44402d400f801e 0x34c4e5405b81c2 0x11f44fe8335155e 0x16c00788250102)) (q (w 0x12ac07080eb0f1e 0x23c0028095084a 0x1d22002c07f003a 0x14e41b5400f8c6e) (w 0x541e6401d8ba6 0x17941778b1711fa 0x16e29a84e90ba6 0x1fe15880bd059d)))) (q (q (q (w 0x1e3c040c0cd14f5 0xe1458e83c8811f 0x25627484f5047e 0x14f427482590645) (w 0x31e2e48238816f 0x25040588c7f0225 0x8e406387d30a7a 0x31e11c841701ba)) (q (w 0x111c20b805b11ed 0x2c82063c239018e 0x31c4a040d1906a 0x11343eb40c78472) (w 0x386227811c81bb 0x172407080dd0e61 0x111c0fe87d681bb 0xbda070c44d089e))) (q (q (w 0x1cc408e84170886 0x37606e87d301c2 0x1ed2070c9e10f1d 0x1134075c7b7078e) (w 0x17243e14109888e 0x2c456981128237 0x111c11c87d30c36 0x8ac0b841138212)) (q (w 0xebc0aa87610356 0x324428683e112b2 0x2b3c5ba80030822 0xb4c2e984e90a6a) (w 0x111c26680c7000a 0x37413d85810bde 0x177c226889f117e 0x2a52084c1130212)))))) (q (q (q (q (q (w 0x42439541138c36 0x238c0f281608213 0x2c0c25586fb0d56 0x1cbc2e38733067e) (w 0x47608480dd000a 0x17bc45a4123889a 0x49656980dd0212 0x1d8c0a2c1a106e9)) (q (w 0xa1c28683a90e1e 0x4942c985951586 0x14d45678ad316ea 0x48c3bd87d909d2) (w 0x1416985d30b92 0x47408480dd018e 0x5ac09382ca8247 0x26c5c782fb05ea))) (q (q (w 0x5542bb822d055e 0x2b4c22684150c5a 0x133406385d303be 0x2b3c274810906be) (w 0x8fa04dc3af01ba 0x60c1ca41258dea 0x140848153067a 0x37409188ff08ea)) (q (w 0x13d404d838c824f 0x2b4c1d585931586 0x2dd40018007089a 0x14d406e8acf018e) (w 0x174c00282d309d2 0x49c3b280ef0c5a 0x174c5698b750006 0x17bc1af84cd05a6)))) (q (q (q (w 0x1408480c7023a 0x1f94567853509d2 0x171c23780dd0246 0x181a04dc72b088e) (w 0x121c2058ae70586 0x12ac44f40ef8bce 0xc40a681731156 0x1f2c3b084e90a6a)) (q (w 0x174c2ef82811516 0xcfc063835f05a6 0x1cac06e8109000a 0x31c3bc83e10ad6) (w 0x18c1218078823b 0x1e613989a9010e 0x22ac25584470fd1 0x2a2c3b6814d02e6))) (q (q (w 0x2a24014800300f2 0x13a429a894d0062 0x47440487850ff6 0x15d41f483e107ba) (w 0xd7c16985d30ad6 0x1419f809b018e 0xeb439580dd0212 0x111c22683868063)) (q (w 0xc4567811d8ffe 0xc639580dd0136 0x476395809b0239 0x1c3a091c4470e55) (w 0x1d8c3468145074e 0x2b0c28686ff0776 0x1f541b1855d175e 0x42419f809b0fa6))))) (q (q (q (q (w 0x374567856b0e56 0x31c27485350826 0x174c00282d30062 0x48c1d9844d0156) (w 0xc608e80310e56 0x26c093c2f90fa5 0x22aa018c1230062 0x9bc5aa414590c2)) (q (w 0x18c03c814502e6 0x9a45a18485005e 0x32ec5618b6d0aa6 0x11343e98363071a) (w 0x174c20982b70006 0x26c06384cd05a6 0x1cac0848005067e 0x13a401883af0762))) (q (q (w 0x474567856b0a6a 0xc6395844701ba 0x23401840638b9a 0x26c22687d30232) (w 0x1e4031872c80f3 0x18c0128b1080c7 0x1cec063803109da 0x21a2018c0790136)) (q (w 0xc3c1e84063826a 0x2360ca8c6a80f3 0x1e63a580790f6d 0x23204dc39f0995) (w 0x32dc648408d81ca 0x1f1a063c4e903fe 0x8ac06f40dd98da 0xebc5c780ff0bda)))) (q (q (q (w 0x13a40048c910562 0x174c00282d30822 0x52402a84068213 0x3043e94119886e) (w 0xd6450d88e4823b 0x12bc50081358d46 0x22ac40f856310b6 0x15ac34186870d16)) (q (w 0xa0456789ff17a6 0x1f143e4833f032a 0xc43d987790f9e 0x2f245724145800a) (w 0x1bec33e86ab05b6 0x39419f8b210dfe 0x114a0a4c0050062 0x53601881111292))) (q (q (w 0x49629a84e90249 0x5563da80b10f6d 0xbcc03c81490031 0x3fc20a8b8f058a) (w 0x2ac092800702de 0xbc2b581ab075e 0x31c096803307c2 0x1f4c05b841103fe)) (q (w 0x186427284df09b6 0x174c229814d15a6 0xc4088800505a6 0x1f22003c5350f1e) (w 0x132003c0070886 0x47200cc0070886 0x1c2e687e50162 0x1e5a387c50032)))))))) (q (q (q (q (q (q (w 0x6628988cd01bd 0x49427a8b1d05a1 0xe7c08481dd1276 0x472017c4110866) (w 0x189c5698c5f1852 0x1f24224878f000e 0x174c0178452800f 0xc4088800505a6)) (q (w 0x13a400e8007099a 0x1e3c569861b0a6a 0x62423e8c6a803b 0xabc24a8018805f) (w 0xddc165823b0b72 0xb4c2e983210102 0x7e404d4019800a 0x20f2026c53d0012))) (q (q (w 0x48453c86430942 0xe7c10f8039004e 0x25405b402783f2 0x1e629e878f03a6) (w 0xc4002843f01b9 0x9ec3d987c5000e 0x31ec18e87ce8103 0xda453f40818102)) (q (w 0x1e3c2f187790f66 0x2560188081000e 0x1d1c0ce80cd0031 0x44422987b30ec2) (w 0x1c266878f0062 0x25456886b90572 0x31b42868b77066a 0x39421280070956)))) (q (q (q (w 0x22fa00cc0050062 0x17bc2c0801900f2 0x2945f140198102 0x1f1203cc3590d46) (w 0x642e4809b9186 0x297400e81448033 0x2042c08007099a 0x6420b87d30162)) (q (w 0x27c4528676803b 0x7402d86f2814b 0x49a02dc4170f1e 0x25202dc05b0032) (w 0x1ecc335863f0a1a 0x3943e984ab011a 0xc4002805b0136 0x44a02dc019000e))) (q (q (w 0x1e3c335861b15a6 0x1eca046c05b08d6 0x1ae443440958d82 0x1ecc16b819514be) (w 0x25607284ab012a 0x1404a801d0135 0x23400380810062 0x2c5c00a82ee803b)) (q (w 0xeb45a140ab968a 0x2940e580270aca 0x16c42dc89890c0e 0x11c4098bbd009a) (w 0x65419f832f17ce 0x1422987b30e8e 0x160426680310222 0x11dc046808108d6))))) (q (q (q (q (w 0x2ac02d80070136 0x1e3c00e853d1186 0x204c2b5804c804f 0x1d1c013832f17ce) (w 0x230c04d847708a6 0x1c26680310222 0x2543c7801d00b6 0x1c0188005011a)) (q (w 0x1600c87d30102 0x44415d807d06fd 0x12003c0050062 0x9ec3d940058b96) (w 0x1c00287d28033 0x11242218314800b 0x7605e86d2800f 0xb22013c3210f1d))) (q (q (w 0x214a018c1d9063e 0x94a023c4ab0312 0x344370404d8966 0x1f6066878e80b7) (w 0x2062a989091865 0x1e3a046c0bf0f1d 0xac43c740959396 0x296105878e8137)) (q (w 0x1d2400780651195 0x2de03a8a3e8157 0x1e3a05fc32b0f1d 0x206c3c740c78396) (w 0x346164878e819b 0x1e3a06ec2cd0f1d 0x20443c740df901e 0x426189878e81ff)))) (q (q (q (w 0x1e3a089c31f0f1d 0xb443c74125859e 0x326064878e825b 0x1e3a05cc0b90f1d) (w 0x2f43c740b5816a 0x33e067878e817b 0x1e3a0a2c1d10f1d 0xb143c74149855a)) (q (w 0x57e157878e829b 0x1e3a0b0c31b0f1d 0x7643c7416583a6 0x5c60ee878e82d7) (w 0x1e3a0cec2bb03bd 0xcb43c741a1865e 0x6f6454878e8357 0x1e3a0e4c92f0f1d))) (q (q (w 0x243c3c741cb893a 0x74618c878e839b 0x1e3a0e9c8f50f1d 0x24fc3c741d992f2) (w 0x776498878e83b7 0x1e3a0efc6dd0f1d 0x26bc3c741e391de 0x7de4d1878e83cf)) (q (w 0x1e3a0fcc99f0f1d 0x2743c741fd9312 0x7fe496878e813b 0x1e3a100c9e90f1d) (w 0x28f43c7420b8d3e 0x8ae511878e843f 0x1e3a11dca270f1d 0x28143c7423f87ee)))))) (q (q (q (q (q (w 0x90e32f878e8483 0x1e3a128ca930f1d 0x26e43c74253917a 0x96653f878e84ab) (w 0x1e3a134cae10f1d 0x2b8c3c7426d911a 0x9ce419878e84df 0x1e3a13bcb2b0f1d)) (q (w 0x21bc3c7427d877e 0xa1e5d0878e850b 0x1e3a146caf50f1d 0x281c3c742a797aa) (w 0xab64d2878e8557 0x1e3a157cc150f1d 0x20bc3c742b19826 0xade4d3878e8567))) (q (q (w 0x1e3a15dcc4f0f1d 0x221c3c742c398b6 0xb1e625878e858b 0x1e3a164c6c90f1d) (w 0x2bbc3c742cb954e 0xb3e643878e859b 0x1e3a168ca990f1d 0x2f643c742d790d6)) (q (w 0x1ae035878e85b3 0x1e3a062c0c50f1d 0x22243c7420d841a 0x5a60b4878e85b7) (w 0x1e3a048c0910f1d 0x8243c742df8c6e 0xee01d878e8413 0x1e3a04bc0970f1d)))) (q (q (q (w 0x3dc3c742a98552 0x35e06b878e81ef 0x1e3a061c0c30f1d 0xd4c3c742ef885a) (w 0xbd61e4878e85e7 0x1e3a03fc07f0f1d 0xe743c7400f801e 0xc36186878e85f7)) (q (w 0x1e3a187c3ab0f1d 0x743c740ef81de 0xc6018878e803b 0x1faa055c0ab0f1d) (w 0x99c04543139936 0x22e0e881b104ba 0x1a1c40e856300a1 0x4c45fb40518d06))) (q (q (w 0x1a6434d8051164e 0x11ec23884ab031e 0x18c450a8b8480a3 0xce45fb8661178a) (w 0x2c9c098827506da 0x63c028807b081e 0x2845c240518956 0x28605887d280f7)) (q (w 0x147a098c5af01b9 0x1d520d8c4b30692 0x172c050431588d2 0xc6e0bc8a3a8633) (w 0x85218eca130fd5 0xcc01a4215854a 0x17f42ce81e28067 0xa9637c8946806b))))) (q (q (q (w 0x87a18fc16905c9 0x215416e421f92a2 0x1ae446783b70dfa 0x15b4433842b155e) (w 0x2a3a16ec8510956 0x3bc13c43218932 0xc8e52a882684f3 0x282195c4191181)) (q (w 0x17140e2432d8b8e 0xcbc0038092865f 0x1c22181ec800f 0xc72003c5c5065e) (w 0x2b6c2af8025804a 0x6a4224843d0592 0x7b6310800712ee 0x13041d9855d0049))) (q (q (w 0xd341be828f0276 0xa3421e844903da 0x9b42f3897715b6 0x6a41648621091a) (w 0x6a416482fb000e 0x123400389770c42 0x84224899a800f 0x10f43e280070f8e)) (w 0x51409640078f8a 0x1c2e1814a804b 0x4ec17c80068277 0xf)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,222652312633348),(2,2040039),(3,139103321989175),(7,7822090597270244720668),(12,16711024704),(13,139103321989303),(14,117108995416116),(16,139102516093015),(17,47152682302493003382161436),(18,846769648611401780),(19,106115556941876),(21,125354929758238),(23,4612122915421945012246),(24,1031430429486719028),(25,9076694405056833142919),(26,5132046388157991812474359244103732),(29,1031441424602669108),(30,36573843402994765795663897),(32,139104865656919),(35,4058720595963329880089),(38,207264451928095),(39,31133308234798268361678855),(40,240188478356696049248083615769),(44,6715078766924048900121),(45,207265324343351),(46,616563055420211386168579899444),(47,68010157743385838343037070),(48,12618036868861837647879),(49,34156250018198482768502816),(51,89464680084040120937947153),(53,9445872497402972512308),(54,138554572144725),(57,79172421296209),(58,864776896871931929),(59,1085494519158989007),(60,1012754948353597334298070089753),(61,3468379716619109343251),(62,117108525670452),(63,959370085729984564),(64,76473450461726245939486926),(68,58491711198744486430295583891032055828),(69,557135888794662531743066685492),(70,86321931657268),(71,959372834509135924),(72,9335083923479846879284),(73,1139547059529613432),(74,1121500773102043188),(75,9335083949869669654580),(76,3481897),(77,12013690932),(78,968361341596360756),(80,8322211925),(81,1842001386330562566),(82,103366375022644),(83,123323420617480157859676189),(85,288594010646978690688823422592209390043164),(87,824254950418931862),(88,16979255381),(89,106115153993840),(90,84122639949876),(91,475416127657131489626027114516),(92,86321663205428),(93,117108525670534),(94,117107988783156),(95,103915459944500),(96,15302557821),(97,846766900167876660),(98,8707894651364685422644),(99,95119098552372),(100,86321663090740),(101,136905372475504),(102,869292595154722868),(103,117107988668468),(104,103366039732276),(106,5679297543922090788337194671267865),(107,9335020892328060756020),(109,141303956250748),(110,97867541938228),(111,95118292983860),(112,103366039478324),(116,7139687984254185742843306739548164),(117,117661972824128),(119,5132058767558347808823805551616052),(123,968374536339898420),(127,1107989974219931700),(132,106115557187636),(133,963870386419859607),(134,9445746381770133438623),(135,1153027619224346784),(137,106115557072948),(140,39881302521181483182598833949612605573),(141,138551350698048),(142,16913301716),(145,16711868440),(146,846774597487591476),(147,14362312789),(148,131955623403632),(150,103365100077108),(152,135800693096500),(154,3925312289969654181037755935318889187420348434),(156,954849988260298807),(161,8782540869556344792471200375939080),(162,92919806599220),(164,12282388532),(166,98417364869172),(167,4464580493531446640672),(168,15101255764),(170,1139528367697559616),(171,16711868469),(173,711647910324084761),(174,1720437186975457367),(175,12550823988),(176,139100906020916),(177,557121078272726585324201902213),(178,125905424130100),(180,1031430430359216180),(181,125905692565556),(182,136351656353846),(184,125905155432500),(186,4058752127206559244329),(192,139102515527708),(194,14906410399175761272864),(198,1121513961402581045),(201,954848891298914397),(204,136354475253856),(205,85768417058849),(206,774711505958502453),(207,53332488495135),(208,139100905775156),(211,8301967182756440096913),(213,139100905906228),(216,34155954888309350722748447),(217,77380144848943670346965168),(218,84628017354219986402648089),(221,123159530381408),(222,1139511321575981108),(226,15101239416),(228,103366375276596),(229,9076622330418150146100),(230,1139511321575858228),(232,103915527053364),(233,100616321007668),(235,1013428127886409812),(236,103363288014900),(237,1153060604707446836),(238,97868145918004),(239,76169411045731338307141684),(241,139100905914420),(243,9076662876008936013876),(251,1107986125392363572),(252,1031422181135917108),(254,124807187562548),(255,824251650474549300),(256,77380587620358628872519732),(257,1720437186572705854),(260,1031427678694064180),(261,8412517030714137452596),(262,1044961021926613044),(264,89464680084040121072164881),(266,123159664599136),(271,968378385771298868),(273,1080943082923106385),(274,66800715545543184231907476),(276,1139528367697477686),(277,1139516820878950452),(279,37480722248663321169739820),(281,61147003104704681136616215439278194764),(282,855784545857036423),(283,123159530176599),(284,16710795288),(285,1139516820879081524),(286,12819341489),(287,103366375145524),(288,968380035038961716),(289,1139542110049198132),(290,3579060181061098192916),(291,7895918115861831000198),(292,5829873724570430832665),(293,130302598029444),(296,959364588843016244),(297,117107988676660),(298,1121500773101920308),(300,1153027610968834064),(301,72846340956972236466946222),(303,138552693170260),(304,7932955736241568268447),(308,1031424931592904756),(311,1031422181739896884),(312,1139533859148005463),(313,84122639843380),(314,1441187618040913952),(315,8117436673482284015668),(316,5132058769069689559795526331441204),(317,16711688304),(318,7748326147773932134452),(319,126457864577158),(321,9187446928742395822239),(322,135802303709236),(323,9445872508950931677236),(325,4169428084750654242847),(326,1153060607123234868),(328,1139543212245393585),(329,2292169806059659504054935750869000),(330,34155954870289454655152153),(333,12987016787980898795549),(334,132504104681649),(338,228706002722910),(339,135802303840308),(340,4888650045273899197649841059971124),(341,1031424930250530868),(342,9335183005420361007156),(343,1139511321576022068),(344,68916889154713392757547060),(345,1107986123714625588),(346,2064505),(347,1040435979809374260),(348,12987070831177568067609),(349,5608481308422950846488),(350,62870046294216368882516103),(351,9445602263833949544608),(353,58035486799474759088373812),(354,103364630306868),(355,1031427681043161140),(357,9335065917326802190388),(358,9335174025162362724404),(359,9113736533434378256436),(360,139102516387892),(363,846772398799880244),(364,959370086669557812),(365,117110606028852),(366,2515298596435104543797936480550934),(367,86321663098932),(370,104465886920854),(372,124807321936022),(374,2892073),(375,7785390790849267400756),(377,8449478085501089120308),(378,8560320691626505961524),(379,1139528367697231896),(382,8191322758108935544991),(383,7674552683927042113669),(384,138555109081173),(386,122105677168612308198793248),(387,15436669071),(390,103364361871412),(391,1085494519158644788),(392,138548666638360),(393,1117010367547162744),(394,136353670201372),(395,117661972275286),(396,5839167541),(397,1585320401322631197),(399,8449478081103512387636),(400,64382863906313925882445969),(401,4169428067158266970144),(402,1121528813735911607),(403,136903425425432),(405,240186059804080545189710766105),(406,6778708053),(411,127008962437172),(413,995397782834733202),(418,106115557081140),(419,127008961380404),(421,69219231389185426411004063),(422,106115691282591),(423,1135012671898640540),(430,279807698212788500753776361504),(432,4169428067157327216671),(434,508963387104223273),(438,10330361346456203501573),(453,10330415394599735599109),(457,436899745081057309),(461,74357129229057803783684231),(466,8449599695888791535749),(474,10134659209),(480,9076667379610442629286),(482,1736829),(483,712789),(485,1736791),(487,136353670217758),(490,16644735101),(491,9224385467181551575197),(505,72846082454832482526281868),(506,139103657795686),(510,13577312604388663361577),(511,1967628966458616865710637108477956),(518,29319956349332572229263364),(525,9187564022333042851999),(531,9298113844446847803421),(532,1139536058171293783),(535,66196547783641049131622548),(536,257509664014224383754369138696),(554,2039961),(555,131955623329879),(556,7933045821429597528223),(557,1753173),(558,2040033),(559,123159530414176),(560,53330005188633),(562,108313439338637),(563,116558434082840),(564,116558702518300),(572,104465886683271),(575,126458065264742),(577,139103322218702),(580,959372835784204340),(585,123709890871453),(591,4169428084752600662048),(595,12986944727088862855199),(600,12986944721041146249247),(603,77681785800844994575253646),(643,1612398074985766950),(652,139103053717710),(655,4169428086951623770150),(656,126459139006569),(675,4464621008333759127584),(689,3449113),(710,111225344864159680141066285),(712,279807698175895012607363776544),(757,9076816018191838306482),(792,218254266122244),(796,1139540463332327612),(800,28412966733120985450618902),(805,3514649),(806,3547417),(807,3547423),(809,3350823),(810,116011228913830),(812,100061396803607),(814,3547433),(822,18135842811238431282331656),(828,4169428061659299364886),(829,423386197889835039),(831,1026918033095172228),(838,3547457),(839,138548934615101),(845,217709342736460),(853,3449175),(864,4058720593213074628633),(866,3383655),(867,197369921331294),(877,3481969),(886,15302557817),(900,9335174030110970650837),(915,75264524646572878884945944),(970,1139547611097506005),(1039,3383607),(1040,508963386433019926),(1042,702645111263600673),(1044,391848905735921689),(1050,3383679),(1052,1008854149649326105),(1057,16711360596),(1058,10268639316),(1059,8053751832),(1060,10268639328),(1065,495449291633688608),(1067,423374103261970464),(1068,8560320698775009263749),(1069,3514721),(1070,29319919527907518755242016),(1074,4169428067158266970160),(1078,689132662241525788),(1080,106115355779241),(1081,1441187618577842208),(1085,117108257234996),(1086,84122639433780),(1088,9445872508951536042172),(1099,1720437186975481918),(1101,105015844151461),(1102,3416373),(1103,10268639318),(1109,4058707070319363227680),(1120,11806353092076122857501),(1121,16711852118),(1125,62870636653085369849487502),(1126,869298093920936096),(1130,86867257270295),(1132,711652310518341665),(1134,188573828309086),(1141,2064437),(1145,63475357754257671850197139),(1147,125354526810136),(1148,1139531116677685405),(1149,959367336615452819),(1152,1139547611433074881),(1154,123709689569425),(1156,1031444175731146949),(1158,9076653868811292082326),(1164,29319919527907518889558048),(1165,756695457309204614),(1172,117658348167263),(1178,1008906378532282399),(1181,8560320698774942154901),(1192,118209782145156),(1193,79167588868105),(1198,1612350795918647366),(1202,131956831232041),(1203,7121298999747663880337),(1206,1040432131183337631),(1211,139101174472756),(1213,126451958226985),(1214,16913170553),(1215,9445872513900143747260),(1216,1080990368634101844),(1223,136353669947512),(1226,1040432131183132807),(1237,47833118138390),(1238,8855301943827497287845),(1241,6494006103054195196039),(1243,954848893111279751),(1247,131949516365865),(1249,1130533264211607716),(1252,125355601207437),(1254,140754200363191),(1260,9445872506201682968733),(1263,532369531816794499237045960839),(1274,1837530776884428881),(1276,11806425149670160670752),(1278,436900847075967008),(1279,436899197338763296),(1280,1396149973036507155),(1288,1720435537305067551),(1292,6383334645262242160775),(1293,12987016787981436035104),(1296,136354743689336),(1298,4464580457792821952520),(1304,990910129817288852),(1306,108312969494662),(1326,1867862),(1327,3579060199205053530137),(1332,9445872508951535780027),(1339,2064485),(1344,125354929463326),(1350,4169428084752600760352),(1357,7674638256168252850309),(1365,9445872513900143747292),(1367,3579091739247999451158),(1368,855784546259615879),(1376,1153058410315260133),(1378,52896666541324006669254792),(1379,824246153117843588),(1380,100615985488004),(1381,131956831363177),(1382,1139547611433148645),(1388,1035925232349929606),(1395,9224480049372071608498),(1401,136354475475031),(1403,9335178530960543547549),(1407,74357461301979076927676551),(1408,9335137996365948010660),(1410,8560081976655523029127),(1411,12987016787982039588881),(1412,7121289985950399848601),(1423,111225344864159681416273961),(1424,210014103412791),(1433,7932955736241568268438),(1437,1837521980522930254),(1443,16711852128),(1446,16710893652),(1453,10330415389101976133654),(1460,47833118138393),(1461,10330613552982870097937),(1465,74357793388417197140197542),(1474,3468379716618840866835),(1478,1139547611097506004),(1480,126455112474729),(1481,83572547723273),(1483,1139547611433148585),(1484,77380587593332633128894628),(1494,1121528256127467544),(1506,10330568516987066195975),(1510,3800466176181140906009),(1515,4464580496828169379881),(1517,4169428084752466501664),(1520,19647184611749197334495236),(1522,210014103412795),(1525,103366039601204),(1527,227056735281246),(1531,222105711403052),(1535,116561924366473),(1536,227055661408278),(1539,123625283092460842499850244),(1543,14610114072242869878825),(1552,11363487112520941248532),(1557,67103020796430335752716433),(1565,9335083949870810767524),(1568,1121528813467394217),(1574,105015642783903),(1586,74357830281905344559308966),(1589,436899747228549142),(1597,2064469),(1600,138553498271829),(1601,9445872497404247769248),(1602,138550679609398),(1605,8264843959344669401113),(1608,623994323909329235074583462020),(1612,12987016787981905371153),(1623,34156213156237184156049425),(1632,9445872482560169468049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692074 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfa09dc0210dd9 0x4bc263800907b6 0x4be0b3816f0266 0x227a099c6c712b9) (w 0x40c2414b884a 0x38400441858716 0x52405781d1058a 0x3240ff40af846a)) (q (w 0xbda057c0af1592 0x38621283110042 0x41c0fd83571665 0x7b616387788353) (w 0x7ee0c984270ead 0x2b6056803f0cd9 0x1e920ffc41d0c09 0x91a11ac0070036))) (q (q (w 0x95404a800901f6 0x886110877884db 0x87a147c0270259 0x25dc15a421f82d2) (w 0xb262dc8bea858f 0xa3a0b2c1650ef1 0x26c06e428f811a 0x1cc11140b5816a)) (q (w 0x1d4c1c9876c80e7 0x5c406142238f5a 0x170c22087c48187 0x11dc3a342f78f8e) (w 0xbdc0a542f98f8a 0x57c44d414b8f8e 0x33417bc38106f6 0x2112066c1ad051e)))) (q (q (q (w 0x2882147c14b0162 0x18ac14e8b0902d6 0x68c16c815f057e 0xa3c40584cd025a) (w 0x52c21287f508a2 0xbfe212845085f7 0x843e985bf05f5 0xbee17d814b05fe)) (q (w 0xac217fc5b517d5 0x1d8a158c1470676 0x1f12188c7d7095a 0x284422814b0042) (w 0x88a18ec7d30296 0x88e3f9875308fa 0x2f6a197c0050f99 0x1d1c0bc833b88fa))) (q (q (w 0x1f440a5832f0ec2 0x8fc18e82231092 0x2c120bcc31d0b7e 0x21c400488cd0bc6) (w 0x3340d6802505ae 0x965f5815f061a 0x6b409689c90561 0x4f411282768447)) (q (w 0x11342f18c91075e 0x57c01282230186 0xb243158beb061a 0x960bc80cd035a) (w 0x8ac16881390f45 0x52c0bc80250162 0x10942df8312804b 0x1f4c227823f0296))))) (q (q (q (q (w 0x9601281b70596 0x940d182cb0239 0x3c403784b68163 0x5ac1798009045a) (w 0x57c15f809b0186 0x940d1812d17d6 0x210a037c44b0162 0x9403782fb078e)) (q (w 0x106c17d40258296 0x19ec3b0406f804a 0x2c621289290f42 0x2c4061c9350ecd) (w 0x57c14e8377066a 0x2fac31282f68163 0xb6411f80b0819b 0x109403780cd08a2))) (q (q (w 0x1be012812d0296 0x1dbc3aa847d0725 0x6b406185bf0f5e 0x5240a5806f0346) (w 0x1dbc0738c6a8163 0x11ac09d87af0fea 0x1f4c30f860512fe 0x9417f81490162)) (q (w 0x52c03781a302e6 0x942c080cb17d6 0xafc0af8bea80df 0x9403781b70c52) (w 0x1be1638025825a 0x11344bb83c50fa5 0x96012806f0fa2 0x92037c4171089)))) (q (q (q (w 0x960a583c710fa 0x742058c21d0ef1 0x30e0a482e703de 0x32e0c381770e41) (w 0x32e06582490e3d 0x23643b3817b0e61 0x20946458730819b 0x3c62e1876281cf)) (q (w 0x113c18a8177079d 0x170c387411d8896 0xc540c581398e36 0xbac2eb82c310f6) (w 0x10c23c802906ae 0x4741af80f30292 0x170c04983008087 0x4ac227887b10fa))) (q (q (w 0x3cc0b984450086 0x9cc0954043823a 0x774199413b81e6 0x24c13e8137061a) (w 0x112c1af85c30012 0x1f14024844f088a 0x113c18a818b0272 0x4ec13982ef0896)) (q (w 0x52408e80f30086 0xad2021c35f02e6 0x7746264049855e 0x2122049c14908f2) (w 0xabc3e984cd0b7e 0x2a0419340438086 0x1dbc004844d0556 0x3cc06981111356)))))) (q (q (q (q (q (w 0x47644f80ed01ea 0x47407c81830429 0xaac08e802b0086 0x3cc07a80ed0012) (w 0x3b62eb82b28057 0x21b2079c0430f91 0xf1c3a540f58b86 0x21b407a8755088e)) (q (w 0x3ca07ac18f011a 0x126024811d8336 0x24c1ab8069025d 0x944024876f0e36) (w 0x65c02181490882 0x3d407681730256 0x12608e802b01e6 0x3b422885dd03cd))) (q (q (w 0xd7c07980f50092 0x662024c02b0086 0xabc04687d301da 0x1240bb81830e9a) (w 0x119a015c0430056 0x334070872f087a 0x10e0bd802b02a6 0x16fc3b882d101e1)) (q (w 0x40455840438086 0x108c0988357146a 0x123c03e825111f6 0xad2024c5ad0292) (w 0x170c007408d837a 0x1cba078c1010127 0x100415e40e181c2 0x69c0b383b30282)))) (q (q (q (w 0x16a41eb82e30052 0x2aa079c0650b5a 0xa9c2e1889b120a 0xb946268355017e) (w 0x3840c8813901e6 0x12404680f10126 0x16a42d685dd07ae 0x177c09f802b02e6)) (q (w 0x58c0a340498086 0xaf2046c05503b2 0x170c3e240938052 0x20c4a9820e8157) (w 0x2437580170cba 0x794133825d0bc2 0xb9c3bc8b911236 0xd5c0e081010186))) (q (q (w 0x3740e58beb12da 0x2ac03e825111f6 0xac0b9814901c2 0x1bb200bc0490086) (w 0x10f407f8c4d04d2 0x10c0248017020a 0x1c040ca8712802f 0x6440cb87308087)) (q (w 0xa7c31781da8093 0x242df89df0fa6 0x37c02b85df0292 0x41404e80ff189a) (w 0x3340b9835f0bba 0xac00b80490086 0x3840ca8214817f 0x5e00b802b017e))))) (q (q (q (q (w 0x240e4889b1365 0x32405c81d100ae 0xbac0fb8c4d06aa 0x1fd42eb809501da) (w 0x19fc0e440bf8292 0x9a402b8a191366 0x313406482bb03a2 0x25407682eb03ee)) (q (w 0x2fc0ca87390bae 0x5c09f81730292 0xac0248043019a 0x4c56282e6817f) (w 0x37402a8c4d03a2 0x175c009c1dd17d6 0x52439c82bb0012 0x32400940c3827e))) (q (q (w 0x6543fa8ac90bae 0x2fc08080fb0186 0x52406680490086 0x4e00b802b02e6) (w 0xfec20084930231 0x32402a8a9b07e6 0x974564804380d2 0x15410580848093)) (q (w 0x241405780c903f2 0x19542d483d71592 0xd5c034804905ce 0x32404640498292) (w 0x12602481d11592 0x11743b7817b0e71 0x5c01581730092 0xac39540498026)))) (q (q (q (w 0x73453b871480ab 0x3ec00480c903f2 0x1540c8815b0202 0x1c42024c1490092) (w 0x1c3c38a8443065a 0x3b4626807d04d2 0x6440ad871b012a 0x1a60248013002e)) (q (w 0xc9c626826911ed 0x3b40bf807d0e42 0x1a439c8701012a 0x1a602480170056) (w 0x20c02b8c4d0ec1 0xa401681f5135a 0x3240b9835f0012 0x20e0e881c90172))) (q (q (w 0x81402e89c90125 0x100c3118c411582 0x7dc0e881c90106 0x175c04a80ed05d6) (w 0x5cc1af8149000a 0x5ec03480490026 0xb14004405d80aa 0xd5c62681d101be)) (q (w 0x23cc02180088107 0x2bc2d6820515b2 0x20c07f82b705ca 0x22c142404385be) (w 0x3fc172847901e6 0x232c33f80d08107 0x31340e882691432 0x17c482808306ae))))))) (q (q (q (q (q (q (w 0x1dbc021800300ca 0x1a402a817b00ba 0x52400b80130092 0x61c39c400382e6) (w 0x61c3a340138eaa 0x26dc0ee40178006 0x52400b80e1087a 0xc0658c4d01ce)) (q (w 0x11244db40178056 0x39c00b801301da 0xac00180cb0202 0x170c2df8022802f) (w 0x3840c387510e96 0x3fc04a85dd0026 0x5240808995002e 0x5e01580030196))) (q (q (w 0x8e3a5802108d1 0x8c2ee810501fd 0xc06585bf0eae 0x11a2021c1870056) (w 0x94c0ef4049887a 0x10c02484690046 0x39c1af8149030e 0x5e00b802b0006)) (q (w 0x78c0e4816b0dd9 0x3fc62685bf0fa6 0x1774082843d03ee 0x39c065801701c2) (w 0x39a00bc02b0006 0xc00b801308ba 0x270c30340038056 0x5e5cb87788027)))) (q (q (q (w 0xf02007c253001d 0x14a40ba40238292 0xd62ff80348057 0x1de2021c5450ef1) (w 0xa643bc4049852e 0x176063877880ab 0x1de202fc2890ef1 0xa8c3bc40658542)) (q (w 0x20e2a1877880d3 0x1de2042c5410ef1 0x14ec3bc408b8a6e 0x12e0258778811b) (w 0x1de2022c0450ef1 0x7bc3bc4093828a 0x2fe0f88778815f 0x1de2061c1f30ef1))) (q (q (w 0x7543bc40c7839e 0x32e0fa87788193 0x1de2066c2190ef1 0x86c3bc40dd842e) (w 0x386103820481bf 0x672073c20703c1 0x81c2a440ed840e 0x14e103805281e3)) (q (w 0x3fa079c0a105b9 0x59427b40f582d2 0x1caa080c08501ff 0x32442c411991aa) (w 0x8da064c08b09d2 0x5940e9411d889a 0x1fd421282148257 0x8f4066411d823a))))) (q (q (q (q (w 0x71c218412f85ce 0x2fdc4324131807e 0x45c0c241378502 0x26432586850426) (w 0x30843378671113a 0x4c400081370386 0x6ca04cc2810a4e 0x2bc011411787b2)) (q (w 0x882089c113068a 0x2fc014822d00ba 0x3442da81fe8053 0x3192098c977025a) (w 0x180a046c08d0186 0x6c3d0413792ee 0x6c3d14139800e 0x2e6200dc7b5000e))) (q (q (w 0xd60428165006a 0x13ea00fc01f01d9 0x332076c08502ca 0x12412640298052) (w 0x13d2024c0c700ae 0x72202bc55f018e 0x41c07b405d80ba 0x6ac02e41078196)) (q (w 0x47608e87e280bb 0x12209dc3ef0961 0x8f406e40498abe 0x62414d413d85c2) (w 0x47608e87308283 0x3520a2c26701c1 0x35650d813b094e 0x82209dc1fd1275)))) (q (q (q (w 0x57c2f5414785be 0x51e01381468297 0xe6a016c02d0289 0x12c00441458206) (w 0x3f40044045808a 0x56e01c80dc8097 0x2c020b1c1050e41 0x14843e985530c72)) (q (w 0x3e40b141678a3a 0x55e0ab87d081f3 0x17920b1c08b09e9 0x313448641758106) (w 0x5e6262834a82ef 0x16c4580801f09e5 0x185c29f85531556 0x5ee1fa87f0803f))) (q (q (w 0x5da024c3310091 0xba41728057015e 0x193442d80d482ff 0x2206ac6ff0dfa) (w 0x2205dc0bb074a 0x10242ec8aff0192 0x60e2ec8afe8193 0x2cca0c2c4b31519)) (q (w 0xc1c17e85bb005a 0x8ba0b7c16f005b 0x31340bf41878b9e 0x5be082816e8317) (w 0x88427d825b17fd 0x89c02a8557018e 0x31e2ea8acc80ab 0x58a0c7c3c70fbd)))))) (q (q (q (q (q (w 0x654320416389d2 0x63e0c787ea8323 0x1caa0cbc33917c1 0x2d6a0cccc010cb2) (w 0x4643b08bef0c86 0x1cac00287cd0f9e 0x29c0068c068233 0x190c35c82c10242)) (q (w 0xa9446e8bef113a 0x64406c80a90616 0x143e687cf0956 0x6d2006c7b30e56) (w 0x6240cc87a10c86 0x330408c40a98e56 0x2fbc35c8b070e1a 0x2a439584ab0c36))) (q (q (w 0x3400287cd0f9e 0x1f1c3a3872b0312 0x23ac3e487d102ae 0x3414788ea801b) (w 0x2a60ab87c6801b 0x211a056c1c70159 0x38c0cb40d98142 0xa4a08cc91910ba)) (q (w 0xc14000803f038e 0x9145c280e30132 0x1cba000c4ab0a4e 0x55c0c6403f913e) (w 0x1f1204cc4cd0fa2 0x2643e880a10892 0x127a006c00d0b96 0x320c0b981af00e6)))) (q (q (q (w 0x12ac194849b0c36 0xcbc3e387c90fa6 0x55c3e8800d0f66 0x55c3e380a10f8a) (w 0x34c0c540738f9e 0x1245b480f30ec2 0x15b409f8caf0e1a 0x2f343d084ab032a)) (q (w 0x5fc06980f28093 0xd7419a83430ec2 0x6542b6813f0092 0x20c5e687a10956) (w 0x1e842eb85cf0f96 0x1cc19787c9179a 0x55c3e887c7001a 0x3643e3400d8fa6))) (q (q (w 0x360ab800d0093 0x27e41fe8309030d 0x1b641f883410672 0x30042c888ab0d06) (w 0x654140856d0956 0x57204cc32f0a4e 0x28c0a189f50dfe 0x16440718001022a)) (q (w 0x149c25581950ada 0x1f1c19780990502 0x1cc00687d102ae 0x55c02440018f92) (w 0x1f140e287cf0002 0x172c0ab87c70142 0x3622a872a8003 0x4024c5810031))))) (q (q (q (q (w 0x2a441c80738fa2 0x2aac2d88b008133 0x26604c87a08147 0x273404c81c50f89) (w 0x2663e880010086 0x26406cc3190151 0x172c3e8800101b6 0x36e0508b4c8133)) (q (w 0x7a071c4490fe1 0x185c24d89d90662 0x600085530fa2 0x1ec02880ad0231) (w 0x12ac0ca830b0322 0x1f2c0008746803f 0x1cc00f85cf0132 0x647580a90132))) (q (q (w 0x1f140008b470fa1 0x472000c8470ba2 0x364000401f8892 0x8c42c640018b8a) (w 0x26611a87b680e7 0x1fb200dc01b0fc1 0x60c00440998132 0x2b613887f68153)) (q (w 0x2012040c0770101 0x6c3eb40d982f6 0x3ce62682608037 0x1e8208ac4c51855) (w 0x2208cc7b30166 0x24241d28179028a 0x2843e2411d8812 0x1f220a1c7c70243)))) (q (q (q (w 0x2c8209cc7b30272 0xc841d9415789fe 0x68457b415d885e 0x843e3417b8002) (w 0x1bc22087d302ff 0x8b4000814a80df 0x23408089090297 0x1764274830f00ee)) (q (w 0x16c2f040778002 0x187c098405b8ada 0x406037872a811b 0x40b384210249) (w 0x20d40ab82d48263 0xc0c4608683103e 0x4c619f803d0262 0x1d1c098808d0f65))) (q (q (w 0x1f342d885b902f6 0x1dc58087c901da 0x59421e8553010a 0x1de00087d30202) (w 0x26c03f85f715cd 0x58c27b81790192 0x147456585d909d2 0xa343b08747007a)) (q (w 0x177c3e4862f08c2 0x41af840902ca 0x2fc0ad408d887a 0x14741168a2500be) (w 0x2420f82f5012e 0x57c04f80cf0312 0x7f4068812d0e8e 0x4e44bb807f05a2)))))))) (q (q (q (q (q (q (q (w 0x1f4c03b808d0f66 0x1de000810102ca 0x4ac01d80bd0011 0x1e840008149020e) (w 0x1de3e9817f00ee 0x154c2ec82790101 0xf40c040818002 0x12c21d403d8002)) (q (w 0x31408b84c5028a 0x22042d485b10a32 0x187c1488977026e 0x2044bd803d0f66) (w 0x154c3e484610ec2 0x2060008409087a 0x35c09285af0239 0x1fc47c849b00fa))) (q (q (w 0x10345f7408d8002 0x5e4054409b9042 0xfaa054c4090712 0x1314038857b07da) (w 0x1464116814f0732 0x4940af8a3108d6 0x131420240718002 0xe40c181a5057a)) (q (w 0x2894004824b0e1a 0x1c404f80cf16d6 0x30ec05484f9012e 0xdb404d87cd09d2) (w 0x2343a381890282 0x1b84266840900fe 0x1d844bb86e910b6 0x1784375864d08c2)))) (q (q (q (w 0x45201cc001137e 0x27405d815d0206 0x1c6000849b00fa 0x3bc07e81150765) (w 0x17641c284f10152 0x60c025407f8002 0x259a025c4c5022a 0x28c40a68ae70bd2)) (q (w 0x176403f804b0a32 0x5041b6809b0f9a 0x69403887470312 0x5c4033834d0e1a) (w 0x1d8401c81c102d6 0x216c3d9846112ee 0x1ba43e7864d0cba 0x178401e86eb0dc2))) (q (q (w 0x404089bf0812 0xe421e87c88073 0xe603b87d30202 0x9742328087037d) (w 0x2402980e1013a 0x5bc016803304fe 0x10241c4817905fa 0x3cc62681050bba)) (q (w 0x1162016c0010292 0xb451885190a0e 0x102404880f303ca 0x178437086c50292) (w 0xab2016c00112f6 0x1074009860702d6 0x240d481e3083e 0x41401680bd019e))))) (q (q (q (q (w 0x464059804d0ec2 0x1f343e485810aa6 0x5442f087a10292 0x1bc1a3897b082e) (w 0x43e980770072 0xfc4039822e8027 0x2c7c13a854707fa 0x1a34001828117ca)) (q (w 0x1b6c37088350dd6 0x42b685e10dce 0x8ac067821e805b 0x4c3e7802d0f66) (w 0x1e843e4897b0f9a 0x13b401c8151068e 0x403b87d3082e 0xb600082d08027))) (q (q (w 0x1f4c01080130f8d 0x4c21f87d08027 0xce00987d08043 0x411d8171043d) (w 0x187404280a28073 0x1c2201ec00102ca 0x105c423404b8106 0x99409740138026)) (q (w 0x7b4095826d03c6 0x20c0b285d70292 0x11ac166404d8002 0x1e845e680470f66) (w 0x1f343e487470ada 0x13400080050f9e 0x20c02582d1041a 0x843e3801300de)))) (q (q (q (w 0x43e980330892 0x1f3402c87c8808f 0x40b08a688097 0x14e14a87ce809b) (w 0x1ec1b68bc501d1 0x1d1c32186b90312 0x12ac3e782d117de 0x1f2400287cd0002)) (q (w 0x4c02387950892 0x1f4c01980210f8e 0x25dc15389008027 0x29413640218002) (w 0x44bb822b02d2 0x11e2df80128067 0x1f4200ec0010039 0xffc0444047808e))) (q (q (w 0xae40a0836d178a 0x8f423c40598312 0x19e06580cd0162 0xa2037c8c3008d) (w 0xa6084834500be 0x11c038c44d0e55 0x1cc224804a80e7 0x1de0378047000a)) (q (w 0x1dc024c049008d 0x23c017874680ff 0x39403b80130f66 0x40b2806f00e6) (w 0x1bc02980728103 0x143e6808100fe 0x7c0234053808e 0xa43dc401f884a)))))) (q (q (q (q (q (w 0xbd410684490012 0x11c0b28083003a 0x19e43e740298002 0x7c072804903d2) (w 0x1dc029802900de 0x11c002805301c6 0x19c004401f8f42 0xec0b281ed003a)) (q (w 0x2b1a00ec0010292 0xc0c414876111f6 0x52403e81e717d6 0x34c04a40298002) (w 0x215c23e8335155e 0x12ac014868f0e8e 0x1cc3e380030bde 0x52401d8325087e))) (q (q (w 0x4c023801f0bae 0x11c2c080190002 0x11c041801c8033 0x158c42d8058803b) (w 0x1d1c4fc86870d16 0x17bc39587cf0d1e 0x175c20b88470052 0x1bc00e81490076)) (q (w 0x11c2ef844d0032 0x4c00f800306be 0x62419d401d8002 0x1f3c3d984890e8e) (w 0x14009800d0f9a 0x1bc00e8001008e 0x11c5a3801f0032 0x1f4400cc0ab0027)))) (q (q (q (w 0x7e00983d4803b 0x8ca014c01312f9 0x15b45f784af099e 0x2cec03c869a8077) (w 0x1260098326808f 0x1f4a029c13b0259 0x16600e8013171a 0x1724037c0130f89)) (q (w 0x1663e7805900e7 0x14a024c0490039 0xfa029c0010026 0x1242ef83c70246) (w 0x20c029403f803a 0x842024c00102ca 0x4d2029cc9905da 0x158c42d8a010406))) (q (q (w 0x1a1c345881f106a 0xcfc43989ff0d06 0xc8a03bc281032a 0xfc0ca8059067e) (w 0x1e600e80490606 0x13ec1c1832b0e8d 0x133431685fb0342 0x4181835f0b02)) (q (w 0x1641b2807880fb 0x12403e817480f3 0x49c2ea81650106 0x1400987db0b92) (w 0x1e43ed80770002 0xfc00e80050026 0x31ea024c7a100b2 0x59403787b30042))))) (q (q (q (q (w 0x7402480010106 0x192436d803a8043 0x11a01dc5270c86 0x127a023c47308da) (w 0x11e02384af07de 0x1de0be80d51421 0x186c02381731905 0x1f4c000846b004e)) (q (w 0x13b423684730076 0x1f4c30d82588077 0xec023c0530002 0x25940f480770f66) (w 0x1bc2b68581000a 0x143e6806f0b92 0x1dc17c80468077 0x4c01d87b30ada))) (q (q (w 0x1bc2c0800512ca 0x1f3403785c903d2 0x16400e8021000a 0x863d08049007e) (w 0x2faa01dc52917ad 0x409240478002 0x14e000812c8093 0x33a02cc0010179)) (q (w 0x40a440778002 0x1f6000815e80f3 0x72203fc00112ed 0x404a40818002) (w 0x22600081ca810f 0x74a046c00103a1 0x41a2408f8002 0x25600081dc8123)))) (q (q (q (w 0x7da04bc00103c5 0x40fc409b8002 0x28e0008200813b 0x8fa052c0010475) (w 0x412140a98002 0x2c600082548157 0x9a2059c00104b1 0x413740bb8002)) (q (w 0x2fe0008286817b 0xaaa062c0010519 0x416740c98002 0x1ae000806a819f) (w 0x5a2068c00105b5 0x40f340d58002 0x38e000833681af 0xaa2011c0010045))) (q (q (w 0x407b40e98002 0x3e000800e81db 0x2e2077c001061d 0x401840b98002) (w 0x3ce00082408063 0xc7a013c001004d 0x407f40f78002 0x3fe000816481fb)) (q (w 0x3d2012c0010049 0x413640f58002 0x24e00080928203 0x2d2001c0010005) (w 0x40f640b58002 0x426000812a8207 0xd202ec00100b9 0x408340358002))))))) (q (q (q (q (q (q (w 0x44e0008112820f 0x201a000c001028d 0x15dc11641158886 0x3a600980ef01d2) (w 0x3be01080130375 0x843eb80c71901 0x1fcc07787f50026 0x8422f40c78042)) (q (w 0x1f5c06381270026 0xd2063c0210026 0x187401e848307f2 0xd4014880a806b) (w 0x7a014c0c70886 0x7e01480c70886 0xa6221803b0fa1 0x154c30e804d01d1))) (q (q (w 0xa400c88031016 0x7c2df80298886 0x110c009898f018e 0x7e063801f0052) (w 0x5d2014c0130285 0x3fc0098623019e 0x1cc0144035810a 0x170c00d401f803e)) (q (w 0xa601080130037 0xc0201dc01f0b7e 0x1f7c00f87c1000e 0x31c22180130076) (w 0xf600980ea8077 0x4c00c827b031d 0x7e00f803b007a 0x31c08a80130252)))) (q (q (q (w 0x4c22b403b803e 0x7e00f803b0fd2 0x4c3d1844302d9 0x8400f803b8f4e) (w 0xf41148c84807b 0x7e00f80130f46 0x7a01ec0210f91 0x1604565802900b6)) (q (w 0x4c23f85bf003e 0xa601e84430fa2 0x126116807d0091 0xe64061814b0765) (w 0x1362ec85110a26 0x12605580c30091 0x1245b9826301bd 0x644058057009a))) (q (q (w 0x5449d85d90886 0x3fc27a83c3071a 0x7c2c0803d0026 0xa4274808b01fa) (w 0xf4009844307aa 0x1f6c4c0802a802b 0x7c2c080130b86 0x84009801b002a)) (q (w 0x6e22187c08033 0x7c010836501b1 0x1c00d4015802a 0xf400c80150fa6) (w 0x1c002801c800f 0x1a00ac5bf000f 0xf400a81d70b92 0x1e037845b0026))))) (q (q (q (q (w 0xd8200ac0210076 0xf1c3d240198502 0x1c00980150f46 0x56057812e800f) (w 0x21458080970b56 0x1e400987dd0fc2 0x6e003810301fe 0x560428015012d)) (q (w 0x3fc03c88071016 0x1d8200fc0070206 0xbc40438105033e 0x1fdc02a81fb045a) (w 0x2bc04b808d1012 0x7c2218083025e 0x1e400985dd0b86 0x1c08180ff01c6))) (q (q (w 0x6e00d81270036 0x3fc06480b50011 0x4140bb401f800e 0x1540c9819f0ec6) (w 0x16fc3ef84430fae 0xd3c07180130bba 0x214033800f027e 0x1c081810901fe)) (q (w 0x21a010c5ef06be 0x27f419a8aaf01a6 0xd43eb81930956 0x843ea85bf0fbe) (w 0x214033800f027e 0x42407f80130fba 0x6c00380030206 0x22007c01b0b92)))) (q (q (q (w 0x42403c80bd0172 0x2bc066401b800e 0x1ed404280690122 0x40c07f80130fba) (w 0x1f0a010c00f000e 0x1e408987bf002a 0x3c003810301fe 0x1f4c05287b6802b)) (q (w 0x1c05080150bba 0x1724010800f01fe 0x26c04b400f8042 0x16fc05b87e101a6) (w 0x42404f81030a4a 0x1f6c00d85dd06be 0x41c00f872d01c6 0x3c00987d7000e))) (q (q (w 0x2bc04b862c802b 0x6e04189cd025e 0x1e400980150fbe 0x3c2c0810301fe) (w 0x5600385dd06be 0xb9c4a880110279 0x25c008c0af0136 0x3fc03c85c31016)) (q (w 0x1c2ee81090206 0x6c00a801f8b92 0x160408180ff00f2 0x1c2ee835f001e) (w 0xb9c1da813c801f 0x3fc03c80af0136 0x5600381090206 0x1f7c00a809704bd)))))) (q (q (q (q (q (w 0x1c2ee81030026 0x110c00f800f0886 0x17240378127001e 0x1e4008400f80de) (w 0x25c08d40118bba 0x177408987b50022 0x40c08480ff0026 0x552008c00f000e)) (q (w 0x3fc0038013014a 0x3da008c011001e 0x17c05780dd076a 0x3fc00987b50122) (w 0x3c00381090206 0x3c0088c7a801f 0x2744a880d6801f 0x4600385dd00f2))) (q (q (w 0x1c844db80bb1899 0x38422380070026 0x1f4a00ac0ed0136 0x7400385dd159a) (w 0x6e03785c90f9e 0x313407080bb136d 0x22404380ed0136 0x3c0718013020a)) (q (w 0x1f3200fc0070bba 0xa0400380e30516 0x1fc2010c00f0036 0xc07180210032) (w 0xe007801b000e 0x177407c8015010d 0x38c007835f0022 0x460018007003a)))) (q (q (q (w 0x44088801f0ec1 0x74221801d0006 0xf1c03740038f8e 0x3cc3ea40038006) (w 0xc00380130f6a 0x5600187b28023 0x1f743f4803900d9 0x7400a83250026)) (q (w 0x7ec0c24019800e 0x1d8c3eb803902fa 0x4c3ed87d5064e 0x2c400c800101c6) (w 0x1c00e801501aa 0x1f1c01c87d28003 0x42e48007002a 0x110c18b80988003))) (q (q (w 0x7400180130002 0xa0c22d80108003 0x1e400e80150002 0x7ec4294001800e) (w 0x26043eb831102fa 0xc9407183270ec6 0x2a401380130066 0x42128025048e)) (q (w 0x175c07a80d50162 0x172400a8007003a 0x1c01280330fa6 0x42128015003a) (w 0x192c08f800c8007 0x6e45c9820f0cb6 0x189c4b2810f02e6 0x91c04781c10006))))) (q (q (q (q (w 0x3d40698325004a 0x175c17380e103ca 0x2c400780e300f2 0x1c00e801501aa) (w 0x1d22001c001084a 0x2f406987d7005e 0x3d400180fb0012 0x1e406a80b10bae)) (q (w 0x1c01280330fa6 0x4c2128015003a 0x1f4c2e48001007e 0x421280250066) (w 0x6003801d002a 0xc00086270219 0xb9c070825d0062 0x3c07180790bae))) (q (q (w 0x7400a80d50162 0x17043ef4001800e 0x1e00087ca8007 0x22006c00114b9) (w 0x14a007c05900ee 0x34400480770126 0x1ff421482b48013 0x10400640118002)) (q (w 0x1f4c05080030027 0x442e3800d0022 0x25c0044003801a 0x8e2008c0af0196) (w 0x342128003024e 0x1402587b2802b 0xc00a800d05a6 0x10c2268726802b)))) (q (q (q (w 0x12a00cc327175a 0x1f4c00b87b30bae 0x643e7800d000a 0xc2128127002a) (w 0x171c0034015801a 0x1f4a00ac015002f 0xce460740138026 0x144127891910ba)) (q (w 0x6542558303012e 0x6e03880028033 0x7600682d30095 0x13c03d86310031) (w 0x65425587cd0e8e 0x25402380e70016 0x403c8005011e 0x215c18180808017))) (q (q (w 0x2c405f833501ce 0x2c03b800f083a 0x12ac30b80c50f42 0x1f4c3e78001032a) (w 0x54006801b003a 0x5c3d98003000a 0x2bca007c00d0796 0x9ec006800f004a)) (q (w 0x18c360400f801e 0x34255819514be 0x18200ac33f001e 0x225c0f586fb0d56) (w 0x543d940198a3e 0x95c0ac40158036 0x194c37f80190c9e 0x29c28f88970ec2))))))))) (q (q (q (q (w 0x1ae419a8c4d01a6 0x1745f782e705d6 0x1d1c03c85d70022 0x12ac003832f0f42) (w 0x1c43e9802d00ea 0x340078003002a 0x40419a88aa8033 0x2c3e680770ada)) (q (w 0x643d982810f42 0x4443e9802d00ea 0x12ac212801500e2 0xc002800f001a) (w 0x4840064003802e 0xf1200ac0030017 0x1aa001c0150006 0x3741bc803704d6))) (q (q (w 0x42c0f2846b0722 0xc6c0998065008a 0x1c343a381530362 0x2406880b30f96) (w 0x1f4c03f861b005a 0x109460086b9160e 0x39416980250956 0x143e6800100e2)) (q (w 0x4402e80228013 0x1fc30d80a30f42 0x4c00480010fa6 0xc0078581001a) (w 0x28c07889008013 0x143e9807f0c36 0x3c2c080090026 0xe00b80010006)))) (q (w 0x400180c10016 0x2b406d87f48007 0x1fbc2e38003001a 0x1a000c0010006) (w 0x71400040038b82 0xf1400540018006 0x2 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h44 h58 h59 h63 h64 h92 h100 h108
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2692074 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4150,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z982,Z2052,(R Z3205 u122 122)⟩,⟨Z396,Z1200,Z2354,Z3613⟩,⟨Z555,Z1496,Z2613,Z3895⟩,⟨Z786,(R Z1658 u92 92),Z2859,Z4026⟩⟩,⟨⟨Z87,(R Z1041 u92 92),Z2161,Z3306⟩,⟨Z460,Z1225,Z2382,Z3670⟩,⟨(R (R Z591 u28 28) u44 44),Z1538,Z2649,Z3919⟩,⟨Z808,(R (R Z1812 u97 97) u100 100),Z2908,(R (R Z4053 u36 36) u100 100)⟩⟩,⟨⟨Z158,(R u85 Z1107 85),(R u108 Z2253 108),Z3341⟩,⟨Z498,(R (R Z1309 u25 25) u28 28),Z2417,Z3763⟩,⟨Z702,(R u63 Z1562 63),Z2686,Z3944⟩,⟨Z883,(R u101 Z1936 101),(R u58 (R u57 Z2948 57) 58),Z4076⟩⟩,⟨⟨(R Z296 u69 69),(R u85 Z1158 85),(R u101 Z2311 101),Z3521⟩,⟨Z520,Z1384,(R u108 Z2474 108),Z3858⟩,⟨Z758,Z1608,Z2798,(R (R Z3969 u36 36) u100 100)⟩,⟨(R Z932 u81 81),(R u101 Z1996 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4163,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z996,(R u121 Z2093 121),(R Z3210 u122 122)⟩,⟨Z403,Z1213,Z2362,Z3617⟩,⟨Z560,Z1511,Z2627,Z3902⟩,⟨Z790,Z1758,Z2878,Z4032⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1062 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3310⟩,⟨Z471,Z1231,Z2387,Z3716⟩,⟨(R u108 Z609 108),Z1542,Z2656,Z3925⟩,⟨Z813,(R u37 Z1873 37),(R u121 Z2935 121),Z4057⟩⟩,⟨⟨Z178,(R u85 Z1111 85),(R u108 Z2261 108),Z3436⟩,⟨Z502,(R (R Z1336 u92 92) u122 122),(R Z2431 u127 127),Z3789⟩,⟨Z719,(R u63 Z1572 63),(R Z2696 u100 100),Z3950⟩,⟨Z898,(R u101 Z1940 101),(R u58 (R u57 Z2952 57) 58),(R (R Z4105 u36 36) u100 100)⟩⟩,⟨⟨Z334,(R u85 Z1168 85),Z2325,Z3545⟩,⟨Z532,(R Z1390 u92 92),(R u121 Z2516 121),Z3863⟩,⟨Z772,(R (R Z1632 u28 28) u64 64),(R Z2804 u117 117),Z3973⟩,⟨Z945,(R u101 Z2000 101),(R u121 Z3138 121),Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1014 u28 28),(R u121 Z2106 121),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z437 65),Z1217,Z2369,Z3645⟩,⟨Z565,Z1525,Z2641,Z3908⟩,⟨Z794,Z1765,(R Z2884 u64 64),Z4039⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1078 21),(R (R Z2196 u41 41) u59 59),Z3321⟩,⟨Z475,(R u121 Z1271 121),Z2391,Z3724⟩,⟨Z647,Z1546,Z2665,Z3931⟩,⟨Z818,(R u101 Z1895 101),(R u121 Z2939 121),Z4063⟩⟩,⟨⟨(R Z189 u100 100),(R u21 Z1130 21),(R u108 (R Z2270 u100 100) 108),Z3505⟩,⟨Z507,(R (R Z1340 u92 92) u122 122),(R (R Z2456 u44 44) u64 64),Z3821⟩,⟨Z723,Z1585,(R Z2778 u53 53),Z3954⟩,⟨Z923,(R u37 Z1959 37),(R u58 (R u57 Z2956 57) 58),(R (R Z4111 u36 36) u100 100)⟩⟩,⟨⟨Z346,Z1180,Z2333,Z3569⟩,⟨Z543,(R u85 Z1475 85),Z2586,Z3874⟩,⟨Z776,Z1642,(R u63 Z2815 63),Z3979⟩,⟨Z968,Z2025,(R (R Z3182 u61 61) u64 64),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1037 u92 92),(R (R Z2139 u41 41) u44 44),Z3302⟩,⟨(R u65 Z449 65),Z1221,Z2373,Z3663⟩,⟨Z576,Z1532,Z2645,Z3914⟩,⟨Z804,Z1808,Z2897,Z4043⟩⟩,⟨⟨Z141,(R u21 Z1085 21),(R u108 Z2205 108),Z3328⟩,⟨Z491,(R Z1282 u81 81),(R u63 Z2399 63),Z3758⟩,⟨(R Z668 u69 69),(R u63 Z1557 63),Z2678,Z3937⟩,⟨Z823,(R u37 Z1908 37),(R u121 Z2943 121),Z4070⟩⟩,⟨⟨Z288,(R u21 Z1142 21),(R u108 (R Z2275 u100 100) 108),Z3512⟩,⟨Z516,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u108 Z2462 108),Z3826⟩,⟨Z749,(R Z1601 u127 127),Z2793,Z3963⟩,⟨Z927,(R u101 Z1985 101),(R u121 Z3039 121),Z4116⟩⟩,⟨⟨Z384,Z1193,Z2343,Z3577⟩,⟨Z548,(R u85 Z1487 85),(R Z2592 u122 122),Z3882⟩,⟨Z781,(R Z1654 u92 92),Z2842,(R (R Z4022 u36 36) u100 100)⟩,⟨Z972,Z2045,Z3198,Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4151,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z983 u81 81),Z2057,(R Z3206 u122 122)⟩,⟨Z400,Z1201,Z2358,Z3614⟩,⟨Z556,Z1500,(R (R Z2615 u49 49) u59 59),Z3896⟩,⟨Z787,Z1712,Z2862,Z4027⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1044 21),(R Z2168 u122 122),Z3307⟩,⟨Z462,Z1226,Z2383,Z3689⟩,⟨(R u108 Z598 108),Z1539,Z2651,Z3922⟩,⟨Z809,(R (R Z1813 u97 97) u100 100),Z2909,Z4054⟩⟩,⟨⟨Z172,(R u85 Z1108 85),(R u108 Z2255 108),Z3432⟩,⟨Z499,Z1319,Z2421,Z3764⟩,⟨Z710,(R u63 Z1563 63),Z2688,Z3945⟩,⟨Z894,(R u101 Z1937 101),(R u58 (R u57 Z2949 57) 58),Z4077⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1159 85),(R u101 Z2317 101),Z3522⟩,⟨Z521,Z1385,(R u108 Z2479 108),Z3860⟩,⟨Z761,(R (R Z1628 u28 28) u64 64),Z2799,Z3970⟩,⟨(R Z934 u81 81),(R u101 Z1997 101),(R u108 Z3095 108),Z4124⟩⟩⟩,⟨⟨⟨⟨Z35,Z4165,Z35,Z35⟩,(R Z1010 u28 28),(R u121 Z2096 121),(R u63 Z3231 63)⟩,⟨Z404,Z1214,Z2365,Z3618⟩,⟨Z561,Z1512,Z2630,Z3903⟩,⟨Z791,(R (R Z1759 u97 97) u100 100),(R Z2880 u64 64),Z4034⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1066 85),(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3311 u127 127)⟩,⟨Z472,Z1232,(R u63 Z2388 63),Z3719⟩,⟨(R Z612 u92 92),Z1543,Z2658,(R (R Z3928 u36 36) u100 100)⟩,⟨Z814,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2936 121),Z4058⟩⟩,⟨⟨Z179,(R u85 Z1112 85),(R u108 Z2262 108),Z3437⟩,⟨Z503,(R (R Z1337 u92 92) u122 122),(R Z2433 u127 127),Z3792⟩,⟨Z720,Z1580,(R Z2697 u100 100),Z3951⟩,⟨Z920,(R u101 Z1941 101),(R u58 (R u57 Z2953 57) 58),(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨Z335,(R u85 Z1169 85),Z2329,Z3563⟩,⟨Z539,(R Z1391 u92 92),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3864⟩,⟨Z773,Z1634,Z2806,Z3974⟩,⟨(R Z957 u17 17),Z2009,(R u121 Z3150 121),Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1015 u28 28),(R u121 Z2109 121),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u65 Z441 65),Z1218,Z2370,Z3649⟩,⟨Z566,Z1527,Z2642,Z3909⟩,⟨Z795,Z1782,Z2887,Z4040⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1080 21),(R u108 Z2198 108),Z3322⟩,⟨Z486,(R u121 Z1274 121),(R u63 Z2392 63),Z3737⟩,⟨Z648,Z1550,Z2674,Z3932⟩,⟨Z819,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2940 121),(R (R Z4067 u36 36) u100 100)⟩⟩,⟨⟨(R Z191 u100 100),(R u21 Z1131 21),(R u108 (R Z2271 u100 100) 108),Z3506⟩,⟨Z512,Z1341,(R (R Z2458 u44 44) u64 64),Z3823⟩,⟨Z724,Z1587,Z2790,Z3957⟩,⟨Z924,(R u37 Z1960 37),(R u121 Z3027 121),(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨(R Z349 u69 69),Z1182,Z2340,Z3570⟩,⟨Z544,(R u85 Z1481 85),(R Z2588 u122 122),Z3875⟩,⟨Z777,Z1646,(R Z2829 u53 53),Z4017⟩,⟨Z969,Z2031,Z3186,Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1038,(R u108 Z2154 108),Z3303⟩,⟨(R u65 Z450 65),Z1222,Z2374,Z3665⟩,⟨(R (R Z588 u28 28) u44 44),Z1533,Z2646,Z3915⟩,⟨Z805,Z1809,Z2900,Z4046⟩⟩,⟨⟨Z149,(R u85 Z1103 85),Z2222,Z3333⟩,⟨Z492,Z1288,(R u63 Z2401 63),Z3760⟩,⟨(R Z669 u69 69),Z1558,Z2680,Z3938⟩,⟨Z825,(R u101 Z1932 101),(R u121 Z2944 121),Z4071⟩⟩,⟨⟨Z289,(R u21 Z1144 21),Z2276,Z3514⟩,⟨Z517,(R (R Z1366 u28 28) u59 59),(R u108 Z2467 108),Z3829⟩,⟨Z751,(R Z1603 u127 127),Z2794,Z3964⟩,⟨Z928,(R u101 Z1986 101),(R u121 Z3040 121),Z4117⟩⟩,⟨⟨Z387,Z1196,Z2344,Z3578⟩,⟨Z550,(R u85 Z1488 85),(R Z2593 u122 122),Z3883⟩,⟨Z783,(R Z1655 u92 92),Z2851,Z4023⟩,⟨Z979,Z2046,Z3199,Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4152,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z985 u81 81),(R Z2058 u100 100),(R Z3207 u122 122)⟩,⟨Z401,Z1202,Z2359,Z3615⟩,⟨Z557,Z1501,(R (R Z2616 u49 49) u59 59),Z3897⟩,⟨Z788,Z1755,Z2865,Z4030⟩⟩,⟨⟨(R u1 Z103 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2170,Z3308⟩,⟨Z463,Z1228,(R u63 Z2385 63),Z3690⟩,⟨(R u108 Z600 108),Z1540,Z2652,Z3923⟩,⟨Z811,(R (R Z1814 u97 97) u100 100),Z2910,Z4055⟩⟩,⟨⟨Z173,(R u85 Z1109 85),(R u108 Z2256 108),Z3433⟩,⟨Z500,Z1322,Z2426,Z3784⟩,⟨Z717,(R u63 Z1569 63),Z2691,Z3946⟩,⟨Z896,(R u101 Z1938 101),(R u58 (R u57 Z2950 57) 58),(R (R Z4103 u36 36) u100 100)⟩⟩,⟨⟨Z331,(R u85 Z1166 85),(R u101 Z2320 101),Z3524⟩,⟨Z522,(R Z1388 u92 92),(R u108 Z2480 108),Z3861⟩,⟨Z762,(R (R Z1629 u28 28) u64 64),(R Z2802 u117 117),Z3971⟩,⟨Z936,(R u101 Z1998 101),(R (R Z3100 u92 92) u122 122),Z4125⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1011 u28 28),(R u121 Z2100 121),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z405,Z1215,Z2367,Z3619⟩,⟨Z563,Z1514,Z2636,(R (R Z3906 u36 36) u100 100)⟩,⟨Z792,(R (R Z1760 u97 97) u100 100),(R Z2881 u64 64),Z4035⟩⟩,⟨⟨(R u65 Z126 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z3314 u127 127)⟩,⟨Z473,(R u121 Z1265 121),Z2389,Z3721⟩,⟨Z618,Z1544,Z2660,Z3929⟩,⟨Z815,(R u101 Z1889 101),(R u121 Z2937 121),Z4061⟩⟩,⟨⟨Z181,Z1128,(R u108 Z2265 108),Z3439⟩,⟨Z504,(R (R Z1338 u92 92) u122 122),Z2435,Z3816⟩,⟨Z721,Z1582,(R Z2699 u100 100),Z3952⟩,⟨Z921,Z1957,(R u58 (R u57 Z2954 57) 58),(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨Z336,(R u85 Z1170 85),Z2330,Z3564⟩,⟨Z541,(R Z1392 u92 92),Z2541,Z3866⟩,⟨Z774,Z1636,(R u63 Z2811 63),Z3977⟩,⟨(R Z962 u17 17),Z2011,(R (R Z3155 u117 117) u127 127),Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1031,(R Z2112 u97 97),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R u65 Z443 65),Z1219,Z2371,Z3651⟩,⟨Z567,Z1529,Z2643,Z3910⟩,⟨Z796,Z1785,Z2893,Z4041⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1081 21),(R u108 Z2200 108),Z3325⟩,⟨Z488,(R u121 Z1277 121),(R u63 Z2394 63),Z3746⟩,⟨Z651,Z1553,Z2675,Z3933⟩,⟨Z820,Z1905,(R u121 Z2941 121),Z4068⟩⟩,⟨⟨Z284,(R u21 Z1133 21),(R u108 (R Z2273 u100 100) 108),Z3509⟩,⟨Z513,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z2460 u44 44) u64 64),Z3824⟩,⟨Z731,Z1591,Z2791,Z3958⟩,⟨Z925,(R u37 Z1961 37),(R u121 Z3028 121),Z4114⟩⟩,⟨⟨(R Z352 u69 69),Z1187,Z2341,Z3572⟩,⟨Z546,(R u85 Z1482 85),(R Z2589 u122 122),Z3880⟩,⟨Z778,Z1648,Z2838,Z4018⟩,⟨Z970,(R Z2033 u36 36),Z3188,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1039 u92 92),(R u108 Z2156 108),Z3304⟩,⟨Z455,Z1223,Z2375,Z3666⟩,⟨(R (R Z589 u28 28) u44 44),Z1536,Z2647,Z3916⟩,⟨Z806,Z1810,Z2906,Z4047⟩⟩,⟨⟨Z152,(R u85 Z1104 85),(R u108 Z2250 108),Z3337⟩,⟨Z495,Z1305,Z2412,Z3761⟩,⟨(R Z670 u69 69),Z1559,Z2682,Z3940⟩,⟨Z826,(R u101 Z1934 101),(R (R u121 Z2945 121) u122 122),Z4072⟩⟩,⟨⟨Z290,(R u85 Z1156 85),(R (R Z2299 u41 41) u61 61),Z3515⟩,⟨Z518,Z1378,(R u108 Z2472 108),Z3830⟩,⟨Z753,(R Z1605 u127 127),Z2796,Z3965⟩,⟨Z929,(R u101 Z1987 101),(R u121 Z3041 121),Z4120⟩⟩,⟨⟨Z389,Z1197,Z2345,Z3579⟩,⟨Z551,(R u85 Z1490 85),Z2594,Z3885⟩,⟨Z784,Z1656,(R (R Z2856 u117 117) u127 127),Z4024⟩,⟨Z980,Z2047,Z3200,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4162,(R u65 Z25 65),(R u65 Z25 65)⟩,Z989,(R Z2060 u100 100),(R Z3209 u122 122)⟩,⟨Z402,Z1205,Z2361,Z3616⟩,⟨Z558,Z1503,(R (R Z2618 u49 49) u59 59),Z3900⟩,⟨Z789,Z1757,Z2869,Z4031⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1060 85),Z2188,Z3309⟩,⟨Z470,Z1230,Z2386,Z3708⟩,⟨(R u108 Z604 108),Z1541,Z2654,Z3924⟩,⟨Z812,(R (R Z1815 u97 97) u100 100),Z2911,Z4056⟩⟩,⟨⟨Z175,(R u85 Z1110 85),(R u108 Z2259 108),Z3434⟩,⟨Z501,Z1331,(R Z2429 u127 127),Z3787⟩,⟨Z718,(R u63 Z1571 63),(R Z2694 u100 100),(R (R Z3949 u36 36) u100 100)⟩,⟨Z897,(R u101 Z1939 101),(R u58 (R u57 Z2951 57) 58),(R (R Z4104 u36 36) u100 100)⟩⟩,⟨⟨Z333,(R u85 Z1167 85),(R u101 Z2322 101),Z3525⟩,⟨Z531,(R Z1389 u92 92),Z2485,Z3862⟩,⟨Z771,(R (R Z1631 u28 28) u64 64),(R Z2803 u117 117),Z3972⟩,⟨Z944,(R u101 Z1999 101),(R u121 Z3137 121),Z4126⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1013 u28 28),(R u121 Z2102 121),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z434 65),Z1216,Z2368,Z3620⟩,⟨Z564,Z1516,Z2639,Z3907⟩,⟨Z793,(R (R Z1761 u97 97) u100 100),(R Z2883 u64 64),(R (R Z4038 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z127 65),Z1076,(R (R Z2195 u44 44) u59 59),(R Z3315 u127 127)⟩,⟨Z474,(R u121 Z1268 121),(R u63 Z2390 63),Z3722⟩,⟨Z645,Z1545,Z2662,Z3930⟩,⟨Z817,(R u101 Z1891 101),(R u121 Z2938 121),Z4062⟩⟩,⟨⟨Z184,Z1129,(R u108 Z2268 108),Z3467⟩,⟨Z505,(R Z1339 u122 122),Z2437,Z3817⟩,⟨Z722,Z1584,Z2753,Z3953⟩,⟨Z922,Z1958,(R u58 (R u57 Z2955 57) 58),(R (R Z4110 u36 36) u100 100)⟩⟩,⟨⟨Z343,(R u85 Z1171 85),Z2332,Z3568⟩,⟨Z542,Z1393,Z2580,Z3868⟩,⟨Z775,Z1641,(R u63 Z2814 63),Z3978⟩,⟨Z967,Z2019,Z3158,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1036 u92 92),Z2117,Z3301⟩,⟨(R u65 Z447 65),Z1220,Z2372,Z3661⟩,⟨Z570,Z1530,Z2644,Z3911⟩,⟨Z797,(R (R Z1788 u33 33) u36 36),Z2896,Z4042⟩⟩,⟨⟨Z139,(R u21 Z1083 21),(R u108 Z2201 108),Z3327⟩,⟨Z489,(R u121 Z1280 121),Z2395,Z3756⟩,⟨Z656,Z1554,Z2677,Z3936⟩,⟨Z822,(R u37 Z1907 37),(R u121 Z2942 121),Z4069⟩⟩,⟨⟨Z287,(R u21 Z1141 21),(R u108 (R Z2274 u100 100) 108),Z3510⟩,⟨Z515,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z2461 u44 44) u64 64),Z3825⟩,⟨Z747,Z1596,Z2792,Z3959⟩,⟨Z926,(R u37 Z1970 37),(R u121 Z3029 121),Z4115⟩⟩,⟨⟨Z371,Z1191,Z2342,Z3575⟩,⟨Z547,(R u85 Z1484 85),(R Z2591 u122 122),Z3881⟩,⟨Z780,(R Z1653 u92 92),Z2839,Z4019⟩,⟨Z971,(R Z2034 u36 36),Z3193,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1040 u92 92),(R u108 Z2158 108),Z3305⟩,⟨Z459,Z1224,Z2379,Z3668⟩,⟨(R (R Z590 u28 28) u44 44),Z1537,Z2648,Z3918⟩,⟨Z807,Z1811,Z2907,Z4050⟩⟩,⟨⟨Z155,(R u85 Z1106 85),(R u108 Z2252 108),Z3339⟩,⟨Z497,(R u58 Z1307 58),Z2413,Z3762⟩,⟨Z671,(R u63 Z1560 63),Z2684,Z3943⟩,⟨Z829,(R u101 Z1935 101),(R u58 (R u57 Z2947 57) 58),Z4075⟩⟩,⟨⟨Z292,(R u85 Z1157 85),(R u101 Z2310 101),Z3517⟩,⟨Z519,Z1381,(R u108 Z2473 108),Z3854⟩,⟨Z756,Z1606,Z2797,Z3966⟩,⟨(R Z930 u81 81),(R u101 Z1995 101),Z3052,Z4121⟩⟩,⟨⟨Z391,Z1199,Z2348,Z3602⟩,⟨Z554,(R u85 Z1493 85),Z2601,Z3886⟩,⟨Z785,(R Z1657 u92 92),(R (R Z2858 u117 117) u127 127),Z4025⟩,⟨Z981,Z2051,Z3204,Z4146⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
