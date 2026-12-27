import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227925) (lf 57349) (lf 57349)) (lf 96218610196615) (lf 47834058006599) (lf 436900847076114464)) (node (node (lf 11342585993) (lf 3293533) (lf 11342585993) (lf 11342585993)) (lf 4228243495) (lf 15906513101) (lf 13282128667113555558440)) (node (node (lf 10537312389) (lf 125356405981236) (lf 10537312389) (lf 10537312389)) (lf 9002857885867424759972) (lf 14430134419) (lf 1007699)) (node (lf 4228128795) (lf 1564735) (lf 68725718605853) (lf 2072701))) (node (node (node (lf 11074084997) (lf 3211559) (lf 11074084997) (lf 11074084997)) (lf 97318121824421) (lf 118211393151111) (lf 15504023779)) (node (node (lf 113811198697607) (lf 3342703) (lf 113811198697607) (lf 113811198697607)) (lf 8781505959783715618958) (lf 7449862223) (lf 1639370194458083372)) (node (node (lf 117657878806662) (lf 123158187999296) (lf 117657878806662) (lf 117657878806662)) (lf 3959840795) (lf 9003002018649834406036) (lf 2056403)) (node (lf 4362346525) (lf 35738356162593) (lf 123709890977949) (lf 9445872513900345000124))) (node (node (node (lf 2617434119) (lf 3178813) (lf 2617434119) (lf 2617434119)) (lf 483373) (lf 468418346611146760) (lf 9003074085041039229092)) (node (node (lf 7674566190327676371080) (lf 126453501706256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766697) (lf 53331750395977) (lf 1648386740299874350)) (node (node (lf 972878685320413320) (lf 138552693194836) (lf 972878685320413320) (lf 972878685320413320)) (lf 35738221977629) (lf 9076798001593970114710) (lf 16980549861)) (node (lf 12953329809) (lf 141300197695665) (lf 9298154428528259072156) (lf 9445881518900173848766))) (node (node (node (lf 22541129293829) (lf 3293511) (lf 22541129293829) (lf 22541129293829)) (lf 11879686309) (lf 181425459019852) (lf 9076870068535266394278)) (node (node (lf 1220629) (lf 1376296) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 123709085556881) (lf 15638077617)) (node (node (lf 51129505521685) (lf 139654889193596) (lf 51129505521685) (lf 51129505521685)) (lf 139100906021045) (lf 6376087635) (lf 139654554501334)) (node (lf 125905692598437) (lf 11953868503918762827780) (lf 8523604055) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 3227927) (lf 1106053) (lf 1106053)) (lf 95668787273862) (lf 56629748359175) (lf 53332488618016)) (node (node (lf 9887797121271134789636) (lf 3228003) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7449468943) (lf 15906611405) (lf 15638257865)) (node (node (lf 14295408773) (lf 1572928) (lf 14295408773) (lf 14295408773)) (lf 9002857885867424645268) (lf 51132995624981) (lf 679987)) (node (lf 6375612439) (lf 69823350956079) (lf 68725987057741) (lf 68727329366109))) (node (node (node (lf 13221601413) (lf 3162411) (lf 13221601413) (lf 13221601413)) (lf 97318121824393) (lf 963883583378350214) (lf 59930162520101)) (node (node (lf 9346855575561) (lf 3277179) (lf 9346855575561) (lf 9346855575561)) (lf 35737416622097) (lf 14966989007) (lf 15906676909)) (node (node (lf 14563860617) (lf 139650862661696) (lf 14563860617) (lf 14563860617)) (lf 12685107355) (lf 1761367) (lf 1728691)) (node (lf 6510092321) (lf 35738289143840) (lf 123709890928845) (lf 2089087))) (node (node (node (lf 11208302727) (lf 3326269) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 119311039013063) (lf 9003074085041038983332)) (node (node (lf 7674638256168252833928) (lf 98966515908636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879686289) (lf 12396576851988690042896) (lf 17114718415)) (node (node (lf 6107389979) (lf 126458199326806) (lf 6107389979) (lf 6107389979)) (lf 68723839311901) (lf 123709622509769) (lf 16443547829)) (node (lf 1351717) (lf 9445602264933595545760) (lf 6510338139) (lf 141304359002305))) (node (node (node (lf 9740205138888510980100) (lf 3244363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12684992677) (lf 14631420108) (lf 9076870067985174806694)) (node (node (lf 29139004465157) (lf 117659019165736) (lf 29139004465157) (lf 29139004465157)) (lf 29140480991253) (lf 15101206673) (lf 1071986469257216176)) (node (lf 2213753419977885646860) (lf 139101174472885) (lf 14967087323) (lf 8389615675)) (node (lf 99517413499013) (lf 125907840344261) (lf 123710025162959) (lf 3350935)))) (node (node (node (node (lf 1409359877) (lf 3244321) (lf 1409359877) (lf 1409359877)) (lf 26940786663461) (lf 12027736546106405347334) (lf 8302034753247350751392)) (node (node (lf 95118293082253) (lf 3178861) (lf 95118293082253) (lf 95118293082253)) (lf 11879702671) (lf 1695823) (lf 15638241449)) (node (node (lf 117110136283269) (lf 1835104) (lf 117110136283269) (lf 117110136283269)) (lf 12953526441) (lf 522468140014780436) (lf 2007267)) (node (lf 4228079639) (lf 11732696719620923932718) (lf 51132995575837) (lf 563017031415988284))) (node (node (node (lf 7231862348606289805445) (lf 3309867) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104447385737) (lf 44535120453701) (lf 4280131071041755430980)) (node (node (lf 26940249612297) (lf 92368640737296) (lf 26940249612297) (lf 26940249612297)) (lf 35737416572945) (lf 16040714439) (lf 139104127590605)) (node (node (lf 14564139157) (lf 125357748158536) (lf 14564139157) (lf 14564139157)) (lf 1548349) (lf 531472590289027094) (lf 958549)) (node (lf 53330676293649) (lf 106115691421881) (lf 123709890863261) (lf 572024230268092478))) (node (node (node (lf 13355835527) (lf 3178821) (lf 13355835527) (lf 13355835527)) (lf 3288703013) (lf 7969930299079227113608) (lf 56631493189671)) (node (node (lf 3422724115) (lf 116558702215196) (lf 3422724115) (lf 3422724115)) (lf 12953460881) (lf 114912858284177) (lf 140203773452463)) (node (node (lf 120409073885339) (lf 126458870415456) (lf 120409073885339) (lf 120409073885339)) (lf 68723570745373) (lf 15101272277) (lf 974951)) (node (lf 55528894308389) (lf 1613893) (lf 69825498701903) (lf 17249050849))) (node (node (node (lf 11342520455) (lf 3178833) (lf 11342520455) (lf 11342520455)) (lf 15906349229) (lf 7315529805) (lf 57731273498665)) (node (node (lf 10182836931262867980292) (lf 138549740404776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 522450545680990228) (lf 6107603027) (lf 1007733)) (node (lf 121508719763613) (lf 103915996946589) (lf 14967070875) (lf 13946306041455445753914)) (node (lf 1026915284316102788) (lf 125907571875973) (lf 140202699579599) (lf 3293449)))) (node (node (node (node (lf 4630683653) (lf 3260709) (lf 4630683653) (lf 4630683653)) (lf 468400752277372964) (lf 127008023060679) (lf 9445746396616225063072)) (node (node (lf 918828892453707908) (lf 3211631) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452263) (lf 5436465167) (lf 1941613)) (node (node (lf 5838659591) (lf 2080894) (lf 5838659591) (lf 5838659591)) (lf 4094124059) (lf 121510599237781) (lf 2023651)) (node (lf 423355958903881742) (lf 139650796044462) (lf 105181121531399715726917660) (lf 139105067180221))) (node (node (node (lf 2617319431) (lf 3326257) (lf 2617319431) (lf 2617319431)) (lf 8560118005452542083208) (lf 44535120437257) (lf 130307766132901)) (node (node (lf 2951695242168969052172) (lf 109960827043856) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 11879702697) (lf 8781650092566125265038) (lf 69826438291535)) (node (node (lf 972865490509791368) (lf 117661971955796) (lf 972865490509791368) (lf 972865490509791368)) (lf 33539064504349) (lf 8191327264458147414166) (lf 8389566517)) (node (lf 15100813469) (lf 106115557171377) (lf 139103053717661) (lf 9445881521099734106334))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3020201997) (lf 8560262142083443753096) (lf 4353900032388126785574)) (node (node (lf 10403094675) (lf 126454307012636) (lf 10403094675) (lf 10403094675)) (lf 3959840787) (lf 123709085556937) (lf 16040960209)) (node (node (lf 1286173) (lf 138553766936676) (lf 1286173) (lf 1286173)) (lf 106115557187765) (lf 1794139) (lf 7986798679)) (node (lf 10773348923201055662084) (lf 46734143692805) (lf 6376087639) (lf 3162371))) (node (node (node (lf 92918464454789) (lf 3178845) (lf 92918464454789) (lf 92918464454789)) (lf 3288719399) (lf 7315628109) (lf 7047258185)) (node (node (lf 14295408787) (lf 109963242962996) (lf 14295408787) (lf 14295408787)) (lf 103915996995749) (lf 14430150867) (lf 1007735)) (node (lf 8117414157133615939732) (lf 7084401006900703232156) (lf 68725987057755) (lf 17114816731)) (node (lf 56628003282983) (lf 954875284611965060) (lf 1843297) (lf 3244303))))) (node (node (node (node (node (lf 155653) (lf 3277077) (lf 155653) (lf 155653)) (lf 127005338443943) (lf 56630151028807) (lf 53332622934048)) (node (node (lf 13490069641) (lf 3342685) (lf 13490069641) (lf 13490069641)) (lf 3154436111) (lf 14832738501) (lf 15638257893)) (node (node (lf 12147990677) (lf 126455917625396) (lf 12147990677) (lf 12147990677)) (lf 9002857885867424759956) (lf 14698569875) (lf 1007667)) (node (lf 6375612443) (lf 4362592315) (lf 53332555767885) (lf 68727732019293))) (node (node (node (lf 13221568645) (lf 3227943) (lf 13221568645) (lf 13221568645)) (lf 92919941079177) (lf 127007486173319) (lf 15436906723)) (node (node (lf 113261375783055) (lf 3252619) (lf 113261375783055) (lf 113261375783055)) (lf 1450033) (lf 7449731087) (lf 1639378441399271468)) (node (node (lf 10805764245) (lf 125357211287616) (lf 10805764245) (lf 10805764245)) (lf 8254873627) (lf 9002984002601856041108) (lf 2056371)) (node (lf 6509830173) (lf 35738221944865) (lf 139103053766869) (lf 9445872513899808129212))) (node (node (node (lf 4764917767) (lf 3195197) (lf 4764917767) (lf 4764917767)) (lf 483375) (lf 114912455614661) (lf 8707908163813707907236)) (node (node (lf 7674638247921714299016) (lf 138548129792016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686313) (lf 53331750395921) (lf 17114718439)) (node (node (lf 1946378259) (lf 139652204838996) (lf 1946378259) (lf 1946378259)) (lf 68723839311925) (lf 123709622509781) (lf 16980549845)) (node (lf 15100813457) (lf 141300197695649) (lf 1826911) (lf 9408965512754617893054))) (node (node (node (lf 40134925950981) (lf 3342663) (lf 40134925950981) (lf 40134925950981)) (lf 12685025453) (lf 1695949) (lf 8781695141208057757862)) (node (node (lf 29139004465171) (lf 105564391079976) (lf 29139004465171) (lf 29139004465171)) (lf 1482805) (lf 14027432081) (lf 17248690353)) (node (lf 51131384602653) (lf 139100906021021) (lf 8255168603) (lf 2056315)) (node (lf 99517145063557) (lf 11953940561512800755716) (lf 8523604047) (lf 3260675)))) (node (node (node (node (lf 1204357) (lf 3244315) (lf 1204357) (lf 1204357)) (lf 126455515512999) (lf 56630687948871) (lf 123709890896033)) (node (node (lf 86321394720901) (lf 3309923) (lf 86321394720901) (lf 86321394720901)) (lf 4058562945784431820814) (lf 14832738445) (lf 15638257833)) (node (node (lf 14295670933) (lf 1638472) (lf 14295670933) (lf 14295670933)) (lf 106115288703145) (lf 46734814781461) (lf 4501537042519412064306)) (node (lf 6375612431) (lf 8523358271) (lf 53332555702301) (lf 68726792364093))) (node (node (node (lf 11074183301) (lf 3195179) (lf 11074183301) (lf 11074183301)) (lf 101716705222821) (lf 1035941177416278150) (lf 55531981545509)) (node (node (lf 26939175854089) (lf 3309947) (lf 26939175854089) (lf 26939175854089)) (lf 35737416605737) (lf 16040730831) (lf 16980484301)) (node (node (lf 14564139159) (lf 116561655005256) (lf 14564139159) (lf 14564139159)) (lf 16845873339) (lf 531476438915366982) (lf 9224480056518695862450)) (node (lf 35736342732817) (lf 292768064666468384) (lf 139103322218709) (lf 572024230805094494))) (node (node (node (lf 13355786375) (lf 3244351) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 119311039013061) (lf 1892455)) (node (node (lf 1204243) (lf 1277980) (lf 1204243) (lf 1204243)) (lf 106114751733905) (lf 12396644407632502292496) (lf 17114718383)) (node (node (lf 10404369013426366930962) (lf 138552827412566) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 33538661785629) (lf 15101272279) (lf 16443416757)) (node (lf 29140078370853) (lf 9445602264933595480224) (lf 53332690001999) (lf 17249067233))) (node (node (node (lf 9740205152082650513412) (lf 3260747) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 11611185293) (lf 1679437) (lf 1908841)) (node (node (lf 46731190509573) (lf 123156577386536) (lf 46731190509573) (lf 46731190509573)) (lf 33538661720085) (lf 8265082710607389065360) (lf 1153052362329948336)) (node (lf 3394471143134332141580) (lf 106115557073053) (lf 16846135515) (lf 8523833435)) (node (lf 125906229502117) (lf 112713432342661) (lf 140202833862871) (lf 3178761)))) (node (node (node (node (lf 4630585349) (lf 3326241) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 118211393167559) (lf 9445746397716005191840)) (node (node (lf 112710479126669) (lf 3195245) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 5436465223) (lf 128108474212521)) (node (node (lf 7822230220957683957892) (lf 1867876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105565532881064) (lf 522464291522641940) (lf 2007251)) (node (lf 4228046863) (lf 140200686117051) (lf 68725718556701) (lf 563017030879117372))) (node (node (node (lf 1105927) (lf 3326251) (lf 1105927) (lf 1105927)) (lf 6789194545579406164104) (lf 57729259987013) (lf 4280131071041755430948)) (node (node (lf 44533509529617) (lf 98965710602256) (lf 44533509529617) (lf 44533509529617)) (lf 11215841098488869093392) (lf 13893165199) (lf 139104127590573)) (node (node (lf 14563942537) (lf 126457259802696) (lf 14563942537) (lf 14563942537)) (lf 35738222026805) (lf 531476438915268630) (lf 958517)) (node (lf 10625756967207516209168) (lf 106115691421857) (lf 139103322218653) (lf 572022031244836926))) (node (node (node (lf 11208417415) (lf 3227973) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 5570207763) (lf 117658213859356) (lf 5570207763) (lf 5570207763)) (lf 7084346957107568115856) (lf 15101206735) (lf 131407143362735)) (node (node (lf 102265051635858) (lf 138553498501216) (lf 102265051635858) (lf 102265051635858)) (lf 95507501207548606221221916) (lf 14564368585) (lf 974935)) (node (lf 55528088969221) (lf 46734412161093) (lf 6510338127) (lf 17249050817))) (node (node (node (lf 13490004103) (lf 3211601) (lf 13490004103) (lf 13490004103)) (lf 15906218125) (lf 6241755205) (lf 7047274569)) (node (node (lf 10182981046450943836164) (lf 139649252048936) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 522446697188851732) (lf 5704933395) (lf 958563)) (node (lf 103914386137229) (lf 139100905971885) (lf 9224371956933029675162) (lf 17114833147)) (node (lf 1026919682631049348) (lf 125908377247941) (lf 1008928926708973774) (lf 3326217)))) (node (node (node (node (lf 4630814725) (lf 3309861) (lf 4630814725) (lf 4630814725)) (lf 468396903785332744) (lf 118210990497927) (lf 1859683)) (node (node (lf 3154255887) (lf 3244399) (lf 3154255887) (lf 3154255887)) (lf 12819226767) (lf 6375989319) (lf 68726792429645)) (node (node (lf 1252047976952643590) (lf 109964048269376) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 8254890043) (lf 121510330671253) (lf 2023635)) (node (lf 423372451980984334) (lf 1581121) (lf 105181121517887267174711324) (lf 139104127525053))) (node (node (node (lf 4764803079) (lf 3227955) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034123400) (lf 468418346611163204) (lf 128108474179749)) (node (node (lf 2951695242168969052168) (lf 116557896908816) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 106114751783057) (lf 1712209) (lf 69826438291503)) (node (node (lf 972878685320429716) (lf 123159530176596) (lf 972878685320429716) (lf 972878685320429716)) (lf 68723570860085) (lf 9076798002144061571222) (lf 7852564565)) (node (lf 106113677893777) (lf 141300197728441) (lf 139103053652125) (lf 9445881521099734106302))) (node (node (node (lf 1122313) (lf 3162439) (lf 1122313) (lf 1122313)) (lf 7315234853) (lf 647245) (lf 4353927054535982366758)) (node (node (lf 10403111059) (lf 138548935098396) (lf 10403111059) (lf 10403111059)) (lf 1378133375302656018) (lf 14027432137) (lf 16040960177)) (node (node (lf 33537051025429) (lf 139653278580836) (lf 33537051025429) (lf 33537051025429)) (lf 106115557187741) (lf 6376104027) (lf 17114783975)) (node (lf 10773348927599370608644) (lf 55530236715013) (lf 8523604059) (lf 3187075))) (node (node (node (lf 11342520453) (lf 3195229) (lf 11342520453) (lf 11342520453)) (lf 4228259887) (lf 6241755149) (lf 7047258153)) (node (node (lf 99516339626131) (lf 116560312827956) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 14698586323) (lf 974931)) (node (lf 8117414157133615939724) (lf 9298023808194401697964) (lf 53332555816989) (lf 17114816699)) (node (lf 56627600613383) (lf 1026932878649892996) (lf 53332690051153) (lf 3293455))))) (node (node (node (node (node (lf 155655) (lf 3293461) (lf 155655) (lf 155655)) (lf 127004935774343) (lf 56630687899719) (lf 436900847076114464)) (node (node (lf 13490266249) (lf 3318163) (lf 13490266249) (lf 13490266249)) (lf 7449468967) (lf 15906480325) (lf 128108608659657)) (node (node (lf 14295474325) (lf 138550545711156) (lf 14295474325) (lf 14295474325)) (lf 9002839869819446395028) (lf 1744981) (lf 811091)) (node (lf 2214780943) (lf 69823350956091) (lf 68725987057749) (lf 68727732019261))) (node (node (node (lf 10000375941) (lf 3309863) (lf 10000375941) (lf 10000375941)) (lf 128104447402149) (lf 127008023044231) (lf 1876069)) (node (node (lf 113261375774854) (lf 3187075) (lf 113261375774854) (lf 113261375774854)) (lf 35737416622121) (lf 4058707078566841466894) (lf 16980484325)) (node (node (lf 12416458903) (lf 126456722931776) (lf 12416458903) (lf 12416458903)) (lf 4501284810151336230938) (lf 9003002017000365523092) (lf 1859795)) (node (lf 4362346513) (lf 292768064666468384) (lf 121510733455517) (lf 9335178535360133824700))) (node (node (node (lf 4765048839) (lf 3244349) (lf 4765048839) (lf 4765048839)) (lf 163831125229612) (lf 119310502125765) (lf 9003056068993060733092)) (node (node (lf 7674638256168252850316) (lf 139647641436176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766673) (lf 53331750363153) (lf 16040911055)) (node (node (lf 3959660571) (lf 123159664394326) (lf 3959660571) (lf 3959660571)) (lf 35738221912093) (lf 119311441764553) (lf 16980549813)) (node (lf 15101075617) (lf 7121298999747529801888) (lf 53332690034775) (lf 17249067261))) (node (node (node (lf 40134926016521) (lf 3162443) (lf 40134926016521) (lf 40134926016521)) (lf 11879686285) (lf 1794253) (lf 9076843046387410583718)) (node (node (lf 46731190509587) (lf 109962437656616) (lf 46731190509587) (lf 46731190509587)) (lf 33538661834789) (lf 15101206729) (lf 1153052362330144976)) (node (lf 51129237020685) (lf 106115557138605) (lf 8255135771) (lf 8523849851)) (node (lf 125906229469349) (lf 11953940565911115702276) (lf 123710025195735) (lf 3293443)))) (node (node (node (node (lf 1204359) (lf 3293467) (lf 1204359) (lf 1204359)) (lf 126455515504774) (lf 56630687883271) (lf 141302345474209)) (node (node (lf 95117487743109) (lf 3342691) (lf 95117487743109) (lf 95117487743109)) (lf 11879702695) (lf 15906480269) (lf 128108608430249)) (node (node (lf 117108525670533) (lf 1736788) (lf 117108525670533) (lf 117108525670533)) (lf 12953526453) (lf 51132995510293) (lf 2023669)) (node (lf 6375858209) (lf 8523341883) (lf 68725987057693) (lf 563017031416119388))) (node (node (node (lf 13221666949) (lf 3244331) (lf 13221666949) (lf 13221666949)) (lf 97318121808009) (lf 1035945575865442438) (lf 59930430971973)) (node (node (lf 44533509398543) (lf 3342715) (lf 44533509398543) (lf 44533509398543)) (lf 26941055115281) (lf 14027448463) (lf 16980484269)) (node (node (lf 10805747849) (lf 117661166649416) (lf 10805747849) (lf 10805747849)) (lf 12819325083) (lf 423386199232135190) (lf 1024117)) (node (lf 53328528777233) (lf 35738289045536) (lf 123709890928797) (lf 572024230805094462))) (node (node (node (lf 10134610055) (lf 3277119) (lf 10134610055) (lf 10134610055)) (lf 12483674284) (lf 128107668971721) (lf 61029942616135)) (node (node (lf 1543675923) (lf 105563585773596) (lf 1543675923) (lf 1543675923)) (lf 12953460905) (lf 123709085573321) (lf 16040714415)) (node (node (lf 102814874558611) (lf 139652339056726) (lf 102814874558611) (lf 102814874558611)) (lf 68723570810925) (lf 14564384969) (lf 2023543)) (node (lf 55528357437477) (lf 9445602264933327044768) (lf 69825498701911) (lf 17249067201))) (node (node (node (lf 9731907719) (lf 3293515) (lf 9731907719) (lf 9731907719)) (lf 15906218149) (lf 5436448837) (lf 7047274597)) (node (node (lf 46732801187861) (lf 125355600674856) (lf 46732801187861) (lf 46732801187861)) (lf 270245118056103956) (lf 1728595) (lf 1153052362061512880)) (node (lf 88521223397525) (lf 139101174472877) (lf 14832853147) (lf 8523833403)) (node (lf 125906229436549) (lf 125908377215173) (lf 140202833862863) (lf 3211529)))) (node (node (node (node (lf 4630618117) (lf 3178789) (lf 4630618117) (lf 4630618117)) (lf 26940786647049) (lf 127007486189767) (lf 9445746397716005126304)) (node (node (lf 918828891648401540) (lf 3309933) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 6376005711) (lf 15638012073)) (node (node (lf 1237015) (lf 1884262) (lf 1237015) (lf 1237015)) (lf 4228358203) (lf 522468140014665748) (lf 2007219)) (node (lf 6375858199) (lf 140200686117039) (lf 68725718491165) (lf 4612235521360850026556))) (node (node (node (lf 1006706695) (lf 3178801) (lf 1006706695) (lf 1006706695)) (lf 8560118009301034123428) (lf 40136939708425) (lf 4280113054993776934948)) (node (node (lf 2951623176328392572936) (lf 1179664) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11215908654132681342992) (lf 16040845519) (lf 1135037413527748780)) (node (node (lf 14564139169) (lf 138551887888456) (lf 14564139169) (lf 14564139169)) (lf 35738222026781) (lf 122609976533143) (lf 8389566565)) (node (lf 10805813393) (lf 141300197744829) (lf 139103053717709) (lf 141304358756543))) (node (node (node (lf 13355901063) (lf 3260741) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 8560262138234951729288) (lf 4353927054535982596166)) (node (node (lf 3422740499) (lf 123155772080156) (lf 3422740499) (lf 3422740499)) (lf 3959857203) (lf 123709085573265) (lf 1144045712428351662)) (node (node (lf 119859250954395) (lf 139653010145376) (lf 119859250954395) (lf 119859250954395)) (lf 95509714830349899919622172) (lf 15101272265) (lf 8523800679)) (node (lf 55528894341157) (lf 55530505183301) (lf 8523620447) (lf 141304224555201))) (node (node (node (lf 110512261111943) (lf 3293521) (lf 110512261111943) (lf 110512261111943)) (lf 8707709976289488437388) (lf 7315497029) (lf 7047274537)) (node (node (lf 10537312403) (lf 1474612) (lf 10537312403) (lf 10537312403)) (lf 4279914870218672078868) (lf 6107619411) (lf 958547)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 1810525) (lf 16980599003)) (node (lf 1368103) (lf 117111747289221) (lf 1144037465621479630) (lf 3244301)))) (node (node (node (node (lf 9463472261) (lf 3326245) (lf 9463472261) (lf 9463472261)) (lf 468400752277372936) (lf 127007083520135) (lf 6913040483)) (node (node (lf 3154239495) (lf 3285391) (lf 3154239495) (lf 3154239495)) (lf 16040583343) (lf 7449731143) (lf 68726792429613)) (node (node (lf 14429642899) (lf 116561118134336) (lf 14429642899) (lf 14429642899)) (lf 4228341811) (lf 9003002018649834406084) (lf 2023603)) (node (lf 1318945) (lf 35738356260913) (lf 123709890978005) (lf 9445872513900345131228))) (node (node (node (lf 2617368583) (lf 3309875) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034107016) (lf 468414498119122952) (lf 130307497435301)) (node (node (lf 2951695242168969035784) (lf 123154966773776) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12953460911) (lf 53331750412361) (lf 1648386740300070990)) (node (node (lf 972878684649324680) (lf 125358553464916) (lf 972878684649324680) (lf 972878684649324680)) (lf 68723570860061) (lf 9076770979996205891734) (lf 7852564533)) (node (lf 123705863938193) (lf 106115557105825) (lf 8265136760400524181660) (lf 9445881521099733975230))) (node (node (node (lf 22541129293831) (lf 3211591) (lf 22541129293831) (lf 22541129293831)) (lf 7315365933) (lf 745549) (lf 131407277777095)) (node (node (lf 14161207443) (lf 139648446742556) (lf 14161207443) (lf 14161207443)) (lf 12550840499) (lf 114912724066449) (lf 15906709713)) (node (node (lf 51129237069845) (lf 138553901154406) (lf 51129237069845) (lf 51129237069845)) (lf 139101174472891) (lf 8255152219) (lf 17114783959)) (node (lf 99517413531813) (lf 55531042086981) (lf 69825364418639) (lf 3195139))) (node (node (node (lf 13490004101) (lf 3244381) (lf 13490004101) (lf 13490004101)) (lf 3288719375) (lf 14027432133) (lf 57731139051561)) (node (node (lf 117108525670547) (lf 117659824472116) (lf 117108525670547) (lf 117108525670547)) (lf 134702859460773) (lf 14295916691) (lf 974899)) (node (lf 8117414157133615890572) (lf 9298023808194401632412) (lf 68725718605909) (lf 16846119099)) (node (lf 1324083581899038726) (lf 1026937276964839556) (lf 53332690051105) (lf 3326223))))) (node (node (node (node (node (lf 141838207991812) (lf 3326229) (lf 141838207991812) (lf 141838207991812)) (lf 127005338427527) (lf 47833655336967) (lf 53332622835744)) (node (node (lf 7379454313395251101828) (lf 3162467) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449600047) (lf 13758931085) (lf 128108608659625)) (node (node (lf 12147925125) (lf 139650057355316) (lf 12147925125) (lf 12147925125)) (lf 9002857884217955877012) (lf 51132995625029) (lf 811059)) (node (lf 4228128791) (lf 4362592303) (lf 53332555767837) (lf 68727731888189))) (node (node (node (lf 11074117765) (lf 3326247) (lf 11074117765) (lf 11074117765)) (lf 101716705222823) (lf 1035945575865450695) (lf 59930162520133)) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (lf 26941189333009) (lf 14027448519) (lf 15906676941)) (node (node (lf 14563942551) (lf 138551351017536) (lf 14563942551) (lf 14563942551)) (lf 12819341499) (lf 9003002018649834291348) (lf 1859763)) (node (lf 6509830161) (lf 35738289143856) (lf 139103053766813) (lf 9445872510601273245884))) (node (node (node (lf 10134560903) (lf 3277117) (lf 10134560903) (lf 10134560903)) (lf 1433773) (lf 128106595147973) (lf 9003074083391570215076)) (node (node (lf 7674638256168252850312) (lf 92369446043676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12953460909) (lf 12396644407632502292552) (lf 16040911023)) (node (node (lf 6107144219) (lf 125358687682646) (lf 6107144219) (lf 6107144219)) (lf 68723839311917) (lf 14564384981) (lf 16443547861)) (node (lf 1008911880453062800) (lf 9445602264933595545776) (lf 69825498701915) (lf 141304359002337))) (node (node (node (lf 9740061023700435124228) (lf 3195211) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15906250925) (lf 1794255) (lf 9076870068535266164902)) (node (node (lf 46732801122323) (lf 116559507521576) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834773) (lf 14027399313) (lf 1153052362330144944)) (node (lf 51131384569877) (lf 106115557138589) (lf 4501428942933745877018) (lf 8389615707)) (node (lf 125905424130181) (lf 117111747322053) (lf 140202833862875) (lf 3326211)))) (node (node (node (node (lf 9798992004) (lf 3326235) (lf 9798992004) (lf 9798992004)) (lf 1384489) (lf 12027664488512367419398) (lf 9445746397716005191888)) (node (node (lf 112709673787525) (lf 3228009) (lf 112709673787525) (lf 112709673787525)) (lf 12819243183) (lf 8707854109071898083468) (lf 15638241481)) (node (node (lf 117110136348821) (lf 1753174) (lf 117110136348821) (lf 117110136348821)) (lf 12416622761) (lf 522468140014780484) (lf 2056437)) (node (lf 1812127759) (lf 8523341871) (lf 68725718556749) (lf 563017031416119356))) (node (node (node (lf 13221798021) (lf 3260715) (lf 13221798021) (lf 13221798021)) (lf 128105521160357) (lf 1646665) (lf 59930162274341)) (node (node (lf 18143082815497) (lf 85771570872336) (lf 18143082815497) (lf 18143082815497)) (lf 35737416605713) (lf 14966972615) (lf 15906480301)) (node (node (lf 14563942549) (lf 123158724870216) (lf 14563942549) (lf 14563942549)) (lf 16845856923) (lf 531476438915366934) (lf 958565)) (node (lf 53330676293661) (lf 35738154827808) (lf 139103322218701) (lf 572024230804963390))) (node (node (node (lf 11208351879) (lf 3350935) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 8560262142083443769540) (lf 61029808365639)) (node (node (lf 1812111379) (lf 109961632350236) (lf 1812111379) (lf 1812111379)) (lf 11879653521) (lf 14027448521) (lf 140203773452495)) (node (node (lf 120407060603027) (lf 125359358771296) (lf 120407060603027) (lf 120407060603027)) (lf 68723570810909) (lf 123709622493385) (lf 1040503)) (node (lf 29139809902597) (lf 9445602263833815416992) (lf 6510338135) (lf 141304358772929))) (node (node (node (lf 110510650499207) (lf 3342667) (lf 110510650499207) (lf 110510650499207)) (lf 12684992653) (lf 6241787981) (lf 57731273498697)) (node (node (lf 46732801122309) (lf 126455112319016) (lf 46732801122309) (lf 46732801122309)) (lf 522450545680990244) (lf 5839167571) (lf 1153051262549885104)) (node (lf 103914654638235) (lf 139101174472861) (lf 14967070931) (lf 8255135803)) (node (lf 810742502202318980) (lf 117111478853765) (lf 140202699612375) (lf 3227913)))) (node (node (node (node (lf 2483200005) (lf 3227941) (lf 2483200005) (lf 2483200005)) (lf 216195324652584968) (lf 113812943986823) (lf 9445746397715736690848)) (node (node (lf 918828892453732493) (lf 3342701) (lf 918828892453732493) (lf 918828892453732493)) (lf 11745419407) (lf 7449747535) (lf 1049465172316979368)) (node (node (lf 5838659603) (lf 2064508) (lf 5838659603) (lf 5838659603)) (lf 4094124083) (lf 121510599237829) (lf 2056439)) (node (lf 279240770828025870) (lf 105565935583406) (lf 105180088500219139439820828) (lf 563013732344234044))) (node (node (node (lf 1543577607) (lf 3244337) (lf 1543577607) (lf 1543577607)) (lf 8560081976655523119240) (lf 57729796874311) (lf 4280131071041755185188)) (node (node (lf 2951695233922430500872) (lf 105562780467216) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 106114751783081) (lf 14966972559) (lf 1957999)) (node (node (lf 828750302433935496) (lf 139651399532616) (lf 828750302433935496) (lf 828750302433935496)) (lf 68723839311931) (lf 9076798002144061571270) (lf 8389566549)) (node (lf 12953329821) (lf 106115691389089) (lf 121510330736797) (lf 140203773386943))) (node (node (node (lf 13356032135) (lf 3293509) (lf 13356032135) (lf 13356032135)) (lf 4094009381) (lf 8560262142083443769480) (lf 4353927054535982596134)) (node (node (lf 3025491222364862709779) (lf 125354795368476) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3557187603) (lf 14027448465) (lf 16040960233)) (node (node (lf 119859250946194) (lf 126459138850916) (lf 119859250946194) (lf 119859250946194)) (lf 95509714816837451367415836) (lf 1008925627905638600) (lf 8523800663)) (node (lf 55528894275589) (lf 55531042054213) (lf 69825364451415) (lf 17248821441))) (node (node (node (lf 9731907717) (lf 3342673) (lf 9731907717) (lf 9731907717)) (lf 1433647) (lf 5167947789) (lf 57731273269289)) (node (node (lf 12147925139) (lf 105565196386356) (lf 12147925139) (lf 12147925139)) (lf 522450545680875540) (lf 5839151123) (lf 958515)) (node (lf 8117288054694580748428) (lf 139100905906333) (lf 53332555817045) (lf 16980598971)) (node (lf 25841275035655) (lf 125908377182341) (lf 1144036915530088654) (lf 3326221)))) (node (node (node (node (lf 10000343173) (lf 3162407) (lf 10000343173) (lf 10000343173)) (lf 468400752277356552) (lf 127008023109831) (lf 194620404039779)) (node (node (lf 9961593105863934074886) (lf 3309935) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040452239) (lf 5302181903) (lf 1639378441399468108)) (node (node (lf 14429642887) (lf 117660629778496) (lf 14429642887) (lf 14429642887)) (lf 8254906427) (lf 8117540287063797563540) (lf 2056419)) (node (lf 2214830097) (lf 35738356260897) (lf 139103322218715) (lf 9445872513900345131196))) (node (node (node (lf 4764852231) (lf 3326259) (lf 4764852231) (lf 4764852231)) (lf 385069) (lf 468418346611163144) (lf 9003074085041039229124)) (node (node (lf 6493974569610265067656) (lf 125353990062096) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702673) (lf 53331750412305) (lf 1648378493358686254)) (node (node (lf 972878685320429704) (lf 126458065109076) (lf 972878685320429704) (lf 972878685320429704)) (lf 35738221977645) (lf 9076798002144061472918) (lf 7852433461)) (node (lf 123708011454621) (lf 141300197728417) (lf 9298167940976811278492) (lf 9445881521099197104318))) (node (node (node (lf 40134925950983) (lf 3227975) (lf 40134925950983) (lf 40134925950983)) (lf 3984766962290204639244) (lf 745551) (lf 9076870068535266394310)) (node (node (lf 7748434236364146507923) (lf 98967321215016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 15101206733) (lf 17248886993)) (node (node (lf 33537319477269) (lf 139653412798566) (lf 33537319477269) (lf 33537319477269)) (lf 103916399665309) (lf 6241869851) (lf 16577781975)) (node (lf 95119098552453) (lf 55531042021381) (lf 6376054863) (lf 3227907))) (node (node (node (lf 110512261111941) (lf 3277149) (lf 110512261111941) (lf 110512261111941)) (lf 7449485359) (lf 14832771277) (lf 7047028777)) (node (node (lf 117110136283283) (lf 123157382692916) (lf 117110136283283) (lf 117110136283283)) (lf 6936804533563976614036) (lf 14698602707) (lf 1007715)) (node (lf 2214813719) (lf 9298010295745849426076) (lf 51133398294557) (lf 1144052860663316666)) (node (lf 1324114368627269638) (lf 1630279) (lf 53332622934096) (lf 3178773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14aa4b1c4050a55 0xc224b2c40b0b96 0x1eba17fc2ff0e2a 0x13bc29749678eca) (w 0x1e34380850e92d3 0xe4c1ca824c92d7 0x1bec38087ae92db 0x25c6346845292df)) (q (w 0x14b24b9c7cf0c31 0x252296c5330df6 0x1c3c3d14533890e 0xc3418147a38f4e) (w 0x14da4bac3670f4f 0x14b24bbc75d0be2 0x1c443244979880a 0x1c843dc46438c86))) (q (q (w 0xb41fd46498e36 0x1e7428e85210d4a 0x25ee27d87430eea 0x3660b680d902a5) (w 0x5dc0be832902ad 0x149c389851e82db 0x1e7439085208a3f 0x1dcc3ce45278e86)) (q (w 0x13bc288497d8e86 0x26063ae853a92ff 0x14fa4c1c7650f21 0x104c29cc5390e36) (w 0xfbc291453f8bd2 0x24024c3c111130b 0x1e724c4c9050d4a 0xc34471498b8e2e)))) (q (q (q (w 0x187432a498d861e 0x1dcc3e487a0931f 0x264e08585209323 0x248c4cac6a512f9) (w 0x265e48e89271252 0x23cc478899511d9 0x229c43348e791ce 0x2666272860e932b)) (q (w 0x26424cdc7730f41 0x184a4cec3690e8a 0x154c49d499f8f9e 0x154449549a1925e) (w 0x1624d0c9a10aaa 0x1c1431a49a38836 0x246c2a9891c934b 0x26a6349863e934f))) (q (q (w 0x24244d5c31111c1 0x26be20c853c935b 0x1eaa4d8c7650f55 0x14524d9c52b0e02) (w 0xf9c28e45158e62 0x246c2aa8920936b 0x24dc2aa8954936f 0x26ee3b287ac9373)) (q (w 0x264a4dec7730f3d 0x106c29c49938e96 0x242c2a9890c937f 0x270e3e3899a9383) (w 0x9324e2c74f0f59 0x42c46849c783ba 0x1c7418149c99192 0x2736160824c9397))))) (q (q (q (q (w 0x273e4668311118d 0xf3a4e8c3e70a3d 0x139430c49d3859a 0x275e1c083ac93ab) (w 0x2766467855511a9 0xbb617b86f705d9 0xbde495810b11f1 0x1bde47a810b1219)) (q (w 0x1e8a4edc6ff0c69 0xc4446f49dd8d4a 0x250a4efc98d11ee 0x1eba4f0c9070216) (w 0x1d8c3d749e38e9e 0x20c4442886c93cb 0x9324f3c24508c2 0xb7c18149e98d96))) (q (q (w 0x127c25189b293d7 0x26ce16683c68947 0x1b9a4f6c41b001d 0xda43d049ef8d96) (w 0x1fa441949f18e8a 0x13e42904833848a 0x27d6277851293e7 0xda40ee896d078d)) (q (w 0x27e6383863493ef 0x27ee1ba87450f41 0x20224fec7770499 0x41447d48099146) (w 0x238247dc9c90206 0x115a4e4c8f5061e 0x9324ffc45508fa 0x1aac3d14a0184c2)))) (q (q (q (w 0x147a502c5bb1407 0x281e1f385b701fa 0x28262dc877313f5 0x282e47f81c511ed) (w 0x18d2506c2cd0479 0x6dc4904a0f8c3a 0x1a643d14a118372 0x27d639889f49427)) (q (w 0x1eba4dfc5e5137d 0x1a943724a158ed6 0x28663ba8572942f 0x1b9a50dc5af0c1d) (w 0x1c242894a1d8d4a 0x20c64188244943f 0x288619382950731 0x288e34682050475))) (q (q (w 0x11a2512c5b313f5 0x12bc2b48a278906 0x15ca514c6170c32 0x8f20a7c503029e) (w 0x14ba515c2c103ba 0x40c0a04a2d92de 0xb3411d4a2f836e 0xdbc1e74a318d2a)) (q (w 0xd3c3c84a33836e 0x1ce451bc58d146b 0x28ee0e882ec9473 0x274251ec56b0e55) (w 0x20c09c4a3f8b6e 0x290e1fb85229483 0x1caa522c1010281 0x1c24178477d8efa)))))) (q (q (q (q (q (w 0x11844ca8898948f 0xeb2524c6bf132b 0x29360d48a4b8716 0x1f7a527c7730f71) (w 0x1c4168a519146 0xd841b9824c94a7 0x1c528886894ab 0x228c4344a5188c2)) (q (w 0x296637f863294af 0x296e3ab85cd0a55 0x93252ec6b10c7d 0x181a1bbc36306ee) (w 0x1fa43f34a5f8baa 0x1fa616f80de8fcf 0x298628787050c61 0x298e28783d10c7d))) (q (q (w 0x279207dc0fb13d5 0x74410c49e58702 0x29963b2878c93d7 0x1442533c7750e55) (w 0x29a639f858701da 0x29ae0e8867d0c69 0x29b649183d71235 0x11a2537c3310795)) (q (w 0x1bb437384a70d5e 0x1bb413386e494e3 0x29d637286b514e7 0xeba53bc77b0499) (w 0xa8c1d74a798686 0x143a53ec6ed14f7 0x12ec3044a7f87ae 0x2a0e34c878c9503)))) (q (q (q (w 0x1f7e3f087df000d 0xf1a3f0c7370f21 0x233a542c295051a 0x1442543c8d707ae) (w 0x1ad2544c2f30e12 0x2a2e37386ed0902 0x1df2546c3310f21 0xf5c4804a8f89fe)) (q (w 0xd0c3f04a9191f2 0x2a5641988a09527 0x2a5e48983d71215 0x145254cc4750f19) (w 0x80c1264a9b81c2 0xf7c1ec8930953b 0x294e5298244953f 0xbc2550c4c50c11))) (q (q (w 0x1cdc54983430e06 0x20b641682449527 0x2a8e28887010f19 0x1182552c6ff0c61) (w 0xd64126486990d2 0xdc41af824c954f 0x2aae38087909553 0x287c1794aad8a1e)) (q (w 0x9a41814aaf8e7e 0x2ace35986409563 0x143a55ac7030f5d 0x1f640034ab78b06) (w 0x161c30147d98fb6 0x2ae62e186028fb7 0x232a55dc7730f75 0xe1454a4abd8b0e))))) (q (q (q (q (w 0x1eac3d782870d7e 0x2b061fb8644957f 0xbc4561c7030f21 0x2b1e2e18980958b) (w 0x23ca164c2c90189 0x25fa474c8e90b9a 0x302564c73f0b0e 0x3b45644acb80ee)) (q (w 0x2b362dc85209593 0x180a567c0e10a21 0x22c5654ad18346 0xdee194837a9597) (w 0x14c2569c0850281 0xac41d74ad5822a 0x2a9e1b28aa695af 0x2b662ba819d0c29))) (q (q (w 0x148a56dc3d10a3d 0xe2c3d74add89f2 0x164c3f04adf8bc2 0x1c1c31947e1869e) (w 0x164c4bf4ae185e6 0x1b9a571c73901da 0x292572c6ed0902 0x17842964297852e)) (q (w 0xaec5534ae7880a 0xc02574c3cd0792 0x99c3cf872304c2 0x2bb62c9851095d7) (w 0x2bbe0a2814713cd 0x14da578c09102f9 0x179429b4af38bd2 0x98417f4af589fe)))) (q (q (q (w 0xdac1264af7879e 0x187432b435b86b6 0x1d942c9879095f3 0xc0257ec73715f7) (w 0x2bfe12482dd03e2 0x279a580c1bf079d 0x1962581c6b90d76 0x15d43074b058e0a)) (q (w 0x2c2615e83cc960f 0x16bc585c4d90c31 0x2c3e2698616961b 0x2c4626985e90c2d) (w 0x2c4e26f85b10c31 0x2c562f285a10c25 0x259a58bc3ff0cd1 0x40c17f4b198702))) (q (q (w 0x2c7639183029637 0x144c2ba80e10f42 0x101432c4b1f8a1e 0x1adc32a4b218c3a) (w 0x2c9639689829647 0x1d3c4b34b278aea 0x2cae1e886349653 0x2cb600f802105fd)) (q (w 0x2c162028b050a55 0x164c277872d0a21 0x19fc33a8932965f 0x2cce352879e9663) (w 0x280259ac4050a61 0xc2416e8a01851e 0x2bb2184c3cf0606 0x1d4c4b44b378e62))))))) (q (q (q (q (q (q (w 0x2ce6085852292d3 0x2cee38887270601 0x2cf638887270609 0x2cfe3a584f91671) (w 0x1a5a0c4810c31 0x179429c47e78fce 0x1a0c3af86649687 0x1942204b458c42)) (q (w 0x2d263ab8ade968f 0x1645a5c3ff0a55 0x2ac65588304969b 0x4824c0c5eb1301) (w 0x5025a7c00b0012 0x187432c460d8c1a 0x2d4e3b187a496a3 0x2b7e3ab876515bd))) (q (q (w 0x1eea590c7591641 0xfb40f84b5594ee 0x115a5abc3050a46 0x14825acc4e50d12) (w 0xd741264b5b8b56 0x3b45764b5d86da 0x92c1bf4aed8e7e 0x188432f4b5f848e)) (q (w 0x2d8e011852296c3 0x11425acc41d16b1 0x232a5b2c53107fe 0x29da5b3c9170692) (w 0x2da63e087bd0d96 0x2dae49a8349119d 0xf8c2308a5710a5 0xd9416383ce94af)))) (q (q (q (w 0x2dbe38f864696db 0xc241e44b718f3a 0x1c5c3e0430986d2 0xf5c4ac47bf8f7e) (w 0xb7c09047c1926a 0x9c13581f096e7 0x14ce014853296eb 0x14fa027c04f052d)) (q (w 0x151c59f42978a92 0x25d608189748a7f 0x288a517c30d145d 0xc2c5154a2380ea) (w 0x2ace3a08ab29457 0x2b02565c1b51595 0x1d2c59c4ac18e8e 0x2c863378b209673))) (q (q (w 0x25924b1c75912c5 0x1cf453549658eb2 0x2cfe3a08b7094d7 0x128a575c37315d5) (w 0x163456844a38bba 0x2c7e3a28b1e96e3 0x1a59ac7591669 0x1f7400347e58fca)) (q (w 0x1e3f180068fbb 0x9123f1c8290489 0x20bc12248299056 0x20ae41d82da848b) (w 0xb6a417c83d05b5 0x219423042db907e 0x20f643384609077 0x118241fc86b08c1))))) (q (q (q (q (w 0x21bc230486590da 0x219e444861e88c3 0x187a435c88d0c3d 0x221c30f486d9116) (w 0x21be45487708c3f 0x1dc2443c8ad0ee1 0x229440f47719156 0x216e452885a903f)) (q (w 0x20ea3f1c8a50fc5 0x229430f483b914a 0x210e45388428c3f 0x224a43dc8a710f5) (w 0x229c3ee4889914e 0x20a645388288fbb 0x1fba41ec8a71079 0x228c40047ef9146))) (q (q (w 0x205e45188169003 0x214a411c8a31045 0x228c42f48539146 0x222e451888e90bf) (w 0x219a415c8a31055 0x227440c48679146 0x215644e88549033 0x912003c89d000d)) (q (w 0x227441f4245913a 0x1fc644287f0907f 0x20123fdc8850ff5 0x22144064805910a) (w 0x215e4428856901b 0x21d2430c88510c1 0x22144404875910a 0x1f9644287e49103)))) (q (q (q (w 0x1ff2432c88510c9 0x213c40e47fd909e 0x203e427880e903b 0x1fca413c84f104d) (w 0x213c40347f3909e 0x21264278848900f 0x204a3fbc84f0fed 0x213c41c4813909e)) (q (w 0xb6e42782da9073 0x25ea427c74515d5 0x1d5c251488588ca 0x223618589f68947) (w 0x2b82447c70705e5 0x1b24234489383a2 0x191a451c649113b 0x18da452c7970d32))) (q (q (w 0x27e417748a783a2 0x17b423448a983a2 0x13ec35588a31157 0x1d0c2d585210a4e) (w 0x22b60398b589147 0x13f44bdc3ef001d 0x1d0c2d585210a3e 0xd041a188da93ef)) (q (w 0x19fc33d893095c3 0xb5c16a8a5295d7 0xbb417881cf16b3 0x1a3c1f6845896ef) (w 0x22a25bdc4e516f3 0xfc422c48a98e7a 0xeba5bec68f09ca 0xb0c1bc4b7f8682)))))) (q (q (q (q (q (w 0x1e8c3ce86ef0eee 0x2e0634887410d4a 0x190416e86a906f9 0x1d2459e82ff060a) (w 0x1b925c1c69103ca 0x22aa5c2c6a709be 0x9c43d048ab8bce 0x2ac41be8302970f)) (q (w 0xc125c4c7230ef6 0xea25c5c1e505be 0x4240074b8d8716 0x115a5c8c0f9171f) (w 0x2e562728b938d2a 0x240a5cbc3411719 0x1b9a5ccc8f9080a 0x2e763458b9b8d86))) (q (q (w 0x293c3de829d072d 0x101c3ef4b9f8ee6 0x13de297852d09ee 0x2e862ef85d910c9) (w 0x2e8e4ad83d7126d 0xc125d2c38b1231 0x19e44ad4ba783c6 0x19e44854ba9926e)) (q (w 0x1c3c5c44bab9226 0x2eb6269860e9713 0x13f40074baf8bda 0x24025d9c9931763) (w 0xbba5dac72f0e66 0x14925dbc1d10e7a 0xac1804bb987a2 0x2bfe57f82dd1777)))) (q (q (q (w 0xf24427828f049a 0x5f2427c309079e 0x1e325dec2ff16ea 0x2efe39a86330dfe) (w 0x2f0627984f114a1 0x1c1417f81c90c69 0x1cec28a850f01c2 0x2f162e185409787)) (q (w 0x27f250fca1f05e1 0x99e3d187a104ce 0x27f60fc81fb14a5 0x213a5e3c7730f79) (w 0x7c2427c3690e8a 0xc04181802b04da 0x2f263d187a10e46 0x2f2e0e481f50431))) (q (q (w 0x2bfe16e8aff0605 0xaee16282bb0499 0xf125e6c5d50c05 0x171c50a4bcf8702) (w 0x2f46390853c942b 0x232a5e9c5c90c05 0x1c2a5eac8b50376 0x15dc5e94bd78c4e)) (q (w 0x2f6e2bb850e97b3 0x15dc5eec5c70c05 0x2f860ff821897bf 0x284a5f1c75d178d) (w 0x1d4432a4be58aea 0x2fa63bb87a097cf 0x7c25eec57b17b9 0xd141d74beb84c2))))) (q (q (q (q (w 0x2fbe209897697db 0x1eba5f8c5b51369 0x1db42ea8bf3871a 0x2fde2e9860697eb) (w 0x2fe6243802907f5 0x1e425fdc3870759 0x2ffe19e8bfd8ed2 0x1eb24c3c74b130d)) (q (w 0x1eca600c27b04fe 0x26f2601c27b04fe 0x1adc3754c058f92 0x25b45f14c078f5a) (w 0x30263e98c050d5a 0x302e41d88910d45 0x302a606c25508e2 0x1f8c41a4c0f84aa))) (q (q (w 0x6431b4c11856a 0x305641d88709827 0x106429b4c178992 0x9543514c198ebe) (w 0xf843f388589837 0x151429d4c1d8032 0x1f145274c1f89f2 0x302660489189843)) (q (w 0x2f8a611c4c51235 0xc5c3854be38f8a 0x309e30e870a984b 0x2982614c2530f2d) (w 0x2ff2615c69b07ba 0x10c32c4c2d866e 0x9fc13c8af8985f 0x30ce30e86329863)))) (q (q (q (w 0x128432a4c358e5e 0x236a61cc49b186f 0x30ba61dc36906ce 0x1b0c3764c2f8082) (w 0x30fe30e8630987b 0x304a620c14b0335 0x12f44344c1383a6 0x12242f884689887)) (q (w 0x26444de8c090ad2 0x242448c874506d2 0x1f4c4844c09922e 0x18da623c917188b) (w 0x1e82624c47308f2 0x225a625c3070e46 0x313e60d8c4d9066 0x31461c2876d13c5))) (q (q (w 0x314e3e287d31251 0x314c49387cd12c1 0x312e3a28c4a98a7 0x197a62ac6c30f7d) (w 0x1b0c3448c578832 0x316e27c852498b3 0x5a262ec4e708a5 0x1d445a84c5f866a)) (q (w 0x318619883a896a3 0x1eaa631c7a10702 0x31962e88607092e 0x319e34e82530f1d) (w 0x1c2a634c3850751 0x1e3a314c7830c52 0x12643034aa5954a 0x31b6017800e98d7)))))))) (q (q (q (q (q (q (q (w 0x31be19b83830751 0x65a620c27d1881 0x1102638c27b04fa 0x29646334c73898a) (w 0x1ab40f84c678d3a 0x30a612a8c2898eb 0x26ba63bc6c30f85 0x2be263cc4f90a8a)) (q (w 0x17545944c7b8ea2 0x31fe1c087ae98fb 0x250a640c1c90c6d 0x11c45304c838baa) (w 0xb4445a4a6188da 0x321e3b687ac990b 0x322629184830b7d 0x26f2645c6c9149d))) (q (q (w 0x32363a283730d5a 0x266e3a287c51335 0x323e236847112d5 0x1a82648c58d1799) (w 0x974649c865112a 0x325e45086be992b 0x1bba64cc5751799 0x16143014c9b8d32)) (q (w 0x327e3b38790993b 0x328634486c30cc1 0x20c2634c33718d1 0xeb2651c2a50556) (w 0x1d5435f4ca58712 0x1f0a653c7af0f62 0x2ac45ab4ca98e3e 0x261c3a582df01fe)))) (q (q (q (w 0xe143b68ca696af 0x329e41e89e71132 0x143a655c15b0acd 0x1be43d84cad89e2) (w 0x25b45b447b18f66 0x25b45aa47b38f9a 0x2d563e682c7057a 0x32be34486c315c9)) (q (w 0x32c63e686c316aa 0x32ce2a284f91831 0x115a65ac00d0149 0x32e63448cb78832) (w 0x1484291848307f5 0x2e00580ff1977 0x199a65ec7770f3d 0x1ab43cf4cbf8d8e))) (q (q (w 0x180a660c24d14aa 0x289c2914cc38b1a 0x171c4324a278a42 0x13c45ed4cc58ba2) (w 0x331e35b87b097b7 0x932261c4c30c11 0x181a664c2c7057a 0x131445d4ccb898a)) (q (w 0x3236646896c999b 0x245a667c7230609 0xcc45564cd18b0a 0x4440074cd39786) (w 0x335e209846899ab 0xeba66cc4f9130d 0xff422a4cdb868e 0x3fc66a4cdd93fe))))) (q (q (q (q (w 0x1bc273845699ab 0x115c011844e80df 0x33861fe844e99bf 0xc0a671c0ff0a45) (w 0x11c2284bbb9776 0x339e280800e99cb 0x5f2674c6c914e9 0x16d44be4ceb8126)) (q (w 0x2aa41814ced8d56 0xb7c1834cef821e 0x2eec63a830099e3 0x33ce38b871d0f3e) (w 0x2fea546c7631519 0x30c41d64bfb8552 0x30de2018c3699eb 0x1cd41ea869b0c61))) (q (q (w 0x33de24283fa87ab 0x181a5fbc4bd17ed 0x1142074c399872 0xf8c42b8894881f) (w 0x97400c8cf98d42 0xf744b54cfb8a22 0xaca4b5c7350d36 0x83411b4cfd84a2)) (q (w 0x125c249865499ff 0x1b0261ccc391a03 0xe1c67a48999132 0x334e39a8cd299eb) (w 0x197a681c5ef0a6d 0x3162682c6c30d12 0x1adc32b4c598eba 0x1e443b186ff0f86)))) (q (q (q (w 0xd0c3c74d078ea2 0x342e258842a9a13 0x262686c5cf0c05 0x343e06280c7003a) (w 0x185a688c1af0fb5 0x1340524d13899a 0x1cc007404d896e 0x4ec09f80f71a2b)) (q (w 0x1f408381409a2f 0x25b41b28af69a33 0x1d141844af78f9e 0x1e7268dc7d50613) (w 0x347e3528d1d8fa2 0x147a690c5c30a55 0x1a943ce4d238b56 0x334e1eb8cd29a4b))) (q (q (w 0x2d52552c7351549 0x18c2693c75b0d86 0x4542974d298d32 0xf1c36d8c049a57) (w 0x34b655d86cb16ba 0x2aea697c5d516e1 0x1dc0a04d318f92 0x10aa69ac1011a67)) (q (w 0xf2269bc53b095e 0x34ee5b68d3992da 0x34f6472867311dd 0x10ea69fc5d50fb5) (w 0x11c0a04d41880a 0xefc17f4d438276 0x3516011802f0282 0x25a26a3c7530a5d)))))) (q (q (q (q (q (w 0x21441f14d49822a 0x2ac40f84d4b8fb2 0x1cc4070897e9563 0x353e0ce86029a9b) (w 0xc0a6a8c5cf0bfd 0x7ac3204d538e96 0x2c641e24d558d52 0x6a42e786069633)) (q (w 0x29fe39d8a7e9aaf 0x334a6acc6210c81 0x201c2304cd38cf2 0x1d5c4b34d5b897a) (w 0x357e27c853c9abb 0x1baa6b0cc8d1a59 0x16e44c84d638976 0x96c6054d6586de))) (q (q (w 0x128e25184a49acf 0x1bba252c5ab0f45 0xf5c28a4d6989ca 0xd1c61483ae9ad7) (w 0x27163b289c49adb 0x15246b7c4e50c2d 0x156c2b085109ae3 0x274e18589d28ac3)) (q (w 0xf3c1e4832d1401 0x35d6310872a9ae7 0x35de28e802d0a41 0xbfc18182df18d9) (w 0x35ee2e68d109af3 0x2b426bec6cb0f7d 0x36062c68d7f8b9e 0x183a6c1c5511325)))) (q (q (q (w 0x147a6c2c4e50a92 0x1852086c10d07de 0x105432f4d8789d2 0x362e3ad86cf1b13) (w 0x363618781e505fd 0x363e3ad86c30f71 0x292a6c8c4bb0c21 0x1efa6c9c2b1034a)) (q (w 0x365e3648d958bda 0x3666076834105e1 0x14f25c5c7491715 0x9b40f74d9b8ebe) (w 0x367e1b787a29b3b 0x4f26d0c2cd1465 0x1d7c4d74da3810a 0x36961b787a0935f))) (q (q (w 0xbfa6d3c7c90e82 0xc2c17f4d739ae6 0x18f42924da983ca 0x36ae1f685228c7b) (w 0x1e7a670ccdf19c1 0x1acc3a0877306da 0x36be3a18b5a9b5b 0x4e26d8c6b10f49)) (q (w 0x76080817d003a 0x14f26d9c4d50c2d 0x17d26dac53b095e 0x36de29d853d095e) (w 0x36e629084830a45 0x25da644cc890a41 0x6a43014dbb883e 0x36fe15883ac9b7b))))) (q (q (q (q (w 0xcbe197832d0f79 0x14ea6e0c5a90a3d 0x14e26e1c53700aa 0x6a41d644218842) (w 0x371e35286409b8b 0x8ea6e4c0530a79 0x36aa6e5c0710622 0x1d0c5f84dab8e8e)) (q (w 0x2b325f8c4f90a8a 0x151c566c743020a 0xf0c09e4dcd89f2 0xc3418443c38272) (w 0x37462ba8d4e9b9f 0x1e82692c7411a49 0x1c846e14dd38e42 0x2d043d14dd58e2e))) (q (q (w 0x1f540e286129683 0x4e418681129baf 0xfa42284dd9827e 0xb343774ddb89b2) (w 0x377e14986e49bbb 0x378608583ed0a3d 0x3dc16f850101bd 0x26fc23440df823a)) (q (w 0x17ac30749bf852e 0x379627e85209bc7 0x32f26f3c08508b1 0xa3c3754cbd8d4a) (w 0x108608f84209bd3 0x1f45be4deb8bd2 0x106c6ed89be96fb 0x4e24dfc073023e)))) (q (q (q (w 0x13f46d54ddb81c2 0x37be31086449bdb 0xf3a50cc5e51431 0x1d045994df18596) (w 0x35963a18d649667 0x37ce2f387790ae5 0x37d625484ab0f7d 0x37de3af84190ccd)) (q (w 0x370a6fcc1c50c2d 0x14044d74dfb89fe 0x37fe1ba89dc9bfb 0x38063b983751665) (w 0x3362701c4cf0dd9 0x7243214cd98aa6 0x381e10786969c0b 0xea2704c41508ad))) (q (q (w 0x12a42284e0b835e 0x383608f853900e6 0x290a707c6c90dd9 0x10ac29b4a438212) (w 0x16fc23385691c23 0x37d43754e139b72 0x6dc08181789c2b 0x37862a98de09c2f)) (q (w 0xea270cc5850a1d 0x151c4f94e1b8352 0x136c22c49f38216 0x387e27f853a9c3b) (w 0x1c943228d9d0c7d 0x139422c4d9d8e26 0x37b607c8dec9c43 0x190a711c1b1075d))))))) (q (q (q (q (q (q (w 0x1f444ee4e258d52 0x1a943e2879c9c4f 0x25f2714c7410ee6 0xc12715c5ab0f8e) (w 0x17d2716c10b0e96 0x6845cb4e2f88ca 0x38c62ba87a4972f 0x1d240f280f70609)) (q (w 0x1554042813e9c67 0x322e2f68c8a9c6b 0x7fa71bc31f074d 0x6a41d74e399046) (w 0x38f613581ee9c77 0x38fe26588751049 0x113c66f848507f9 0x118c2698ce89c83))) (q (q (w 0x41c0074ce98f96 0x10946734e4381ee 0x339e3af85390a76 0x39160f282dd0601) (w 0x1b9a4e6c2b71399 0x1e8c1bb86c70572 0x80c15c823a9c8f 0x392e27785309c93)) (q (w 0x3936016851b07f9 0x1182727c75b0cbd 0x31e2728c4790ab6 0x1d6c3334c798ebe) (w 0xbc0f74e538d86 0x395e1ba88cc9cab 0x195432c828503f9 0xdbc3e987a29cb3)))) (q (q (q (w 0x39c07787e69cb7 0x397e2c28aac9cbb 0x1fa627e80ff0fd1 0x28662cf84ff1431) (w 0x398626684d908d1 0x1e7413883270499 0x2d641784e638f42 0x1d7427f8d0296b3)) (q (w 0x28de3b28a369a07 0x502732c34d0f21 0x181a733c0850aa6 0x39ae2628e69834e) (w 0x1e5a4dac5a91369 0x39b61a682ef04b6 0x28b2737c4930821 0x39c62f0874f0716))) (q (q (w 0x4463a58111174d 0xd245d3c1a10751 0x39d60d78cc29ce7 0x39de19881a11719) (w 0x2d1273cc553130d 0x38c42874b458832 0x25fe398897e9c63 0x2b4273dc58715a1)) (q (w 0x39fe2c38e7d8baa 0x26f2740c62118b1 0x16ac4f94e838d56 0x1ca41824e858e8a) (w 0x3a260f58ab29d0f 0x3a2e361875b1575 0x10ea62bc62118ad 0x12141fc4e8d88ea))))) (q (q (q (q (w 0x3a460e283cc9d1f 0x3a4e3b285cd0f55 0x360a74ac6a10f1d 0x32fa74bc4f90b5a) (w 0x42c7334cbf8406 0x13f45ab4e67838a 0x1f343618a8a96af 0x1d241ac8e449d33)) (q (w 0x10c42ff4e9b8616 0x2a9c4b68b089d3b 0x3432584cd3b16da 0x1b247014b6d8aea) (w 0x81420e86649a77 0x27562aa89d49c07 0x2b4a509c3311425 0x2142ab4ad38aaa))) (q (q (w 0x211a74fc13b026e 0x211e1aa83e310aa 0x2d7256dc0e115b5 0x21409c4ea18d96) (w 0x16ac6e98b5a9d47 0x18626e9c7430aa2 0x17343014ea58952 0x3aa63b5870a9d4f)) (q (w 0x1862755c46f0b35 0x296a756c4e50a9e 0x319663284930e02 0x2d42757c4bb0c0d) (w 0xcc45f24b518cda 0x37f608e8dfc97cb 0x1bba758c02f07f1 0x26ba759c6ab09be)))) (q (q (q (w 0x16bc5a049af8a9a 0x70c27486169683 0x1d0c2a18b5a9d6b 0xdbc5024b5b89f2) (w 0x147c3a38bf89d6f 0x39325fcc52102fa 0x1f246d64e4d8906 0x3a2e3e28e8a9b5b)) (q (w 0x27ca6f6c5531bd9 0x15346fe49f38e96 0x3ade3e98eb69bfb 0x22b25bdc54f16f5) (w 0x1f2c5d748ad8aaa 0x31ee3368c7a975f 0x2df265ec7411979 0x1f147004b7d8aaa))) (q (q (w 0x39263458e489c03 0x391270bc3671c2d 0xc3c7194e458e92 0x32fe3458cbe9c67) (w 0x27da442c5a31109 0x1cf445349f78a9e 0x2e263b98b88914f 0x2a61ac66d1869)) (q (w 0x163c4b5400b8e96 0x2fee0d28bfa92d7 0x28da4dfc54d137d 0x314c4cb4a378e72) (w 0x22363e4888c932f 0x287a451c7cb1145 0x1cdc5564a1f8e7e 0x30266238c089d73)))))) (q (q (q (q (q (w 0x30aa658c75b1961 0x1cec5304c2b8e6e 0x33be3a58cee94c3 0x33ca555c6f51555) (w 0x1d145e44cf38e1a 0x35160168d449793 0x3232584c7cd1611 0x1d4c7254c8d8f9a)) (q (w 0x224e39e88929c97 0x323a660c7451981 0x9446334c8f8e6e 0x18a63c4862898cf) (w 0x35823c4c75b18ed 0x1f246964c778f9a 0x35863458e469a5b 0x199a683c72d1a0d))) (q (q (w 0x38ca331c6630e32 0x13f4005466785be 0x38ce3ab8e928017 0x2982615c58f1855) (w 0xc346a24a6188de 0x323e2c78c8e9a8b 0x31da633c73518cd 0xb466e4c778e8a)) (q (w 0x19ec4ab4e4788aa 0x160c2304e938cea 0x1cf431a4ebb8aee 0x37fa75ec61d03a2) (w 0x1c8431e4dff8b66 0x16e43d087a31896 0x11a231ec10f06ea 0x8ac22586ed0d9a)))) (q (q (q (w 0x12140f883fb045e 0x1494181824d005e 0x1ddc3ba826d0a42 0x312c3d187210e46) (w 0x16e4087837513f6 0x2cc469e422b8e86 0x112e3368ebc845f 0x22a453f8be5114d)) (q (w 0x1ccc17849fb8cf2 0x3afe61882189a7b 0xbca760c89b0d81 0x1f1c5274ec383ae) (w 0x361e3e58d869d8b 0x1e8a763c6230e55 0x120c7584ec9890a 0x144c72e8eba9d97))) (q (q (w 0xfea766c73f14fe 0x2ce46dc802f0c76 0x3a31dc10b0e96 0x101432a4ecf80e2) (w 0x1e8a769c61d1da3 0x183a76ac6ad06e6 0x3ad276bc4e50a9e 0x144276cc5eb0a96)) (q (w 0x223a76dc7050de6 0x6fc30c46f38de6 0x1f5c272854f0b5a 0x5240c98324911f) (w 0x47400741498ede 0x23ca76fc11f1dbb 0x240894ee18cf6 0x11142904113801a))))) (q (q (q (q (w 0x1502222ccd50a4a 0x143a771c75d09fe 0x352c772c4610afa 0x2a642874ee78fce) (w 0x1ffc0784ee98b1e 0xc3c74f4eeb8fb2 0x3bbe12881da9ddb 0x4ea699c1071a65)) (q (w 0x38b2778c11d01ee 0x2ac6085874b1562 0x384a779cb211289 0x42c3a589f30a8e) (w 0x7d410189511de6 0x24bc55389cd0466 0xb7438e807b129e 0x78c17f836706d2))) (q (q (w 0x4443948e790216 0x7140a04ef3861a 0x80c7094ef58aa2 0xef45a78233154e) (w 0x1d2c0a08d77027a 0xda438e807b0012 0x42c0f182ff06ce 0xc3408887291cf2)) (q (w 0xc424580969c27 0x32444a640318a2e 0x24da04bc8d31296 0x122e49a88cf1922) (w 0x23644ae8c9112bd 0x12ec04b848b1a82 0x80c14c87bb0dd6 0xfd435a8aa70cd6)))) (q (q (q (w 0xc429283d107ee 0xef41df8233047a 0x1d2c0ce81c10766 0xd94391871d00f6) (w 0x78c17f836706d2 0x4443948e790216 0x25e2018c547061a 0x24d44a5895d0b9a)) (q (w 0x13140d68608812f 0x1a4456045178b1a 0xc45a781369a83 0x384c2a38d411de6) (w 0x2403d81e3167a 0x1492018c30d0216 0xb341194d418b7e 0xc1416f800f00a6))) (q (q (w 0xfec2924e138e96 0x1dfc232856b1de7 0xd641b4874b1612 0x17542e7894c8ad7) (w 0x3bde3a789188eff 0x233c58481a30915 0x1dfa245c36706d2 0x392446c4ef99612)) (q (w 0xd9c4698aa712f2 0x3b1a77dcef916e2 0x2a9c5848e490ec2 0x3b1e77d848a8ec3) (w 0x151c3a5856b0ec1 0x4a470982f9024e 0x42c18680310aa6 0x257477c897885f3))))))))) (q (q (q (q (q (q (q (q (w 0x122c3458ec71296 0x3c02982cd1b96 0xc418682f909fa 0x4541b485470aa6) (w 0x8ca17cc129024e 0x7940078053139a 0xc3409482f90cce 0x2a9a094c3590062)) (q (w 0x4dc1de82330402 0x199c0f2800f00e2 0x4a4018830d0216 0x122e2c688ca85f3) (w 0xda448b83670c06 0x1d863dd856b8efe 0x16432e84b1084d 0x8046e58761053e))) (q (q (w 0x197638d8721001e 0xa7c366842700b1 0x11942b48ef2853f 0x1efc2b547618be6) (w 0xa7c15080a10ec2 0x3c72482010e96 0x2a9c2a385530cba 0xbe41ac8031139a)) (q (w 0x4dc1df83b3033a 0x2860858129061a 0x554232856d1de5 0x28414fc4fd0fd2) (w 0x154c018810b0e96 0xbe4094836706b2 0xa7e3a5829e8143 0x243a2b5c3fb1a81)))) (q (q (q (w 0x1634461465d8ea6 0xa7c0074761915e 0x4a417c80a100e2 0xc4085835906ce) (w 0x31fc1e240a18aa6 0x246459480968253 0x45418683c50702 0x3c0388e49026e)) (q (w 0xc3418182df0aa6 0x1f4c166874b0216 0x25e2a387cd0efe 0x131449a858d119d) (w 0x70430187610c0e 0x1dfc04b819d036e 0x154c01887d30f9a 0xc0c16e824d0a8e))) (q (q (w 0x1d2c08582ff03ba 0x15aa04bc30d0142 0x164213846308ce 0x1dfc3014059801e) (w 0x1644f88575053f 0x4cc4b6829b1c92 0x2a140ce81b7024e 0x93404b89d3078e)) (q (w 0xb7c16e81dd059a 0xc0c17f87230e52 0x42c3a580a11b52 0x151c2a98031061a) (w 0x80411940599222 0xc46e5800e812f 0xef411681408143 0x284042800a824f))))) (q (q (q (q (w 0x16409381e50476 0x932050c10b061a 0x3c03889cd012e 0xc141b2835905be) (w 0xc34085874b05fe 0xa6454540978062 0xda41ac83bf049a 0x89411081dd03ca)) (q (w 0x42c04b82230282 0x2dca093c059061a 0x49c1818d790a7e 0x1d2c111813d00a6) (w 0x25c02c830d0216 0xfec0388a30824f 0xb7c6dc8523001e 0x42c3a583030e52))) (q (q (w 0x79402c8031061a 0x1dfa112c127012e 0x1c8438d85c30f7a 0x234c661894a85f3) (w 0x18ec27682f90a5e 0x244408f865d1462 0xecc0ce836906ce 0x4f408a8141077e)) (q (w 0x49c11280a10462 0x164186810b012e 0x3c518800a85f3 0x894050823105f2) (w 0x16404b81e5024e 0x22ba018c30d0062 0x184a02cc1a3034e 0x16c430a40979d4a)))) (q (q (q (w 0x17b430a40a189be 0x2e2c0054127899a 0x15c29c422581fe 0x12c29c405380a6) (w 0x106457a42f9808e 0x175c3d543bd8ebe 0x218c20843bf8ed6 0x15ae33c843a884f)) (q (w 0x18ee27084d508d1 0x1fa6303846f0c05 0x279a4a5c5690be5 0x1bf455a4af5897a) (w 0x2ad633689148dfb 0x20fc43f4c7f9226 0x386a709ceab1a83 0x15a42fa4ea58716))) (q (q (w 0x315e3428c569d8f 0x30bc3f2882503f9 0xabc4f341fd819a 0x181c3f48ef3982e) (w 0x3bee04f819a9df3 0x1a8a77ec1190a5d 0x187475e863308ea 0x1faa77fc1d10e7a)) (q (w 0x1f9440d4f018fb2 0x202c6204f0383b2 0x31063f287df1062 0x1ec2782c5dd0f61) (w 0x21be385886f0b9a 0x1b92783c071027d 0x2942784c6ab09b6 0xd6c5804f0b8926)))))) (q (q (q (q (q (w 0x3c360dd83ca9603 0x3c3e27286a50ddd 0x16f2764c4831d91 0x3c463cf87a30eea) (w 0x34c2789c1d105e5 0x8411a4ea19d42 0x1c343ce4f158476 0x257a78bc7731576)) (q (w 0x186278cc74f0ea2 0x5f278dc1c50a96 0x198a78ec27304e2 0xbe409c4f1f953a) (w 0xbe44d14f21823e 0x165a791c11f00a6 0x3c0a2cbc83b10f2 0x3c0e17782f1002e))) (q (q (w 0x1dc15d808d017d 0x34661868d189e4b 0x1d3c2ee84010a55 0x101c72e886a9e4f) (w 0x15345204f29880a 0x3cb60668eea9e57 0x3cbe2e585c510d1 0x1afa798c7571429)) (q (w 0x3b45624f3384fe 0x1cfc6cc4ac58b26 0x3cd61e98a509b33 0x147a79bc5851b79) (w 0xfbc0848f398aa6 0x2c5e0fa8b169e77 0x357279ec5850a21 0x12c2144f3f8b9a)))) (q (q (q (w 0x3d0e34186609e83 0xc0c6bc87291671 0x3d163a5810b1a86 0x3d1e33080570cbd) (w 0x3d26434885f0821 0x20c27a5c5db1605 0x39e45584f4d8676 0x3d3e0848ef49563)) (q (w 0x1eea733ce670061 0x1f9c2134f518eb6 0x190472a863e884f 0x3d5608081369ea7) (w 0x3a698c75b1a61 0x3e409e4f5781f2 0xe2c1d34f59823a 0x2cae59585249eb7))) (q (q (w 0x1f9a7aec2eb0a29 0x3d862308f5f822e 0x3d8e12b825d0c65 0x3d96199833f1065) (w 0x3d9e16a82d713f9 0x218a7b4cdc31c21 0xf5c75e4f6b8fce 0x3dbe0e7821e9edb)) (q (w 0x1e32780cf0100d1 0x376a7b8c7670afa 0x13bc4b48511022a 0x3dce4fe82189bb7) (w 0x37227bac1a5075d 0x3dde1068dc980ae 0x1e3a7bcc0570419 0x15e45814f7b8eca))))) (q (q (q (q (w 0x3dfe0e482ec9efb 0x4fa7c0c1050275 0x1442154f8380da 0x3e161c08c7c80a3) (w 0x334a015c02b03dd 0xb5417741ef8b0a 0x174435c87aa9f0f 0xf5c2be8cac9f13)) (q (w 0x3e36329821a9f17 0x3e3e0e682ab043d 0x18d260acc150995 0x2d427c8c1d307be) (w 0x321a7c9c1fb081a 0xc544e24c87870a 0x1d9c2ad878c9f2b 0x1da419d878e9f2f))) (q (q (w 0x3e6e16a83249f33 0x20c27cec5830c11 0x3ba21c2c389070a 0x3e863968f9f89de) (w 0x11827d1c0230a3d 0x16cc6cf4fa5893a 0x6241d44fa78faa 0xa40be4fa9832a)) (q (w 0x3eb60d283a89f57 0xaac15287e915e9 0x3ec60ce8c9c9f5f 0x22a27d9c1031dd9) (w 0x1bfc32b4fb587ae 0x3ee624b89e69f6f 0x181a7ddc065087d 0x16242614fbd80b2)))) (q (q (q (w 0xa0414386568987 0x368e2a68da29f7f 0x7441eb86f314d5 0x2fec25f89e68de7) (w 0x3e060db8f8094d7 0x36fa4d2c3d71349 0x1c245344fc18362 0x3bc3ef4fc39b32)) (q (w 0xec022821c9f8b 0xd141c24fc78822 0x10c7964fc9875e 0x1d4c4b4852b1f97) (w 0x3347254fcd89de 0x201c42f80f11f8e 0x87a7e7c46110d2 0x87a7e8c01103a6))) (q (q (w 0x57c1d34fd38036 0x3dac7374fd5875a 0x3f5e3e38bc69ed7 0x295c42b83851e09) (w 0xc5c1d34fd987c6 0x159a7edc82f063a 0x12743604fdd8642 0x30d41088af916a2)) (q (w 0x30c444b88a11836 0x21641f18ee496a3 0x8640e68b029dcb 0x12744d84fdf95f2) (w 0x16627f0c5dd0a56 0x16627f1c83f10fe 0x39bc2954fe588be 0x1cc42be8c9e9fcf))))))) (q (q (q (q (q (q (w 0x124c2bb8868993f 0x181c29587e90c06 0x18227f4c4ef0ea6 0x1042530cebb14c2) (w 0x3fae43184611f16 0x143a7f6c69d0f1d 0x3aec2308fef87ba 0xda472b4ff18fce)) (q (w 0x1c0c7ee882e9caf 0x3fce18e882e9fbb 0x86c10f827903fd 0x3fde2d884689feb) (w 0x2f227fcc0450435 0xefa7fdc3690faa 0x21e42cc4ffd8ea6 0x76c120882e9fff))) (q (q (w 0x1e943b187aaa003 0x37fe3e88dfea007 0x2462802c95b12aa 0x401e48988cb1c02) (w 0x2244804c7691d29 0x402e2be883b13ce 0x7fa806c7690f1d 0x3bbc0ed821d047e)) (q (w 0x209c7fa500f9fea 0x194c24e84612023 0x40563e78910a027 0x405e41d900b1ffd) (w 0x2372804c3372011 0x277469283750ee6 0xea418c8196a033 0xa94651809f0706)))) (q (q (q (w 0x40763b8870aa037 0x1f94410881b201d 0x401446e501f8fba 0x267448c500592c2) (w 0x3bbc10e499d922e 0x10d46a550218436 0x3f241d650238026 0x40966288fc99946)) (q (w 0x1ec2813c34105d9 0x12744f350298ca6 0x102c4f3502b9362 0x40be3f2882ea05b) (w 0x17743b28f9f08c1 0x19547fa50318bae 0x279c41484a11042 0x40ce10d821f04f2))) (q (q (w 0x40d619f81d505d9 0x278c3d8855d1f49 0x40de3f28fa5870a 0x26c459482872055) (w 0x2dd4678800ea057 0x7409c817d00e6 0x6e408187451cae 0x246c4668927136e)) (q (w 0x2d2447b8cf19242 0x4542ae857f0afa 0xf5c312857512d2 0xe9c7c78384a073) (w 0x40940d5816300d2 0x118443287f31946 0xd1c7f6416398a2 0x20ec0b18ffe9fdb))))) (q (q (q (q (w 0x7fc0e6821882c7 0x31444128fa51946 0x3ffe3e889d49f4b 0x58c24e838b1e09) (w 0x14ac02184731212 0xf7c4b484ef0ea6 0x309c208416387ae 0x21a43f3885f01aa)) (q (w 0x26c43b2849d08c2 0x40e40b1903b8086 0x1d4c295851108e6 0x144c1eb83df12d2) (w 0x3f6a0b1c73109de 0x3543f287e716a2 0xe9a7edc61d0e16 0x90c11f828106ae))) (q (q (w 0x1a4158821903fe 0x209c3f9862b1fea 0x2174431870b1086 0x3f6c213841101aa) (w 0x1d4c29588438086 0x15d408a8cf108e6 0x2c342344cf18c4a 0x15543e381b9012e)) (q (w 0x2a4448289071192 0x15fc2be8cf111fe 0x1cc422f85590aba 0x18942ba896909de) (w 0x2be2678c3d707be 0x303c3608c350422 0x14442398f60981f 0x13bc28983df0086)))) (q (q (q (w 0x13942274fdb8e62 0x24542aa90398d12 0xffc1e8903d952e 0x189427787530a56) (w 0x144c6788fdb0816 0x25a40b187310a22 0x244427787530a56 0x2e8c81c895e82c7)) (q (w 0xf5c31283d11372 0x155468c8d1699e3 0xc340e28ffb0f82 0xda43e98bc89a2f) (w 0x4541868d1712a6 0x3ffa68bc62512d2 0x2a4468cc9051416 0xe6c3128d1711fe))) (q (q (w 0x40c1b38bbc9a2f 0x232c7edc30d177b 0x2ef281fc1c51ff7 0xc3481f88d51422) (w 0x179c2344bbd8736 0x25cc30984d9207f 0x241c2aa87cf024e 0x2ef447f8a911416)) (q (w 0x345c597857d2076 0x14ac4b481630736 0x144423985750ea6 0x144c1eb83df0c4a) (w 0x1c2a0b1c73109de 0x15741df84110c9e 0x6ac034497388be 0x16642059025201e)))))) (q (q (q (q (q (w 0x1fcc43e897314ae 0x214c40f885b103a 0x354428885910ae 0x10c2398d4b07c6) (w 0x403a0d5c7530a56 0x20ec43488151046 0x1a9434786ee90b7 0x86432981fe90fb)) (q (w 0x345e08b8d4a977b 0x216a81dc827201d 0x41062008435080a 0x295c21a8405201d) (w 0x410e2308827103a 0x4c00d8f8d1e91 0x26c424e904307b2 0x205481d50458afa))) (q (q (w 0x6aa40ac61f10d6 0x11cc5a4855d2082 0x24243a9852b0086 0x6ae27789690e62) (w 0x20ac0ff89732059 0x21844148821105a 0x242462882ab1946 0x6c10f821b04f2)) (q (w 0x6ac00183d90026 0x14ac02184730e62 0x41144b484ef0ea6 0x1d4c295804308e6) (w 0x345a0d5c96909de 0x216a415c04308e6 0x35440a870b0aba 0x10d42028815a03e)))) (q (q (q (w 0x13bc415c82b0802 0x245a42dc04308e6 0x1dcc6924973a00e 0x241c48087c7205b) (w 0x15fc4b9503b920a 0x2bbc1c1819a92e7 0x1ff42cc809f0342 0x20ec23089e710f2)) (q (w 0x40ee81d88fea083 0x86c328901110d5 0xe0c0a2819a90d7 0x21ec41485990342) (w 0x127c2058ff51042 0x9e402189732082 0x87c15582b10436 0x25443428e5292e7))) (q (q (w 0x40464a7892f12aa 0x6c48489732075 0x25a4398885b0026 0x1d4c29584730aea) (w 0x405a0d5c1ab09de 0x216e2be89e7066e 0x20a24b9c3372019 0x3fd441088892012)) (q (w 0x9e4155885b0816 0x4c00d821f0436 0x1cc4484882b08e6 0x10c23984ef0ea6) (w 0xf642008a509057 0x6ac597882a9113 0x14ac39885110a26 0x58c4b484ef0ea6))))) (q (q (q (q (w 0x207432890208357 0x3542ae88590e16 0x11cc6a58a5707c6 0xda448b482b8086) (w 0xc340e287d7079e 0xda43e989dca013 0x4026804894f12a6 0x402447f8d1911f1)) (q (w 0x346600d821f0546 0x25a42ba87311056 0x14ac20584050736 0x3ff2415c4ef0ea6) (w 0x3542ae870b0c9e 0x20ac009902314ae 0x11cc39884050816 0x13bc3a9852b0086))) (q (q (w 0x2074807482b92d2 0xf8c4288859103e 0x205240ec39b1a32 0x1cc440e83d90802) (w 0x11cc2ba84ef0ea6 0x45c811481d8086 0x10c239882b103a 0x25a427787530a56)) (q (w 0x20ae4ce88f4903b 0x1f541e74d198aea 0x207468c500986d2 0x6c7c68410903b) (w 0x21a4821885f07b2 0x14ac02189b1093a 0x34664b484ef0ea6 0xd9c6b990151231)))) (q (q (q (w 0x232c50881031c2e 0x3e3647a839b061a 0x15f423985751a32 0x26c47c64d19903a) (w 0x4c21a8a57093a 0x2074597857d1a32 0x144c23985750356 0x1d4c29587310a22)) (q (w 0x40da0b1c16309de 0xe8478241ab8fce 0x279c249849d0c0e 0x279a1d0cc51054a) (w 0x20b240ec40b03f2 0x3c141c48d199c72 0x87440e8f49093a 0x24246288f8f0742))) (q (q (w 0x13bc3a9852b0086 0xe8271cc57712d2 0x388c03443a18556 0x3aec40e87f31ec6) (w 0x1cc430e840b1fbe 0x3e92711c5770ea6 0xe2403487f30fe2 0x12743038f050362)) (q (w 0xe847118f490926 0x14ac021890918a2 0x15dc4b484ef0ea6 0xf5c1ef84731c72) (w 0x3d2444f8c0e8fe3 0x355a3f9c2a510ca 0x1d4c3f98c0f8926 0x1dc418d8e368fe7)))))))) (q (q (q (q (q (q (q (w 0x1fcc60788651086 0x1dc602187531212 0x1dc23f9c31b0e15 0x1d4c29584730e62) (w 0x16142bb896909de 0x1fc41eb83df0b0e 0x100421a88148ee3 0x11cc277896307b2)) (q (w 0xe8452647f18086 0x20560098fd28743 0x14ac23985770741 0xe8648484ef0ea6) (w 0x249c4668e011251 0x1322421c8f71246 0x6c6ab821f0562 0x20ec52b88710026))) (q (q (w 0x303c711c57708e6 0x1dc43f883a11086 0x13bc3a9852b0e62 0xe862c3858512d2) (w 0x1dc60218f5f1d75 0x124c303819d1ff5 0x15d4277852b0ee2 0x1d4c47a86250b0e)) (q (w 0x6dc7ed477192d2 0xe841ef87709087 0x14ac0218d168ee3 0x38de0db88ca9a2f) (w 0x194c7a44e39878a 0x38e41c087b1093a 0x6c10f821b0546 0x30ec1868d170026)))) (q (q (q (w 0x1d4c47a852b0086 0x16142ba899c9a2f 0x23243b98da69c73 0x38e448289071202) (w 0xe843b887f11a2e 0x1d4c29589690e62 0x15dc239857509de 0x144c0b185870b0a)) (q (w 0x58e27787310a22 0xf221d0c49d2005 0x32023b8c7a113ca 0x1fc63d18c4b0d32) (w 0x3ac2bf859114a1 0x4400b821e9897 0x345e71389129903 0x208c7fa838b2051))) (q (q (w 0x86c15282ab105a 0x10c00880171902 0x5840b38b8c9b4f 0x24246288da71e5a) (w 0x1d4c295804302c6 0x289271cc96909de 0x1dcc48888cb0f8e 0x11027afc919144b)) (q (w 0x242c7c7c401182a 0x232c0dc87cb13aa 0x163c2be89191222 0x32041588f5f122e) (w 0x14342ba8fcd0022 0x3d7e27787530a56 0x328c10e80b900d1 0x66c1c3838303fe))))) (q (q (q (q (w 0x124c24f84010816 0x1f943f688211896 0x5840b2815d0fba 0x10c0668f5f01d6) (w 0x25a427787530a56 0x5963448e5282bb 0x58c71c815d1211 0x303460990069c73)) (q (w 0x303648b8d570926 0x232c3ea830d1465 0x404c4d84f5f9222 0x10c48b858f0afa) (w 0x3f3400880170436 0x13bc29582e302c6 0xa8c7af875312d2 0x38e40b18fcd1902))) (q (q (w 0x1f4c58f4f5f85c6 0x14343988369061a 0x155449a4b1f89de 0xc34625813b0802) (w 0x164c58f8953038a 0x33429580431ebe 0x1d4c4b48e39022a 0xb8c0b180e109de)) (q (w 0x38e60d09024963f 0x14ac02187e51212 0x26dc6ed4f5f8ea6 0x1cc4287805b086a) (w 0x376e27787530a56 0x3d7a7d2c3d308c1 0x143c00c8f2d019a 0x13bc2958043163e)))) (q (q (q (w 0x1d4c171816312d2 0xa1c4164f5f8e62 0x2ca45ff83511fa7 0x346a7edcafd1362) (w 0x3f7e488830d038a 0x40227fdc2a71059 0x3f7a804c30d038a 0x3d7c171816301c2)) (q (w 0x194c4d88934a027 0x1d4c1088ff5080a 0x18bc53287c0a02b 0x405410d90210c4a) (w 0x4ec09b855500b6 0x1cc42878115038a 0x13bc3a9852b0086 0x30a47e947c192d2))) (q (q (w 0x254c4d88b2917fe 0x1f063a987310f82 0xbfc1988afd122d 0x4dc02d821f0392) (w 0x3f4e1868115038a 0x1f047e98fdb12a5 0x1f74410873105c6 0x1f7c18687e51036)) (q (w 0x13bc3a9852b0086 0x3cb47af901312d2 0x143c29580190086 0x1d4c3988969019a) (w 0xb8c0b180e109de 0xcfc17647c1963e 0xe7437e4b1f8396 0x6c17982ed043e)))))) (q (q (q (q (q (w 0xa144164f5f8026 0x1ec4175833f0432 0x1f94651838b074e 0x3f4e07780e70fbe) (w 0x2c7c2398f5f0355 0x38e20d5c7310a26 0x10c6d38f2d0fca 0x58c47b8c51019a)) (q (w 0x13bc3a9852b0f82 0x94c1764da792d2 0x1db45f94e398396 0x38e4601882c97e7) (w 0x12743b584609ebf 0x408a7edc7b10f5e 0xbb410f87071ec6 0xe3c41681cb05e6))) (q (q (w 0x3d7e5f98f5f1fb6 0x3d7a809c255043d 0x1cc4288851308e6 0x14ac02187e70fbe) (w 0x3d7e4b484ef0ea6 0xa941ce88331fb5 0x1dac24e8fe2a02b 0x87280bc9e30f62)) (q (w 0xf8c21a840503fe 0xe1441688571046 0x366480a90170712 0x45c7af501598a2) (w 0xcc4713502592d2 0xbb449089232053 0xc0e783df0356 0x14442898575204a)))) (q (q (q (w 0x13bc29580430e62 0x389a81bc75312d2 0x248c416827706ee 0x41062d981d10396) (w 0x18dc454825d06a9 0xbbc1c786fca087 0x41164228355105a 0x13a43e886a50dd5)) (q (w 0x2ef415182ad116e 0xbba5dec23f0d6e 0x2ef43d587032052 0x41048218923208a) (w 0x10c398850d17e6 0x1e044b484ef0a56 0x23342d988450ea6 0x3ffc48d4bbd81da))) (q (q (w 0x2fcc8208ff5080a 0x28442d98bbd1bb6 0x13bc2958043119a 0x2ef6076875312d2) (w 0x2ef46edcc511fa5 0x39c3ee88210fbe 0x13bc3a9852b0086 0x2ef681b80ef12d2)) (q (w 0xf4c4448f291d51 0x3aa607384ef07ae 0x40dc5de8ddb1241 0x1d4c29580431b4e) (w 0x407a5dec96909de 0x113a6d3c01907ae 0x376e2aa84e50d1e 0x1a8a3e0c7c111e9))))) (q (q (q (q (w 0x224c1768fd384ba 0xcc468b501f83a2 0x40940e783df05da 0x1cc428885750a26) (w 0x155454b502989de 0x118281bc1c50272 0x86c2058653077e 0xf7481b805b1fea)) (q (w 0x22a21dfc6250ea6 0x2f9628788a717ca 0x13bc39881d1077e 0x376c46743bf8faa) (w 0xdbc2d98d16a083 0x3aa4820c9132082 0xffc3a9873107a2 0xdbc465504581da))) (q (q (w 0x345e28785751a2e 0x3b439882e9208a 0x3bc3ee8821077e 0x10c0708e5d01ce) (w 0x45427787530a56 0x10147fa504592d2 0xf448209047886a 0x20841df80ed07fe)) (q (w 0x397407380ef0fba 0x1d4c295804301c2 0x345c4b4811509de 0x45439883bf208a) (w 0x208472e80ed01c2 0x14ac02180ef0fba 0x39c4b484ef0ea6 0x2e478043bfa052)))) (q (q (q (w 0x27ee1eb89fa9a2f 0xefe3e083bf1779 0xf7c17982d71ebd 0x1cc4277851303a2) (w 0xefe1df8910977b 0x14ac0219015124d 0x1444289847312d2 0x1cc4178875309de)) (q (w 0x15f419d902aa02b 0x3d7c16b82f1202a 0x14ac0e781d10396 0x1cc4288851308e6) (w 0x40aa80ac75309de 0x6ac493857d069a 0xbcc17682d705aa 0x1d4c2958043202a))) (q (q (w 0x1444289847312d2 0xd5280ac4ef0e62 0x194c40e89b10afe 0x1f8c41188411fea) (w 0xb5413c8e39105a 0xbcc176821b043e 0x14ac02181cf0026 0x144c23989690ea6)) (q (w 0x40a627787310a22 0x405680a839b204a 0x1274434857d0acd 0x2ca44d88ee90322) (w 0x39c3ef89170eca 0x10c398901501de 0x1d4c4b484ef0a56 0x21921dfc3bf0f82))))))) (q (q (q (q (q (q (w 0x1bf43d58ff3093a 0x208c7fa47c18e06 0x3fce10d882d103a 0x1ec480ac1870c0d) (w 0x25944b18653182e 0x3f6c24990148ca7 0x2084413883d202b 0x3fcc15686531fea)) (q (w 0x2f6c601858317e6 0x5c640821b0a1e 0x39ec7e680110032 0x1d4c398852b0086) (w 0xefc0b1896909de 0x25944b18a568ca7 0x1db418a87aea04b 0xe1414287b08edb))) (q (q (w 0x10d46018355043a 0x3d2443289e71092 0x16142c185771d76 0x3f64423502b8eda) (w 0x1db4815849d0802 0x3d7c16b82f1204a 0x14ac02181cf0396 0x15dc2898a6912d2)) (q (w 0x14442c28bbd0b06 0x211e3a9873109de 0xb5c0d590291ebd 0x10c288884705e6) (w 0x13bc3a987310a56 0x405475d41ab92d2 0x11b47ed48478b06 0x143c30185ff030e)))) (q (q (q (w 0x10c0d58e5d108e 0x13bc3a987310a56 0x6ae1df865312d2 0xefe48c902d152d) (w 0x1a0c36186211c9d 0x328c1c383a68ca7 0x1c2c16a82e5105a 0x1014444886d0aba)) (q (w 0x7443ef87e51a96 0x10c23984ef039e 0x411c780821e908f 0x20b44108ca317f6) (w 0x10c3ef87dd0fca 0x117c2af8efa977b 0xe741d18ff30ff6 0x87c13c8ca30562))) (q (q (w 0xb545de80130436 0x2c7c42382f305da 0x245a3fdc04308e6 0x22242be8c53077e) (w 0x73c0e88d4b085e 0x1a8a423c4730aea 0x352c4498f630f16 0x1f7444b8821208e)) (q (w 0x144428984730fce 0x13bc3a9852b0086 0xbcc38382ed12d2 0x15f41aa4f5f8e62) (w 0x1f8c7f988410afe 0x86c10f8e3904f2 0xbb416a8f5f0026 0x11cc3fd884705e6))))) (q (q (q (q (w 0x10c39885110a26 0x25a427787530a56 0x215420083e2908f 0x166443c887f1076) (w 0x21944364f5f88e6 0x405620084051fb3 0x295c428840b0c3d 0x1e1c385901507c6)) (q (w 0x2e27afc4731ebe 0x40a610e8069098e 0x100480a88652039 0x25a408b8846a03b) (w 0xe92423c1ab02c6 0x8741c38f01034a 0x1f943ef8ca3105a 0x40ac1c18324a057))) (q (q (w 0x1c2c794886d0ca2 0x1f94277855d0abe 0x72c0e880ef01ce 0x40aa820c2eb05d2) (w 0x3ffc498502b93fa 0x253c46b81b9129e 0x26e40dc80969fff 0x1dd44aa88dd08d2)) (q (w 0x3ffe7ff8d25205a 0x221a822c1b913a9 0xbbc38583330aba 0x232c1b78908a093) (w 0x163c2be8868a097 0xab61568ffaa09b 0x3fee4a785b311ad 0x413e49785b3119d)))) (q (q (q (w 0x4146352868f0c85 0xb9c651825f2055 0x248a829c7e505aa 0x3bea82ac94f206e) (w 0x40dc48450578366 0x3c0410d50379222 0x1f7c41682ad04f2 0x3e1e19d8f86a0b3)) (q (w 0x90c18d8c2703fd 0x416e7808ff4984f 0x41761c183871059 0x26c1418f010439) (w 0xcd40ad882d0336 0x1f7c82e81a1074a 0x248c6ed891aa0bf 0x376c48950619242))) (q (q (w 0x10d46d350639216 0x20ac4844da7880a 0xd4419e882ca0cb 0x67c05c818f02d6) (w 0x87c10c8f0103f2 0x26dc81c433d8fbe 0x40e6490891b124a 0x40f61e8903d1221)) (q (w 0xe9c23782150881 0xbac820905d0b32 0x397444180ed0396 0xe1c0ff50678a1a) (w 0xb9c6518219074e 0x419c824906985aa 0x3ca42028e5d09de 0x1b047db8324a093)))))) (q (q (q (q (q (w 0x328c0bf842720cf 0xea422d8211054a 0x410482e8599074e 0x1f7c0e582e905d6) (w 0x228406680ef0fca 0x3b40218e5d1106 0x3f9622d8fe4a083 0x69438582e7075d)) (q (w 0x87c10c8f010ca2 0x41741998f9aa0d7 0x157c83582ab1946 0x3e6e3f287df0aba) (w 0xcfc1998ca31ee5 0x11ec23c905305de 0x109c3f28f9b0b32 0x13bc82490411fca))) (q (q (w 0x1f7c07687530e62 0x208472e88830fca 0x33402180ef0fba 0xe9c8068ca29ee7) (w 0xbba7cdd05d0d42 0x102c7cd81cb20d2 0xd0c64f858f08c2 0x1f943ef87311ee6)) (q (w 0x1f744108e5d112e 0x3dce066804301de 0x31241a1833f0d45 0x3dcc0e888a71152) (w 0x397444b87310a1a 0x328c1d34f738086 0x1c2c444905d0ede 0x411c0e582e905d6)))) (q (q (q (w 0x1f7c2778f2907a6 0x3bc3ee88210fca 0x8440bf90669f37 0x40ac1d383a90486) (w 0x72c17482eb20ba 0x2ef2815c0cd0fbe 0xbbc5dec33f0666 0x11dc213902b20a6)) (q (w 0x3e6c6a5845b08ea 0x397445080cd01de 0x328c8354f9b8086 0xbbc38182d520d2) (w 0x3e6c0e88a7f177a 0x1cc42778f730a1e 0x1f7441087e50ea6 0x2ef6066804301de))) (q (q (w 0x11bc220806520ad 0xc8c2cc8243063e 0x3dce441855d110e 0x3e6e14082830335) (w 0x86413e827b0335 0xe4477d502b9f36 0x157c0a54efba056 0x3fd403281b31df6)) (q (w 0x3dcc38582d505d2 0x10042028f29209a 0x212c72e84ef0a56 0x1f7c408880b0ff2) (w 0x3b407787dd1042 0x61c1454f738a1a 0x874780809b2052 0x66a820c7dd0fda))))) (q (q (q (q (w 0xab413e827b0366 0x2044416904104fb 0x41063ef87f50112 0x85426380b50569) (w 0x52419281872052 0x194432790410486 0x2242ae855f0e16 0x1f7c41b87f50b32)) (q (w 0x3f9421387dd0fda 0x61c05c41498086 0x874780809b0516 0x1c2c327827d0137) (w 0x221c4fe882d0296 0x10c3ef88111016 0x5fc68b821ca053 0x1c2c1928651031e))) (q (q (w 0x61405b4d178086 0x2f404f40b78366 0x195c10980b70336 0x1fe468b86ff0646) (w 0x10c21387df1022 0x194410e40bd8486 0xc7c05c870b1e02 0x1b0405e81870326)) (q (w 0x2f61218043084e 0x61612186c10cad 0x5fe0c3817f0649 0x2d40c9818f0649) (w 0x61437f82b502fe 0x90c05e8211042a 0x11ec23780b5a052 0xba4175814908ba)))) (q (q (q (w 0x20dc45088770396 0x220c7f284270fbe 0x86205ec0cd0086 0x97a0a4c9fd20b2) (w 0x2be057817f8d3e 0x2bc0cd80a902fd 0x3bea054c21f1e02 0x2a4057c2ad0366)) (q (w 0xb9c0a4823f0722 0x20443fc884b05aa 0x66a054c4270fbe 0x2c405582ad062a) (w 0x21ac3288f010432 0x157c05482ef0e16 0x109c3ef85990aba 0x2bc12f40a99fca))) (q (q (w 0xb54173814b0292 0x204440587f91096 0x194410c40af8fbe 0xd5444382530e16) (w 0x2c4055819a82ff 0x194478082190163 0xc5418c870b10d6 0xbbc0bf81858636)) (q (w 0x117423d8479015e 0x3f9421380bd0152 0x1f7c42288971106 0x3e6a054c043019a) (w 0x26c10980b7816e 0x310204dc7df1022 0x26c156827b0366 0x1c2c3b4814b105a)))))))))) (q (q (q (q (w 0x1fd40e582e90112 0x3343ef88111016 0x1f2c4ea890a8137 0x7fc7cd9011033a) (w 0x52c156821903ea 0x24643ef880b07fe 0x1f744108ff51e02 0x13bc3a9852b0086)) (q (w 0x21b404d8f8712d2 0x4134249849d0816 0x3dcc054858f0afa 0x1f943ef8e5d0aea) (w 0x2ef402180cd01de 0x13bc3a987310a56 0x87204dc0ed12d2 0x1dbc416827d016e))) (q (q (w 0xba4044870b0aca 0xf4c82388890396 0x13bc21a84311e52 0x1f7c40887f501da) (w 0x10c07787dd1042 0x1e5c05a40a9819a 0x22840e582e905d6 0x10c21387df106e)) (q (w 0xd340bf40b5819a 0x6143ef88450292 0x109c05a80af05de 0x1174236847508ee) (w 0x143c0548d4b08b6 0x10c0778e5d0136 0x1cc42958bbd019a 0x3b44b484ef0ea6)))) (q (q (q (w 0x90c18a90568137 0x166482180650abe 0x3ed48268ff51892 0x100420283d714fe) (w 0x211440887f909de 0x1e2c7f240a983a2 0x229c75e88a9084e 0x220c07780ed0a1a)) (q (w 0x16c81b40af9cba 0x7443128ff5016b 0x2bc28780e1022a 0x1f744108bbd0152) (w 0x3bc3ef8e5d1106 0x10c0d5809b01da 0x211c4b480cd0a56 0x2de39884ef0ea6))) (q (q (w 0x52412a80b5043d 0x4540e88625186a 0x2a4057850f01c2 0x220c3ee8821177a) (w 0x3b407787df1cba 0x14ac02181ab0136 0x1d4c4238969019a 0x2be05b873109de)) (q (w 0x27ac10d80b11e01 0xbbc61383150632 0x74405480af05aa 0x220c4108bbd0136) (w 0x3bc72e87df0fba 0x211c06681ab01da 0x1d4c398852b0086 0x4dc96909de))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,8412688192242479177875),(14,66498889919009148548333701),(21,810742502202318997),(24,1008923427472842921),(38,122607224676495),(39,13825794191),(40,1035941177416278159),(41,999917878961823879),(44,85771571437601),(55,8560262138234951311495),(75,9445746396616225054880),(77,415979288813396001076315332649),(80,9445746397714998100125),(108,102265387180181),(111,118209647952019),(125,9002857885867424587923),(134,8117540287063193264261),(136,7859141737249454235781),(137,954862087519248519),(147,77380661308244735383117984),(148,3914970574576625371637836923453534),(164,17282053211673979174780475922614108164),(167,9224371956933029240979),(174,2018388960061860836581263073660855387991384085),(177,415979288739577498482359214100),(178,1148544912062988454),(182,66498963579883003948712076),(213,50779570365235191695974441),(247,55617265986633110162939977),(254,19608222563471557371704759905662705668),(274,65289853472986468395065491),(277,9445872501803636400285),(279,126457260343401),(290,220455974060076),(307,77380587606836832189685934),(331,1013428127551529110),(335,1144031959606591520),(342,1783457341564592145),(349,106115355779217),(356,7674624745369370738828),(365,1842004136921817106),(374,32988905898004),(379,900801844728102964),(380,999917878961578119),(383,846777897163456660),(388,77380587377133459514589332),(407,9445881518899099820187),(414,766325601881571758596903408305414313139195418195896877060),(429,106115557081245),(443,139100905914525),(445,9298023808193998979227),(450,1819524072808636460),(464,42041784859015451887492429512637538375),(478,8523409192380991725769),(479,77380587498739441855012933),(481,9482599337519161180296),(490,4612154448320548937801),(519,12027664488512367419431),(528,999917878962151559),(531,30830486416546749686530052),(546,604181237950603220591672991878),(549,463926291520200745),(560,224306412503116),(581,85770296369245),(593,38387453479846891496267846),(594,9445872506202488479932),(609,563003284902903825),(635,119990241451739539671531524),(650,50583239688212),(651,563003284634443793),(655,990910679573102740),(659,77380587570808037050065044),(662,51682885550102),(665,108313439240333),(668,999917878962077846),(671,118211795779765),(688,522469789684899860),(693,454907547729051716),(715,29017651170518961356374044),(774,77681785940487371027021960),(783,213861857525859),(788,309520677154868823049275588645),(797,123709689569425),(798,77380587606841781669765277),(801,1062977070777794724),(804,1153061708313116883),(809,140203236565190),(814,1753207),(817,1071984270166769830),(819,125906229469331),(889,3726625148993387438100),(891,9999908916),(894,69825297104947),(944,9297861653862831333392),(950,572022030170824763),(952,348491185511860379796876932600370304041054),(958,74357940935341590908985522),(959,139652338819167),(964,1148555359436914878),(977,1153060608667254972),(979,9002880406064584867988),(984,69826371108926),(985,1148553159809441964),(991,1153061708313116862),(992,2576158201926111010775838264549394),(1004,213856219611140),(1005,436900846605959197),(1006,216055242866692),(1007,218254266122244),(1008,563017029335293981),(1009,213858904293420),(1010,222652312633348),(1011,224851335888900),(1012,53332622811168),(1015,3252489),(1016,42540427859497475283016244316735316036),(1017,35667591764654508822978610),(1019,3350797),(1021,723424706294752802405955230900028232396199067778241691666),(1022,3350799),(1024,3252501),(1026,3318037),(1027,3350805),(1028,3252503),(1030,3318043),(1031,3350811),(1033,3350817),(1034,468412297619251205),(1035,3252517),(1036,3285285),(1038,2089311044680134223620899460161575),(1039,3186983),(1041,3252519),(1043,3350823),(1044,216057927548972),(1045,990898029350322228),(1046,217707194990636),(1047,1819486138784964626),(1048,222105241501740),(1049,224854020571180),(1052,3350833),(1053,213861052039244),(1054,216060075294796),(1055,220458121805900),(1057,8412706195644597207197),(1059,50778721769967956357619732),(1060,3350845),(1063,633901773084789919550507647136),(1065,3252549),(1066,3285317),(1067,3318085),(1069,1393954482543712550708968228298584932986748956),(1071,3252551),(1072,3318087),(1074,222657145061452),(1075,218259904036963),(1076,217709342736460),(1077,257521754969624567618824372230),(1078,222108194734179),(1079,36538923740107435077656454036465512214335140085810),(1082,3318097),(1085,3219805),(1086,9445872502353056833712),(1088,3318109),(1090,9445872496856035664072),(1091,15053110685878018850874),(1092,1825632291587963895034968969199622),(1093,3252585),(1094,77078355922228152618000549),(1095,1013427027637182621),(1097,3984965149811403989012),(1100,1765480330611507246),(1102,140203773345996),(1105,9408979012007151444116),(1106,4949474988140540958171541778694204),(1107,3984965149812410720297),(1108,3837377668281373466665),(1109,140202833862860),(1110,127008694149255),(1139,633891797232867035848850964520),(1140,9371909852130196578344),(1149,81919253839900),(1189,1008928926910300366),(1201,463922444504809545),(1202,463924093772251215),(1203,572025880072405054),(1204,51682885672982),(1205,68726255427661),(1206,140200686117036),(1207,69825297276990),(1208,69823140833611887920095368),(1209,563013732344012859),(1210,1098984424098644125),(1211,9408812373322977894598),(1212,463922444504735766),(1213,959377234770149510),(1214,9445881522748330311893),(1215,50583374045204),(1216,9408852906269715611798),(1217,572025879938170940),(1218,73752444949314405024301189),(1219,7969952822025367494789),(1220,1067452076055625780),(1221,9445872512251077689564),(1222,101716972797992),(1223,4353927054535982620742),(1224,9408979022452780179644),(1225,990910679573217461),(1226,201766424133708),(1227,66498004196050638557839424),(1228,9445746397716005191881),(1229,1148557007965880501),(1230,990898033041326204),(1231,77077323035185857238147232),(1232,119303454752840),(1233,64987179143083960426365063),(1234,35062686146501874832449572),(1235,977386677893398592),(1236,73753182891143743537709225),(1237,12953526312),(1238,12415664168),(1239,1040449725517078678),(1240,572025880072536158),(1241,9445602264933595545769),(1242,73752777004220180550230217),(1243,977386678698704960),(1244,1144033610820223048),(1245,572025880072536126),(1246,9445881522748867313852),(1247,1031448024156020871),(1248,14563311688),(1249,9408979022453115945148),(1250,69827377872958),(1251,837769048171552933),(1252,12415565864),(1253,9113790554088039424148),(1254,106115355779241),(1255,833251697265803292),(1256,8117540287063462060180),(1257,9445602263833614033056),(1258,1153045214430568608),(1259,105007722922016),(1260,977366887489404956),(1261,4538421516870707871780),(1262,1153060608197492924),(1263,101709120962600),(1264,1143996227424780340),(1265,69827176415294),(1266,1130508518354239582),(1267,3320765255823988736044),(1268,140203773083820),(1269,3837377660034230853670),(1270,968384434159108228),(1271,9445881513402212679855),(1272,9445872513898734166197),(1273,120960709206197),(1274,47834460618772),(1275,9335065928324669931654),(1276,4280113054991763529764),(1277,633901768398830479986183807017),(1278,31131979875570177766735876),(1279,8560262140434176327816),(1280,105015844151461),(1281,1153060607593390268),(1282,1153060606586618013),(1283,7969952819276588228755),(1284,9445881522746786488477),(1285,810736450055700532),(1286,8560158546095726952584),(1287,4280113056093489889316),(1288,88521222914112),(1289,1153060607592603709),(1290,572022030372397118),(1291,9445872507302470000848),(1292,1139534415481462938),(1293,77380587521269540660576461),(1294,9445872507302470000816),(1295,382843355748802580),(1296,139650796069031),(1297,8523301086745796616327),(1298,1148557005347880988),(1299,73752518749803148616515732),(1300,77379554463061318557016224),(1301,8560158544446727987336),(1302,4686004471161141313558),(1303,972883634532098184),(1304,7416460413525734768776),(1305,9445872482560236716189),(1306,4612235521359775965213),(1307,572025878662783005),(1308,563017030140600349),(1309,454896551270359060),(1310,74357940935342691024781490),(1311,7969952819276588228756),(1312,7969898751338625532049),(1313,9003042551046480740485),(1314,7969822190145429897349),(1315,522463190534496276),(1316,4095636601008770613294),(1317,69823350833184),(1318,69825498456112),(1319,9445881522749001547998),(1320,3320765255821304053764),(1321,2140029502323630850052),(1322,139100905971886),(1323,30226466255621554296102916),(1324,4538421519069932724260),(1325,572010484829143110),(1326,76473561146694288360972484),(1327,69825498578976),(1328,1010190507854859483463891394592),(1329,4949492321115697447244426442874962),(1330,572025879938302044),(1331,76473634987712128990462130),(1332,436895898602479645),(1333,240187571441019951737509085201),(1334,8412616123095850721344),(1335,9445602264932790042685),(1336,77380034150470326601253037),(1337,1153052362061512877),(1338,77380550686333686760734924),(1339,140204578291884),(1340,562985691106377760),(1341,97311141625888),(1342,77380034150464820049575968),(1343,454914145604223049),(1344,114905475416096),(1345,1067421839351775324),(1346,9445602263833815408807),(1347,8412616103304641421340),(1348,4280059002999135305748),(1349,77380550686333686760472748),(1350,1130507418708377692),(1351,74357940935341591244529842),(1352,8412616116498780954676),(1353,4612100396326712680468),(1354,201764276387884),(1355,125357748035653),(1356,4612235521359776161861),(1357,81919790981188),(1358,1040433780048076967),(1359,1026930671908069381),(1360,436899746289025041),(1361,4612208495363965493268),(1362,4612172464368527114300),(1363,106115557138606),(1364,103915996954781),(1365,68725651431484),(1366,4612208486567402569788),(1367,382843355278901268),(1368,564565040962565720007884816552),(1369,9335097462319832473764),(1370,15435898981),(1371,4280081520999218651204),(1372,122602056810528),(1373,9445881522749001547966),(1374,85768417288277),(1375,314473646569875856253933592620),(1376,8560320698775009263749),(1377,563013731270230067),(1378,4612208482717434028061),(1379,9408812373322977427551),(1380,436896998315434013),(1381,936835043887792261),(1382,1139529467276443805),(1383,671100122327326802),(1384,53332622934045),(1385,8301940157860812161172),(1386,680108420758126662),(1387,292766963879641105),(1388,9445746397715198877729),(1389,990910679572062229),(1390,9002984003701568995476),(1391,69827377684545),(1392,1134992872366907445),(1393,562997787881807901),(1394,1153052362061488304),(1395,572013783363952662),(1396,77378373754333815486283921),(1397,125357748199465),(1398,562996688168853533),(1399,2878034374362090676251),(1400,66497856833787026402869393),(1401,74357239914028594649227462),(1402,240187571441019956135555612716),(1403,631417429234200764237563035796),(1404,4353927054535982620710),(1405,4686036008453026578461),(1406,572025877857533981),(1407,73752887558569537844977832),(1408,77379554359465331444269213),(1409,38387490413869084560539692),(1410,35667149065321336745304102),(1411,9445746397715736690781),(1412,1148524020201070752),(1413,77379554481080115515695264),(1414,77380587521266241387438240),(1415,9445746397715736682656),(1416,9445746394417134690464),(1417,9445746394416463216797),(1418,77379554476576516559077533),(1419,9076870067985173766183),(1420,3914970574576625371637837124780126),(1421,846777897163456669),(1422,9261364506677715837076),(1423,292763115857453076),(1424,463926292795432998),(1425,8818075149170713051206),(1426,69827377725500),(1427,121504558719036),(1428,69827377741886),(1429,40545916528978668292919869428718125092),(1430,846777897163235461),(1431,562997787881611284),(1432,126457259827241),(1433,1153060609606852796),(1434,463918595878494230),(1435,562996688168656916),(1436,972894631594852533),(1437,1022420481855627428),(1438,1022418282630906004),(1439,77380587570812985120686244),(1440,77380587521266241387331744),(1441,8302021240249378193558),(1442,1040457422434017446),(1443,3837283095438514528273),(1444,69827176357953),(1445,896281203341713490),(1446,3367251419139847623215925340856402),(1447,14362534021),(1448,67793183675685566520407210787240026153),(1449,9335151509363249086587),(1450,1148553160883183793),(1451,65289853477490068022427795),(1452,287220224957064504800886964228),(1453,1139534415213011092),(1454,139101174472878),(1455,1135011022027219100),(1456,9076870068535266418886),(1457,73752444949314401467441285),(1458,4381515518200857701633400834244630),(1459,138548934615101),(1460,9445881518899099844780),(1461,9298059818841827450941),(1462,121502545141792),(1463,9261364533069014925476),(1464,68725987065885),(1465,963869838073323654),(1466,125355601207437),(1467,287220224957064504802296365062),(1468,8449581680390435315848),(1469,1031448024021803144),(1470,125909182521477),(1471,292763116058705949),(1472,5192923325413826708133835431026844),(1473,623990997887383082222459519124),(1474,9445804950009323200717),(1475,77380587633871627382128813),(1476,77078282130749907755303060),(1477,8449437547607555735699),(1478,69823350931488),(1479,117107988775046),(1480,14295408774),(1481,7969930299079226892424),(1482,8302007721203017785480),(1483,69823350874141),(1484,8486403092793753395252),(1485,9445881513402213130416),(1486,9445881513402145570985),(1487,77380661434359819607212218),(1488,222657480679500),(1489,9371972920119111884869),(1490,17046183999),(1491,35738289143837),(1492,1144039663100477545),(1493,15302459497),(1494,9445746397716005191887),(1495,1148541614803321039),(1496,117112149426308),(1497,8117540287061850898564),(1498,15302295669),(1499,454896551270432809),(1500,9003002017000365129797),(1501,9002857885867424759941),(1503,4612172464368527310884),(1504,3136320334185749331972),(1505,465521072037195040879723323460),(1506,9076766473646993752159),(1507,9445881522749001416894),(1508,633901773084911518939671339176),(1509,752191854459879465),(1510,69825498677280),(1511,7121289990348714803263),(1512,9261373529272213880982),(1513,53332488708128),(1514,106113676836880),(1515,302093037177446991626880196658),(1516,53332421550112),(1517,522470889196527684),(1518,572010485097168925),(1519,572010485097603104),(1520,727940178934465571109608914950),(1521,1148557008100319422),(1522,42540427601980556717682442660882063401),(1523,495453140528414790),(1524,9445872510600199241915),(1525,1026918033095172228),(1526,292760367078309917),(1527,9408812373322977894601),(1528,1139528917520589001),(1529,69826907979835),(1530,69826908004411),(1531,53331616145440),(1532,4462664967283387205360403575185556),(1533,4362461201),(1534,563013731270230075),(1535,563013731270221853),(1536,572024230804594735),(1537,572022030170726447),(1538,9408979022453853921468),(1539,633896634412110201894426558526),(1540,968373434143703104),(1541,4575283472122610548780),(1542,1109621067308462298770098150185098829041523438762204504069),(1543,436896997912928321),(1544,2361444477154332344336),(1545,35062833733974056664997893),(1546,3542180230654153293840),(1547,3320778767723590647824),(1548,8523395679932775022793),(1549,1639378441399271473),(1550,25390246441303524251942918),(1551,9076798001594171465878),(1552,1148557009711120606),(1553,7379562373944026071057),(1554,36876591452319023630884923),(1555,48851522456661506743019208508797411334),(1556,563013731270139949),(1557,563007134804648013),(1558,563013731270271035),(1559,4353900032388126400519),(1560,4353900032388327940143),(1561,4280131071041889673252),(1562,59380540940324),(1563,35667149065323536305479753),(1564,35667149065323536439697440),(1565,869298644079050780),(1566,9445881511203122577584),(1567,4280131071041889673284),(1569,14610258205025279508553),(1570,17249050688),(1571,17247993920),(1572,4280113054993441464356),(1573,28110661603829374198628358),(1574,200664764760108),(1575,37480722140567033904218156),(1576,69825297129531),(1577,141295700901952),(1578,1153061707843354814),(1579,9076870067985376272585),(1580,1148544913740849353),(1581,9003002018100078477460),(1582,8560194582591139094664),(1583,19647221428669554555518988),(1584,103908211408928),(1585,633901773896676362166603358240),(1586,38387748641262869798314016),(1587,563007134804353069),(1588,572025876515348512),(1589,436900846203305999),(1590,108312969494662),(1591,68723839295520),(1592,220702222412103702),(1593,3837359656632179630088),(1594,9335119979764321132676),(1595,9408979023550479794357),(1596,1040449725718405270),(1597,60480052568102),(1598,69827377766462),(1599,15436906601),(1600,468400752277233669),(1601,1144030860094988372),(1602,12953460752),(1603,572022031244599355),(1604,5111771402567281864138860839272596),(1605,9445881522749001441487),(1606,1148557006153965749),(1607,68725181653069),(1608,572025878662610973),(1609,4021840617514677665836),(1610,4021840617514677665853),(1611,1837529677708247086),(1612,121504558489632),(1613,1153049061915754605),(1614,563003286044188704),(1615,68725584339004),(1616,9408947490108965724326),(1617,1819489987478298665),(1618,571992890025566240),(1619,314465183056012789434441646124),(1620,9408947493957323702462),(1621,302085782737004513073710735381),(1622,522468140417458244),(1623,9445881510651621875888),(1624,1148544912331448513),(1625,1040453574143418569),(1626,113261375807631),(1627,70126220906306276918108296),(1628,8523368657784785150088),(1629,604183655912936430039030988932),(1630,1153060608197230779),(1631,1108012515215138985),(1632,9445872513896452366510),(1633,563003286043754525),(1634,1824027674583752780),(1635,131400163115070),(1636,12953534641),(1637,436900845800652817),(1638,7822068058931142991945),(1639,9261364504478491115668),(1640,138544975421525),(1641,55617265986633109827395657),(1642,117110136283270),(1643,981902929958609095),(1644,968391031363379333),(1645,562985690770808864),(1646,574473094970082794893887996036),(1647,8560262142083443769477),(1648,574473094970082798742581878982),(1649,73752444949314404689027219),(1650,65289669010057028514799751),(1651,8523395679932774531204),(1652,9408974512256620175567),(1653,66498484090639526938181777),(1654,1153061709319676109),(1655,7859141737249454276765),(1656,5152289172191679818659719159652421),(1657,633901773785923822537653264552),(1658,35667149065325183559393312),(1659,1067478469435760772),(1660,32946918275626545650696196),(1661,19276016969143894476424433561640673341),(1662,11215841098488600633360),(1663,574473697957081921931403395206),(1664,4353900032388126875727),(1665,1148538315999994054),(1666,9408947490108965724358),(1667,42374132388109497791028127430919815206),(1668,4612235521360849805365),(1669,1076486768202145926),(1670,53332488675360),(1671,515044718053547161499015979150),(1672,436900846606229533),(1673,77379554490087314904653984),(1674,110510717608068),(1676,3763397025106856566790),(1677,76472859994754359898669204),(1678,9335178535360133865692),(1679,9335178535359664103644),(1680,1004367593928802374),(1681,9335065929974743072916),(1682,1153060609606852828),(1683,140203236270257),(1684,8744279165676485886020),(1685,680108421227929682),(1686,77078356160953568625934520),(1687,69827377766429),(1688,9408979019154983493822),(1689,7969822201690503389317),(1690,7969822190145429971077),(1691,4990042280206309504225034221305990),(1692,77380661164111953577476256),(1693,9445881511201511907504),(1694,32988906012692),(1695,572010484694515741),(1696,191870819483724),(1697,972878685320413319),(1698,9482599339721070387333),(1699,51682885648406),(1700,83019436843093),(1701,30225949719762040749342724),(1702,81919790997589),(1703,88517196365916),(1704,53332488675408),(1705,7859159753297432559764),(1706,9003056068993060610221),(1707,53332153073729),(1708,9003074085041173471396),(1709,10219933115482406223945),(1710,572025878461734974),(1711,9076770979996407218326),(1712,77380587570814084632092829),(1713,1153052362329686097),(1714,1148557007496159389),(1715,4575283472122610548773),(1716,9445795942809799827632),(1717,454914145604149268),(1718,4612208486566060204064),(1719,9445746397715736633504),(1720,9445746397715669524640),(1721,633883637721715640168799756436),(1722,75566940623003906559590578),(1723,9003002018649834406021),(1724,73751743860435318383739014),(1725,4685909891720541642781),(1726,1153061707239112879),(1727,53332488675357),(1728,68725987008541),(1729,1013430876733325493),(1730,9445746397716005183689),(1731,9408852909568585629841),(1732,74357719601440902302261449),(1733,9408884439714182586569),(1734,1031427680908943508),(1735,1153061709118496990),(1736,8302034753247350358097),(1737,69823350775825),(1738,9445881514501254799550),(1739,1153061707440578750),(1740,382841706011574301),(1741,8523368657784919343254),(1742,70126147096801536703266948),(1743,9445872506202152771741),(1744,9445872482560236658845),(1745,7933005276386621046932),(1746,77380587633871626241056925),(1747,141571921717750138777988500200609546387462),(1748,8449478083853298245780),(1749,8449581680390569533588),(1750,1148557008569901229),(1751,9335065929974743187604),(1752,76473782561666368001384636),(1753,77379554490087314904318097),(1754,9076770979996205965462),(1755,628947897160002727845331353750),(1756,9002984002601856114836),(1757,9408879927867479834831),(1758,53332622934081),(1759,292768063391268881),(1760,8302007727800557535380),(1761,9076798002144061571207),(1762,53330676531248),(1763,9335151507164830122148),(1764,9076770979996205637767),(1765,8560158541697680457863),(1766,139102651064477),(1767,9445872482560035258516),(1768,121506840191070),(1769,9445872500154369015956),(1770,1130525566757953671),(1771,9335065933273747882177),(1772,4381525419301992269962623283429508),(1773,1031448023216472260),(1774,9445795942808658911401),(1775,9445795942808658780335),(1776,1031445275242733749),(1777,77380661308244735987212496),(1778,9003002018649833898131),(1779,8560262142083443753129),(1780,9445804952206936891567),(1781,1013428677844263047),(1782,125908377215123),(1783,9003056070092773687460),(1784,77378373745326615426236561),(1785,9408852908469007302810),(1786,1153061706366836926),(1787,8781695141207319584934),(1788,9445746397715736690881),(1789,9076798003793396162695),(1790,127008023060627),(1791,1139536614907093149),(1792,1148557008569802909),(1793,74357498236005667703169159),(1794,1062977070777794597),(1795,1049465172316979241),(1796,70126220906302428560302216),(1797,436884902144081949),(1798,65289927291497307614773383),(1799,9445881511201579065520),(1800,4990042282019735149658621567631494),(1801,307037240588872628475169177628),(1802,77380661366800326631866544),(1803,990898033041580186),(1804,4612208489316181753924),(1805,53330676531260),(1806,8560262140434176311432),(1807,9076798003793396162710),(1808,8560302678878136598664),(1809,141574081956681726947967120564956850298921),(1810,1044961020786090148),(1811,1139536614907412668),(1812,140204712960220),(1813,1148557009039925461),(1814,959367887847833764),(1815,1144037465621381325),(1816,5132068673496698013831782027903044),(1817,572025879535558743),(1818,8301940157860812161174),(1819,12953329692),(1820,238717721305751572),(1821,53330676514864),(1822,810740302977540228),(1823,10884011393588319059984),(1824,586853704731496090487578239174),(1825,12147925126),(1826,8449455565305607004329),(1827,574473094970082794893888102536),(1828,1040432680737775752),(1829,47834460635158),(1830,125359158239381),(1831,9408911461862038323398),(1832,1837528577726980174),(1833,1148545463832068262),(1834,887308094182588581),(1835,1139514621720789020),(1836,727944410248868925175312482310),(1837,1139540462862344349),(1838,1842018980395655174),(1839,4612208489316181639228),(1840,123709689569481),(1841,77380587633871626241040558),(1842,4612235521359775965229),(1843,7859218305040592052393),(1844,53332622835729),(1845,53332622778385),(1846,4612208486565254938669),(1847,12027736547755672788998),(1848,69824827367446),(1849,68723839320093),(1850,563003286044024861),(1851,103912372183069),(1852,959382182841196677),(1853,53332622876701),(1854,69825498677277),(1855,69825498619933),(1856,1148544913942175945),(1857,9445881522748867059900),(1858,1139534415213011125),(1859,9002961468658854166676),(1860,9335097462319832539309),(1861,140204712976574),(1862,4021858626415561875526),(1863,1067469673342738564),(1864,9445746381771073061040),(1865,126459138875433),(1866,901258132033147823810859728940),(1867,1013428127954018461),(1868,631425590922509368908993396908),(1869,1031430430090764457),(1870,3579091739247060246597),(1871,554661822953447988319411683476),(1872,9408979023550479843517),(1873,7969898756287098962068),(1874,69825498456124),(1875,572010485164728352),(1876,1416257952659451971430942870031014231900594182),(1877,105181121517887267174752284),(1878,9445746396616023679136),(1879,114905475432480),(1880,954875284611965093),(1881,9445872504003465158832),(1882,1153045214564909201),(1883,139101979811997),(1884,563000536661000252),(1885,1837521980522930254),(1887,292185285143143893822542757924),(1888,1783494729120989230),(1889,4280099517803394138117),(1890,9408979023553500029150),(1891,1144037465621504206),(1892,1153060606586691772),(1893,995412079304810661),(1894,2048763556029139360751868812107782),(1895,92918531563652),(1896,35667370430758769427931209),(1897,35667370430758769629257801),(1898,1153060607593193645),(1899,9445746397716005167305),(1900,1153061707440644241),(1901,54432000286740),(1902,118207634522244),(1903,14429642884),(1904,1144006672785416293),(1905,9408839397120100843670),(1906,67793163373463481372911573572795301892),(1907,170160459294859547969547302448268228739076),(1908,4612235521359306440781),(1909,1918587496001439842308),(1910,554661822953434477520529571988),(1911,10773348927599706152964),(1912,7969961814929628725395),(1913,1825617434191872281639170223775790),(1914,8301994206005149466760),(1915,2080887),(1916,16118796218247631997453358877349625888),(1918,531476438915366919),(1919,901257829137551587253078556713),(1920,2656412220204165152772),(1921,2353007120167293719528285115924486),(1922,572017631654699070),(1923,7969822195093433663623),(1924,9445872507302469804233),(1925,27203819656181702929203204),(1926,77378373754336014173970577),(1927,77380587552798586946789552),(1928,5192923329947888899567644306800796),(1929,4280099517803394310164),(1930,8560118009301034123397),(1931,77380661434355422500454590),(1932,17047535735),(1933,9445746396616157954241),(1934,8744747577974843482260),(1935,71939646596761015184359593),(1936,8191327264454791561351),(1937,8191327264457542975623),(1938,58337533764411983830040709),(1939,572004986935435337),(1941,7933005263191206428817),(1942,1918587497101152796676),(1943,1783478785128718412),(1944,572010485097619518),(1945,1648378493358686257),(1946,222854899623056136557652131844),(1947,563003286044188737),(1948,990909029500354708),(1949,120960574890117),(1950,4612208489316181753876),(1951,572025878663061566),(1952,963883583378350217),(1953,9076870067985376362662),(1954,7969952809929598738592),(1955,9076870068535266394247),(1956,30830929165428868883472390),(1957,38387490413871833339609132),(1958,14905532195049400811564),(1959,8301994206005149368453),(1960,9445881521099197178046),(1961,604186074354943536044875022504),(1962,6789122481387224498309),(1963,117107988676740),(1964,7969961830872748548232),(1965,69823350931504),(1966,3394583752918373408805),(1967,88308679923022423561880680305508105000717638728646660),(1968,27204041026120535813177348),(1969,4280113054993776877613),(1970,1842007985816510510),(1971,31131795439656287464644612),(1972,609136020754362200886062203080),(1973,30830597097011191943839748),(1974,31435871794169839217975337),(1975,3837161484502867968005),(1976,563013732344225877),(1978,35738154827793),(1979,74357424381469331744473255),(1980,126457193283751),(1981,572025879938302012),(1982,2576175538225075449395465706487852),(1983,90713736257556),(1984,7969952812678377611414),(1985,7969822190144960209031),(1986,105011884302433),(1987,563013729055580196),(1988,4686022498754864357455),(1989,4612208491515607687241),(1990,8117436656435960643612),(1991,17281911279381360920289159400036368392),(1992,35062686146509021791985669),(1993,463926292795170823),(1994,572025879535263803),(1995,563013732344258651),(1996,563013732343963701),(1998,436895898468458528),(1999,4612235521359440683085),(2000,563017029469773901),(2001,8117540287059636330629),(2002,15052948534847936733253),(2003,1139540463197888669),(2004,52231164887063),(2005,66498188942734347585355909),(2006,35738289143825),(2007,16118796218248538728711557996649717792),(2008,725148265993715797),(2009,554661822953434477520529629334),(2011,4538430527368699109414),(2012,33551012273072582468943916),(2013,3837283095438648746001),(2014,702640713217327184),(2015,4353900032388126728239),(2016,436884902143926289),(2017,436895897461628957),(2018,14647097629632178044934),(2019,807168341448865030987638505513),(2020,122106193546838133239447581),(2021,2619671861042086060036),(2022,28412966877247168575610884),(2023,77831357261185869416809557770142315871913926390358020),(2024,3837377657284981858309),(2025,1639378441399271485),(2026,292768063861006357),(2027,9408979023552627589310),(2028,3763586205431351590988),(2029,123315119605163336223219774),(2030,1000283964893958988116212998162),(2031,1139516820744732768),(2032,4686036009552672604239),(2033,37480242601799905253621788),(2034,12839492374438441771036),(2035,6612357715470792687868834457649158),(2036,14610258207224705490976),(2037,67793163373464086426130702044970409990),(2038,4612235521360380043309),(2039,4280099539246220197965),(2040,19275854702438820564438954115535519748),(2041,1159761266432580034302558510024558872509874182),(2042,88859885123832280323784710),(2043,1013431426824650909),(2044,3837242545447534395399),(2045,9335079443514820132892),(2046,69826371084375),(2047,5192923322693152948844808465088540),(2048,1000343807017002160010809196548),(2049,5132053815797784654234915712122974),(2050,76773467834405364932804636),(2051,1139510219983585308),(2052,1139534413736353968),(2053,20771540441269452626571073393193762860),(2054,563013732343971899),(2055,48855051566222284086320996748709904388),(2057,4021858607171692167176),(2058,30226798351064124178899015),(2059,2576173057811192995662985037332508),(2060,77380587539282837308948508),(2061,67131490230869530513710367312277798918),(2062,11510708200815722400574445176444148692561007427634),(2063,901257829137542566309928443924),(2064,722988418703555085364703068164),(2065,30225949715258441121996806),(2066,17115838926879937729609419262651834372),(2067,292763115253374996),(2069,31435539509557940829028378),(2070,1153061709319807196),(2071,2140056527769685770244),(2072,123315119636700629517918293),(2073,10779734347472206855218411425229923513378938093574),(2074,454899300049461268),(2075,564545998093217742097664745536),(2076,59849060059348248283381824),(2077,66497561474192869528698932),(2078,8412607066419311059013),(2079,1148541615004565708),(2082,1153045214430568605),(2085,139100905013276),(2086,1783494178157273166),(2087,9335047906772287815708),(2088,1139536613296603300),(2090,4624760816379639761284516492648512),(2092,17281424422311224789912552945005674500),(2093,48851238468255968294704792911449473028),(2094,217707664891948),(2095,1159766708457925113766143261917826547709952004),(2096,59849060059347148771754048),(2097,1013418780963668040),(2098,990861195576082484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3fd4158846f1c7d 0x4400b8c810882 0x369c2878c4b1f9a 0x13bc3988401080a) (w 0x328c19a83a88153 0x1f943ef905f20ba 0xaac5f640af8342 0x3f340d080af0163)) (q (w 0x1d4c2958043019a 0x2902057c96909de 0x23e445985550386 0x143c158815d11fe) (w 0x2a405780191902 0x33408a80e10356 0x1cc42958043108e 0x26c4b484ef0ea6))) (q (q (w 0x369c625850e8153 0x20aa057c4ef0802 0x3f342ba89090b26 0x2e40c7816a816b) (w 0x194410e8f01033e 0x1e5c21388870e16 0x116c22e846d105e 0x90412b825b04b2)) (q (w 0x206c3f381db1a96 0x66a05bc0430fca 0x3c041438289033e 0x109c4fe821d15f2) (w 0x1f7c416845f028e 0x51e205903c817b 0x1dbc385415d87fe 0x11847ee80bd02ff)))) (q (q (q (w 0x73431583dd02ba 0x1f943f380b70c4a 0x26f205bc4ef0086 0x3f7c3a083311312) (w 0x314c0c7891702d6 0x11dc21380b9067a 0x352c82a845b08da 0x87c780819f00b6)) (q (w 0x45448c89090086 0x2f43129036817b 0x45405b821f00b6 0x3f740bf882c816f) (w 0x1f9c21384611862 0x51c05ec7e50fbe 0x3bbc312862b07ba 0x206c1ff84ef04a2))) (q (q (w 0x21ac38541478fca 0xab46148f01110e 0x1f7c3f3882f20b2 0x20dc15a415d8fca) (w 0x2ac435417f8fbe 0xc5c18d819b0e16 0x5fc0cf816b062a 0x5741208243028a)) (q (w 0x2ae6a5845d08ee 0x41646338b512079 0x5161ee86250fce 0x40f4205861d0179) (w 0x18941ee81450482 0x143c05b81470156 0x3847e680af016a 0x14ac02183ff019a))))) (q (q (q (q (w 0x25a427787530e62 0x118441381fe8157 0x2422057c401080a 0x6428785751f1a) (w 0x211c0d580ab01d6 0x2a404d84ef0e62 0x144c2398d4a8137 0x3e9428740a98a22)) (q (w 0x2d623a87968157 0x13bc64f87671955 0x3a7428740b78b26 0x40743f982f0817b) (w 0x13bc80a888905ae 0x3aec72e8513028b 0x100427785770b06 0x10c39880bd028f))) (q (q (w 0x13bc4b487530a56 0x5742c280bc82bb 0x13bc3a9852b0e62 0xe7c30f886e817b) (w 0x181c42888550666 0x124c24e83e305e2 0x388c00182d712ca 0x1d4c29587310ff6)) (q (w 0x160c2bb896909de 0x3dba0aec0bd0a1a 0x21b20b5cd4b2046 0xd5418d870b204a) (w 0x216442b81cb1092 0xb5c1f182f105e6 0x9e47f9417f8006 0x38e4179821b05aa)))) (q (q (q (w 0x352c811816b039e 0x1cc4286815d02fe 0x1d4c295804314d2 0x15dc05e896909de) (w 0x6a47f4415d8b06 0x334077816b8fbe 0x13bc3a9852b0086 0x574289896902ff)) (q (w 0x7fa0c2c73109de 0xba40a582192056 0xc7c0cd418f85aa 0x63c38588870646) (w 0xba4121886e831f 0x3c0410e821f03fe 0x1c0c78187034e 0x1f7441087df1016))) (q (q (w 0x127424f886d019a 0x10c06687e512ca 0x416a003c7530a56 0x1f7c16a82e9055a) (w 0xad20c7c7dd1042 0x904121819b034e 0x1c2c4438323063e 0x21b43ef8837031e)) (q (w 0x127c00380cd0fca 0x39740c28ebb12ca 0x15dc0ae851301de 0x14ac0218a690e62) (w 0x2f44b484ef0ea6 0x352c23685fe800f 0x144428780cd01de 0x14ac0218731000e)))))) (q (q (q (q (q (w 0x2f44b484ef0ea6 0x3b92003c1ab0136 0x3bc72e849308da 0x1614288850f0bfe) (w 0x14ac02180bd000e 0x13bc3a9873112d2 0x2412003c09b0356 0x2f648389011c52)) (q (w 0x5c10f852b181a 0x1d4c3988fcd0022 0x15dc2ba81ab09de 0x58c04d85870b0a) (w 0x1c832415d800e 0x26c2c2857502ba 0x11b4300415d8356 0x3346d38d4b0346))) (q (q (w 0x647e680430032 0x1cc44b4850f0a56 0x58c04d84ef0ea6 0x3f2a003c15d000e) (w 0x25a4287852b0032 0x57627787530e62 0xb5c3f38897203d 0x160c2c2818587be)) (q (w 0x744288851305e6 0x10c0b5418f8e62 0x25a427787530a56 0x229c7e988a882d7) (w 0x397444b85830a1a 0x14ac4b48043031e 0x3fd20c9c4ef0ea6 0x1eea11fc21f16a2)))) (q (q (q (w 0x1c34234896d0d92 0x232c8258eb70f3e 0x242448c89170ee6 0x3bfc2ac8699049e) (w 0x124c7378461186a 0x8fc78081a70c02 0x208444b886303a2 0x6ac62980430fba)) (q (w 0x39c0b58e5d14d2 0x25a4021818f01de 0xf7453f87530a56 0x13bc04d81930a1e) (w 0x327a0b5c0070e62 0x39bc0a484610676 0x29fc2ff869d0926 0x5ac2c2896b177e))) (q (q (w 0x3bc72e80e710c6 0x25a42958043031e 0x26c277875303a2 0x207c0ff416b800e) (w 0x9e40218c1b1122 0x3e44609821b0c3a 0x3f3400880171fa2 0x26c39885830b0e)) (q (w 0x25a40b58163000e 0x63e27787530a56 0x3f320c9c30d05fd 0x63c28783df1cf6) (w 0x58c003809b0e62 0x3c2a0c7c4ef02d6 0x5742ff83df016e 0x63c2c2896b0a1e))))) (q (q (q (q (w 0x25a4066852b0086 0x26c27787530e62 0x1e0b58163000e 0x21fc0e790270b31) (w 0x464230883f0fce 0x3eea04dc5df022e 0x185446189350976 0x2de3e58d8713aa)) (q (w 0x15d40b1ce291225 0x24d4203814482d7 0x254c4ac8ddb028b 0x26c29883ff02d6) (w 0x144423985610ea6 0x1cc4277851307a2 0x3dfc59f409b8b9e 0x389c3e8818f8662))) (q (q (w 0x63c4ee41ab8d4a 0x173c4aa418f8d4a 0x26c4b0895b0356 0x1444289857507a2) (w 0x414204dc4ef0e62 0xf4c177904f0392 0x1f94651846105aa 0x65408c83a50fce)) (q (w 0xf4407380ef0312 0x8fe2ec85df01da 0x95e1e984071111 0x2da4527832713d1) (w 0x414431f82690e32 0x2ccc35287410d1e 0x95c29842598ee6 0x39c27785d9047e)))) (q (q (q (w 0x2ccc1988259209e 0x3b41e887730b86 0x173c3e28913205a 0x5ae277816b0a1e) (w 0x118429881191cb9 0x39c27783d304ae 0x97e2aa8d6e847f 0x8fe2ef85d9047d)) (q (w 0x185446184bb168d 0x8fc28785751b0e 0x1f2c0dc825f126a 0x3b446d85c309de) (w 0x9f42e7895284fb 0x1d4c398816b055b 0x11a20b5c0070136 0x185468e84d30eea))) (q (q (w 0x16cc3e881b90142 0xc643bf89548633 0x256c46e87410d4a 0x26c076816b12c2) (w 0x26e00385c30a52 0x22542e588811fc9 0x31243518c0b0682 0x224c2b08b1f05da)) (q (w 0x5ae0e884ef0a22 0x3fe218cc5b32089 0xc6e08c85310076 0x177c2ec84611cba) (w 0x2f941ee831f89de 0x1cc40e884ef0f8a 0x1d4c156c2ad0ea6 0xc8e398800702d6))))))) (q (q (q (q (q (q (w 0x1f445f283191745 0xc6c7f8433d8c4a 0xcf44aa85cb0b8a 0x39c191896111ba) (w 0x7440b580ed01de 0x13bc3a987310136 0x1784003409b800e 0x31247f7409b8136)) (q (w 0x63c489416b88c2 0x97c0a280b68647 0x25844938953038a 0x173c1e88c530646) (w 0x144c2b0857508e6 0x2de2e184ef0a22 0x3fec82782591231 0x8fc52b846b1ffe))) (q (q (w 0x3bc2e185df0bb2 0x254a0a2c3d101da 0x5144b0827d84fa 0x40b4489414598a6) (w 0x514287857504fa 0x173c629891909de 0x1f4c49040b7816e 0x178405b41458fa2)) (q (w 0xbcc6248184816f 0x6160e885110a26 0xc6c0c282ad1231 0x1c04d80b703a2) (w 0x9f639884ef0ea6 0x9f42eb85dd02d5 0x74418d81851cba 0x1d4c398809b016e)))) (q (q (q (w 0x38f204dc00709de 0x4642984027804e 0x5ae3ea8954816f 0x6163e487c71241) (w 0x5ae0c2816b1251 0xbb20c2c05f087d 0x1f9a13ec1cb0696 0xbcc1ef8e5105ae)) (q (w 0x74428885131126 0x3d42156c4ef0bbe 0x177c23043238d86 0xd5616b87e7067b) (w 0x85610a82130515 0x3d7c29885df1ec1 0x2bb43a9835505e2 0x1584288858f0b0a))) (q (q (w 0xa2e39884ef0a26 0x10fc10e82a70995 0x101c02f887303ee 0xd5652b883d13ce) (w 0xf8c42b88951d29 0x12542988037087e 0xb5417283550936 0x1d4c18d81cb0e06)) (q (w 0xf8c42b886c85cb 0xdc020843f0cb6 0x1c2c29884950942 0xcec3c38f5f06aa) (w 0xc6c0e582e505e2 0x161457687530516 0x144c2b085110b1e 0x40ca145c73109de))))) (q (q (q (q (w 0xb541a682791fe6 0xbb410d821f0e0e 0x40e7801305e6 0x144c2b0858f0516) (w 0x13bc3a987310a22 0x1e5423a831e8517 0xba417387030a1a 0xbce2c7831e85cb)) (q (w 0x1cc417482e50a1e 0xb9614584ef0ea6 0x1d6c31086c31e85 0xd56175879685d3) (w 0x14c414181890171 0x3fd4208821900d2 0xd34418814920b2 0x1d4c1aa82ef0676))) (q (q (w 0x20843ec87eb0fca 0x11b423a84770fba 0x218c11f83e308b6 0x39c0778e5d10b2) (w 0x1cc43a984ef05ca 0x295a0a4c28b0a1a 0x1e5a1aac0ef047e 0xf8c42b88950d42)) (q (w 0x12542988037087e 0x143407783550936 0x13bc18d82eb0396 0xc6c1758c9f016a) (w 0x1d4c277850d0292 0x1c04d828b0e62 0x52672e833c816b 0xcf6203805f0879)))) (q (q (q (w 0xe7e2c782a52015 0xe961d3818d075d 0x177c1cfc731073e 0x9ec0d981968823) (w 0x1da44f3814b054e 0xfc10e88670e16 0x14c401d8045081a 0x1184409880f0232)) (q (w 0x1cc43a984ef209a 0x177c2c7855b0b0a 0x72c17581490822 0x143c2ad858f05e6) (w 0xa2c07382e5016a 0x2bb400387530e62 0xab201fc4ef0136 0x744615831b063e))) (q (q (w 0x13bc3a98731007e 0x413201fc09b000e 0x10d480740458bbe 0x35404dc531166a) (w 0x419205ac3e30fce 0x5a40d0828b8bc2 0x20fc43f85750b32 0x20bc19083170b9e)) (q (w 0x214405a8003002a 0x20ec230881b104a 0x11cc2b0875310ca 0x13bc39885110a26) (w 0x206c80041698bbe 0x126c24a8184854f 0xa9c42b886507c6 0x5a400280010636)))))) (q (q (q (q (q (w 0x1444289856108e6 0x1c27787530e62 0x45c06b4169807e 0x2bbc62f41438286) (w 0x87c0fc82ab1946 0x4c00a8ff50436 0x6840a187e70036 0x21942308fe3104a)) (q (w 0x15840b485df08e6 0x1cc42888513000e 0x101c05b401589de 0x50e0008a57016f) (w 0x40841f188571035 0x14c401b8041087e 0x5a6000849b092a 0x17c81080410a61))) (q (q (w 0x219452b881b080e 0xa2a0b4c00102d2 0x11cc0b480150aea 0x1cc428985610a22) (w 0x1d4c2778007007e 0x40ea00ac0070b9e 0x10347e341858aea 0xcf408c8eef0a62)) (q (w 0x3940758c4b0636 0x20f47f1881b10ba 0xa2e28684ef10ca 0xa2a153c1632009) (w 0x156c2ba82a70b22 0x6163a981850bbe 0x17642ef816914a1 0x26e43e889988517)))) (q (q (q (w 0xf4c0b18955126e 0x13bc15380e50516 0x58e2e189170032 0x33440d88250135) (w 0xa2c5d0816914ae 0x26e2ec85df0032 0x1f1448982591215 0x11a425886e4854f)) (q (w 0x1f4434784e51bb6 0x255449b859f0d4a 0x11ac1e982a712b6 0x170c27781630136) (w 0x1d4c47a83d1122e 0x13bc48b81850a1e 0x1c7c31f41638e62 0xa9e12f890a830b))) (q (q (w 0x312a156c7d11221 0x17840b142e581ca 0x173c00a803f000e 0x1b447624015800e) (w 0x1a0c31f41638eb6 0xc7e008844085e7 0x255449481c51b9d 0x2bdc1e4432182d6)) (q (w 0xea219ec30d038a 0x241a0b3c16702c2 0x1b0c76243218642 0x188417944118eb6) (w 0xc7e237831e85e7 0x1a21ac7311c31 0x408222dc20f0b9e 0x117e2988041006e))))) (q (q (q (q (w 0x56e0ad815f032d 0x20ec40c849b08bd 0x407887ff1006 0xa4c553445f800a) (w 0xc340e2833d079a 0x11ee3df84778f9e 0x1f3c15345598f9e 0x242448c8911038a)) (q (w 0xfc3a9809b07a6 0x116c10780070b86 0x1cc427785930a1e 0xa9e10780070bc2) (w 0x157e0db81c511a9 0x157c23dcaf708f5 0xc3448c89110f9e 0xa9c2f088f51212))) (q (q (w 0x83c00385c3007e 0x83c00a845b01c2 0x15962c2897e854f 0x3e322ccc1031195) (w 0x13bc2888b2f0aea 0x2424107803f0e62 0x83c00a82a70aca 0x187e3a48974854f)) (q (w 0x83c00385e1054d 0x1e5c23a809a854f 0x13bc2c983490a1e 0xfc00387530e62) (w 0x3cb234fc2a7041e 0x418c48846a38232 0x1a8c29883ff07a2 0x1c3a9809b07a6)))) (q (q (q (w 0x6434f845b007e 0x1cc4277820f0a1e 0xe7c15583a48137 0x864328886c873f) (w 0x1e1c65181db0e16 0x205c1cf8337068e 0x14c424d904d10ca 0x13bc7758f2d01a2)) (q (w 0xa9c01f87530e62 0x163c10780070ab6 0xaac2ef885a83b7 0x76c64083a5854a) (w 0x26c2ad858f08be 0x1c3a9873109de 0x116c153820f007e 0x3d7c298409b8d3e))) (q (q (w 0x209408b8853016a 0xa2c43484611036 0x1d4c0b485df1742 0x2d42ef839e816b) (w 0x1c2b08513007e 0x14442c78b2f0aca 0xa9c27787310136 0xe9410f40b5841e)) (q (w 0x2cbc2b2801b0026 0x26c288858f0a26 0x83c00382a70e62 0x83c00a80b509de) (w 0x87401b8530802b 0x14c413d8fc68137 0x2747c9811902b6 0x21a44f3885f0fbe)))))))) (q (q (q (q (q (q (q (w 0x40bc385409d8ea6 0x3e5c31786270636 0x2743cb40b58ac6 0x1f7c18d81cd0c5e) (w 0x177c3a98bff10d2 0x83c003803f016a 0x29fc61580eb01ca 0x2ffc277850f002a)) (q (w 0x97a04ec7310ea6 0xd4a05aca911416 0x3afc4f3415b9ec6 0x207475f4169903a) (w 0x126c0b48f4883b7 0x1a7418d8f2d0a62 0x1e443cb87690c5e 0x83c01f8007193e))) (q (q (w 0x143c1ef8a7f1856 0x5439884ef0ea6 0x1c2c3b4815a82d3 0x140688f490c3a) (w 0x2004424853101e2 0xa2e43484610d46 0xc6c38580d11dd5 0x158c7cb862f0c4e)) (q (w 0xa9c2ef828a854f 0x83c003803f02d2 0xf7c53f8c2b013a 0x1cc427787530a1e) (w 0x344385409d802a 0x27604e897e8517 0x23fc490884311a9 0xa0c1408196873f)))) (q (q (q (w 0x2f82141cc710432 0x1940d98283056a 0x18a430e8ff51e92 0x1406880cf0e16) (w 0x204c41c853101e2 0x118435188011046 0x1a743c1855b10d2 0x2e8441242838bbe)) (q (w 0x5c7c8861d1fea 0x2a9414180010022 0x1c3a9873109de 0x542c285930b1e) (w 0x274286820f007e 0x6cc04f81968507 0x2b40598196813f 0x27c5a38065043a))) (q (q (w 0xd4c1218315184e 0x1ff441388491026 0x14c424d8feb1e92 0x13bc00280cd019e) (w 0x163c003855b0ea6 0x734318861d0e0e 0x164c286878b0c6e 0x83c01f809d0b0a)) (q (w 0x20ea04fc0150e62 0x27c07887ff0bbe 0x1cc4141878b1826 0x164c2c780070ab6) (w 0x274107803f002a 0xa1414089c4813f 0x2ce3b28c010432 0x5c7c8861d1fe9))))) (q (q (q (q (w 0x65e07880010022 0x1c2c16c81db1061 0x187431987830d3a 0x35c0c180b88367) (w 0x1a41448703098e 0x56c10e8af90f1e 0x141218c3103f2 0x309480640b98c3a)) (q (w 0x22405c89e70ed2 0x18740d981cd0c5e 0x1fdc43885311e92 0x20ec08b87ef1092) (w 0x156c434846110ca 0x1e0c5eb4089800a 0x23dc3eb80b48173 0x1d4c2ef8088816b))) (q (q (w 0xf5c1ef858f000e 0x164c277809f0a26 0x83c01f809d0b0a 0x233a044c0150e62) (w 0x1f2c2af825f1086 0xe7c6789039016a 0xffc1eb83d10c4a 0x1f7c7c981190a62)) (q (w 0x170c3a984ef10d2 0xf7c107803f000e 0x156c04485df002a 0x27c289858f000e) (w 0x15d42c2859309de 0x226398820f013a 0x14c43c7862f0365 0x1c2c16c80d502b6)))) (q (q (q (w 0x3e5441840d78c3a 0x7fc10c8c671e66 0x1c2c3c7862b0166 0x3d2429880d50172) (w 0x1d943a9800501ae 0xb6a059c865113e 0x18bc385878f062e 0x2cc3f3831b0c56)) (q (w 0x1d9481888271092 0xf7c1eb80890bba 0x164c2c7809f0a26 0x1cc4277809d0ab6) (w 0x83c01f80070ea6 0x3f040344089802a 0x7e457c821d050e 0x3c47e78833000a))) (q (q (w 0x1fbc4008ca3068e 0x29fc61683df02d2 0x1594797846110ca 0x172c2e28585086a) (w 0x1c3a9873109de 0x83c00a8c2b007e 0x2fec034821c813b 0x21944f387ef1946)) (q (w 0x1a67a4881d10d2 0x1406685310936 0x126c0fb809a813f 0x201441d87e31946) (w 0x27c0788eeb0ffe 0x5a41ef8347054e 0x25fc53f850f185a 0x1c3a9873109de)))))) (q (q (q (q (q (w 0x83c00a8c2b007e 0x18bc4b980688137 0x14c47a481b3039a 0x142ad8865022e) (w 0x1d4c39884ef0bbe 0x26c1078c2b000e 0x541eb83df0112 0x3f1c4b98ca280d3)) (q (w 0x3e4c18d85310c5e 0x219442f87df0232 0x1a42ef875310d2 0x1cc427783df07ae) (w 0x26c2ad80151856 0x1a610780070112 0x18740d986290c61 0xe9c14080ae813f))) (q (q (w 0x63419240b38432 0x194059901b1946 0x18dc7fa87830f16 0x1ff4434882310ca) (w 0x156c24d8f4908c2 0x3e3c35e82148167 0xe1c5fd83ad0316 0x2a9419b89e71946)) (q (w 0x3d2405981cd0c52 0x126c432889f013e 0x33406880cf0a62 0x162ad8753000a) (w 0x1144008823032d 0x13bc0348513000a 0x54615803f0e62 0x1c044809b013a)))) (q (q (q (w 0x83c00385e1041e 0x864140882c800b 0xc6c82c87df1faa 0x394075862f0d3a) (w 0x2cbc53f850f0f2e 0x142c9834917fe 0x543a9873109de 0x164c3cb40058112)) (q (w 0x3f7c47f40458e62 0x3f7c47a406992a6 0x3842e78909122e 0xfc39884ef0a22) (w 0x226002820f000e 0x14044857520c9 0x1c2f0820f007e 0xb942894089841e))) (q (q (w 0x1600289168137 0x245204ec7c71331 0x3943ef8f930822 0x144422d85c3144a) (w 0xf742ef886907be 0x5439884ef0a1e 0x246410780070bb2 0x23d4002845b1222)) (q (w 0x1c2f0820f007e 0xe0c651409f841e 0x2a5c2aa809c8167 0x1d6c48a861d0c62) (w 0x1e741b08699173e 0x24643e387731386 0xe6c31285c30e62 0x1448887450aea))))) (q (q (q (q (w 0x116c04f8089002a 0xfc47a820f000e 0x83c00385e1041e 0x1e1ba899a800b) (w 0x1bb200ac6cb154d 0x2bdc2ac403f8d6e 0x29fc49b408991d6 0x13bc0708ad3013f)) (q (w 0x25fc00288f30622 0x7145678088819f 0x1439884ef11d6 0x3a64365820c8113) (w 0xcc5158a311516 0x24bc3f380850d2a 0x18946158a7f08c2 0x541e340d7859a))) (q (q (w 0x3ac07280d6802b 0x22427781c50abe 0x2c24002898d0f9a 0x11ea06bc005131a) (w 0x254c0adc7cf038a 0x144c680e101ae 0xf3c1b2896c81af 0x2a9c69c4169879a)) (q (w 0x5a60b482b70582 0x238206bc0d712fd 0x2b8c2af418b800a 0x25b20cbc5cf1416) (w 0x6ce1e683cf06d6 0x23543e681cd859a 0x76e47f897f01da 0x1cc427780b50a1d)))) (q (q (q (w 0x3b453f88ce816b 0x18942778b01016a 0xf341ca82cd0f9e 0x2b4c0ed87cf059a) (w 0x65c4bf81db01c2 0x24d205ac5cf0b86 0x254c0708ad314fe 0x2d44a981c50a22)) (q (w 0x35c0c5873109de 0x173c2ef85d90b86 0x33a05ac18b0622 0x173c05a8955038a) (w 0x21434a8e20816b 0x246c4db83d1019f 0x35e4908a7f0a1e 0x2e5409e83ff15a9))) (q (q (w 0x35a0cbc555010a 0x14471873109de 0x25b205ac5cf016a 0x35e1e483cf0582) (w 0x170c4c685cf0111 0x97c4724089800a 0x1f342e7823f11d6 0x3b446381b70b86)) (q (w 0x1444287808911be 0x1d4c39884ef11e6 0xf444524089800a 0x36a459e83310a1e) (w 0x253c4a981e50e92 0x56c39884ef0b9e 0x56e2e1831101c2 0x76e50580ed0abd))))))) (q (q (q (q (q (q (w 0x8d45ce80710419 0x78435481f7847a 0xc44480869112da 0x8561ca82cd0f9a) (w 0x784354869103ed 0xc441ad896d11ae 0x3b41ca82cd0f9a 0x76c1e783cd042a)) (q (w 0xc443e682cd0b9e 0x56e05a808902b6 0x7de34881e11c49 0x229210ac5290efd) (w 0x36a4121cb3d0662 0x241a141c1e50e92 0x2b4c49b8283047e 0xf442e78955038a))) (q (q (w 0x56c4b0895b0a1e 0x1d4c39884ef01c2 0x25fc0448311016a 0x1d2412182fe8113) (w 0x90e4c6815b83ca 0x2484569823f1235 0x23dc07688cd1422 0x13bc28783d10486)) (q (w 0x249c49180e10ea6 0x173c398800511c6 0x144d680b50112 0xb744e6408992fe) (w 0xda417f8303111a 0x32344d940b58e8a 0x167c26684688487 0x15546eb8b0d0c2e)))) (q (q (q (w 0x23ac0e28a7f11ca 0xf32141c00509de 0xdb41ae896d139a 0x76c06bc7c901ae) (w 0x2d618880e1016a 0x76e1b487c90485 0x2d428842438622 0x13bc2e78283016b)) (q (w 0x170c04487c90e62 0xdbc2d989908507 0x11dc46f80ed118e 0x25b43df851101c2) (w 0x23b447587411b5a 0x1f24002873109de 0x13bc14185cf016a 0x2d604485c30e62))) (q (q (w 0xf240bc832d1399 0x23741b785b31466 0xc44070832101da 0x5ae4aa81c502d6) (w 0x1442141c36913a5 0x2d4479821502d6 0x224002873109de 0x1c7416e8b9e8113)) (q (w 0x1c3436c8ec4816b 0x18543b987a10f46 0x226044890882d7 0x20c2144c70d1395) (w 0x3962153cc2d1ada 0x1a5462e42b5985e 0xf4445a8a970102 0x76631781d885b3))))) (q (q (q (q (w 0xa9c1d7827b0751 0xb6e1a18796854f 0x244a18bc8f5122e 0xbba0adc91702b6) (w 0x65c54b43218e06 0x2384488815b0c4a 0xf444bf80e1000a 0x1cc427787530a1e)) (q (w 0x65e04088b882b7 0x27220adc5cf02b5 0x56e0ad82e3000a 0x24521a9c6871bdd) (w 0x128432186550d0e 0x18bc1aa89130936 0x1c0c37f82ef0392 0xd0c34c8791193e))) (q (q (w 0x1447088f5062e 0x56c28783d10a22 0x1cc427787530112 0xd5423a831686ab) (w 0x13bc044815b0a1e 0x1554751415b8e62 0xccc19f8830862f 0x56e0ad891686ab)) (q (w 0x2e521cfc3210f21 0x190a1d2c555010a 0x2d92208c6910d4a 0x27409e860b022a) (w 0x2a5c2aa808515a6 0x1d4c27789111232 0x38404ec30f07a2 0x62c2e7815b0b86)))) (q (q (q (w 0x155406744358c4a 0x143c21a897e819f 0xc1221ac73109de 0x116e0f28745016a) (w 0x272448987c71a9a 0x1448c88e11222 0x173c21a82e30736 0x2260ad80890b86)) (q (w 0x242a12cc7c504b1 0x16cc3098555047e 0x3b43e388cb0372 0x170c3a988f51222) (w 0x1cc404485110a1e 0x24642e7815b09de 0xd9c3e78d728113 0x23aa0adc1031c2e))) (q (q (w 0x173c488423f9dda 0x5e41968396886b 0x32fc3618aa90f7e 0xffc48a875b0f96) (w 0x13bc08a8531166a 0x23840818ad31216 0x1d4c0dc815b000a 0x12ec3e5861482b7)) (q (w 0x3c3338a970882 0x4dc02d807b00e2 0x6e4569890b02b6 0x23844e488cb0206) (w 0x7941a9415b800a 0x1f3c0b443538e92 0x170c2c9815a82d3 0x56e21a80890aea)))))) (q (q (q (q (q (w 0x8cc234828f1be9 0x117e6f982010902 0xbec06c800f0c1e 0x3dc083812d025e) (w 0x2740e48a0e81b3 0x1cc422d83051226 0x245405a800511c2 0x270c1b08b9f0eb6)) (q (w 0x170c04485750e8a 0x1c422f409d8f8e 0x36400781530c2a 0x27407b810705f6) (w 0xd8452a8b9f0e36 0x1f1c4e181590f3a 0x26743b98745144a 0x1447089c9122e))) (q (q (w 0x173c04485750b86 0x4f204ec15b086a 0x73206cc0850aaa 0xddc0b5415b8f9e) (w 0x27447a416b8f8e 0x50e3178142813b 0x116e15c82c30499 0xb54128838713cd)) (q (w 0x366417683af0752 0x117e0d0834101da 0x2384465815b1211 0x26b42fc88cb1422) (w 0x7140dc88cc82b7 0x56e002815a88ef 0x6e4465447b886a 0x3746f98468898f)))) (q (q (q (w 0x4844ff84cd01b6 0x155418b868d08ae 0x10344858915010a 0x46429883ff080e) (w 0x14a407081490066 0x1f9a0a4c75309de 0xb5c00d878f0286 0x144c17882ed0e06)) (q (w 0xd0c2ef84610292 0x1d4c39884ef0b1e 0x11ec263855b0aea 0x2384044809d086a) (w 0x15d41df4143800a 0x58c48a4149922e 0x52421d840502d6 0x18542aa84bb1216))) (q (q (w 0x50c48b87c70c26 0x10d426385750b86 0x24220a1c8cb0112 0x58e21a8149838a) (w 0x58c0b5c5df08bd 0x50c2c8809d0ab6 0x35c48b41638112 0x26b447083bf9212)) (q (w 0x2240a18593000a 0x50c2c8816b02c6 0x246404e80890ab6 0x1cc41eb81468113) (w 0x67474f409d8ea6 0x25fc07086030287 0x58e2fc85290a0a 0x2f1c55d84b50be5))))) (q (q (q (q (w 0x10362d3846882d7 0x25a408a81630315 0x35a21ac005135a 0x23844d689171c6e) (w 0x16142c38909000a 0x58a21ac089086a 0x3b320b1c969022a 0x2760a38401013a)) (q (w 0x1e7c377829314a9 0x1d1435584db1e12 0x1cc4277809c828f 0x23d204ec5850ea6) (w 0x15d448b88cb000e 0x10d46de85870b0a 0x33446de40078112 0x3aba22fc089086a))) (q (q (w 0xf4416c84530362 0x1f148168695010a 0x1cc40bf85131216 0x13bc3a9852b07fe) (w 0x25a4021809d0aea 0x1c27787530a56 0x117c04484351b7a 0x7140b440078316)) (q (w 0x62c488890911ea 0x276003800513be 0xa9a0b4c7670acd 0x33407587e50342) (w 0x1cc427785110692 0x14ac021851102ba 0x25a427787530e62 0x394c11486ec82bb)))) (q (q (q (w 0x12ec09b868b0d86 0x101422081b9122a 0x3641ff890b1196 0x3cb400888e10f96) (w 0x164c02180e10a1a 0x8a608a80051392 0x1d6c36886870cbd 0x363448a8b3d1552)) (q (w 0x2a5c465840503ca 0x23841ff80d91216 0x8a42898599000a 0x1439884ef1392) (w 0x3a114c593022a 0x20403d88bf0cce 0xa8c4eb42a780e2 0x14ac114891085b3))) (q (q (w 0x5744b484ef0ea6 0x1a1c322415d91ea 0x10140f28915167a 0x245c4858a970e8a) (w 0x143c295822987a2 0x3643a9873109de 0x353408a80051392 0x57448889690316)) (q (w 0x10d60448007013a 0x23d222fc3d1019d 0x1a543764435886a 0x8a404d447b89ca) (w 0x242c08c852b0802 0x13bc06c8917144a 0x4540c587530e62 0x57421a891112d2))))))))) (q (q (q (q (q (q (q (q (w 0x27240448007013a 0xa445a64229800a 0x3c03882010466 0x1d144e182fb14aa) (w 0x8a407b8107122e 0x27240c58969022a 0x15d4002875309de 0x2740ae84351222)) (q (w 0x26a04ec089000e 0x1cc4277840104ae 0x27447a409b8afe 0x57682e83a8813b) (w 0x95c3c7862f0151 0x144c38182d70036 0x1cc427782f105da 0x1c4884229993e))) (q (q (w 0x274076815a886b 0x2cbc0ad44cd886a 0xefa0adc4cd086a 0x144d688e10292) (w 0x143a0adc43502b6 0x13bc2008257209a 0xabc82e43bf8e62 0x13360d283af0752)) (q (w 0x22c40dc85551481 0x22ba298c8c711ca 0x242a2acc1b90386 0x13342988559062e) (w 0x1f7c1df80e1022a 0x327c11480e701de 0x142778aed0686 0xd5426642298086)))) (q (q (q (w 0x80c1bb43bf97f6 0x1a1c31089c30cca 0x13363ad85b30e82 0x19c220846f0995) (w 0x244c54b8a7f077e 0x10142008915099a 0x13bc48b88cb1216 0x1f9407683ff000a)) (q (w 0x1fb472e88770fbe 0xc5c07380ef0fba 0x45400288e1098e 0x10c07680e10452) (w 0x25a427787530a56 0x27421a815b0112 0xaa405d4007800e 0x1ac249849f1062))) (q (q (w 0x2a43f68869206a 0x6c3ee87e50fbe 0x15fc04d82d505da 0x22c408b8d990682) (w 0x14442398043118e 0x1ae39884ef0a26 0x236c0d580cf150d 0x144c1e885110aea)) (q (w 0x2ee0dc873109de 0x1f7c054903502b9 0xb5c17682570036 0x2ec6cc83410afe) (w 0x6740dc81c300d6 0x14441148043000a 0x1ae39884ef0a26 0x49c3098b0d207d))))) (q (q (q (q (w 0x245c48587c70aaa 0x13bc28885750153 0x2a5c26689148177 0x10bc20289171196) (w 0x13bc28983ff0176 0xb5c12b80a88177 0x62c05d8d990afe 0x1d4c295822900d6)) (q (w 0x15d421a808912d2 0x13bc00385130a22 0x1e398809d02b6 0x2462035c58502c5) (w 0x2262f08007800e 0xa0a04ec6990c65 0x193c43640a98faa 0x403418e80b90e16))) (q (q (w 0x2e63b287ab0eda 0x95c385864f1e91 0x10c39881170f82 0x1d4c29587ab093a) (w 0x163c2be851309de 0x13bc3b2897f12d2 0x27c205dc0070e62 0x49e3a28369163a)) (q (w 0x2ae17287e70155 0x8f20add0150e15 0x79474d8693139a 0x3ac07280aa82bb) (w 0x6dc55e81628157 0x277c0c581c51222 0x1dc2072c089000a 0x3ecc46d87450fa6)))) (q (q (q (w 0x15d42c381151876 0x17e40b1806b12d2 0x1c3a985290a0a 0xbfc11683c480d7) (w 0x15f42028a488357 0xd9c57e8b2513b2 0x127414381ab0662 0x4dc09d852b1362)) (q (w 0x25a41c081151f3e 0x1cc427787651652 0x39403580070ea6 0x62c00289df0112) (w 0x14146a4823e8357 0x245a114c0050a52 0x6ac114822d8152 0x277c04480e500d6))) (q (q (w 0x24420d5c18b000a 0x8ca035c22d00d6 0x1aa114c20100e2 0x3940d580e10176) (w 0x22400289df0316 0x1b9a035c8f51212 0x2ee48089890d22 0xeba072c3d91e69)) (q (w 0x2b7c00341ab84a2 0x8fe2378440845b 0x143c796831f202d 0xe2c3b580e50156) (w 0x8b429580431692 0x13bc7938969019a 0x22400387530e62 0x276c15340ab80d6)))))) (q (q (q (q (q (w 0x5c30384c51692 0x3cb4286813d033a 0x35ec6de85571d3e 0x14a428280ab0bf2) (w 0x25a42958043022a 0x10bc0c5830f0112 0x1d4c398806b09de 0x15f40ad40ab800e)) (q (w 0x1d4c39884ef0eca 0x45c04d901682b7 0x8b60218adf0716 0x8b42fc81430c0d) (w 0x25fc28984730862 0x14ac29485050156 0x4543a9873109de 0x1c035808912d2))) (q (q (w 0x14aa055c18b061e 0x144c2398969045a 0x25fc398875309de 0x10c46ab800701c2) (w 0x14ac05580e10a26 0x1cc403584ef0112 0x36448540ab8ea6 0x62c0a1c30f1222)) (q (w 0x2244b480ab022a 0xcc46c68912845b 0x18d405682838756 0x52c26486ff0336) (w 0x203c4398b490716 0x181c2498ebb107a 0x3cb4286819d002e 0x36f42c185771d3e)))) (q (q (q (w 0x33411685f91af6 0x45462885290a0a 0x1cc4277852b0086 0x1ac04489690ea6) (w 0x2ac0c5830f000e 0x50e08a8142815b 0x2c0c77c8f630755 0x8b630e87b10d76)) (q (w 0x8b435d8ef90505 0x124c7a4838b0f62 0x15dc74f819d0c0e 0x144c23981430bf2) (w 0x14a428280ad12fe 0x14ac021811518a2 0x25a43a9873109de 0xc3c003806b0112))) (q (q (w 0x242a056c0ab0316 0x1d1468f41439c6a 0x4fc2aa89171262 0xe9445c422d861e) (w 0xa9c1ff822d0386 0xd141d582af1222 0x1f9c7a483df1606 0x405c7ed849d0342)) (q (w 0x45c3b1876b0f62 0x314456f8b490716 0x13bc2958043022a 0x15d400389690ea6) (w 0x35ec465422d88e6 0x40c4bf8513045a 0x62c05580ad01c2 0x1c03584ef0112))))) (q (q (q (q (w 0xbba035c8f50e62 0x3ccc1d340ab84b6 0x30041d340ad8f5a 0x95c16b815a8317) (w 0x6c0ec415b87ae 0xd0c3c782ed04b6 0x3bc3ef904c83b3 0x8b6289850f01ce)) (q (w 0x41842af81431221 0xd343c789ad0d3a 0x205c05c81d91062 0x41342c2886502b6) (w 0x3e7c08a850d0afa 0xa1c1ff8aed0eca 0x26c424e822d07a2 0x1cc43a9852b0086))) (q (q (w 0x3bc52940b989de 0x1444732876d01ce 0x10c14380b9164a 0x2ca44b4852b1362) (w 0x1d4c39884ef0eca 0x2240358007000a 0x4dc22081968173 0x3f6c033855908de)) (q (w 0x50e06c838b077e 0x2520adccbf1cc5 0x3e9c0be848d1e3a 0x1ec04089092096) (w 0x6e42ba81370286 0x19c11f41439196 0x26b41c583bf1fb6 0x1fb418b890b0286)))) (q (q (q (w 0x1f943ef87e70372 0x3bc02188cb0fba 0x14ac07080e701da 0x13bc4b481150a26) (w 0x1c00287530e62 0x2e448b808900d6 0x24240db8e9e80cf 0x144c0bf80e1135a)) (q (w 0x161c4b488cb022a 0x14a428280671222 0x1ac002873109de 0xe2c80b40678112) (w 0x14ac0038473172e 0x1ac04484ef0ea6 0x1d4c29584311aae 0x1ec20a1c08909de))) (q (q (w 0x3a920bfc3851606 0x3f8c432817f067e 0x1dac5a4417f88e6 0x5fe205817e832f) (w 0x24d446787d31b41 0x303c7a441d99236 0x26c825417f82fe 0x14ac3b881170232)) (q (w 0x26b448481c50faa 0x1d4c27789690286 0x15d40448007000a 0x19c2178a970e82) (w 0x3a04dc0b9122e 0x32c0db801d1e0e 0x14ac12b88cb2096 0x24442ab85770b0e))))))) (q (q (q (q (q (q (w 0x26c08a89ad1212 0x141421789690286 0x143a984ef0a52 0x245c03385750112) (w 0x208c434401d8172 0x242c22f80668137 0x31440bf40cb803a 0x10c2c3857708e6)) (q (w 0x245c6238da08287 0x14ac0a189ad1212 0x24442c389691196 0x1d4c277801d0196) (w 0x2240358007000a 0x159a00ec0670172 0x3947ed87030322 0x143c1e98f271d52))) (q (q (w 0x14ac0218e5d01ce 0x13bc39885110ea6 0x1f7c3f283be80cf 0x6d45088043117a) (w 0x3bc74f88d50a56 0x45407080e701da 0x14144b4897f02c6 0x13bc3a9806b0a52)) (q (w 0x32e0dc83168173 0x244405c8dbd1359 0x232c033890b0196 0x25fc08a80e101da) (w 0x224003800512d2 0x14470806b003a 0x1e237843a800b 0x2a8200ec6c70cc1)))) (q (q (q (w 0xae411e40678362 0x173c6de406b8d2a 0xb3400a87be8113 0x1b3437540158f9a) (w 0x29543cd82b90173 0x58e3e88d248287 0x5fe35286910c81 0x9320c8c3751635)) (q (w 0x2acc126422d8d66 0x2a60e280a8847f 0x95e346841d1c8d 0x29547228b3b047d) (w 0x8fe11c823d051a 0x3b3a141c1bb0789 0x3a3c32042a780f6 0x40c55482fe855f))) (q (q (w 0x8fe0f2823e85cb 0x1914320802d1d1d 0x1c6438e8305062f 0xbfc16e89c6863b) (w 0xeae554831f8606 0x143a1dfc7371e79 0x134c0a143d98e6e 0x1a44153823e8287)) (q (w 0xfa4321423f8cce 0x18840bf42a78d4e 0x10062b485bc87bf 0x2ea21ac5a108d1) (w 0xd8c1bb845b0d96 0x16bc23440bb8f02 0x62a24fc59f08df 0x6c50f418b8712))))) (q (q (q (q (w 0x10f401c86588037 0x132e146820c898f 0x1a82266c331179d 0x28a40674531989a) (w 0x17fa2afc4e5074a 0x137c30c45619fce 0x159e26d86ee8ac7 0x15fe0db835b079d)) (q (w 0x10ea0e6c1b70399 0x1c7c0bf45918976 0x11a22ccc74102c6 0x177e26985d989be) (w 0x182e0b18b810eea 0x103230ac0ed11b9 0x1a64453440d8b76 0x13145a346278f46))) (q (q (w 0x18740e886328c53 0x193e6d6896c8c57 0x224a328c27d16ed 0x3b42332c2ed1426) (w 0x1b1433146678eb2 0x114e1fe84528d3f 0x26f435ec6ad12d9 0x1b14372476b9d16)) (q (w 0xfe41b68ec88edf 0x18fc320802f1caa 0x18843a086a50d06 0x6dc08183088ee3) (w 0x18fc1f48f108f07 0x1f47aa47878e82 0x1f0614686628f2b 0x1b0c74586bd0dcd)))) (q (q (q (w 0x1a943c347dd9a4e 0x3b241fc47878c42 0x218a3f5c1ed0fcf 0x13bc28885611cba) (w 0x197a2b0c7310ea6 0x1e8436d870d0e22 0xe043b1819d0796 0x124c78287ab0c0e)) (q (w 0x15dc3d18f49093a 0x10c2b085750b06 0x173452d896907fe 0x1bba3f6c75309de) (w 0x33241f48469099e 0x1dba3f7c63f0eea 0x167c48984690d4a 0x7144ea84e50b5e))) (q (q (w 0x19ac4d689110cf6 0x23943b88aea8fe7 0x19ac3f687f28feb 0x141400282e30fea) (w 0x235c3638a1c8fe7 0x19ac463867b16ba 0x19ec4a747f786de 0x139435287f991d6)) (q (w 0x1fee33586ed0dce 0x1fec3fec6c716b9 0x1fcc1dc87f714d2 0x1417187f509de) (w 0x19ec47043b98a0a 0x332465e87f39226 0x7143c387f89003 0x1e1e33583cf1466)))))) (q (q (q (q (q (w 0x1e1a3fcc7411b8d 0x1fd433587ed1002 0x141dc850505c6 0x1fdc53487fa8773) (w 0xd745ae8cc90d8e 0x13bc28287f50772 0x232a1dcc2e3000a 0x1fb448847f794d2)) (q (w 0xc4416683cf038a 0x1b9c35281f28fdb 0x2a7436382351e2a 0x1fb41b6835d16ba) (w 0x1fb618882e3059a 0xee23fdc9cd0475 0xee6002866b0fda 0x2ccc65e871f0fdd))) (q (q (w 0x25423f6c6a50e82 0x1fbe0e288d914d2 0x256a1dcc3b91229 0x1fb43ee88019dc2) (w 0x256a3fac66b0fea 0x1b1c33d86e70d4a 0x33243ee8b5d11e6 0x34c2401c35d0cd6)) (q (w 0x200c3fa48058da2 0x19ac3ee89188feb 0x202e36886609007 0xd745ae8cc913dd) (w 0x19ac74986a51666 0x1fbc06b480f8ee6 0x203c4778311039a 0x13bc1dc880312be)))) (q (q (q (w 0x19ec48043b9800a 0x237a3f7c30d13be 0x24ba408c9010cf6 0x15d475381c50f0e) (w 0x2bfc5e4819d1992 0x1fbc4088745109e 0x1fac47c47878a0a 0x1a943f686410c7e)) (q (w 0x14143c387410c42 0x1e1e1dc80050cd6 0x1a9466486c70dcd 0xd741b4881116ba) (w 0xee4002866b0f0e 0x282c2c38d7e8f0f 0xc4451983cf1192 0x95c00747ef859a))) (q (q (w 0x41c07b812f025a 0x15d42c3812703b2 0x6743c085051d4e 0x3c07b830284af) (w 0x8f41cc81e305ba 0x24bc0428a231c92 0x274c1e3900904ae 0x19ac3f78745131a)) (q (w 0x83c3d483b9000a 0xf7a12bc787059a 0x1fbc12b874903ca 0x1fea12bc7870772) (w 0x2a7447c8311010a 0x95c1b6835d06d2 0xee4002866b0f0e 0x19ac3f68e9284af))))) (q (q (q (q (w 0x161c0d18ea687bf 0xf7c47780a912a2 0xc343c1836911b2 0x1412b89331206) (w 0x19ec4ad42578772 0x1f7449b88f30fda 0x203c47743df8cd6 0xda41ef478792be)) (q (w 0x240a1efc7870fea 0x200c188895f03b6 0x14141dc825707be 0xda43f541db800a) (w 0x1a943b886410c7e 0x8bc47687410c42 0x1f9c31f42578cd6 0x18840bf86a503ce))) (q (q (w 0x1fdc4a743b98e82 0xc4451983cf038a 0x13bc28282cd0772 0x161c75343df8cd6) (w 0x274c4a788d7033a 0x240418580a90f06 0x19ac1ef85050772 0x1f741dc8ba88153)) (q (w 0x2a628280a90cd6 0x70423f84ab09d5 0xf3c37786e7038a 0xb3418886a513ba) (w 0x95c33580a912ae 0x1414217867f0cf2 0x129c6e584288153 0x2d7436386ed1e3e)))) (q (q (q (w 0xd741b68a9d059a 0x95c05489150a52 0x76c217867f0cf2 0x2a6002866b0a0a) (w 0x33407580431ed5 0x144452d89690bfe 0x161c2e6873109de 0x2a63e980a881d7)) (q (w 0x76e47287ed11d9 0x2774788847f0ddd 0x71448987410d4a 0x14141668a33079e) (w 0x1433581db0622 0x1433a866d0fa6 0xa6437341db8152 0x2d7435282578ff6))) (q (q (w 0x76446b89cd010a 0xdbc1ae8781118e 0x23b478788ea8773 0x1a944a743df91ca) (w 0x1fec14c847b0dce 0x2b241ef890b010a 0x2d74002866b1992 0x76c4d683b906ba)) (q (w 0x1433686750cd6 0x273412b43b98152 0x277c4c4808516ba 0x1e041dc88f911be) (w 0x19ac0ed836906ba 0x2a4002866d0cea 0x1c7c53141db8fa6 0x1a944ee8b330aea)))))))) (q (q (q (q (q (w 0x19cc00242578e82 0x2012054c0a903b6 0x76e5ae836d12da 0x21f21dcc68f0fd9) (w 0x1ff437343df89ca 0x1dc665e8cc888f7 0x1dd43c1c6c508d1 0x9847648b330dce)) (q (w 0x19047a9863f04d2 0x24943a086a50c42 0x83c33d86751246 0x2a448447878cd6) (w 0x1a7e20a869e8153 0x1d6c1268a9d1015 0x1fae1f48a5c8fcf 0x11a436384cf0dc9))) (q (q (w 0x2ccc65e8775049a 0x110c3e047ed8d4a 0x295436386e50dce 0x3a2431f83e90fda) (w 0x19d448d89250c42 0x1a943a2866b0cfe 0x1fb6356824c8f83 0x1c4c38781510ae5)) (q (w 0x1fbe3628d8882a3 0x11a23fac28d0dcd 0x19c461947f7899e 0x1fd614c87f48ff7) (w 0x9867a982610c81 0x1ff63ba85a70f49 0x1b2c23484a90dc9 0xd8c2dd85a7173e)))) (q (q (q (w 0x1a9448c88cb06ee 0x16ee3418d5886c7 0x3d4a116c7770459 0x1e8a401c79d0e3e) (w 0x8b61bb87a1045a 0x8b2402c32706f1 0x72c177422d8b66 0x203e2b881569017)) (q (w 0x3b8a1dec5490779 0x1d7c62b48118bde 0xa9e34782a69027 0x322a34fc6890d3d) (w 0x1f2c76c48178f8e 0x18f63a4863c9033 0x399a40dc7d11d65 0x1534791481d861a))) (q (q (w 0x20962a38f58903f 0x2992413c74f1361 0x1f4418c482b8e5a 0x5fe3a0817e8633) (w 0x1fba1efc7d107bd 0x95462747ef8d12 0x20de39c8e64905f 0x3b4a41fc73d1d85)) (q (w 0x19f47b648458eb2 0x21263aa8f88908f 0x572425c73b1f15 0x1ce4684415d8616) (w 0xb6e39c82da90a3 0x8fa0e6c3110399 0x15542af423f861e 0x1f763e687dc8abf))))) (q (q (q (q (w 0x397a116c7410459 0x1ce473648558e6e 0x11163a5844490b7 0x2a2242ec7371dd1) (w 0x1d64582485f8e7e 0x219e39c8ac490c7 0x5219ec7cf0679 0x1c3418e40158616)) (q (w 0x21ae3968790863b 0x2ea315c6710c55 0x1f440a140bb8f8a 0x19c63e087868287) (w 0x3b9a057c407015d 0xdd407d44079782 0x18f411540fb8e8a 0x18f633788448457))) (q (q (w 0x3c923c3c03b2045 0xd3c43347c18382 0x18ae39e862a908b 0x101a05dc3750175) (w 0x1ddc3f644078e6e 0x1e923f6c7a10f46 0x6162ba83d1030a 0x2952433c07308ad)) (q (w 0x137c76486e50d8e 0x16ec31f81ed07f2 0x1f443a286830c42 0x3934228486d8d4a) (w 0xd8457f486f8282 0xa5417448718e8a 0xa3c2b487be90e7 0x1a3c0a386e70b7a)))) (w 0x1b2c7008d250d4a 0x1f143b98b3314aa 0x28f 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,6980034645),(3,3837341644433029382212),(5,8412688192242479177875),(10,9408839382824771821737),(13,3136216737647807332357),(14,9076843046387410395302),(19,98967322140813),(21,810742502202318997),(24,1008923427472842921),(31,1153049061915754607),(34,563009332753956893),(38,122607224676495),(39,13825794191),(40,1035941177416278159),(41,999917878961823879),(44,85771571437601),(51,436899746289295377),(52,8265010621122144370740),(53,7416419876181286092936),(55,8560262138234951311495),(68,53332488675393),(75,9445746396616225054880),(77,162184005533772),(78,8744279165676485885988),(79,76774168810667520975085650),(80,9445746397714998100125),(84,139094060081216),(85,4280135550448905371693),(86,7423676388583081251012150938812476),(87,27204041017111690512547879),(88,292758717542432797),(89,1819489987813842985),(90,77380661434346623454322867),(91,531472590289051655),(92,9445795929614452129967),(93,77078355904207155763118132),(94,8117378109642684268596),(101,8301940149613669564564),(103,123708548612265),(107,9408978994412817555616),(108,8301940157860812079252),(111,118209647952019),(114,27203967239142594794635270),(117,38387158345452511361040413),(125,1139511872942481555),(134,8117540287063193264261),(136,7859141737249454235781),(137,954862087519248519),(147,77380587498735597457416340),(148,3914970574576625371637836923453534),(161,76472860120867794385805481),(162,141304223498304),(163,77078356084381381119516853),(164,15100813376),(167,9224371956933029240979),(168,9039904516195933970589),(173,42540427933791409389187082171104878761),(174,8449514115399096279176),(177,1139548160047980764),(178,1148544912062988454),(179,418870503634346005),(180,4612109407376003186714),(181,633902378470275643323539177662),(182,66498963579883003948712076),(191,1139536614974103716),(194,626471413061307075289770860613),(197,4686022498752313917487),(199,77380587539282838314983444),(200,1139511872942538909),(201,869298094323564692),(203,69825095983169),(213,292766964148117536),(217,77380661164109754017251485),(230,1153061705292783773),(236,60453080143727095429201948),(237,1148557008704118973),(247,55617265986633110162939977),(251,125907236135081),(254,19608222563471557371704759905662705668),(266,139644487065687),(274,65289853472986468395065491),(276,6789194548878142374023),(277,1153060607123431581),(278,9445872502354197463197),(279,126457260343401),(287,139103590326441),(289,1148557006153883817),(290,220455974060076),(299,633901773232526003921429897298),(300,9408979014206577254596),(303,1153045214564786336),(304,604186074354943536044875063464),(307,77380587606836832189685934),(318,238715522013962260),(321,58337681405931764137042065),(324,1112492474403037332),(325,36876591452319023630557203),(331,1013428127551529110),(335,1144031959606591520),(339,125907840344228),(342,17249050720),(343,4949482416688578056022604863799428),(346,727944410248868925175312482327),(349,106115355779217),(356,7674624745369370738828),(364,105015239254048),(365,563009333223759925),(370,828761848916770973),(372,140203236565158),(374,32988905898004),(377,1099008066954502340),(379,900801844728102964),(380,999917878961578119),(383,846777897163456660),(388,77380587377133459514589332),(395,604184865318429938479321612437),(396,139103322054813),(397,35667148993257142550298631),(398,611612505554079163135789801636),(399,73751411801025943365296276),(400,554006529867948068),(401,1153061709118496958),(407,9445881518899099820187),(414,9408852893623519715476),(425,1040457421158785193),(426,1819489987679658030),(429,106115557081245),(433,42540427923883657281088015168472858652),(443,139100905914525),(445,9298023808193998979227),(450,1819524072808636460),(463,4612208486565724725284),(464,42041784859015451887492429512637538375),(466,123708548628649),(469,73751264213558706180432020),(476,9445872502352587006140),(478,1040455223679312073),(479,563003285440184340),(481,9482599337519161180296),(490,4612154448320548937801),(492,563000536661114948),(495,1139536614907257008),(512,8265145769249046364316),(515,2535548814156867580247910194921476),(518,139103053660317),(519,12027664488512367419431),(520,1139536612960837796),(528,999917878962151559),(531,30830486416546749686530052),(538,1013431426019328157),(546,66498779337646440900370566),(549,463926291520200745),(553,4706083592785844875715963922743428),(557,12483698857),(559,123708548390981),(560,224306412503116),(567,1139534415615705294),(571,123705863176220),(573,633901773380113490954656653488),(581,85770296369245),(591,139103322218702),(593,38387453479846891496267846),(594,9445872506202488479932),(609,563003284902903825),(611,292185285143130397319258210311),(613,126455716831366),(614,7121271971551084273725),(635,119990241451739539671531524),(650,50583239688212),(651,563003284634443793),(655,990910679573102740),(659,77380587570808037050065044),(662,51682885550102),(664,4021840609816753848364),(665,108313439240333),(668,999917878962077846),(671,118211795779765),(684,123705862881296),(687,1153045213155238048),(688,2069045968353243100729199882051590),(689,9445746396616225038496),(690,563003285574426644),(691,9445795942808457650352),(693,454907547729051716),(703,9445602261634255274141),(712,941309501624598596),(715,29017651170518961356374044),(716,9335083949321524420772),(733,1099008066954502308),(748,123709689569486),(751,15101280465),(773,5192923325414011229617768054988956),(774,77681785940487371027021960),(778,9371648620261259255829),(783,1031430429688086685),(787,5192923322692562553955805833895977),(788,3837359656632179826705),(789,486445391383273513),(797,123709689569425),(798,495452590638293065),(801,1062977070777794724),(804,1153061708313116883),(807,1148557008569901247),(808,287220224957064503152223617030),(809,140203236565190),(814,1753207),(817,1071984270166769830),(818,5192923322689463487414233655967764),(819,4058752127208774099017),(824,77380587539267439045378089),(847,127007486189734),(849,3209967671400791711748),(862,1148557009106772159),(889,3726625148993387438100),(891,9999908916),(894,69825297104947),(944,9297861653862831333392),(949,77380661434358720699572412),(950,572022030170824763),(951,9445795942810202538191),(952,9445872502352050094257),(958,74357940935341590908985522),(959,139652338819167),(961,131407143452876),(963,3689691127350883926025),(964,1148555359436914878),(970,7416419867934143463557),(977,1153060608667254972),(979,9002880406064584867988),(984,69826371108926),(985,1148553159809441964),(991,1153061708313116862),(992,7121280977100065587333),(1004,213856219611140),(1005,436900846605959197),(1006,1148557008771539137),(1007,218254266122244),(1008,563017029335293981),(1009,213858904293420),(1010,222652312633348),(1011,77077581330138582339649705),(1012,53332622811168),(1013,76473561146694288360972489),(1014,9445872510600199241902),(1015,1108012517094449353),(1016,42540427859497475283016244316735316036),(1017,15302197353),(1018,1153051262549614759),(1019,119860794851529),(1020,1139538264443338916),(1021,4280131070491999150116),(1022,9335151509363181977757),(1024,1144039660952993897),(1025,42540427918933106160482617329886527656),(1026,7084410015749225414812),(1027,3350805),(1028,3252503),(1029,4279914870218672152617),(1030,3318043),(1031,122608030015634),(1032,1148538315932745878),(1033,1071983720276877513),(1034,468412297619251205),(1035,1148557009711014095),(1036,140202833797265),(1037,1139538264174731440),(1038,959377234502000809),(1039,999917328266281095),(1041,3252519),(1042,968391030222250120),(1043,69827377872990),(1044,216057927548972),(1045,69827377856604),(1046,217707194990636),(1047,4575283464424686755886),(1048,222105241501740),(1049,224854020571180),(1051,563017029805056045),(1052,3350833),(1053,213861052039244),(1054,216060075294796),(1055,454892702778163205),(1057,8412706195644597207197),(1058,68725181423645),(1059,3800484189480675614761),(1060,572024229798355023),(1061,563005484866117705),(1063,633901773084789919550507647136),(1064,563017030878896181),(1065,3252549),(1066,563003285440069692),(1067,3318085),(1069,563000534513369133),(1070,563017029335531597),(1071,414377898519330836),(1072,3318087),(1073,3837386689776091471910),(1074,222657145061452),(1075,8560262142083443769479),(1076,217709342736460),(1077,68727664771132),(1078,76473081517835373067698357),(1079,4624936624419614004798506415685768),(1080,9335079424828760301736),(1081,1148544913941979311),(1082,3318097),(1085,3219805),(1090,9445872496856035664072),(1093,3252585),(1095,1013427027637182621),(1097,3984965149811403989012),(1100,1765480330611507246),(1102,140203773345996),(1105,9408979012007151444116),(1107,3984965149812410720297),(1108,3837377668281373466665),(1109,140202833862860),(1110,127008694149255),(1139,633891797232867035848850964520),(1140,9371909852130196578344),(1149,81919253839900),(1189,1008928926910300366),(1201,463922444504809545),(1202,463924093772251215),(1203,572025880072405054),(1204,51682885672982),(1205,68726255427661),(1206,140200686117036),(1207,69825297276990),(1208,69823140833611887920095368),(1211,9408812373322977894598),(1212,463922444504735766),(1213,959377234770149510),(1214,9445881522748330311893),(1216,9408852906269715611798),(1217,572025879938170940),(1218,73752444949314405024301189),(1219,7969952822025367494789),(1221,9445872512251077689564),(1223,4353927054535982620742),(1224,9408979022452780179644),(1225,990910679573217461),(1226,201766424133708),(1227,66498004196050638557839424),(1228,9445746397716005191881),(1229,1148557007965880501),(1231,77077323035185857238147232),(1232,119303454752840),(1233,64987179143083960426365063),(1234,35062686146501874832449572),(1235,977386677893398592),(1236,73753182891143743537709225),(1237,12953526312),(1238,12415664168),(1239,1040449725517078678),(1240,572025880072536158),(1242,73752777004220180550230217),(1245,572025880072536126),(1246,9445881522748867313852),(1247,1031448024156020871),(1248,14563311688),(1249,9408979022453115945148),(1250,69827377872958),(1252,12415565864),(1254,106115355779241),(1255,833251697265803292),(1256,8117540287063462060180),(1258,1153045214430568608),(1262,1153060608197492924),(1263,101709120962600),(1264,1143996227424780340),(1265,69827176415294),(1266,1130508518354239582),(1267,3320765255823988736044),(1269,3837377660034230853670),(1270,968384434159108228),(1272,9445872513898734166197),(1273,120960709206197),(1274,47834460618772),(1275,9335065928324669931654),(1276,4280113054991763529764),(1277,633901768398830479986183807017),(1278,31131979875570177766735876),(1280,105015844151461),(1281,1153060607593390268),(1282,1153060606586618013),(1283,7969952819276588228755),(1284,9445881522746786488477),(1286,8560158546095726952584),(1287,4280113056093489889316),(1290,572022030372397118),(1291,9445872507302470000848),(1292,1139534415481462938),(1293,77380587521269540660576461),(1294,9445872507302470000816),(1295,382843355748802580),(1296,139650796069031),(1297,8523301086745796616327),(1299,73752518749803148616515732),(1300,77379554463061318557016224),(1302,4686004471161141313558),(1303,972883634532098184),(1304,7416460413525734768776),(1305,9445872482560236716189),(1306,4612235521359775965213),(1307,572025878662783005),(1308,563017030140600349),(1309,454896551270359060),(1310,74357940935342691024781490),(1311,7969952819276588228756),(1313,9003042551046480740485),(1314,7969822190145429897349),(1315,522463190534496276),(1316,4095636601008770613294),(1317,69823350833184),(1318,69825498456112),(1319,9445881522749001547998),(1322,139100905971886),(1323,30226466255621554296102916),(1324,4538421519069932724260),(1325,572010484829143110),(1327,69825498578976),(1328,1010190507854859483463891394592),(1331,76473634987712128990462130),(1333,240187571441019951737509085201),(1334,8412616123095850721344),(1335,9445602264932790042685),(1336,77380034150470326601253037),(1337,1153052362061512877),(1338,77380550686333686760734924),(1339,140204578291884),(1340,562985691106377760),(1341,97311141625888),(1342,77380034150464820049575968),(1343,454914145604223049),(1344,114905475416096),(1345,1067421839351775324),(1346,9445602263833815408807),(1349,77380550686333686760472748),(1350,1130507418708377692),(1351,74357940935341591244529842),(1353,4612100396326712680468),(1354,201764276387884),(1355,125357748035653),(1356,4612235521359776161861),(1357,81919790981188),(1358,1040433780048076967),(1359,1026930671908069381),(1361,4612208495363965493268),(1363,106115557138606),(1364,103915996954781),(1365,68725651431484),(1366,4612208486567402569788),(1367,382843355278901268),(1368,564565040962565720007884816552),(1370,15435898981),(1371,4280081520999218651204),(1372,122602056810528),(1374,85768417288277),(1375,314473646569875856253933592620),(1376,8560320698775009263749),(1377,563013731270230067),(1379,9408812373322977427551),(1380,436896998315434013),(1381,936835043887792261),(1382,1139529467276443805),(1384,53332622934045),(1385,8301940157860812161172),(1387,292766963879641105),(1388,9445746397715198877729),(1389,990910679572062229),(1390,9002984003701568995476),(1391,69827377684545),(1392,1134992872366907445),(1394,1153052362061488304),(1395,572013783363952662),(1396,77378373754333815486283921),(1397,125357748199465),(1398,562996688168853533),(1400,66497856833787026402869393),(1401,74357239914028594649227462),(1402,240187571441019956135555612716),(1403,631417429234200764237563035796),(1404,4353927054535982620710),(1405,4686036008453026578461),(1406,572025877857533981),(1407,73752887558569537844977832),(1409,38387490413869084560539692),(1411,9445746397715736690781),(1412,1148524020201070752),(1413,77379554481080115515695264),(1415,9445746397715736682656),(1416,9445746394417134690464),(1417,9445746394416463216797),(1418,77379554476576516559077533),(1419,9076870067985173766183),(1420,3914970574576625371637837124780126),(1423,292763115857453076),(1424,463926292795432998),(1425,8818075149170713051206),(1426,69827377725500),(1427,121504558719036),(1428,69827377741886),(1429,40545916528978668292919869428718125092),(1430,846777897163235461),(1432,126457259827241),(1433,1153060609606852796),(1434,463918595878494230),(1435,562996688168656916),(1436,972894631594852533),(1437,1022420481855627428),(1438,1022418282630906004),(1439,77380587570812985120686244),(1440,77380587521266241387331744),(1441,8302021240249378193558),(1442,1040457422434017446),(1444,69827176357953),(1445,896281203341713490),(1447,14362534021),(1449,9335151509363249086587),(1450,1148553160883183793),(1451,65289853477490068022427795),(1452,287220224957064504800886964228),(1453,1139534415213011092),(1454,139101174472878),(1455,1135011022027219100),(1456,9076870068535266418886),(1457,73752444949314401467441285),(1459,138548934615101),(1460,9445881518899099844780),(1461,9298059818841827450941),(1462,121502545141792),(1463,9261364533069014925476),(1464,68725987065885),(1465,963869838073323654),(1466,125355601207437),(1467,287220224957064504802296365062),(1468,8449581680390435315848),(1469,1031448024021803144),(1470,125909182521477),(1471,292763116058705949),(1472,5192923325413826708133835431026844),(1473,623990997887383082222459519124),(1474,9445804950009323200717),(1475,77380587633871627382128813),(1476,77078282130749907755303060),(1477,8449437547607555735699),(1478,69823350931488),(1479,117107988775046),(1480,14295408774),(1481,7969930299079226892424),(1483,69823350874141),(1484,8486403092793753395252),(1485,9445881513402213130416),(1487,77380661434359819607212218),(1488,222657480679500),(1489,9371972920119111884869),(1490,17046183999),(1491,35738289143837),(1492,1144039663100477545),(1493,15302459497),(1494,9445746397716005191887),(1495,1148541614803321039),(1496,117112149426308),(1497,8117540287061850898564),(1498,15302295669),(1499,454896551270432809),(1500,9003002017000365129797),(1501,9002857885867424759941),(1503,4612172464368527310884),(1504,3136320334185749331972),(1505,465521072037195040879723323460),(1506,9076766473646993752159),(1508,633901773084911518939671339176),(1509,752191854459879465),(1510,69825498677280),(1512,9261373529272213880982),(1513,53332488708128),(1514,106113676836880),(1516,53332421550112),(1517,522470889196527684),(1518,572010485097168925),(1519,572010485097603104),(1521,1148557008100319422),(1523,495453140528414790),(1524,9445872510600199241915),(1525,1026918033095172228),(1527,9408812373322977894601),(1528,1139528917520589001),(1529,69826907979835),(1530,69826908004411),(1531,53331616145440),(1532,4462664967283387205360403575185556),(1534,563013731270230075),(1535,563013731270221853),(1536,572024230804594735),(1537,572022030170726447),(1538,9408979022453853921468),(1539,633896634412110201894426558526),(1540,968373434143703104),(1543,436896997912928321),(1544,2361444477154332344336),(1546,3542180230654153293840),(1547,3320778767723590647824),(1548,8523395679932775022793),(1550,25390246441303524251942918),(1551,9076798001594171465878),(1552,1148557009711120606),(1553,7379562373944026071057),(1556,563013731270139949),(1557,563007134804648013),(1558,563013731270271035),(1562,59380540940324),(1563,35667149065323536305479753),(1564,35667149065323536439697440),(1566,9445881511203122577584),(1567,4280131071041889673284),(1569,14610258205025279508553),(1570,17249050688),(1571,17247993920),(1572,4280113054993441464356),(1576,69825297129531),(1577,141295700901952),(1578,1153061707843354814),(1580,1148544913740849353),(1581,9003002018100078477460),(1584,103908211408928),(1585,633901773896676362166603358240),(1586,38387748641262869798314016),(1587,563007134804353069),(1588,572025876515348512),(1589,436900846203305999),(1590,108312969494662),(1591,68723839295520),(1593,3837359656632179630088),(1594,9335119979764321132676),(1595,9408979023550479794357),(1596,1040449725718405270),(1597,60480052568102),(1598,69827377766462),(1599,15436906601),(1600,468400752277233669),(1601,1144030860094988372),(1602,12953460752),(1603,572022031244599355),(1604,5111771402567281864138860839272596),(1607,68725181653069),(1608,572025878662610973),(1609,4021840617514677665836),(1610,4021840617514677665853),(1611,1837529677708247086),(1612,121504558489632),(1613,1153049061915754605),(1614,563003286044188704),(1615,68725584339004),(1616,9408947490108965724326),(1617,1819489987478298665),(1618,571992890025566240),(1619,314465183056012789434441646124),(1620,9408947493957323702462),(1622,522468140417458244),(1623,9445881510651621875888),(1624,1148544912331448513),(1625,1040453574143418569),(1626,113261375807631),(1627,70126220906306276918108296),(1628,8523368657784785150088),(1629,604183655912936430039030988932),(1630,1153060608197230779),(1631,1108012515215138985),(1632,9445872513896452366510),(1633,563003286043754525),(1634,1824027674583752780),(1635,131400163115070),(1636,12953534641),(1637,436900845800652817),(1638,7822068058931142991945),(1639,9261364504478491115668),(1640,138544975421525),(1641,55617265986633109827395657),(1642,117110136283270),(1643,981902929958609095),(1644,968391031363379333),(1645,562985690770808864),(1646,574473094970082794893887996036),(1647,8560262142083443769477),(1648,574473094970082798742581878982),(1649,73752444949314404689027219),(1650,65289669010057028514799751),(1651,8523395679932774531204),(1652,9408974512256620175567),(1653,66498484090639526938181777),(1654,1153061709319676109),(1655,7859141737249454276765),(1657,633901773785923822537653264552),(1658,35667149065325183559393312),(1659,1067478469435760772),(1660,32946918275626545650696196),(1661,19276016969143894476424433561640673341),(1662,11215841098488600633360),(1663,574473697957081921931403395206),(1664,4353900032388126875727),(1665,1148538315999994054),(1666,9408947490108965724358),(1667,42374132388109497791028127430919815206),(1669,1076486768202145926),(1670,53332488675360),(1671,515044718053547161499015979150),(1672,436900846606229533),(1673,77379554490087314904653984),(1674,110510717608068),(1676,3763397025106856566790),(1677,76472859994754359898669204),(1678,9335178535360133865692),(1680,1004367593928802374),(1681,9335065929974743072916),(1682,1153060609606852828),(1683,140203236270257),(1684,8744279165676485886020),(1685,680108421227929682),(1686,77078356160953568625934520),(1687,69827377766429),(1689,7969822201690503389317),(1690,7969822190145429971077),(1691,4990042280206309504225034221305990),(1693,9445881511201511907504),(1694,32988906012692),(1695,572010484694515741),(1696,191870819483724),(1697,972878685320413319),(1698,9482599339721070387333),(1699,51682885648406),(1701,30225949719762040749342724),(1703,88517196365916),(1704,53332488675408),(1705,7859159753297432559764),(1706,9003056068993060610221),(1707,53332153073729),(1709,10219933115482406223945),(1710,572025878461734974),(1711,9076770979996407218326),(1712,77380587570814084632092829),(1713,1153052362329686097),(1714,1148557007496159389),(1715,4575283472122610548773),(1716,9445795942809799827632),(1717,454914145604149268),(1718,4612208486566060204064),(1719,9445746397715736633504),(1720,9445746397715669524640),(1722,75566940623003906559590578),(1723,9003002018649834406021),(1724,73751743860435318383739014),(1725,4685909891720541642781),(1726,1153061707239112879),(1728,68725987008541),(1729,1013430876733325493),(1730,9445746397716005183689),(1733,9408884439714182586569),(1734,1031427680908943508),(1735,1153061709118496990),(1736,8302034753247350358097),(1737,69823350775825),(1738,9445881514501254799550),(1739,1153061707440578750),(1741,8523368657784919343254),(1742,70126147096801536703266948),(1743,9445872506202152771741),(1745,7933005276386621046932),(1746,77380587633871626241056925),(1749,8449581680390569533588),(1751,9335065929974743187604),(1752,76473782561666368001384636),(1753,77379554490087314904318097),(1754,9076770979996205965462),(1755,628947897160002727845331353750),(1756,9002984002601856114836),(1757,9408879927867479834831),(1759,292768063391268881),(1760,8302007727800557535380),(1761,9076798002144061571207),(1762,53330676531248),(1764,9076770979996205637767),(1766,139102651064477),(1768,121506840191070),(1769,9445872500154369015956),(1770,1130525566757953671),(1771,9335065933273747882177),(1772,4381525419301992269962623283429508),(1773,1031448023216472260),(1774,9445795942808658911401),(1775,9445795942808658780335),(1776,1031445275242733749),(1777,77380661308244735987212496),(1778,9003002018649833898131),(1779,8560262142083443753129),(1780,9445804952206936891567),(1781,1013428677844263047),(1782,125908377215123),(1784,77378373745326615426236561),(1785,9408852908469007302810),(1786,1153061706366836926),(1787,8781695141207319584934),(1788,9445746397715736690881),(1789,9076798003793396162695),(1790,127008023060627),(1791,1139536614907093149),(1793,74357498236005667703169159),(1794,1062977070777794597),(1795,1049465172316979241),(1796,70126220906302428560302216),(1797,436884902144081949),(1798,65289927291497307614773383),(1799,9445881511201579065520),(1800,4990042282019735149658621567631494),(1801,307037240588872628475169177628),(1802,77380661366800326631866544),(1804,4612208489316181753924),(1805,53330676531260),(1806,8560262140434176311432),(1807,9076798003793396162710),(1808,8560302678878136598664),(1812,140204712960220),(1813,1148557009039925461),(1814,959367887847833764),(1815,1144037465621381325),(1816,5132068673496698013831782027903044),(1817,572025879535558743),(1821,53330676514864),(1824,586853704731496090487578239174),(1825,12147925126),(1828,1040432680737775752),(1829,47834460635158),(1830,125359158239381),(1831,9408911461862038323398),(1835,1139514621720789020),(1837,1139540462862344349),(1838,1842018980395655174),(1840,123709689569481),(1841,77380587633871626241040558),(1844,53332622835729),(1845,53332622778385),(1848,69824827367446),(1849,68723839320093),(1850,563003286044024861),(1851,103912372183069),(1852,959382182841196677),(1853,53332622876701),(1854,69825498677277),(1855,69825498619933),(1856,1148544913942175945),(1857,9445881522748867059900),(1858,1139534415213011125),(1859,9002961468658854166676),(1861,140204712976574),(1862,4021858626415561875526),(1864,9445746381771073061040),(1865,126459138875433),(1867,1013428127954018461),(1869,1031430430090764457),(1872,9408979023550479843517),(1874,69825498456124),(1875,572010485164728352),(1877,105181121517887267174752284),(1878,9445746396616023679136),(1879,114905475432480),(1880,954875284611965093),(1882,1153045214564909201),(1883,139101979811997),(1884,563000536661000252),(1885,1837521980522930254),(1888,1783494729120989230),(1890,9408979023553500029150),(1891,1144037465621504206),(1892,1153060606586691772),(1893,995412079304810661),(1898,1153060607593193645),(1899,9445746397716005167305),(1901,54432000286740),(1902,118207634522244),(1903,14429642884),(1909,1918587496001439842308),(1912,7969961814929628725395),(1913,1825617434191872281639170223775790),(1914,8301994206005149466760),(1915,2080887),(1918,531476438915366919),(1921,2353007120167293719528285115924486),(1926,77378373754336014173970577),(1928,5192923329947888899567644306800796),(1929,4280099517803394310164),(1931,77380661434355422500454590),(1932,17047535735),(1933,9445746396616157954241),(1936,8191327264454791561351),(1939,572004986935435337),(1941,7933005263191206428817),(1943,1783478785128718412),(1944,572010485097619518),(1947,563003286044188737),(1948,990909029500354708),(1949,120960574890117),(1951,572025878663061566),(1952,963883583378350217),(1954,7969952809929598738592),(1955,9076870068535266394247),(1956,30830929165428868883472390),(1957,38387490413871833339609132),(1958,14905532195049400811564),(1959,8301994206005149368453),(1960,9445881521099197178046),(1961,604186074354943536044875022504),(1963,117107988676740),(1965,69823350931504),(1966,3394583752918373408805),(1970,1842007985816510510),(1971,31131795439656287464644612),(1972,609136020754362200886062203080),(1976,563013732344225877),(1978,35738154827793),(1979,74357424381469331744473255),(1980,126457193283751),(1981,572025879938302012),(1982,2576175538225075449395465706487852),(1984,7969952812678377611414),(1985,7969822190144960209031),(1986,105011884302433),(1987,563013729055580196),(1993,463926292795170823),(1995,563013732344258651),(1996,563013732343963701),(1998,436895898468458528),(2000,563017029469773901),(2001,8117540287059636330629),(2004,52231164887063),(2005,66498188942734347585355909),(2006,35738289143825),(2007,16118796218248538728711557996649717792),(2008,725148265993715797),(2011,4538430527368699109414),(2012,33551012273072582468943916),(2014,702640713217327184),(2015,4353900032388126728239),(2017,436895897461628957),(2018,14647097629632178044934),(2020,122106193546838133239447581),(2027,9408979023552627589310),(2028,3763586205431351590988),(2032,4686036009552672604239),(2038,4612235521360380043309),(2042,88859885123832280323784710),(2043,1013431426824650909),(2046,69826371084375),(2049,5132053815797784654234915712122974),(2051,1139510219983585308),(2057,4021858607171692167176),(2060,77380587539282837308948508),(2074,454899300049461268),(2085,139100905013276),(2086,1783494178157273166),(2094,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bb243bc0770271 0x232a43ece63051e 0x220647a887f81da 0x220e46780ed11f1) (w 0x236230ac615120d 0xc7a443c90301da 0x2bac472431f94aa 0x23b433688ee9113)) (q (w 0x614288488d9d26 0x1433584ef13ea 0x19d44a841858e62 0x19e447648a591d6) (w 0x257a444caeb1112 0x296a458c8f30cea 0x3d22459c4ef181e 0x10c2b085830aee))) (q (q (w 0x15863a984ef0a5e 0x13bc2e68a5b1166 0x1ff430a89f48aef 0x24dc3f787eb08d2) (w 0x18fc1e888f30cfe 0x143358f5304d2 0x1d0435285bb0c42 0x400c24e8abe8ffb)) (q (w 0x1d4c27785cd14b6 0x1e963d287630152 0x1d043f787eb08d1 0x1d8c5a448b38c42) (w 0x1dd43f784689173 0x1cc471847ef8e2e 0xfe2482c6a50e82 0x1ec2221c44308fa)))) (q (q (q (w 0x296c32689738716 0x25d600284ef0b9a 0x139452a86cb0dc9 0x1dcc3e281471666) (w 0x2d2c727497f8d4a 0x1fcc00249898b86 0x9845cd87fc8fe7 0x1a943a080050cd6)) (q (w 0x1ff43e287f30c42 0x9a438b890484c3 0x16ec2778f5304c2 0x1d04310863f07a2) (w 0x1433587f30d4a 0x349438b801c84c3 0x143c52a85750fea 0x188431f83d104ae))) (q (q (w 0x24ba3fac6a50e82 0x23ac0a387fd8cfe 0x1fac3f7414792aa 0x19fc1ba8937120a) (w 0x161c3e288f311ba 0x9840a3850f0fea 0x1414310863f07a2 0x14335873109de)) (q (w 0x51e3f986a50e82 0x334021846d1a95 0x170c297852b0bfe 0x143c00c83d104b2) (w 0x10bc71485750a22 0x51c11788a51162 0x1cc4002875309de 0x1ff20a3c7f30c4a))))) (q (q (q (q (w 0x1c5c3ba88eb1166 0x93c13489050f4a 0x143c2ba85bb0c96 0x1d04310863f07a2) (w 0x1433587f30d4a 0x966398814709de 0x232c7a483750741 0x2f6c2c1852f0086)) (q (w 0x192c2e68a5b01d6 0x1d4c277850f0aea 0x10bc48880eb8e62 0x3d4c0a3863f07a2) (w 0x1a943a0862104b2 0xe86002866b0fe6 0x3ac3d2c67f11c1 0x1d04310863f07a2))) (q (q (w 0x1433587f30d4a 0x3ac3fe88ea81d7 0x188412c8f530742 0x1a943a080050cd6) (w 0x240a075c1470fe6 0x1424e864d0ac2 0x245433a88e0828f 0x2272075c00501d6)) (q (w 0x38a4372859f0b5e 0x19ac11788b109ca 0x1e0a12cc7d10d4a 0x1fbc3728d1d0b3e) (w 0x18fc43683e909ca 0x141412c862104c2 0x1a943a080050cd6 0x96607587d10fe6)))) (q (q (q (w 0x18842dd82691ea5 0xf7c1518f5a84c3 0x1d043358261045e 0xf7a1d0c3310d4a) (w 0x295411784e51bbe 0x96412b83a10fea 0x1fcc35280eb0fa2 0x2a4335873109de)) (q (w 0x107400740eb800a 0x14ac249856084af 0x241c3bf86791aae 0x1d4c277852912b6) (w 0x1f9a12cc955000a 0x363a1d0c45b14e2 0x1dcc3e286c31312 0x19ac05484ef04b2))) (q (q (w 0x116e3a9864b000a 0x10cc00c8491084d 0x144428785f3019a 0x32fc73185750ad2) (w 0x14bc29583ff0086 0x1f147458d8f0b86 0x1c6438f871104b2 0x14277852908b6)) (q (w 0x1d4c32580eb0152 0xc6430a42598e62 0x109c22f89f4884f 0x109e07580051752) (w 0x32fc388849f1cc5 0x170c29583ff1c9e 0x1b0c6c7875b102e 0x1f4421387731d16)))))) (q (q (q (q (q (w 0x19ac3a984ef04b2 0x240a12cc0eb000a 0x3d22213c9010cda 0x14ac77e87e90926) (w 0x173c0d48d5717b2 0x13bc33c866d12a2 0x1222dc0050ea6 0x96612c8913156a)) (q (w 0x158632585771221 0x23d448980050cf2 0x2c1a2bbc0a904b2 0xf44295850f0b86) (w 0x15541d280cf07fe 0x1cc43a984ef09ca 0x1f4407580051756 0x253a2bbc5770c2b))) (q (q (w 0x15dc22d895712ea 0x96630a80a904b2 0x143c2ba8e291231 0xf44398845b89de) (w 0x1d0435286210c7e 0x15de12c80050cd6 0x244452d84371aad 0x23d400284ef0ac2)) (q (w 0x35822b0c0a90aee 0x15de3e886a50b66 0xfe423484e50edd 0x15dc305859f0b5e) (w 0x18fc0f385610fa2 0x19ac28286210b76 0x3ac054839b000a 0x158612c86a50e82)))) (q (q (q (w 0x116e398845b04b1 0x1f1471483631379 0xf4431f87191232 0x143358ac908b6) (w 0x96435287410736 0x15d404443638152 0xd8e1b1891088b7 0xebc1518a810ddd)) (q (w 0x15d419888c9035e 0x23fc3e289bd0176 0x1e041b18907017a 0x1894002866b0152) (w 0x3ac12c86a50e82 0x1ec421b81468177 0x173452d838b1aae 0x51e054800509de))) (q (q (w 0xf4417681c90821 0x13bc0c285130662 0x1a943a080eb0e62 0xd8e326852a830b) (w 0x25441c585e10f62 0x1d4c00284ef028e 0x2ee05d85610152 0x232c33983191215)) (q (w 0x140c280ed122a 0x51e05d856104b2 0x182c24f84b10749 0xf7c37282b9045a) (w 0x240c33988f909ca 0x158405d87d1028e 0x1433582590d4a 0x2ee07580a90736))))) (q (q (q (q (w 0x51e72481030755 0x161c187808511ba 0x13bc4aa8ba90a22 0x56a0c2c731000a) (w 0x1444295857507fe 0x3ac398875309de 0x1d6c74580bb0e8a 0x1dcc3e28d8f0b86)) (q (w 0x3ac05d8745030a 0x214724831e82b7 0x2ec3a28ba9061e 0x56c070800501d6) (w 0x8b63a2831e830b 0x32fc04284af1e81 0x14a4187822d1c92 0x363c07080bb01d6))) (q (q (w 0x6143ad87730f8a 0x56e0028c7f02b6 0x2a5c4658085028d 0x51e1878d7b13ea) (w 0x107413386e312e1 0x41c07b800f1446 0x2147248a55045a 0xf442888575061e)) (q (w 0x253c33c892f13ea 0x1cc400284ef028e 0x56c05d874501d6 0x2145d540a98152) (w 0x14187822d1c92 0x2a407080bb01d6 0x3ac11f800518fe 0x2fa412640a98176)))) (q (q (q (w 0x24ca0a3c74514aa 0x255a0adc6790cda 0x56e0ad89310ce6 0x11a20c2c6150151) (w 0x16bc38f8b330286 0x7942cc817f0b3e 0x2ec05487d1030a 0x74433240a981d6)) (q (w 0xbb40eb8b588177 0x233a075c73d206a 0x7fa0a1c7a10b72 0xd040a140398072) (w 0x16d423441438662 0x16e46cf417f8b46 0x1dcc5c3897c830b 0xccc65142598e86))) (q (q (w 0xc661528ca484cf 0x18d218fc1cf1fe9 0x9321d5c70707c2 0x20bc319428f851e) (w 0x18840f38ac087c3 0xcd41a288308823 0xce41a58830866b 0x20fc1ed89f88673)) (q (w 0x1c0c5a441d783ae 0xd2e16a82f0868b 0x6ae19f81ab05d9 0x11a22b0c73d1e25) (w 0xcc453e457787e6 0x182e3ab8a2c8b33 0x119623184650be5 0x3ca1bcc32906f1))))))) (q (q (q (q (q (q (w 0x13da30ac7d90ffe 0x310a31ac7df0232 0x19363f4860717ba 0x279a332c70905dd) (w 0x2e5c46546e38b16 0xcc445c87a08edf 0x1ec60ce8783971a 0x17623ecc3311151)) (q (w 0x275430c8097110a 0x1f9e3e885510b56 0x1f9c0dc876f0291 0x3845dc41499232) (w 0x1fae3a180bb1152 0x7444548adb05d9 0x1fce4198c968fdf 0x1fd647a81491221))) (q (q (w 0x16ea1a2c345176d 0x1fd448647fd8e82 0x3e429047ff8152 0x1c6c38e8ab0907f) (w 0xbb416b8c1c90db 0x168c27d851c913b 0x76c3b548b38e86 0x301435e83c683b7)) (q (w 0x1e6c6b186008d7b 0xf4461f476b8aea 0x147448988c98d32 0x1d0c3b58e2912fa) (w 0x19ac50e8c7e8ed7 0x1e6c70a85f29203 0x1aa3cdc7bf0b46 0x148467b81f3025a)))) (q (q (q (w 0x38a44be851d1aee 0x3a84365871b0f36 0x1af41d9836d16ba 0x1d0c166831101ae) (w 0x3a8438d876a80d7 0x2d744b68cc90d96 0x18aa3b5c36d06ba 0x2ccc60289130d32)) (q (w 0x1ac47086750ed6 0x14a446585cf0346 0x1dcc17185f90e86 0x242448a8d650e66) (w 0xc440428a3080d7 0x1a9434182608c57 0x231426b86ea84c3 0x245461f89128ed7))) (q (q (w 0x149434c815b07a2 0x1c6c3cd8f171c52 0x1d0c2948d2d0d96 0x2d742a987330bf2) (w 0x4bc1ae89cd12da 0x24161b6831101ae 0x241418882cd0d79 0x112c48949058e86)) (q (w 0xf4448a89ad125f 0x7041e681310a4a 0x1a5c3768df509d6 0x3a843cd871b1c52) (w 0x2d744b68cc90d96 0x17e4294836d06ba 0x1d0c67685530736 0x1af409a83ca8263))))) (q (q (q (q (w 0x4d660286ad12da 0x180445a84c51381 0x1b6c02c87bf0b86 0x1ab44b6813505a2) (w 0x4c44c88c050aea 0x24146b287430152 0x7f2098c74303b6 0x1c1417782f1002e)) (q (w 0x258c29687090dea 0x2caa09ac40510c6 0x23d20fec4ed0e0a 0x72461a460186d2) (w 0x23d448a8913060e 0x1ab44b6816b0e3a 0x2ccc2d185190d32 0x17e43008991180a))) (q (q (w 0x14a43a181db0ee6 0x2ed421388c88a33 0x38a405e897d0a3a 0x1b2c750879b0e36) (w 0x240c664824d12da 0x1e041b4836d06ba 0x33ca05ec74303b6 0x2ccc47a8243061a)) (q (w 0x25b40b544278ee6 0x30142d186ad084e 0x14a428c80bd1322 0xe6205ec5f90e86) (w 0x3a820b5c2470492 0x258a213c36d12da 0xd0446545198e12 0x9241cb46bd9212)))) (q (q (q (w 0x9e460846f5848e 0x2326198879e8f37 0x24163a185b91b49 0x229a4b8c1c50fcd) (w 0x1a6429288a787a2 0x27468e49758e42 0x1fac5db87210e0e 0x2760e885ab0e86)) (q (w 0xcc425289750f41 0x1d0c05d80e1013a 0x3840c7409d8b56 0x14920c7c7430a4a) (w 0x2e2015c6470056 0x2e61ae8b5d1992 0x179c76b85511109 0x16ac470809d12b6))) (q (q (w 0x179c6c7435d976a 0xd74400888d094b 0x1a5c43e435d8f32 0x1b242a7875b0f7e) (w 0x1d0c5d788170bda 0x23ca323c4d30b56 0x1fae4ad8801013a 0x1aac1ae84690c8e)) (q (w 0x1faa1aecbb50f32 0xd745da85ab12fa 0x27639e809c86bb 0xb8c3c0810b00d1) (w 0x191e08587a680d3 0xda43a18bb90fe1 0x24623ccc9f10e42 0x1e9e08585511146)))))) (q (q (q (q (q (w 0x34943f5c7211b05 0x2d743f647f18b56 0x149c35584688fdb 0x33b42344527910a) (w 0x17dc26f860e90fb 0x1544442887d08d2 0x22ac48c487d8b56 0x21f476b80cf07ce)) (q (w 0x149a43ec5ab0a52 0x149e2d585510216 0x16ac2a88baf1231 0x1ca408883fa92eb) (w 0x360c085830f1a46 0x199a088c5ab0aa2 0xde2333c9630e0a 0x13ec6f98d83159a))) (q (q (w 0x15443a185ab1386 0x19246c1880486f3 0x183c0dc84ab1bea 0x20162f68551012e) (w 0x1b4c10384230cd1 0x108e76a8146840f 0x1aa2afc1c50abd 0xe6c47586d38262)) (q (w 0x2542475c74303b6 0x1d0c0ed839b0da6 0xa1461b8ec09313 0x1f7c31e8b2112c6) (w 0x1c240688019183a 0x3461988bb705da 0x18cc23a8699180a 0x18740e88f930896)))) (q (q (q (w 0x1ccc3a987a90152 0x2634369894e931b 0x8bc1cd88eb1312 0x24424c4c74303b6) (w 0x26263d48989017a 0x3444de498d9212 0x112c61a84750d32 0x1ea405481d11f26)) (q (w 0x2384068c61d0ea6 0x1d0c489864b045e 0x1e842dc86bc9323 0x26763b987430662) (w 0x64651831b0fc9 0xbb438482d505ae 0x19ec0e88bb71152 0x26741d388e10ea6))) (q (q (w 0x262448a8e8b0702 0x2626489898d1322 0x844151803f15f1 0x1a6419887fb075e) (w 0x12ec2ba897d0f42 0x173c0d48d570c06 0x1d4c39787730e86 0x192c34b88e10cda)) (q (w 0x51a01fc98d1222 0x1a5c48186ed0d96 0xebc1c082a31d16 0x9643d083310752) (w 0x355c30184bb0aea 0x1dcc3a185cf0352 0x26344c48911007e 0x3a431a403f9226))))) (q (q (q (q (w 0x19342ba80bb01c6 0x2412071c1a30c06 0x412c46583cb13ca 0x84664288b50382) (w 0x14a43bf8e6b01c6 0x1d4c33d89091232 0xfc3ff88e11216 0x3eba071c91305c6)) (q (w 0x6a46ab8a4d142a 0x50a12cc5cd0716 0xd145a482590ec6 0x1d4c2e68c510e86) (w 0x38c01f891911c2 0x50e171803f0ffe 0x9662e68c5104b1 0x253c49888ed12b6))) (q (q (w 0xfc3a980e30286 0x1e646e8884e81c7 0x24240a1c10b061a 0x238433d88f50b9a) (w 0xfc071872f1232 0x23fc0348920868b 0x1822034c34501c6 0x3f221a2c4c10b16)) (q (w 0x241a2c5cbdd10ca 0x1e663a988df04b2 0x18cc218870514b5 0xebc41782510c6e) (w 0x51c13b89e7066a 0x12f42ba88651daa 0x2f741a286070c06 0x23a44638c51035e)))) (q (q (q (w 0x1cbc294878111e6 0x2cc1d744318cf2 0x51c13b83350752 0x15d42bd88651daa) (w 0xd143038603097a 0x14a446e877f035e 0x10c412c822b0862 0x1a43a987990456)) (q (w 0x162a059c03f01c6 0x6bc3f4860718ca 0x8ac2e68c51119e 0x2cc47288f9126e) (w 0x1d4c03480e3007e 0x345201fc9131222 0x1a6290813909fa 0x180c60e85750c4d))) (q (q (w 0x2422059c0a90fd2 0x1b4c49240e383b6 0x19ec3a180d101c6 0x2cc60e87d881a3) (w 0x7f46a3831b019a 0x180c2ba80bb01c2 0x19ec3a180a90fd2 0x2ce0e887530e5e)) (q (w 0x23da068c0d11231 0x344071c919017a 0x2f448440d191c2 0x3440a3c2e31232) (w 0x154c79d806881a3 0x4540ce874300d3 0x2ec07081fd1a8e 0x74433d872f0e86)))))))) (q (q (q (q (q (q (q (w 0x29c0d182108177 0x1d4c05d85b900b2 0x242421785cd0166 0x19ec0a188f4814f) (w 0x238405385cd0e5e 0x244c01f80d11212 0x6a405940a79222 0xfc21788e10b9e)) (q (w 0x154c43340b3814e 0x305c30e8c388177 0x3a2c465857b122a 0x180c3f483810562) (w 0x173c6ab83a9075e 0x8ac33d87530352 0x1d0c3d0833111ea 0x10bc48c845b0ee6))) (q (q (w 0x29c059803f11c2 0x2ce3a98c64807f 0x162c068c1971c25 0x181c30187e90166) (w 0x173462880a90f02 0x29c01f81a911c2 0x2f201fc9111226 0x29e47188f311d6)) (q (w 0x50e05c84050b21 0xfb42bb866b11ca 0xac40188ef07a2 0x1dd41b6836904c2) (w 0x34944ee871f0e42 0x2b420fec6a50e86 0x29c2e681fd0aea 0x1a944718185118e)))) (q (q (q (w 0x50c49b40a7807e 0x22c41e883ed0aee 0xda4130802b12be 0x1c7c390877506da) (w 0x265c7148d2513ba 0x18943a180a90f02 0x7f65b681438d4a 0x98403581311211)) (q (w 0x1ae3528743137a 0x1ac098c1a311b9 0x38c0fe81430b72 0x135c7de406b828e) (w 0x24240c280b90976 0x1c84352818f0aee 0x173469289dd0eea 0x2e642c840e380d6))) (q (q (w 0x1a3c1e886eb11f2 0x984401802b1992 0x1a943a1836906da 0x1ddc390871f13ba) (w 0x135c2bb402b9a4a 0x42c15f85250dd6 0x22da0a1c1ad116e 0x1b9415f868f1846)) (q (w 0x50c30384bb0dd6 0xac47b84231cae 0x1dd43d586b701c6 0x34944ee87210ec6) (w 0x173435287530e86 0x2e4234402b80d6 0x1baa05cc5b50b46 0x1d8c3d586b70ee2))))) (q (q (q (q (w 0x2e635280b91666 0x9bc68740e38b9a 0x68c46640c5818a 0x16e43a980e30287) (w 0x12ec05c814281c7 0x15d42dc86030bfe 0x1ac2e687530056 0xdb41b48f528057)) (q (w 0x1a9469289dd0e3e 0x17fc25d80e28173 0x2e42ba85cd0c06 0x1ac015866b0ce2) (w 0xae01f8743014e 0x218c4b182130cc9 0x24dc202843d0efe 0x3a94399852912be))) (q (q (w 0xf441f6822f11c2 0x1d0c1718261031e 0xcc469287211c52 0xbec292406b93ba) (w 0x1daa053c743167e 0x1b341d782a30562 0x40640d780a70aee 0x1e0447389070846)) (q (w 0x1c8471486a50c4a 0x27741988d250eea 0x29c45c8d24814f 0xac22d80a900d6) (w 0x1472015c911007e 0x68c825403f8aa6 0x29e2768d2a80d7 0x232a01fc3ed007d)))) (q (q (q (w 0x154c6d540e38346 0x616122884c828f 0x18d20c7c1a116fd 0xaa0d6c4f7022e) (w 0x166a0fec5f9188a 0x29c03442119a82 0x22a2034c5530a42 0x29e0e88bb7113a)) (q (w 0x162c059c0b30c0d 0x84e0d787e918a2 0xac115c7c51231 0x23840fe82130bf2) (w 0x1e0410880888427 0x91610981fd0152 0xac12281970455 0x1fa20cbc1fd0bf2))) (q (q (w 0x65e0fe81970352 0x24dc46281b500d1 0x4146ab84bd097e 0x1a63a188dd0b72) (w 0x1f1403481a90165 0x65c10985f90056 0x1a62e781fd0ea6 0x1afa0cbc5cd0165)) (q (w 0x25bc0fec7ab050e 0x10c7a442138e02 0x147a122c52b0a5e 0x227c1094259820a) (w 0xad4296421390ca 0x9864b184050e0a 0x9be2e2857b0c05 0x242a15fc3ed1e71)))))) (q (q (q (q (q (w 0xafc48542fb8cfe 0x1b1c3f642bf820a 0x180c25d85750dda 0x1b4a218c7d30c0e) (w 0x246422dc7d30736 0xc4406b813089af 0x3a40eb40d7833a 0x135c34584308263)) (q (w 0xb34519874301ae 0x35e03483110fa6 0x193448981310359 0x1f4c1668a331196) (w 0x3a41d541d78622 0xce40ea82ed05de 0x21a443289e710a6 0x2fcc48988cb17ba))) (q (q (w 0x15d40eb87ed04ee 0x2a405986030fd2 0x1f4c1668a33176a 0x18520ebc7530622) (w 0x33400b80430346 0x182c17882ef0a56 0xcc41c086fd12de 0x75c0ce83cf079a)) (q (w 0x1d4c3a180a901ae 0x17e40188bb50622 0x23d403482cd0fa6 0x10e03485f90062) (w 0xf3c1e6829b16b9 0xe6c03540d7818e 0x1ac6f8805880d7 0x84a035c19d0622)))) (q (q (q (w 0x10c48441d789ea 0xce674589148427 0x256c09881ad10d1 0x9ec1c081350672) (w 0x9bc1a08b7f0752 0x1ccc034820f0ea6 0x4d630384bd0fd2 0x13d4410887b1d55)) (q (w 0xce21d5c96304c2 0xce63a1877318c6 0x1e0409a83ab1232 0x1a410787530152) (w 0x180c2ba86070426 0x4d610981a90456 0x3a2c41182611229 0xcc41d4838110d2))) (q (q (w 0x24643a187730f42 0x28244654261841e 0x9842bd891911ea 0x1fa425e822b0aea) (w 0x4d40d48d570112 0x4d603487530426 0x2e345258c030669 0x2cc3a98bdd10ca)) (q (w 0x180c3f480d10fd2 0x24240d480b30c0e 0x10c0548781026a 0x3ac60e863081a3) (w 0x14ac08b81190e0a 0x244c77984930a5a 0x2a43c08383105e 0x9bc3f486070e66))))) (q (q (q (q (w 0xea43a98b7f04f6 0x10c06889090682 0x187461c883a81d7 0x2e4a08bceab10f2) (w 0xffc48589c1010a 0x1e0408b84f50a56 0x180c03487530152 0x45e30384bb0fd2)) (q (w 0x45c48c87c50671 0x10c06889091226 0x6a407586030aea 0x242a075c0431212) (w 0x1f1436586ed0d2a 0x42c11689190572 0x272430384bb11ea 0x242407581a9041e))) (q (q (w 0x3ae068804300d2 0x29347988c031de5 0x1fa44848bf30716 0x34402180b30c0e) (w 0x2422059c75301d6 0x10e02180b30352 0x33f2059c7d31bb9 0x3a41d482ed04f6)) (q (w 0x23d40d6834116fe 0x11844348839188e 0x15d42bd80b31702 0x1fa425d84bd098a) (w 0x1d4c3c086070c06 0x1a943488159041e 0x1f4c03540d1847e 0x1a40d180d080d7)))) (q (q (q (w 0x29ec37440d18086 0x3ff455f86b7067e 0x8442ae89091232 0x15d405988f51c52) (w 0x1fa425d84bd0756 0x2a43c086070c06 0x1a94348820f0ea6 0x28cc03540e9847e)) (q (w 0x26b448487d3059a 0x344074806b841e 0x3a40d480690086 0x346068804300d2) (w 0x246c4d383ed1bcd 0x2ce34886a50166 0x154c042869308b1 0x233c25d80e987da))) (q (q (w 0x3ae2ba85b90bfe 0x137445984d108d1 0x22bc1f6855301d2 0x3a44854117919e) (w 0x344074c6070976 0x45a08cc0690086 0x68c07581a7057e 0x1a402180d10232)) (q (w 0x20f414288988087 0xf92068c63d1642 0x4e21f843b0026 0x3ae00988531e5d) (w 0x2f2021c5cf0085 0x3de205ec7a908b6 0x21451884550532 0x242c4e0890107da))))))) (q (q (q (q (q (q (w 0x19cc325866b18fe 0x2a418882cd0fa6 0x11a208bc04300d2 0xfb426784db1166) (w 0x269c491891b0166 0x19b403480a9022e 0x2f2059c0430ce6 0x2f63e4874303b6)) (q (w 0xb343bf84311229 0x10c33587430a52 0x95c22a411780d2 0x154c0428ded07da) (w 0x2f408b41198822 0x19e449140b38166 0x2ce0598908817b 0x180c2ba8e2918fd))) (q (q (w 0x45e02185cf0c96 0xeb41518eaf0dd9 0x3a2c6c783810b86 0x19ac3e289150d86) (w 0x45c3b980b30086 0x45e3258c7e8167 0x45c10a80e900d1 0x3a605980430ce6)) (q (w 0x11a400784fb107d 0x3cec1f3841d082a 0x12ec2ba845908ae 0x154c04286070c06) (w 0x245448c8bab0b9a 0x10c33580690e86 0x14aa08bc0e90166 0x181c3f4843703ae)))) (q (q (q (w 0x246448585cd032e 0x1d4c08b89150232 0x2cc021866b00d2 0x1ac034404381d2) (w 0x10e02181a90086 0x2422034c67911ad 0x514015806b92e2 0x270c0a4402b8086)) (q (w 0x16ac3a187b106ba 0x244447a87e70fa2 0x10c48840b38086 0x374c0ce859881d3) (w 0x42c3f384d30d9a 0x2cc07487d10a4e 0x3a42d587d10846 0x23d2059c02b0166))) (q (q (w 0x1f444708913013a 0x223404ec0431222 0x2ec20b85f6822f 0x360c4fb88a309f6) (w 0x3b5c272854f0216 0x45c07487d10b56 0x3a2059c5290166 0x2e343d3406b80d6)) (q (w 0x6740858dd30662 0x16ac75680bb8fa2 0x2cc34b806b022e 0x23d2059c0e90fa2) (w 0x2cc3528e2b0292 0x3a43e887f101d2 0x154c12c40b38166 0x20141bc8468822f))))) (q (q (q (q (w 0x4d60848d9c8233 0x51622c804b089d 0x2e9a0a4cae71215 0x25d443e41978682) (w 0x1d0c3c141d78fa2 0x1f9c0ce87d10b56 0x1aac08841db80d6 0x2cc0ed81d68423)) (q (w 0x136c23440b381d2 0x1f1c08c41db899e 0x1ac42d587431386 0x347208cce2b0d66) (w 0xe241d342118422 0x3a43d481d68427 0x85602187ff03af 0x1a34701409d813a))) (q (q (w 0x1f9a115c7250e36 0xac074809d0176 0x2ee12584228057 0x1fac2d587430421) (w 0x75c48c42118b56 0x178466341d78056 0x4f402a86690716 0xfd4007820300e2)) (q (w 0x348c116871b0e4a 0xc3c6c181110016 0x3a405985ab0aa2 0x75c035802b013a) (w 0x27da02ac09d0216 0x42c2a78daf0456 0x2cc04e802b00aa 0x854444402b81d2)))) (q (q (q (w 0x222407482110056 0x3d5c4fb402b8056 0xac2d58f3b115a 0x1852015c0b301d2) (w 0x4643fa4055819a 0x58a021c02b0086 0x10c2d58d830e42 0x3a4015806b0736)) (q (w 0x10e0d88cca8057 0x21aa035c67517cd 0x150c29b409d8b0a 0x6c456b40b389f2) (w 0x4463628b6081d3 0x3a08cc7130a6d 0x291c28841d799be 0x41342c086148423))) (q (q (w 0x147210ac7df10d2 0x24d209ac51f026a 0x254c4a0895916f6 0x8b623a86a08457) (w 0x340424a87050a55 0x197c02b82088497 0x5bc0a942578cc2 0x22120b7c0db0652)) (q (w 0x167c4cc425989ca 0x14e4006842a84c3 0x5be194816f02a6 0x5bc3d0870d1ed1) (w 0x2e3435e88f482df 0x246c536843a84df 0x2ec5d5891904de 0x14dc06d83ff02a6)))))) (q (q (q (q (q (w 0x5bc3af8d8f1c3e 0x12ec0ce84ff1432 0x184c0b181b91bae 0x167c3ba84670c1e) (w 0xd0450f40bb84c2 0x30fc4a4415381da 0x1a640b189471b1e 0x25320b7c7450f3a)) (q (w 0x1e84198816f171a 0xf5c0a988fd0e8a 0x24b446989470cf2 0x6e40b180bb123e) (w 0x184c0ce87751bae 0x98439880a90b3e 0x183c12c890c8177 0x1e8a05dc0bb0b3e))) (q (q (w 0x14da0b1c6ad06da 0xf5c61f416f8826 0x98625886ea84b3 0x5be2f4854902dd) (w 0x5ec0bc80250129 0x15242f48d12804b 0x14dc392866884df 0x1c9429b42998ebe)) (q (w 0xca63ae8ec4857f 0x1f5419ccb1108d1 0x167c2d7854b038a 0xdb6253846886bb) (w 0x179404b85d91e35 0x152c0e2835d0c26 0x17a46d9435d8faa 0xeae5a1846886f3)))) (q (q (q (w 0x2ea1e6c70d1315 0x1c3408c40bb8bca 0xfd638b8bd08233 0x10463c986f10f2d) (w 0x14e429e856f0be9 0x1b3c20f8e4e8847 0x28e25b80a28863 0x10de3ae85eb1fad)) (q (w 0x15e329805705d1 0x104222dc34d1015 0xaa460b44b78d32 0x243c054890c8553) (w 0x135e002891e89a3 0xf2227bc3411d49 0x258a292c1bf06b6 0x24ea293c4f50bae))) (q (q (w 0x11a22aec0a90056 0x37240eb45818bde 0x10643af8dfd0a9a 0x162e35287fc83af) (w 0x1a2c8c54b0c2d 0x11e42cb400788e6 0xca62f583288b2f 0x166668084030875)) (q (w 0x166e3b987c51665 0x3f122d5c49b13cd 0x13cc28845b981ce 0x17fc0c686088b8b) (w 0x182e253842a831b 0x35c2313c5a91615 0x174c2ff46318bd6 0x1f3c2f585908c6b))))) (q (q (q (q (w 0x18de2a385368b23 0x103e32b840f0ca9 0x19362c2872d1545 0x2cda32ac5ad0a3d) (w 0xf3a332c5931556 0x21aa334c3c91402 0x14aa338cd3d0e06 0x1952358c4f51f2e)) (q (w 0x17a46e146558aa2 0x1af62f28dc28d67 0x393a362c1c5133d 0x1c7c3bc877b0742) (w 0x1f2c6c786c30d16 0x1b3608485228743 0x370c08e8a43001d 0x1c4438c85470a76))) (q (q (w 0x42c6a946d38e4a 0x1cdc56182f48de3 0x1bf65618bb685eb 0x143a389c2b11ee9) (w 0x23723b5c73b134a 0x162430447778b1a 0x107c08847838982 0x32425680be8f27)) (q (w 0x31cc46240bf8376 0x16dc2d284688377 0x1d7c20f8af28f33 0x1ec62ce84688f4f) (w 0x1d2c67147c98b52 0x1f660d186088fab 0xeba3efc5a90ac5 0x55a3f3c25d04aa)))) (q (q (q (w 0x13f43ea41578ada 0x180c24a84c88fab 0xdec0be47eb8c12 0x2dc446e417782ee) (w 0x11b623683e486f7 0x8d23f8c3490e25 0x1b323fac30b059a 0x169429046cd87de)) (q (w 0x195608286548ffb 0x1d2c27e80ff0a41 0x14840118bb08fff 0x16b432a8d430282) (w 0x6946df48038372 0x20163e58c3c834b 0x202e2c28c8f0c11 0x159a41cccc51061))) (q (q (w 0x47429e45678d5e 0x20ee23f84688a7b 0x15d42c688fb0a41 0xfcc6e0483f8a0a) (w 0x213e1938398909b 0x932433c4b31595 0x158c2344879853a 0x158e05d8b11093e)) (q (w 0x10d605084350c25 0x184c30c85e50bbd 0x1bb4138887890f7 0x1ec243cc3270dde) (w 0x150c43d8b110fbe 0x6260c48b2890f7 0x1b5637282bd0da9 0x6ca43ecd290dcd))))))))) (q (q (q (q (q (q (q (q (w 0x1b5437741b3836e 0x1bbc36186968dab 0x227602c86029133 0x1dc615e8b5d0ee1) (w 0xbca3c9c75f0f25 0x22ce2bb88a38d4e 0x22e66818dfb0855 0xfea463c1af18c1)) (q (w 0x13e431b43fb8e8e 0x237e25d87d88c6f 0x10a632980570851 0x25da472c7cd1b1d) (w 0x12ae25584a70c92 0x297a473c8530025 0x17544b948e9834e 0x1dc63e9877091d7))) (q (q (w 0x295a476cbcb0c81 0x1f468a48f38032 0x23e62318e2e91ef 0x3c3247ec75d1841) (w 0x17c447e48ff85a2 0xf4c55b48fd8d92 0x1e4e34187929203 0x10ea0fec1fd0f5d)) (q (w 0x174425e87ab093a 0x174425e85fe8f5f 0x24163ae87b29207 0x2d8a212c4251b35) (w 0x4247d1494d8212 0x25c62e489e692df 0x25ce0e082d10191 0x1eb24bac75f0a75)))) (q (q (q (w 0x300c1d649779f7e 0x1cb47bd497d870a 0x262e3e68c549313 0x293a4c6c7c519d9) (w 0x1dcc3de8e63053a 0x6f60de86109323 0x265e3a187c51321 0xa6014848707f1)) (q (w 0xa3a125c4930495 0x3282131c32704c6 0x2a52147c7110e1a 0x35740fe876d050e) (w 0x1d5c3b285d71ffa 0x14ac38282b48927 0xe0c3f142b58a5a 0x140c51e45d7870e))) (q (q (w 0x140e281877c9333 0x299a3bec7491aa9 0xdcc183499d89fe 0x123a1b9c74903d6) (w 0x15f40b44027804e 0x156c524416989e2 0x278c3d6827f0942 0x214423c874f074e)) (q (w 0x1cb41a189830eca 0x267e1f38e1c891f 0x1e5c13d847113cd 0x35b461683af0752) (w 0xbcc765858a934b 0x80c554458b8d4a 0xc746c68b830cc2 0x18843a481e5062e))))) (q (q (q (q (w 0x265218ec68b061e 0x2c943c780ad08f2 0x156c3b2874f0e5a 0x128439687650f22) (w 0x35d2056c9c51652 0x15e457a49958e8e 0x269e3f486030c0e 0x1d8c37f8b230f85)) (q (w 0xe9c12a878e8f87 0x11c474649b3868e 0x26c24dbc0071056 0x1f024dccd5d050e) (w 0x1d2c32342498492 0x157e3eb855e8c8f 0x26d201fc747007d 0x7142c847c18a9e))) (q (q (w 0x26d639c8f988b23 0x1af2088c6830221 0x140429e46bd89fe 0x12ae2f884aa8a7b) (w 0xee24dec7371ee1 0x1f4c3f643b98fa6 0x96639d82588fdb 0x21e222dc73908b5)) (q (w 0x1a3c4bf426384c6 0x2e63e980b88e77 0xe7a125c7590495 0xf5c3b5439f8e72) (w 0x4c639e81308ed7 0x1bf209ac7470269 0xaa477946fd8e6a 0x30414880a48553)))) (q (q (q (w 0x19b44ac473d8192 0x1394402487992ba 0x242c339891492ff 0xe7c34c8e049387) (w 0xd0c1e8850d05b6 0x3a6c54e87f4938f 0x1fd6310877d03ca 0x14ac2ee904d122d)) (q (w 0x33c1ff83d10a1e 0x1cc40548753074a 0x1a0444589cb89de 0x10bc3258625041e) (w 0x179c1d049cd800a 0xe9420a84691232 0x246220ac2a7139a 0x88417449cb9396))) (q (q (w 0x19ac20a89cb100a 0x83c340888b09ca 0x192c312842f000a 0x1a9c01382a6882b) (w 0x1f5c0e2825e804f 0x143c47985108d03 0x23ce34c82f29117 0x245a451c3e91145)) (q (w 0x178412249cb8152 0x3e84325842f139b 0x1d4c2778fe10eca 0x26f412e849293a7) (w 0x272c7f089d3193e 0x124e32584ef0ea6 0x327c4de8cfb1959 0x1cc4277845d0afa)))))) (q (q (q (q (q (w 0x11a46c5891888bb 0x124c31080050cd6 0x1984146825693a7 0x2bb446e42578dd2) (w 0x95c3618961120e 0x1c343a480270b62 0x274c1f486a71146 0x1433584ef0152)) (q (w 0x124c20a862109ca 0x1f2c3bc84a4804f 0x1a042b489d4882b 0x105448c44a5838a) (w 0x222a013c493004e 0x2422249cfa11fc2 0x23842af890795be 0x1448b89150cea))) (q (q (w 0x157e48c80270152 0x23624e9c5e70d01 0x97c46081b90fe2 0x230633a85551d6a) (w 0xf442ba8b671d71 0x97c067860f0372 0x23844e989090aaa 0x179c48b89150cea)) (q (w 0x2a4002855f0f96 0x238a12fc02709ca 0x27322afc9250cea 0x23663b28fa11fc2) (w 0x376a1b1c3631361 0x14ac28783ff07a2 0x1a044ea85c30aea 0x238e27787d7038a)))) (q (q (q (w 0x143c2348575175d 0x376c45883d107d2 0x14ac1b183ff074a 0x272c12f802709de) (w 0x1d4c39880050aaa 0x6e42f088dc939b 0x164c30786110f96 0x15544e584e50aea)) (q (w 0xd2435145e18b86 0x124444584750822 0x1cc4e38e4b085a 0x376c710855f07fe) (w 0x143c1e88019019e 0x238c4e685e10a22 0x1cc43a9852908ba 0x1894217866b09de))) (q (q (w 0x142aa89cb004e 0x3641878886885b 0x27d408a80e10196 0x33c1ff83d11c96) (w 0x157e2168027074a 0x124a351cfa11115 0x23043e588b10eca 0x13bc00285c30bc2)) (q (w 0x9c216855f11de 0x272c217862508ba 0x912249c7530e62 0x143c234858f0922) (w 0xffc6ed83d107d2 0x1d4c22e84930a56 0x189421784ef0e62 0x91621689cb04be))))) (q (q (q (q (w 0x10b412288e31249 0x9e3988753004e 0x26f422e862d1959 0x91639880050afa) (w 0x45407080cb1195 0xffc1e88e4b13ea 0x9c44683a5019e 0x117c287425f800a)) (q (w 0x223443c825f0b26 0x13bc39880a9000a 0xc3c440425f804e 0x45407080cb01b2) (w 0xffc1e88e4b13ea 0x2362065c3a5019e 0x192c21784ef048a 0x23c2067c75304be))) (q (q (w 0x183a06cc9590cf6 0x390424483ff1a42 0x1b0c3e58a750dca 0x155406c80cf1002) (w 0x2a428287530196 0x1394002866b09de 0x2012013c25f004e 0xa3433040cb9a4e)) (q (w 0x33e3ad871f14ee 0x1b0c20a85df14e5 0x33fa06cc7cb0cd6 0x137c1fc80090046) (w 0x1aa40fb81e10dde 0x364117815b0586 0x3663e5866b048e 0x9c0fbc9c30009)))) (q (q (q (w 0x8bc2148baa845f 0x1401385290bda 0x22244398a7684bf 0x1b0c1d08d8f0f7e) (w 0x36412f89c30f96 0x36601380050a0a 0xaba12fcfd90e15 0x18843a4835303ca)) (q (w 0xabe3d2890a851b 0x225c41588370d41 0x3bc0738e5d042a 0x35407242158eca) (w 0x10cc2be8e4b04be 0x1cc43a989f50a22 0x1433c8fa109de 0xc3e5d5800484bf))) (q (q (w 0x13bc05b43a1804e 0x117446c40b78ea6 0x1d4c05b83a5926e 0x192c01380d909de) (w 0x97a05bc3a10c4a 0x1d4c2778fe10eca 0x8c36d823c84bf 0x794146831d0c82)) (q (w 0xa36310874906a6 0xa3218ec0d91231 0x85415788f51392 0x19ac054850504be) (w 0x1433f86250c96 0x1d947d084ef1fc2 0x1fd447a428d8ea6 0x19ac12f8215055e))))))) (q (q (q (q (q (q (w 0x3f8400286250c96 0x1d4c3b28fa109de 0xe8405b831d051a 0x13bc3a983a5004e) (w 0x1894325802701b2 0x8bc05489170742 0x1d9c2ad8790804f 0x366054893c816f)) (q (w 0x18ca10ac4c11f39 0x9c48f422f84a2 0x125c3f9425f923a 0x209c2ff8b03050e) (w 0xfc4322428d9652 0x41c0c942af8d0a 0x1a945b78b32863b 0x370a1a9c7410fa6))) (q (q (w 0x37921d0c75d0bd6 0x110c12b40fd81fa 0x1d7c32f81ed03ca 0x1a0c17985bb0c42) (w 0xac49f41ed8e92 0x209a12bc9490152 0x2c92179c49b093a 0x209a0b0c15f02c2)) (q (w 0x3eb21d2c497092a 0x173464e43f98686 0xa04143865a885b 0x10fc236843c8867) (w 0x184c23f86168887 0x117e5148e2088bb 0x3a236c14d02e9 0x1f3461e449380da)))) (q (q (q (w 0x13ec2ce8d82892f 0x25340108e868937 0x219224ec74b0216 0x1c3c667452b8ba6) (w 0x13c427980e48ab7 0x2c222afc5150a22 0x14044c045e1861a 0x305232fc54b023a)) (q (w 0x21ba2bec57d0b1e 0xaac66d46858d1e 0x1e9608281408db7 0x9ce139848d0d69) (w 0x3b5a3fac5cd1371 0x1d5c7f048018f96 0x21ce2588a7490df 0x3fb243cc70f0f71))) (q (q (w 0x12f430348818e6a 0x118435089bc910f 0x1d1c2dd4889912e 0xb2604882c88b77) (w 0x1e32445c7050c65 0x1a8413c827f1f6e 0x279c1c38cf5075a 0x22543a88c6f1ada)) (q (w 0x1614044488d90ca 0x21de0808876912f 0x1822458c24b08c1 0x16341a488c1934a) (w 0x2236396888c91b3 0x238e13c827f0cb5 0x16242ff84710f19 0x23be2c48d5088e3))))) (q (q (q (q (w 0x23620e6c7cd0399 0x152c2b148d9835e 0x23c623e851e8ac7 0x234a028c4b300a1) (w 0x33224c0c9451cf6 0xda43a2877115fe 0x27745e449a5859a 0x27363bf8966937b)) (q (w 0x3ee24e9c7d1142d 0x2fcc3f4860704a6 0x2e344758c03142a 0x94e1c581a9075a) (w 0x23d2475c5ed161d 0x179c36245e18bc2 0x23d24ebc59d0bcf 0x3a2c4a449d9954e))) (q (q (w 0x139434480ca93b7 0x11ce2398a988197 0x1ace35e86b308d1 0x1af631086830ef9) (w 0x286a4f2c5871281 0xac06c49e98fa2 0x109608f842481b3 0xf3a4f7cb8911e9)) (q (w 0x8321b4c369134a 0x53c4f649f5852a 0x184a0a7c7790bde 0x1bf24fbc1bf0b5a) (w 0x11d467c49f98aea 0x1e2c453851e93ff 0x17bc70f48a78aea 0x16a44e84a018eba)))) (q (q (q (w 0x28262aa810b13a3 0x2b72227c417089d 0x368a505c74b1af2 0x572508c0f7023a) (w 0x122435a4a13810a 0x1a2420c8cde942f 0x1d4c3a889489437 0x159e1638566943b)) (q (w 0x287e30b85690c31 0x288e469802711a1 0x24fa4e8c54f13a1 0x1a5a4a4c949004e) (w 0x1a5e37686eb0d4e 0x259a512cd3f126d 0x6040b44a298baa 0x1db43018471051a))) (q (q (w 0x9743b285d51652 0x16143a787311056 0x60666088f482d3 0xbb2146c74718b5) (w 0x96e1a6898904b6 0x2c920f4c1e90639 0x2342266cb29099a 0x3a3b6c5850b1a)) (q (w 0x15744a24a2b803e 0x25162c48f7c8abb 0x229a281c50308d1 0x7445df889301c2) (w 0x28b61a38832914f 0x269a3f7c9f90fdd 0x31bc1d782ab054a 0x5d24fcc5cf0352)))))) (q (q (q (q (q (w 0x139422f415782ae 0x28c6554817c88bf 0x35da51ece751195 0x159448b4a418f32) (w 0x21dc24945658152 0x351447a44938272 0x1b3e3678d9490ef 0x10d646684770869)) (q (w 0x23d2505ca0b11e9 0x13ec3fe4a439786 0x1cd452c88508ffb 0x2f0c1988854948f) (w 0x398466f4a498b0a 0x247c1a488d29497 0x304132809891a7 0x13840de4099818e))) (q (q (w 0x2474054891e8183 0x9961708502837b 0x1ce41a680ab0f1d 0x185c0dc85c08157) (w 0xb8623384630c1e 0xd8a07ec5ad01f9 0x13bc70c43638eaa 0xd9e1b388f489c3)) (q (w 0x2a0a281cf4511e9 0x29363dc86eb0ec6 0x23d251fc105147d 0x17b43e44a4f9776) (w 0x2c92528c6170c32 0x37da0b4c58502d2 0x104c7064a538d12 0xef61de8a4a94b3)))) (q (q (q (w 0x26dc04e8c951055 0x17442e387650b0a 0x2e62c580b89497 0x94e3a785d504a5) (w 0x4d62a983ed0269 0x23d24bfc68912fd 0x43c47a4a5d9d2e 0x27a626f89e894bf)) (q (w 0x37a43dd4a6388d2 0x40c47a4a658d96 0x119c2f788b88207 0xb7e16f88f49173) (w 0x2aa533c5790c05 0x43c51840ab8e12 0x28c63878b6e821f 0x58a459c7471165))) (q (q (w 0xc3447a41638fa6 0x21441288320861b 0xcfc39987e7075e 0x16443e784aa8643) (w 0x29b608f8c7894d3 0x23d21b8c37111e9 0xc0447a41dd83ba 0xc1618288f48603)) (q (w 0x23d2181c30311e9 0xd9447a435986b2 0x42e08588f486cb 0x23d2183c30711e9) (w 0x3dc47a42ff85fe 0x3fe07f88f481ef 0x23d2083c10711e9 0x1d2c47a47458e8a))))) (q (q (q (q (w 0x1d263a488f48e97 0x23d2185c30b11e9 0xb8c1bf41e383c6 0xb7616e88f486ff) (w 0x23d21afc35f11e9 0x79447a436186c2 0x7ae0f588f483cb 0x7ca189c2e30625)) (q (w 0xbf447a41f385c6 0xdd61ba88f485fb 0x23d24c9c99311e9 0x2cb447a4a2f945e) (w 0x29d659c88f494e3 0x23d229fc53f11e9 0x2ba447a4a5594aa 0x29ee59d88f494ef))) (q (q (w 0x2d7a53ecb3d11e9 0xc2447a4a8185c6 0x2a0e5d988f48613 0x23d2543cb7311e9) (w 0x302447a4a899716 0x266e4cd88f49523 0x23d2005c00b11e9 0x261c47a4a9596ae)) (q (w 0x2a6667788f4930f 0x23d254ecaf711e9 0x378447a4aa198ee 0x2a966bc88f49547) (w 0x23d24f8c9f111e9 0x37c47a4aa79b06 0x2aa674288f481bf 0x23d2558ce4311e9)))) (q (q (q (w 0x336447a4ab39c5a 0x2ade73c88f4956b 0x23d24f9c9f311e9 0x37fc47a4445888a) (w 0xc601888f49577 0x23d255fcef111e9 0x334c47a4ac39a66 0x89611288f4958b)) (q (w 0x44a564ccd511e9 0x207447a411385c6 0x7be0f788f4903b 0x23d2565d00711e9) (w 0x210c47a433d867a 0x5600a88f49087 0x23d205ac0b511e9 0x57447a461f8c3e))) (q (q (w 0x2b3668d88f482bb 0x23d2093c12711e9 0x90c47a42898512 0xb9617288f48487) (w 0x23d20c8c19111e9 0x3ec47a423f847e 0x21c643888f481f7 0x23d2441c2e31105)) (q (w 0x1cec47a46478c8e 0x21b643688f48e77 0x23d20c9c19311e9 0x1ffc47a46f18de2) (w 0x5de17181768fff 0x23d23eac7d511e9 0xdcc47a477d8efa 0x126e24d88f486e7)))))))) (q (q (q (q (q (q (q (w 0x23d20f6c1ed11e9 0xc7447a455b8ab6 0x127624e88f4863b 0x23d21b4c36911e9) (w 0x269447a41e983d2 0x26f64de88f4934b 0x23d2508ca1111e9 0x282447a4a139426)) (q (w 0x1af635e88f49413 0x4d2524ca4911e9 0x43c47a413585c6 0xb8e2a588b8821f) (w 0x1f5c4ea868508ad 0xaba342c1c509ca 0x6c17642af8c42 0x61c0c4401b81de))) (q (q (w 0x87458b843e8313 0x23d60e582ec887f 0x1a9c377847d0c85 0x1bbe2a48cb688fb) (w 0xd7e16e835f060d 0x200a567c56d02a9 0x1be47db48038aa2 0x28b619b8a2c95a3)) (q (w 0x2b5627c854517dd 0x219470580b10709 0x33946af40b1835e 0x3cec7ab4ad78836) (w 0x27443e0870d15ae 0x13e42a484d907ce 0x152414b83aa89b3 0x3e4007811f0836)))) (q (q (q (w 0x147a1d5c4d91e76 0x148438686b312f6 0x152426c84f90756 0x387c06d85728d67) (w 0x5bc35984690bca 0xeac290870d0e1e 0x36e27c854909b2 0xa5a0b7c34f0ce1)) (q (w 0x16a42ce8469023a 0xbe4515429781b6 0x3a1d5c51b08a2 0x46427c83ab130a) (w 0x15242f484210826 0x11a4272829701b6 0x36e06d859d0b52 0x4662cf85af19ad))) (q (q (w 0x8ba14bc9631255 0x7042f0422f84aa 0x1de42f787b88757 0x9544c444218eba) (w 0x9560e5834d0432 0x13665948f4b1389 0xc1228dc1c31585 0x8422b9c70d0e3a)) (q (w 0x72c80942118e7e 0x119c2e080968b3f 0x11fc362409788c6 0x18fa2c8c5eb0b22) (w 0x16a61f486a70d1e 0x1cc2a6811f0271 0xb547b38d188d67 0x18402e89eb0ac2))))) (q (q (q (q (w 0x1860e8867b043e 0xf1a38ec4790d41 0xbd215ec7cd057a 0x271c42a42f58392) (w 0x1cfe2c28a930686 0x1f061ba81030605 0x5024bdc2df0605 0x74438e49858206)) (q (w 0x1c761208f87136a 0x245a0a3c105028d 0x2de24e3c8cb069e 0x27466f688f70aa6) (w 0x27443fbc47f0fed 0x15ec3714a2b89f6 0x28ac34781348af7 0x1154240836c826b))) (q (q (w 0xfb43a386931352 0x23dc27d87250aa6 0x4d609a89d11bda 0x274409a87f71545) (w 0x345422c413589f6 0x120602c860886db 0x1204115816f11a9 0x189403984690b46)) (q (w 0x3840a38505085e 0x11fc25d85751b56 0x133c27384e5007e 0x1d1c366868f06da) (w 0x154c09a8a751bda 0x4d4366800f07da 0xfe3a38ded0aa6 0x113a09ac75b1329)))) (q (q (q (w 0x5120a3c469099e 0x11a20a2c14709b6 0x1c64654414789f6 0x8ae25b864282df) (w 0x365a1b6c72d0f19 0x7ac18343ed8f96 0x279c25f82b2889f 0xace2eb827b106a)) (q (w 0x331450a8287104d 0x224444a8c930fc6 0x1d3c3c586a11206 0x236424a8e74850f) (w 0x16343c887670c12 0x12de2ba8e7c8903 0x11c418a825d050d 0x259c04e85851056))) (q (q (w 0x183a143c7310eca 0x2e1423444fb8a96 0x1a0c36184150f96 0x1a4e07682108c1f) (w 0x443f28f4d1dd5 0x85422084f302be 0x324c1e984c110ba 0x20ac204825d0abe)) (q (w 0x17442c2809d1496 0x1d9433987310b8e 0x14c42508c8684bb 0x178c23046a19926) (w 0x9e456845e38bb6 0x2232371c7551802 0x1c0c42d47678352 0x17242e987668fef)))))) (q (q (q (q (q (w 0xc1e54d83068ecf 0x272c39b84ef0d45 0x2154317839e8d47 0x18be2c2834305b6) (w 0x1aac5028a6506ed 0x103a26dc46909b6 0x3d743b5440f8d82 0x1f440dc8562906b)) (q (w 0x2c4458984688ac7 0x6fe0df87d7162a 0x26443118a8f08dd 0x1d1405a86c3173e) (w 0x17ac3ae88170652 0x16be2d78a0288df 0x216e5998c750f3d 0xc2e18581e305fd))) (q (q (w 0x1502446c29d0731 0x239a095c5370256 0x128a2a0c869182a 0x128e1d286b90bba) (w 0x25c200fc01f15b9 0x9622eec9a717ee 0xec77542598cde 0x46220843b0022)) (q (w 0x2832220ccd11219 0x279446d43118622 0x2af4486466f8eda 0x245c415891890d3) (w 0xf64380836c91b3 0x23de013890e91cf 0x25c64888903921a 0x28d24cac54b0869)))) (q (q (q (w 0x152c1bc49a98aea 0x19f633e87ee86f3 0x119e23184670b79 0x3c76f841b1abd) (w 0xfc4368a95130e 0x13e42a3830d103a 0x253477a89108b7b 0x42c3a5830d1976)) (q (w 0x243c2de84f90a8e 0xd6456780de8b7b 0x1d2c552800f06ce 0x42c186853f13e6) (w 0xa2430085be903b 0x12c17c8d5f0ad2 0x350c09e8f81038a 0x151c085830d023e))) (q (q (w 0x21b64f9853f0906 0x21b440e83f70b79 0x23822dec90f0a7e 0x2a743de494d847a) (w 0x24624c3c5eb0f9e 0x164c46549d1964a 0x29c41b3833113a2 0x842ad8573130e)) (q (w 0x152c0a08917121a 0x41c48881c5159a 0x164e2de890f061a 0xc340e28abf001d) (w 0x1f4c18449878a96 0x1d1430083028613 0x164c4c3891093a3 0x156c3dd4593921e))))) (q (q (q (q (w 0x1c443938302930f 0x279616688e08e23 0x2432501c1e511c1 0xcc407088cb0cca) (w 0xe0459489188ccb 0x17ac33287d70792 0x4fc08182f90b86 0x152c48b8d43023e)) (q (w 0x244418681c506ba 0xf2648785bd0b26 0x164e08183670325 0x16f607b82df0609) (w 0x244c19887490605 0xb7c48c81ef164a 0x110448683ab01ee 0xc3440e8087001e))) (q (q (w 0x232a332c90b0f02 0x1dc2c988b50a2e 0x199648586650042 0x28164858ac51225) (w 0x17fc14487291789 0x145c46581030c3e 0x232a506c4c5061a 0x2814506851706ce)) (q (w 0x242c220890d116a 0x47c436806d0096 0x12e3c0830d0cca 0x5a43ed8ac71231) (w 0x2afc0ce81b71196 0x3c486811d0a02 0x1f440e854d061a 0xf24487804b00e6)))) (q (q (q (w 0x106c55c85388097 0x4f408380f7001e 0xd940f446658a9a 0x1f6c2e187b303d3) (w 0x24340b489190eba 0x47408f800f156a 0x232c2c681a30cca 0x12c186854d145e)) (q (w 0x2452332c3c9121e 0x12f43ec4a058ea2 0xcc465872d0abe 0x40c085876d01c2) (w 0x157e558890b0792 0x7042f08e7d13c1 0x23ec49585171176 0x157c081810b0eda))) (q (q (w 0x24322afc6650792 0x31f44a147d990da 0x1ef45e6891891f7 0x21dc1d985730ab6) (w 0x1f64505881d005e 0x6742a3853f061a 0x504644883f0ad2 0x27cc2a384f9145e)) (q (w 0x17e4186890d0e96 0x3334304402f8f02 0x22622adc19d0382 0xbfc52681eb04da) (w 0x24143e68365058e 0x180c30485c30976 0x1d7418685e1033a 0x7ae017872d0b0a))))))) (q (q (q (q (q (w 0x7ac2b4c1691231 0x12c332855f005e 0x22ba017c3c9121e 0xf5c52186290b0e) (w 0x256c73f88d68097 0x157e51288ce83d7 0xc3402c81eb0096 0xbc48b860111c2)) (q (w 0x2dd40ab404b8792 0x6dc07d81911086 0xc34438804b0206 0x12e01789170c02) (w 0xc3408181b70611 0x11fc446869682af 0x26f478883c70b16 0x1f4c4d286a5197a))) (q (q (w 0x17e4186804b02ae 0x245c30087450792 0xda2025c505005e 0x39f446741578fa6) (w 0x3dc16f89d08613 0x7040ab4369861a 0xbc48b830d0096 0x151c4368a0a8097)) (q (w 0x2434314c30d0216 0xc340ab46658c02 0x245c332890e8d2f 0x30d44af4665805e) (w 0x1e7c34c8bcd12b6 0xc7452781c90e46 0xa7440f8a53001e 0xe647638a850536)))) (q (q (q (w 0xf1c438857508ce 0x1f4c4d283b9137a 0x18a40db83690e8a 0x1a5c0ce85f90c02) (w 0x2e4598431d861a 0xc74025866b15d6 0x1d1447083c90cca 0xbc48b86010c52)) (q (w 0x1d74550404b921e 0xc3401789170096 0x170c44e402f921e 0x78c4f68cdc8097) (w 0x21434a831102ba 0x2e61868a110a9a 0x734482876d0095 0x245c0ee804b8756))) (q (q (w 0x5762fc80310486 0x27d417f812f00a5 0x180c2e180150766 0x1a2c3b685e1033a) (w 0x57418885930466 0x90c48b82cd061a 0x17e40178031121e 0x1dec19140158792)) (q (w 0x36d40aa842b0726 0x734099853d1402 0x47428080df0bc2 0x1d7400a8071001e) (w 0x17e401880b90f9a 0x56487802f0792 0x245c00a81e90095 0xbc018890f0486))))) (q (q (q (w 0x250a00ac3c90bf2 0x2c94555895b013e 0xcc4348876d0097 0x78c18583110b26) (w 0x14e2fc8031020e 0x195c5ff83511605 0x256c4ab84f107a6 0x144428a8edb11ae)) (q (w 0x133204fc72d158a 0x31ec34d86bb1072 0x156c4158bff06a2 0x250c468893d127e) (w 0x1cb43b6830d013e 0xcc54f8bc0813f 0x14543b28c2b1092 0x24c4499800f0a22))) (q (w 0x3dc04f82f7126e 0x12c19882ff01c2 0x1a2c34881f5140a 0xb3418683110466) (w 0x243c05c80530e5a 0xbc018876d002a 0x25c3c90bf2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,6980034645),(3,468425493705203782),(5,8412688192242478899252),(8,257515709381282297887949234194),(9,802216581217963559589350285382),(10,140200685256756),(13,46733271146501),(14,9076843046387410395302),(15,73752444958323253210849413),(18,544755279439118145865691381904),(19,15100207189),(20,116561655931021),(21,16980287575),(23,106114147074100),(24,1008923427472744500),(28,1324114368627269641),(31,15369674953),(33,436900845800923153),(34,563009332753956893),(37,477894426878757695180384157748),(38,122607224676495),(39,13825794191),(40,126457260597391),(41,5152227273680144848258008219394100),(42,3099179117818564100100),(43,140203236565127),(44,85771571437601),(48,250079907973851330217171386385),(51,436899746289295377),(52,1026906483994468380),(53,495452590436827177),(55,8560262138234951311495),(68,53332488675393),(75,633901470742758149637293736092),(76,515044717463179285298995593348),(77,162184005533772),(78,563017030140862524),(80,9445746397714998100125),(81,122607224619151),(83,2109620688057955812204622354128902),(84,16979255381),(85,563017029201076269),(86,4686036000755103023164),(87,27204041017111690512547879),(88,2576106207235092483328596299292701),(89,9076811516241478590662),(90,77380661434346623454306356),(91,563013731471810620),(92,7933054825329981726772),(93,9445872500154771898583),(94,1026926275203768384),(95,62569032400989367489888392),(96,68010268698602297154052241),(98,515044718533180521813973803150),(101,1148544913673625793),(103,77078282337941882249027756),(104,311992023466418580665611681865),(107,5192923319065969922881863455744136),(108,139103522553943),(109,123709488275657),(111,118207835955252),(113,10469777441),(114,27203967239142594794635270),(116,436884902009708561),(117,17281992426353354334483322461829537862),(123,10000425012),(125,1139511871331786804),(126,9003024536647970824339),(127,117107988783156),(129,10537312308),(131,10000310324),(133,14295408692),(134,8117540287063193264261),(135,66498779175494311507755060),(136,1108012517295775942),(137,954848892909838389),(139,990909029500354717),(140,9335065932723656401095),(147,77380587498735597457145908),(148,3914970574576625371637836923453534),(149,9076798001593970114745),(152,3837377671029682577413),(154,77078245412926886963200178),(161,864776896872185889),(162,8560271153680745005191),(163,117112150016204),(164,900789751375388694),(167,631415919036265033522105000068),(168,9039904516195933970589),(169,382843356084346909),(171,1139516820946157620),(173,126459139653737),(176,572025874367619093),(177,139102986444973),(178,1148544912062988454),(179,418870503634346005),(180,69827377766485),(181,17047216301),(182,66498963579883003948712076),(183,1148548762098712766),(187,5111711971772292256281481385705525),(191,139103053717710),(192,9445872513896452309044),(194,175375997321260),(196,69827377242135),(197,4686022498752313917487),(198,53332488618047),(199,35737685065757),(200,1139511871801630772),(201,869298093182582836),(203,35738289086493),(210,35738288988177),(213,292763115857379348),(214,14647246270964299276292),(217,9445881489759491457181),(221,628917065935527240566311518216),(222,1139528367697559616),(223,1013428677844148381),(235,70126220901799928511668391),(236,60453080143727095429201948),(237,14631444681),(238,95119098552372),(241,92919806599220),(242,125905424130100),(245,9371972895928111341653),(246,71939794170730649237487668),(247,55615199843208263807606836),(249,1026915284114505781),(251,126457259679829),(254,110621398517237324282839118),(259,9076838540037728886919),(264,414377898989232148),(265,571992890830880815),(266,436895898267099168),(274,65289853472986467589578804),(276,6789194548878142374023),(277,70126147029229946415054908),(278,1639370194458026028),(279,4280113054993776779309),(287,139103590228020),(290,562999987039543368),(292,869289845570257029),(293,468430991934496847),(297,8523620417),(298,38388006927186405009727526),(299,139103657705574),(300,486445391383535689),(301,572025875709927444),(302,2576175535807113129702865215496238),(303,1013427578131185728),(304,9445795929614452318384),(305,1153049061915877565),(306,74357940935334443680751763),(307,14905261979071758606377),(311,9445746393866841956512),(313,138554371768461),(318,238715522013962260),(321,58337681405931764137042065),(323,314474553264231561676901228617),(324,1112492474402766900),(325,36876591452319023630557203),(326,8449599695888791928980),(327,1148552610657673382),(331,64080447601127274584899666),(332,71939609662750368669941926),(335,1144031959606591520),(339,125907840344228),(340,222853690697250034379781521457),(342,17249050720),(343,9003051565391755378821),(345,16118715066325691962461586594384412712),(346,727944410248868922977430323240),(349,106115355779217),(350,9408708776786176442543),(351,9076820523440800456902),(356,7674624745370176069774),(364,105015239254048),(365,563009333223759925),(366,12550823988),(367,12013690932),(368,633901470742785173434417152207),(369,77078097834468499038855368),(370,828757999954927668),(372,140203236565158),(374,32988905898004),(377,69827377619015),(378,49872802159499779833765908),(380,999917878961578119),(381,13422633001),(382,134702859329588),(383,846777896022474804),(384,9002857885867223318580),(385,9002857885867223187508),(386,9002839868169239298100),(387,604171565252566992884712636468),(388,7379400260851189121096),(390,12953526324),(391,125357748052053),(393,105565532782645),(395,604184865318429938479321612437),(396,571992889958408224),(397,35667148993257142550298631),(399,727940178934488086356751859717),(400,562985691106353184),(401,1153061709118496958),(404,1148557009174143191),(407,9445881518899099820187),(410,1819489987679600669),(412,77379554472072916932067488),(414,9408852893623519445044),(418,436891499951816733),(421,522450546083667988),(425,9335083933376794034340),(426,1819489987679658030),(428,106115557187636),(429,106115557081245),(430,139103322169537),(431,9002853371271070253108),(432,139100906020916),(433,38388006931717495716503634),(434,106115557072948),(435,106115556941876),(438,68727664902236),(440,103915459944500),(441,9335083923479846879284),(442,139100905775156),(443,139100905914525),(444,9445746393866841620625),(445,9371648620263943970910),(447,9298010295745312423989),(450,1819524072808636460),(463,563000534983155748),(464,9408852906269715611783),(466,69827377635407),(469,140200685740084),(476,1139536613296578748),(478,574474001996506921287833665669),(479,563003285440184340),(481,9482599337519161180296),(484,106109315235892),(486,1153060609405583580),(490,4612154448320548937801),(492,563000536661114948),(495,1139536614907257008),(496,20605386951702276787986697789051879460),(502,140202833731774),(506,1130522268155822230),(508,562985691710398481),(509,9039863975001919627396),(512,8265145769249046364316),(515,2535548814156867580247910194921476),(518,139103053660317),(519,498227553768957941177454859239635368345646),(520,68726725247036),(522,140203236532443),(528,1153061708313092311),(529,628947897159993720095716720790),(530,1040450275608510599),(531,1148557009710751933),(532,9408879935014238273736),(534,4686035998007800537120),(536,9408884439714182652111),(537,4353900032386247680047),(538,633893310382795283148564856860),(539,1148557008301646014),(543,40878588655868438485289975538365308936),(544,138552692973661),(545,802216581217963555740656402436),(546,66498779337646440899985460),(549,463926291520200745),(551,73752924452052736723288116),(553,4706083592785844875715963922743428),(557,562979093835259945),(558,9445746397715736666272),(559,633895426113660070443569381512),(560,224306412503116),(562,123160269340877),(566,56826413324833400558870668),(567,633902378470194579079800815668),(568,4612235521360111845453),(569,563017031415865413),(571,123705863176220),(573,633901773380113490954656653488),(574,9445777926760680521892),(576,37783211944467164335177757),(581,85770296369245),(583,4686036000755103023157),(585,65287897924441177293209745),(587,9408884439712974512304),(589,123709756710964),(590,7969952807727420973108),(591,139103322218702),(593,4686036001306335371334),(594,1153045214363459777),(597,9445881502405955821775),(603,121504558489629),(609,563003284902903825),(611,292185285143130397319258210311),(613,126455716831366),(614,477900472245833618766617624668),(616,16980295892),(619,963875880353570880),(620,38388006922695450907066412),(621,5192928284428645743138213885190301),(624,4612208489316315996228),(635,572010483352510493),(637,9445746397716005183696),(641,7969952809929598566452),(650,50583239688212),(651,563003284634443793),(652,463922444504735795),(653,8302007711853611884596),(655,990910679573102740),(658,77379554359468630516023453),(659,572013783632502857),(661,1824011181775077452),(662,51682885550102),(664,4021840609816753848364),(665,108313439240333),(668,999917878962077846),(671,118211795779636),(672,17281992423875962987930555386316767248),(684,123705862881296),(686,139103255052384),(687,76774168945773310303076384),(688,454892702778335252),(689,139103322169501),(690,53332153114644),(691,9445777913566272692397),(692,139646366130261),(693,454907547729051716),(697,1112490274037334068),(699,1031444175731146949),(701,29319882571365127322697757),(702,37782474056700813969571856),(703,9445602261634255274141),(704,1148540514956067020),(709,76473561142190688398115016),(712,9408852906269715570881),(713,106113879220276),(715,32946770778245046251143196),(716,35667149065323535231688772),(717,140204712960188),(719,4021858611570007154696),(724,1099004218328064201),(725,28715308972093318854197292),(727,1153060607928934588),(732,1787975784867209222),(733,1062976521022120100),(734,1098979475155214388),(738,522468140014272531),(747,213859374194732),(748,123709689569486),(750,309514329076704617347842146336),(751,15101280465),(752,140200685862964),(753,224308895670348),(755,9408852908469007352001),(768,139101174472756),(773,1035942826683719814),(774,77681785940487371027021960),(775,1148544913942257870),(778,3099179116718851145732),(783,1031430429486587956),(787,77379554463064067738771616),(789,110513871986854),(791,4612140935321771057205),(792,9445881507353758081184),(794,53332488618063),(795,1108007568553976006),(797,123709689569425),(798,495452590638293065),(801,1062977070777794724),(803,959372836119920692),(804,1153061708313116883),(806,563009333559468052),(807,1148557008569901247),(808,287220224957064503152223617030),(809,140203236565190),(810,123709353918621),(814,1753207),(815,140202833797267),(817,1071984270166769830),(819,4058752127208505663561),(820,77378373745327715944538272),(823,1135023664799686749),(824,563000534983155732),(830,534854476883319679885928472617),(832,123709957939393),(834,68010047252095123309658248),(841,414377898989232157),(847,127007486189734),(848,21103888027319925594447968272061415468),(849,302087596125729434168235507784),(856,37783285817035493674246214),(857,968384431541878919),(862,127008962355252),(866,9408852909568586088641),(870,9002984002601856082053),(871,9445881510652964102334),(873,1031449124137525461),(874,633902075611568394063201288385),(877,562985690569449504),(881,4685968447862754123823),(887,70126220946838673564442760),(888,959370087072415796),(889,3726625148993387438100),(890,12886466733),(891,9999908916),(894,4612140932571314167849),(904,1022420481855356980),(905,35738154770449),(910,110016861793418370311692329),(925,9408979014205906165812),(926,62871743399174749788635270),(927,70126146709437536547643445),(930,16980549684),(932,16443547700),(933,16443416628),(944,9297861653862831333392),(947,309516445693121229664322945089),(949,3837377681477190885412),(950,954848891298914397),(951,85770430324789),(952,139103590424753),(955,9371648620263943970909),(958,1044961022799355956),(959,139652338819167),(961,563003284903239712),(963,3689691127350883926025),(964,1148555359436914878),(969,127008962699471),(970,7416419867934143463557),(972,121510330744989),(973,2361444477154198085648),(977,1153060608667254972),(978,7969952807728964673672),(979,8523409190731657134287),(983,314473646569884865102522949700),(984,1013431426489106636),(985,1148553159809441964),(991,1153061708313116862),(992,9335151480773127938100),(993,5172623582532897670569360605634630),(996,123709890928846),(1002,972894630654926900),(1005,436900846605959197),(1006,1148557008771539137),(1007,9445746394417000456352),(1008,563017029335293981),(1009,213858904293420),(1010,222652312633348),(1011,59927746158624),(1012,53332622811168),(1013,101553347930352102320373776),(1014,1139544860908855470),(1015,534854476883333206077973372969),(1016,562985690300915729),(1017,4095636594410358423596),(1018,4686036009553343733807),(1019,563017579560869933),(1020,1139538264443338916),(1021,4280131070491999150116),(1022,9002997515050206601364),(1023,990910679572701236),(1024,9408852909568586064073),(1025,9003024534996757225620),(1026,9408884439714115485872),(1027,3350805),(1028,3252503),(1029,563003285440143392),(1030,3318043),(1031,122608030015634),(1032,1148538315932745878),(1033,1071983720276877513),(1034,468412297619251205),(1035,1148557009711014095),(1036,140202833797265),(1037,1139538264174731440),(1041,3252519),(1042,968391030222250120),(1043,69827377872990),(1044,216057927548972),(1045,69827377856604),(1046,217707194990636),(1047,4575283464424686755886),(1048,222105241501740),(1049,224854020571180),(1050,257522056942888122233301475381),(1051,563017029805056045),(1053,121510666313934),(1054,216060075294796),(1055,604180029024783564174210605108),(1058,68725181423645),(1059,3800484189480675614761),(1060,572024229798355023),(1061,563005484866117705),(1062,8449622214436684669076),(1063,139650796069038),(1064,563017030878896181),(1065,3252549),(1066,563003285440069692),(1067,3318085),(1069,633901773896676344572874629252),(1070,563017029335531597),(1071,414377898519330836),(1072,3318087),(1073,3837386689776091471910),(1074,222657145061452),(1075,7674777889197983408261),(1076,116558702321757),(1077,68727664771132),(1079,572025877991931983),(1081,633901471001066607665733009607),(1082,3318097),(1084,9445881518900643741918),(1085,1153045214095122592),(1086,5192886188117718783578524365897796),(1087,85767611654165),(1088,563017030409134125),(1089,7379400237759766896661),(1090,9445872496856035664072),(1091,436900846203641888),(1092,123315045737117300424278060),(1093,4280131071041755308068),(1095,1013427027637182621),(1097,3984965149811403989012),(1099,563003285574426689),(1102,702640713217327196),(1105,1099005318041018569),(1106,1035951070872674400),(1107,4381527874628413211676686955225129),(1108,3837377668281373466665),(1109,140202833862860),(1110,127008694149255),(1112,123314270987379752888311884),(1113,8523427206229543993549),(1116,77078097834465200302645448),(1120,2535588431865418743148354831089696),(1123,851233660249554973),(1124,9445872513900345131069),(1129,7896071240446439505981),(1132,139654889046108),(1135,114905475416093),(1137,4353900032386247565359),(1138,1148555359436914881),(1139,563009333223923780),(1140,69825498578961),(1141,9445881507353825239200),(1142,4949492321115697447272464794386473),(1143,563003285574385741),(1144,8117540287063730528404),(1145,1099005318040944749),(1146,270245117720600596),(1147,15101247573),(1148,139653010940109),(1149,9371900821291441750078),(1150,140204712845519),(1151,9445602264933595324561),(1152,4280081520999218651209),(1153,15101247700),(1154,1148539965200146604),(1155,105561640116311),(1175,1026877344453140521),(1186,314474553005990655443782287404),(1188,1035951623716372582),(1189,1008928926910300366),(1190,8560118009300698333224),(1201,463922444504809545),(1202,463924093772251215),(1203,572025880072405054),(1204,51682885672982),(1205,68726255427661),(1206,140200686117036),(1207,990910679572619397),(1208,14363033696),(1209,936854835097075848),(1210,8523395679932775022742),(1211,314473646569911890550188687407),(1212,463922444504735766),(1213,9002857885865209913396),(1214,1000293939491215002092498681888),(1215,1148544913673625776),(1216,8265105201110352314453),(1217,572025879938170940),(1218,7969822190145429897268),(1219,5192928282312582584734570150789172),(1220,69827377856572),(1221,1148544913472233662),(1222,140204712829133),(1223,4353927054535982620742),(1224,77380661434359821083853020),(1225,990910679573217332),(1226,633893310382790779548937486364),(1227,9408979023552426246357),(1228,74357940935342691024519315),(1229,1148557007965880372),(1230,76473634987712128990503090),(1231,8560262144832491298952),(1232,119303454752840),(1233,64987179143083960426365063),(1234,1139516820946296884),(1235,309514329740787404001386004512),(1236,8154023897611037483037),(1237,12953526312),(1238,12415664168),(1239,1040449725517078678),(1240,572025880072536158),(1241,4612235521357964099629),(1242,68726724976693),(1243,4686036001855420047430),(1244,4686036009553142407215),(1245,572025880072536126),(1247,1031448024156020871),(1248,14563311688),(1249,15436677225),(1250,69827377872958),(1251,138548934582325),(1252,12415565864),(1253,8322211925),(1254,76774685324018380354363454),(1255,833251697265803292),(1256,9334921797192131969076),(1257,9335124485567065891024),(1258,1153045214430568608),(1259,9408852907919050186945),(1260,106115557081140),(1261,9408979005958091751510),(1262,1153060608197492924),(1263,101709120962600),(1265,69827176415294),(1266,12953460776),(1267,3320765255823988736044),(1268,1139534415682797773),(1269,3837377660034230853670),(1270,968384434159108228),(1271,77078282130749906077515828),(1272,9445872513898734166068),(1273,120960709206068),(1275,77379554490087315307241629),(1276,37782510923160765480796201),(1277,633901768398830479986183807017),(1278,31131979875570177766735876),(1279,4021840607618468773892),(1280,1148538315999994006),(1281,125905154768936),(1282,1884279),(1283,7969952819276588228755),(1284,1013427027905683508),(1285,534855084593248318369779728436),(1287,4280113056093489889316),(1289,1031434828539830324),(1291,1135037413527888044),(1292,1139534415481462938),(1293,8523368657784785150085),(1294,15436791927),(1295,9445746396066469249184),(1296,139650796069031),(1297,1013427578130890780),(1299,73752518749803148616515732),(1300,572025880072429630),(1302,1842040971433844782),(1304,1130533264211607716),(1305,9445872482560236716189),(1307,572025878662783005),(1308,563017030140600349),(1309,454896551270359060),(1310,702630267856863297),(1311,972894631259349149),(1312,73752444949314405359919237),(1314,7969822190145429897349),(1315,37782916828106973918961700),(1316,455599717226260582550557196340),(1318,42540468488704677714845312379259879516),(1320,77380661308242536762572960),(1321,1071983719337238694),(1322,139100905914420),(1323,30226466255621554296102916),(1324,7969961827575354916999),(1325,572010484829143110),(1326,1013428127953821748),(1327,117108525670452),(1328,1010190507854859483463891394592),(1329,9335065933273613664462),(1330,77380661420849021664755887),(1331,563003286044237856),(1332,9408852906269715587265),(1333,240187571441019951737509085201),(1334,1040449725718405255),(1335,9445602264932790042685),(1337,1153052362061512877),(1338,972894631594852404),(1339,77378373754333814076874804),(1340,562985691106377760),(1341,1022420481855488052),(1342,1022418281489924148),(1343,454914145604223049),(1344,1135011021691519029),(1345,8117540287058696765492),(1346,9445602263833815408807),(1347,963868736682508340),(1348,8449437541009076674612),(1349,77380550686333686760472748),(1350,1130507418708377692),(1352,968343197439230004),(1354,65289853477490067149840436),(1355,125357748035653),(1356,7859141735599918260276),(1360,9408979023550479794228),(1362,73751743860435316169031732),(1363,1013430876733325364),(1364,1139534415213010996),(1365,68725651431484),(1366,4612208486567402569788),(1367,382843355278901268),(1369,959367887646392372),(1370,968391031362986036),(1371,959382182840803380),(1373,1139536614906896436),(1375,7969961814928219332660),(1376,8560320698775009263749),(1378,55615199843205515028537396),(1380,117107988676660),(1381,1139479981668597788),(1384,554003234286264358),(1385,8301940157860812161172),(1386,1148536116775346377),(1388,9445746397715198877729),(1390,9002984003701568995476),(1391,69827377684545),(1392,1134992872366907445),(1394,1153052362061488304),(1397,125357748199465),(1400,66497856833787026402869393),(1405,4686036008453026578461),(1406,572025877857533981),(1409,38387490413869084560539692),(1416,9445746394417134690464),(1420,3914970574576625371637837124780126),(1423,292763115857453076),(1424,463926292795432998),(1426,69827377725500),(1427,121504558719036),(1428,69827377741886),(1432,126457259827241),(1433,1153060609606852796),(1434,463918595878494230),(1435,562996688168656916),(1440,77380587521266241387331744),(1442,1040457422434017446),(1447,14362534021),(1449,9335151509363249086587),(1450,1148553160883183793),(1453,1139534415213011092),(1459,138548934615101),(1460,9445881518899099844780),(1461,9298059818841827450941),(1467,287220224957064504802296365062),(1470,125909182521477),(1478,69823350931488),(1479,117107988775046),(1480,14295408774),(1483,69823350874141),(1487,77380661434359819607212218),(1488,222657480679500),(1489,9371972920119111884869),(1490,17046183999),(1492,1144039663100477545),(1493,15302459497),(1494,9445746397716005191887),(1495,1148541614803321039),(1499,454896551270432809),(1503,4612172464368527310884),(1510,69825498677280),(1513,53332488708128),(1514,106113676836880),(1516,53332421550112),(1517,522470889196527684),(1518,572010485097168925),(1519,572010485097603104),(1521,1148557008100319422),(1525,1026918033095172228),(1528,1139528917520589001),(1529,69826907979835),(1530,69826908004411),(1531,53331616145440),(1532,4462664967283387205360403575185556),(1534,563013731270230075),(1539,633896634412110201894426558526),(1544,2361444477154332344336),(1547,3320778767723590647824),(1548,8523395679932775022793),(1551,9076798001594171465878),(1556,563013731270139949),(1558,563013731270271035),(1564,35667149065323536439697440),(1571,17247993920),(1572,4280113054993441464356),(1576,69825297129531),(1577,141295700901952),(1580,1148544913740849353),(1587,563007134804353069),(1588,572025876515348512),(1589,436900846203305999),(1590,108312969494662),(1591,68723839295520),(1597,60480052568102),(1598,69827377766462),(1599,15436906601),(1600,468400752277233669),(1601,1144030860094988372),(1602,12953460752),(1604,5111771402567281864138860839272596),(1607,68725181653069),(1608,572025878662610973),(1609,4021840617514677665836),(1612,121504558489632),(1613,1153049061915754605),(1614,563003286044188704),(1615,68725584339004),(1617,1819489987478298665),(1619,314465183056012789434441646124),(1623,9445881510651621875888),(1624,1148544912331448513),(1625,1040453574143418569),(1626,113261375807631),(1628,8523368657784785150088),(1629,604183655912936430039030988932),(1630,1153060608197230779),(1633,563003286043754525),(1634,1824027674583752780),(1636,12953534641),(1643,981902929958609095),(1646,574473094970082794893887996036),(1648,574473094970082798742581878982),(1651,8523395679932774531204),(1652,9408974512256620175567),(1653,66498484090639526938181777),(1658,35667149065325183559393312),(1665,1148538315999994054),(1666,9408947490108965724358),(1667,42374132388109497791028127430919815206),(1669,1076486768202145926),(1670,53332488675360),(1672,436900846606229533),(1682,1153060609606852828),(1683,140203236270257),(1687,69827377766429),(1690,7969822190145429971077),(1691,4990042280206309504225034221305990),(1693,9445881511201511907504),(1695,572010484694515741),(1697,972878685320413319),(1703,88517196365916),(1704,53332488675408),(1707,53332153073729),(1709,10219933115482406223945),(1710,572025878461734974),(1711,9076770979996407218326),(1715,4575283472122610548773),(1716,9445795942809799827632),(1717,454914145604149268),(1719,9445746397715736633504),(1726,1153061707239112879),(1728,68725987008541),(1730,9445746397716005183689),(1733,9408884439714182586569),(1735,1153061709118496990),(1736,8302034753247350358097),(1737,69823350775825),(1752,76473782561666368001384636),(1754,9076770979996205965462),(1755,628947897160002727845331353750),(1756,9002984002601856114836),(1757,9408879927867479834831),(1761,9076798002144061571207),(1762,53330676531248),(1766,139102651064477),(1770,1130525566757953671),(1772,4381525419301992269962623283429508),(1777,77380661308244735987212496),(1781,1013428677844263047),(1785,9408852908469007302810),(1786,1153061706366836926),(1788,9445746397715736690881),(1790,127008023060627),(1795,1049465172316979241),(1796,70126220906302428560302216),(1799,9445881511201579065520),(1800,4990042282019735149658621567631494),(1805,53330676531260),(1806,8560262140434176311432),(1807,9076798003793396162710),(1808,8560302678878136598664),(1812,140204712960220),(1817,572025879535558743),(1821,53330676514864),(1830,125359158239381),(1837,1139540462862344349),(1838,1842018980395655174),(1844,53332622835729),(1845,53332622778385),(1848,69824827367446),(1849,68723839320093),(1851,103912372183069),(1853,53332622876701),(1854,69825498677277),(1855,69825498619933),(1856,1148544913942175945),(1857,9445881522748867059900),(1861,140204712976574),(1864,9445746381771073061040),(1865,126459138875433),(1875,572010485164728352),(1880,954875284611965093),(1882,1153045214564909201),(1883,139101979811997),(1884,563000536661000252),(1885,1837521980522930254),(1891,1144037465621504206),(1892,1153060606586691772),(1902,118207634522244),(1903,14429642884),(1914,8301994206005149466760),(1915,2080887),(1921,2353007120167293719528285115924486),(1928,5192923329947888899567644306800796),(1932,17047535735),(1936,8191327264454791561351),(1939,572004986935435337),(1941,7933005263191206428817),(1947,563003286044188737),(1949,120960574890117),(1951,572025878663061566),(1952,963883583378350217),(1955,9076870068535266394247),(1959,8301994206005149368453),(1960,9445881521099197178046),(1963,117107988676740),(1970,1842007985816510510),(1979,74357424381469331744473255),(1984,7969952812678377611414),(1985,7969822190144960209031),(1986,105011884302433),(1987,563013729055580196),(2004,52231164887063),(2005,66498188942734347585355909),(2008,725148265993715797),(2015,4353900032388126728239),(2017,436895897461628957),(2043,1013431426824650909),(2085,139100905013276),(2094,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7aa04fc309126d 0xc3404f890d158a 0x12c0f2809f8eda 0x243c2fc80310172) (w 0x12e1e4802f002a 0x2ea473e8069119d 0x12c335823d03ca 0xb3400a830d0eda)) (q (w 0xbc018890f0172 0x4da025c3c90bf2 0x12c08181b71dbe 0x2e400a830d00a6) (w 0xbc1e485f90062 0x1dac45d404b921e 0x14e33c8609098a 0x24f446b8d3f12b5))) (q (q (w 0x24dc69f81d880d3 0xe6c03480531256 0x1f4c1668a330172 0x6742fc8031047e) (w 0xc3448b81570382 0x1dd46db40698392 0x4bc09187170e42 0x48e186812713e2)) (q (w 0xa5439182dd0301 0x15d403482330602 0x1f4c0ab83c70246 0x12c48b87450c02) (w 0xf242fc890f061a 0x12e01782cd002a 0x24dc5d48ba30375 0x3a034cbcd1286)))) (q (q (q (w 0x67409680691512 0x17e401880b9061a 0x20403d807100b6 0xc405c809e80d3) (w 0xc3407b8a890bf2 0x1ad4246817c813f 0x182425d86e9142e 0x774118824d053a)) (q (w 0xd9c2c9814d078a 0x3dc06f8a89013e 0x1c4166830d001e 0xbc025806900f6) (w 0x245c1e48015121e 0xe042b488fa813f 0x27c02c8367078a 0xc4166830d122e))) (q (q (w 0x12c03480810bf2 0x243c1e4802f002a 0x243c186806902ae 0x12c00a802f0792) (w 0x1f4c09181568097 0x3e141e24069861a 0x16141b381b71286 0x15d403489170cde)) (q (w 0x243c18682cd0096 0xf242fc802f0062 0x161c4674015802a 0x3dc4bd402f9256) (w 0x1a60e08f828097 0x8a204fc4e11395 0x1c8c18140b9856e 0x343448840df8e1e))))) (q (q (q (q (w 0x5419e85e1033a 0x245c2f081b70916 0x244418682891542 0x19bc44e4123867a) (w 0x24ea093c7811276 0x14a44b8412d8b9e 0x4ce00a812f8bf2 0x27320a6c30d0de2)) (q (w 0xe0448887530a52 0x246416e8cc9078a 0x14a40aac5570c8e 0xc340ab89170246) (w 0xc3c486415d802a 0x3c02581818e92 0x540ae85031a86 0x860c98021061a))) (q (q (w 0x245c01081550281 0xc3400a852902ae 0x39ac46740218246 0x1e04301858d0ec2) (w 0x67429489110efe 0x48c01081c1036e 0x14c4954155802a 0x14a42ae802b01b2)) (q (w 0x1f4c3d08b330aea 0x1c540aa89171396 0x64c0e4830d01be 0x5401081c1033a) (w 0x1bc40c083028043 0x8600a830d0042 0x259c1c08fb10789 0xc341668031121a)))) (q (q (q (w 0x54294877f0ea6 0x1e52018c1231222 0x16430f8beb169e 0xc3466482d105ba) (w 0x10b409480150a52 0x1d9418680151f62 0x140c41f8d4e80a7 0x1d2c32385530e52)) (q (w 0xc340188053121a 0x24443bf87530326 0x5429481230042 0x1342018c1231232) (w 0x2a14315885b156e 0xf1c39482dd0732 0x1d143e989a513a2 0x14a40108031122e))) (q (q (w 0x64c18680df002a 0xb740a640218246 0x840e287d70cd2 0x17da010c30d0326) (w 0x48454a85e1012e 0x180400a8529061a 0x1a042aa81c506ce 0x8409d87d7094a)) (q (w 0xc340e28ad31a86 0x135406240318aaa 0x7c42918db90aee 0x146c24d8ab305fa) (w 0xaec53b829b025e 0x48454380dd13b2 0xd941b380150a52 0x4ec6a1802106b2)))))) (q (q (q (q (q (w 0x4ca029c1c5061a 0x21a029c0530aa2 0x3bd42a8849d1a86 0x14c09981c5061a) (w 0x4ba029c7d70062 0x14a41868121044a 0xc346a1813b002a 0xc60188053038a)) (q (w 0x540188551025d 0x1bb46fa84ea8063 0xeac66486cb15ca 0x144b689d90cd6) (w 0x841ac8365002a 0x1db43cb40538062 0x1a643bc8f51114a 0x2a2c37385f31426))) (q (q (w 0xcc44ec86cb1afa 0x14a4300891706ce 0x25b43358d3b002a 0x14c0028cc906ca) (w 0xd6400a85050e6e 0xc40108601122e 0x13ac01f812680a7 0x2b9437685c31bea)) (q (w 0xeac3658d7d1516 0xd941b389d912da 0xc40108601122e 0x841ac8cc900a6) (w 0x11344c98126810f 0x252c2f984eb0ade 0x25e23285c31bea 0x1ad431c8573130d)))) (q (q (q (w 0x35f423280970dd6 0x27644b683ab0d96 0xd941b380150a52 0xc40108601122e) (w 0x3324186808700a6 0x22f2029c02106b2 0x21e02c88d5033e 0xe043bf8d5d06f5)) (q (w 0x14a41868a771222 0x180448b8367002a 0x70402980310042 0x3163bb8602812f) (w 0x245c1b3848b1d4d 0x1dfc06280150c02 0x245c1b380150a52 0x21c02989110c02))) (q (q (w 0x841b38031012e 0xc6018891080a7 0x232a029c7cd00a5 0x360446e40979a5e) (w 0x540188053012e 0x84300891706ce 0x159459b88d48043 0x272c010810301c2)) (q (w 0x5600a802709de 0x2432018c07111c1 0x56010810b002a 0x92406484ad0149) (w 0x1dc0e08247058a 0x244c01f890a8043 0x1c6082880280a7 0x145c052c98d122d))))) (q (q (q (q (w 0x244446588b51216 0x357c6da846913da 0x3c08f875d1402 0x245c6238884818b) (w 0x232c45a890b0a2e 0x1a47c0839b1222 0x27b42fa813f038a 0x3146e18d5f1b6a)) (q (w 0x4fc0e28f8100d2 0x366412800f023e 0x18206ece6b1215 0x224c13e8475105e) (w 0x7cc05c88e10896 0x18600a824704ee 0x1a542d18e4d0289 0x28c4d1820b0fda))) (q (q (w 0x28dc5f9891700c2 0x232c48a813d01c2 0x31fc21780531f02 0x3744f68539007e) (w 0x1a445a80150baa 0x47c09f81c51222 0x3643a68825001e 0x1a40e280c51232)) (q (w 0x3c08f8f81027e 0x37445a4061904a 0x357c2e189ed1222 0x1840e2870d1b86) (w 0x47c212813f00d2 0x2382030c825001e 0x37f400740698472 0x349c25386ec8147)))) (q (q (q (w 0x1f3432986c30852 0x1c7c47240b98d06 0x31623485f10862 0x1d6c62c8419057d) (w 0x1eec16c8ae481b3 0x37e0e88a4681bb 0x1bcc28488351151 0x20ea090c9fb07ae)) (q (w 0x5d405f80c90ada 0x22c1dd83c102fa 0x49e16382748247 0x4a63e6896d0795) (w 0x1fca097c54b14d1 0xe410f41338942 0x11a201cc1d113d6 0x5c02a41458912))) (q (q (w 0x139434789d2802f 0x5363e885ae80ab 0x556487802b09a1 0x16742a885e702d5) (w 0x57607a846c82af 0x378a0b5c2531211 0x2dc53341758f96 0x60634a88e082fb)) (q (w 0x3e1a0c9c5751335 0x118c459419f8e72 0x7362a786268377 0x22e20ecc54d14b1) (w 0x16c406041e58eba 0x7a62a986cc8183 0x16420f5c7450f81 0xe5415e41f18a96))))))) (q (q (q (q (q (q (w 0x82e64e89ca83eb 0x162a112c03f0e75 0x1d5c4dc42298e82 0x8ce3ab87f48463) (w 0x8211cc75d05c5 0x1d2c41f40218012 0x8fe12289ca847b 0x1f0a121c27f0dc5)) (q (w 0x16142be42458df2 0x62e3b2818a8493 0x11ba13ac1b50925 0x102c25142898f8e) (w 0xa763ac82b48537 0x238215ac8a70fdd 0xb0c47042bb8582 0x77e0ef88e0857b))) (q (q (w 0x23820eec1dd11c1 0xb2c47042b7856e 0xb0634888e0857f 0x2382161c68711c1) (w 0x1a3447042c58d16 0xb3616788e08597 0x2382110c22111c1 0x89c47042b98572)) (q (w 0x20604088e0844f 0x2382042c08511c1 0x1e4470407b80f6 0x1d603a88e080f3) (w 0x23820f1c1e311c1 0x80c47042018402 0x81610288e08407 0x23820f0c1e111c1)))) (q (q (q (w 0x1fc47041e783ce 0x88e11188e080ff 0x238211ac23511c1 0x8dc470423b8476) (w 0x8261078208846f 0xc4a167c20f05a5 0x1d3c603420f841e 0xd342cf898885a3)) (q (w 0xb662bc8bd285a7 0xb8e3a48a030c89 0xbde2a6808508a9 0xbf63a786bb12ed) (w 0x6ca181c75b1a09 0x1f344f283099356 0xc36193837e8617 0xb8a14ac2950411))) (q (q (w 0x356c00842e38582 0x74c069834901e2 0x212c6b58a7f10aa 0x25ac2c283d70ed6) (w 0x21541758d6a81a7 0x3c61eb85850ed6 0x87c10d8c670f35 0x29c384831a83a7)) (q (w 0x2dc46040a785de 0x180c05bc609092a 0xc4639885c4861f 0x1442189c4e50ddd) (w 0x142c42f431d9116 0xcf60e8844b0a0e 0xd4615e82b90499 0x115a16dc58505b5))))) (q (q (q (q (w 0x20c21acc0850302 0x25e448543659742 0x3d3a1b3c90f122a 0x18c18f436980f6) (w 0x18e41181ad0002 0x18218fc38b091d 0x133c228437b8062 0x4363cc810c8727)) (q (w 0x43468185a5029d 0xd0c3f7414f95aa 0x17c429c43998cf6 0xeae5008cd708d2) (w 0xece2db83f30a3d 0xeee20e82050cc5 0x116402784870185 0x118c0c082cd0476))) (q (q (w 0xeac09f81c709ba 0xb344a6404f810a 0xeae69b8d5e8187 0xb0c31081e71581) (w 0xf061fb8adc83cf 0x148428f896f07f5 0xdea1e4c8f91d8e 0xdee00484f91356)) (q (w 0xfa61f4868f1c39 0x41e08381e305fd 0x7a1d5c4f90755 0x280c182401f8046) (w 0x1d2c4e4800b05be 0x253426580688017 0x1a615e894c8047 0x8215ec67b13d5)))) (q (q (q (w 0xcec1a54021811a 0x2cd47d48962811b 0x1e603c80c28697 0x30e1c486bb1375) (w 0x263c4d88fbf0b55 0x1d5430e8b030f5a 0x75431943898eca 0x9820eac7390d3a)) (q (w 0x26ac5194261894e 0x1d7421343fb93ca 0x295423f8a648817 0x1dcc3558e830f3a) (w 0x5444c8441d8e8a 0x1d742f785a7173e 0x109e2cd862282a3 0x295423486cb0841))) (q (q (w 0x10b647e875d083a 0x168c226c6931239 0x103446683310aea 0x10b420588fd1c52) (w 0x263422644658b36 0xcc42ba846508d2 0x23f4714840d119a 0x10b62cd842d0816)) (q (w 0xcbe365832f072d 0x744076858710bd 0x27940ef8236872f 0x77e03f8181120a) (w 0x96450785991acd 0x1aa422942378c3a 0x17bc4088905008e 0x3400489ed08d2)))))) (q (q (q (q (q (w 0xeea023c6d90dae 0x253212cc1810d86 0x804024824d03ba 0x7ce13481f28093) (w 0x1bb2100c42108d1 0x7d2134c6c90956 0xee411441f59502 0x1a0c352847b13ba)) (q (w 0x3b241a943bb8ee2 0x217c19881c91e22 0x256c35287410422 0x14141cb858701da) (w 0xb14101801c81db 0x1fe440d8eb0803b 0xcac38f83510c7e 0x1d0435289dd1a4a))) (q (q (w 0x17a45d6432b8582 0xae430d887c889b 0x114e16286c7003a 0x277c083804b001d) (w 0x119e35281ec88cb 0x8e40ba8baf0bb1 0x134c170446d8a96 0xb04501864285c3)) (q (w 0x17ac1d08e1088df 0x26fc007447b8eba 0x494011447f96fa 0x31b41f585c11c3e) (w 0x21420d89ed1c42 0x1d742f5818106b2 0x6e432f84e50a92 0xfae3868878824b)))) (q (q (q (w 0x33a148c291059d 0x1b0c40280cf94e6 0x1efc258847a859f 0x17ac27c85430166) (w 0x26ac0e283ce890f 0x122e4d58e908913 0x4be097823908d1 0x1de4234448d83e2)) (q (w 0x12561f687bd0927 0x11a224ec75d0bd6 0xc9c1bf815711d6 0x6cc244848b0fbe) (w 0x154400a89ab038a 0x12411a415793ca 0x1f7c4eb84688093 0x11a21bfc551038a))) (q (q (w 0x279424b8ae509a6 0x128e3618415058a 0x37e2252c6af0dd5 0x134c3d844ab8aa2) (w 0x71425587df0c26 0x288424544ab8aa2 0x27944d58489046a 0x1aa42dd44ad858a)) (q (w 0x153c6b744b183c2 0x18620e6c1cd1156 0x15241378a1f028a 0x8341db8234828b) (w 0x159c1368047093a 0x35a406585eb120a 0x279437686cb1a76 0x3a023c18109ca))))) (q (q (q (q (w 0xc601880cb80f6 0x243a106c4d71239 0x9b64868235800a 0x1c846ea8d0b0a6d) (w 0x9be3ae87bd0f7e 0x2e7c3958361084d 0x11a42f784ff016a 0x23f43a287c5083a)) (q (w 0x25321dbc75d0ee6 0xb0450182cd0102 0x8da213c913116a 0x38a44898a9717b6) (w 0x1e0448a88cb081a 0x24543a8890b042a 0x3f0c0aa873111fa 0xd0c2c2830e846f))) (q (q (w 0x8de11b89170e62 0x109a187c3b702a9 0xf5c52443b79392 0x16144e48067076e) (w 0xedc3b38932876f 0x245c2c2880b0c06 0x270c0d48237061e 0xc3e20e8468846f)) (q (w 0x177211bc2371219 0xede1d4827b18de 0xae402480cb1299 0xb0408182e506be) (w 0x280c4e487490b7a 0x8de11b890885cb 0x24421afc4bd0c69 0x6141c84237846e)))) (q (q (q (w 0x152c11c8a62830b 0x1d742f58917102e 0x8dc013890f046e 0x1ab424f87a28723) (w 0x2862213c7cb11fa 0x1b2c234824d065a 0xca447e814d084e 0xb847fb4329886e)) (q (w 0x1f2c2a5823908da 0xe041fc44278bd6 0x2064213826f115e 0x17ac3c087cb0a96) (w 0x25c41c88237108a 0xcaa1c8c2370bf2 0x1f2c14488fd093e 0xa261c88237122e))) (q (q (w 0xd245b58ac511ad 0x15d424182e30752 0x137c22e8175033a 0xe0423d84690e4a) (w 0x2724213826f05c2 0xe443e5854b0472 0xa243c082370bd6 0x10841978df282eb)) (q (w 0x17ac3e584ff0b42 0x134c70742398eba 0xb04501847d08d2 0x5d447b426f8f96) (w 0x5d6484890d046e 0x21fc3278d6b1225 0x6cc00a83c7122e 0x102c48b42378f9a)))))))) (q (q (q (q (q (q (q (w 0x26ac0d98869046e 0x242c0ba87cd13ca 0x211446542379222 0x27944d581b3002a) (w 0x123411b81750f9a 0x291211bc90d02ea 0x7dc4874289836e 0x13d404d41f7846e)) (q (w 0x2fdc14b829d0fd2 0xc24468812d0346 0x24ac33984051276 0x24fc49c89e50f9a) (w 0x26e11b817503ee 0xaec15b896d0a49 0x4b64d587cf0366 0x26e11b89030135))) (q (q (w 0x5d6317873f1225 0x1f1447e815109b5 0x5d448b81518ee6 0x24447e188cb0302) (w 0x7de3ae809b1212 0x4920a8c75d02a1 0x361430b83590232 0x127a08cc4e50f96)) (q (w 0x17ac08c412591fa 0x26c0fb81198a92 0x228420741f7921a 0x30e41aa8f6510c2) (w 0x2da11bc61d19ea 0x243c4e5820b0b0a 0x251a05bc1a90e66 0xd0c4e589170b36)))) (q (q (q (w 0x19b405b82978662 0x18bc39f8956816f 0x244405b825712ba 0x7dc04d818104da) (w 0x354205bc1f711ee 0x259400c8a57191e 0x10bc11f809f0aca 0x245c2c284ef0e66)) (q (w 0x6f448f89210cda 0x2dc492825f041a 0x6648681f70136 0x3a05ac0b51339) (w 0x47c08e802303c6 0x77403440239392 0x4f4081804e80d3 0x2142a689c90046))) (q (q (w 0x8e00c809b0302 0xc1a027c005121e 0x190c32083d10e4e 0x26a05bc6990e92) (w 0x13e02781198232 0x11651188d30089 0x8d209ec1b91309 0x464011404f809e)) (q (w 0x3ae41e8822a8047 0x251a0f1c3490233 0xb9463f41f78cda 0x7da115c04f0032) (w 0x7de0548257044a 0xb7418083310231 0x27244a6866f06a2 0x280c48b80851222))))) (q (q (q (q (w 0x7dc63f866b0e92 0x13c00c809b0456 0x243401188f70046 0x8e15f82828033) (w 0x1eca027c331016d 0xfa40f084690bde 0x1f340c089e51a76 0x326c18e40b78eba)) (q (w 0x31fc48986090976 0x21a40e481a3016e 0x15344a6887f1196 0x24444d680850612) (w 0x279404d81810736 0x2de39980190f9a 0x253443f89c705e9 0x26b422080850612))) (q (q (w 0x272c054839b1222 0x26c0c080b7121e 0x2a600c87cd13ca 0x2a447b80470c61) (w 0x243400c87cd0136 0x71422f8684808f 0x60404289ab0aaa 0x6402380148137)) (q (w 0x248c07889268033 0xfc405140479236 0x81420c82cb05ee 0x8a471440a9968a) (w 0x245c39f8910816f 0x46600c80b7058a 0x1f1421080dd08d1 0x245c0d4877311fa)))) (q (q (q (w 0xb14361875b1222 0x110455641f78032 0x1e043988911152e 0x242408c81f70686) (w 0x75c68181da8233 0x1b0c52982c50a9a 0x75e62c87250832 0x243a08cc0190232)) (q (w 0xb140ba41f79396 0x46400c81f71222 0x10c42ec41199212 0x17ac6c7871f059e) (w 0x23dc0bac4150f96 0x46600c82c50232 0x1b0c3e684210189 0x1d8c2e188e4818b))) (q (q (w 0x245c2c2878d0bfe 0x1b9c3ee84bb0d32 0x1b0c1628911092e 0x1cc400c89e50f9a) (w 0x1f3c25141f78232 0x46600c811903ee 0x3c12686d11e8d 0x41c38882dd03ba)) (q (w 0x40c0f580fb0322 0x3ee4e4875b06ea 0x239a0c8c1ef1225 0x1904322869907a2) (w 0x7763108a030e92 0x23f43e2841d0401 0x93416e830483df 0x280c3a4801d062e)))))) (q (q (q (q (q (w 0x7de16286210d7a 0x75c488890b0322 0x1b0c0f789171392 0x64600c81190eb6) (w 0x1d603a807f001d 0x245a03fc2c303b9 0x80c11d41d783de 0x26020eec2c50572)) (q (w 0x1f146c785c301f6 0x4644e589170ee6 0x3ee00c82c50322 0x362c1268265001d) (w 0x1d2445182af003a 0x1d6c31086bd1406 0x243a100c259058a 0x81607d8191112e))) (q (q (w 0x1fe48d807f0179 0x11240ae82730dd1 0x6740af8141119a 0xa3c18182210c06) (w 0x119417f8711001e 0x3842088331020e 0xb1404f85650c5a 0x248c12c85850f02)) (q (w 0x1b0c2e780851392 0x21403481dd049a 0x1fc10082c51392 0x1614102891f041a) (w 0x464398801901f6 0x31203fc9110322 0x1f3436182c515ca 0x5403f409f93ca)))) (q (q (q (w 0x205c187407f8232 0x89c0fb40bd8f96 0x1d6c174826f0402 0x5ec02240fb882a) (w 0x9c12f80dd033a 0x1f2c26f86e50d32 0xc8c139832d064e 0xb3c3728351142e)) (q (w 0x11a426f8ae514e6 0x2f448b80fb19d2 0xb1420a87cb02ea 0x46400c875b0d86) (w 0x243408c801500fe 0xeb413383a8808b 0x2f6073831080ff 0x27207dc1b519d5))) (q (q (w 0x22d208cc33b0ed2 0x57610788cb1a6a 0x57e16e82df101d 0x1c843bc87a708d1) (w 0x1d241b8844e8323 0x8063c185dc83ef 0x2f6410a8bf710c9 0x144c2b083e2840b)) (q (w 0x16e400184f301aa 0x65402087e90236 0xf8a020c8531012 0xb5c28985610b06) (w 0xc07384f3017a 0x3644ae40038e62 0x6642e180d597c6 0xf63f289fd007a))))) (q (q (q (q (w 0x73c0778815155d 0xe04020803c81cf 0x257201ec9cb040a 0x2f8c06c86c10cb6) (w 0xd40cc85c30ba6 0xf410e80370076 0xe043d4890b0a9a 0x2f640a588331142)) (q (w 0x39c3f2880d031e 0x20c40d482050006 0x214c3988383070e 0xe201ac04520ba) (w 0x81401a8297046e 0x1ea448881a9075e 0x208c1c183871062 0xd602289cb20ba))) (q (q (w 0x20c401e800103fd 0x26bc74940399046 0x144c23484ed054e 0xf8c0e482eb0922) (w 0x180c3f482171d76 0x4540ca80371402 0x11433d867f0e62 0x66408d80010a9a)) (q (w 0x180c3038ebb0932 0x153401c80d50b86 0xebc5ec890b0296 0xe040d48fc30006) (w 0x417442988091066 0xe0c1c38831101a 0x19fc33a87311396 0x3a2c4a8403b808a)))) (q (q (q (w 0xec487403d92a6 0xe0401a8675007a 0x144a01ac0451396 0x73c17587e907c6) (w 0x35415e82190b86 0x1cc4485854d0072 0x814001814b0702 0xd045ec905d10a6)) (q (w 0x203402281a9075e 0xe61c183871062 0x24d201dc9db122d 0x11433f8b311d16) (w 0x3a4c74589588083 0x281206ac0450cf6 0xe402080d51d02 0x1bec3a8803d0076))) (q (q (w 0xd64e58381006a 0xd5a01ccbe302a9 0x24440d483af1a22 0xd448b80390b86) (w 0xe0c1c085d71082 0xcfc71d8910806b 0x180c19881928077 0x170c48881a9075e)) (q (w 0xd401d89170072 0x3adc46540358702 0x17bc73d84691212 0x2f8c47e80398b86) (w 0x244448b89cb121e 0xd61c080350077 0x1ea44e58a91121d 0x1067408912807b))))))) (q (q (q (q (q (q (w 0x202c79b82d90a55 0x6a41d783471062 0x242c020891481ab 0xe0c1c380d48083) (w 0x3662d4846881ab 0x35648880d50069 0x1bfc0e58fbf0309 0x101a077c791073e)) (q (w 0x131425f805d057a 0x23fc4fe88b5043a 0x323c0778331069a 0x28140738119031a) (w 0x24241c08731122a 0x161405e88451196 0xc8c54683ca80bb 0x6dc02e80ef9a4e))) (q (q (w 0x16141c087310f52 0x1f3402288451196 0x19ec020405d9212 0x17408dc6750cfe) (w 0xd7c649405d808a 0xe7c23a81cb13fe 0x6c42a8c9f0822 0x54484401b8b0a)) (q (w 0xd406a805d0327 0x25a40c3820a806b 0x244401a890f0b9e 0x23f420e8580806b) (w 0x1763ae87c517c6 0x104206ac4750a61 0x61e2c28855045a 0x14520cac05d122d)))) (q (q (q (w 0x14520ccc8151902 0x7fe2c2864d13fe 0xd41c08437122d 0x82e01a8027121e) (w 0xdb410bc57509f5 0x11ac1c183870a62 0x2b643c8422189be 0x8841054225875e)) (q (w 0x1ef43bc84690ec6 0xfb43e585eb0eba 0xc42110c0350702 0x31ec4fe84f30516) (w 0x66439887510c3a 0x89419b8217122a 0x11a411084df0e62 0x1d8c3bc86b70d86))) (q (q (w 0x1d742f587bd0f7e 0xd41f680450f96 0x9c487820b0702 0x1a240674199806a) (w 0x1f2c361832312fe 0x85c3c840cf89ca 0x49a105c4df0e62 0x24242d48a310052)) (q (w 0x1abc38f870f1226 0x61414082190392 0x1ea41058331062a 0x1ef43bc84690ec6) (w 0x17ac5b4891707da 0xe0421b87cb0eba 0xd40cc8027121e 0x137c10b4029808a))))) (q (q (q (q (w 0xa0463d89148417 0x82c3c88315030a 0x1adc39887a90052 0x1ef43bc84690ec6) (w 0x1efc361891707da 0x10dc3e5875d0bd6 0x664013890f0702 0x1de406c4029806a)) (q (w 0x3a4c598870f0e3e 0x1d742f581750f7a 0x19ac1f687cb008a 0x2524067892c81b3) (w 0x11433a867f01b2 0x1d742f58b68819f 0xa4127890f0f96 0xe0401a8027019e))) (q (q (w 0xd66e289108053 0x1e1c32c40d98052 0x1454380870508e6 0x87468382eb0a22) (w 0x4644fe82bd0432 0x1d442c280bd01ce 0x1140c981858e62 0x1a6447641998eba)) (q (w 0x11c3c6868305d2 0x16143c08731008a 0x1c3c3b18c590326 0x2494361878902de) (w 0x36401d89210332 0x1140c28914808f 0x11c48881931316 0x11e06c803b0eba)))) (q (q (q (w 0xbac28a843903fd 0xaf410c821d0036 0x2f4073811913fa 0x364484416f8b0a) (w 0x17fc0b78914830b 0x3bc02285c30b0a 0x170c3988603033a 0x24440c985850f9a)) (q (w 0x36401d8047030a 0x232c20681628077 0x244c4848397120a 0x314c02288fd085a) (w 0x23f401c803d0f52 0xf64888039922e 0x244093404781b2 0x244c0e488b50d52))) (q (q (w 0x182415e8219034e 0x39c08c816f13fa 0xdac2c280bd122a 0x392073c8451196) (w 0x172421d843f00be 0x17fc1ff890b0ba6 0x1c7c25d812b18b2 0x1b0c6c78a4d0c92)) (q (w 0x232c163857f01ce 0x24243e68905072a 0x1cc40228845017a 0x17e0c985850eba) (w 0x24244b68b550949 0x170c3ae85ff0976 0x17c423487b70f6a 0x24442c2805f0bde)))))) (q (q (q (q (q (w 0xec0148047006a 0xba402b8294806b 0x1401a890e8077 0x1401c890e806b) (w 0x16141a6839e8073 0x64c02281cb0072 0xd601a80d91222 0xca40d288191185)) (q (w 0xd401483a70662 0xe6002890f008a 0x17ac3ae87cb0929 0x11a42a58b10808f) (w 0x2d9c05080470472 0x1f2c1d683a7033a 0xe42f587810736 0x17e44b88029006a))) (q (q (w 0x36142364029806a 0x1f2c3b981251b1e 0x11e48b80398bd6 0x15e2f581f11329) (w 0x11dc21a8631025d 0x1f2c2a582e100ae 0x64202fc0390bd6 0x363c2a582e100ae)) (q (w 0x211402f87cb0bd6 0x243c0c980470072 0xd400280290073 0xd633a89148053) (w 0x244448784410111 0x46c02240478f02 0x17e01a804480af 0x194c19184af0925)))) (q (q (q (w 0x244c3e6898b1962 0x244a050c9091216 0x19ec33f80a10076 0x364050c05f008a) (w 0x1a9c06240d98052 0x2cc432f847e818b 0x11433a89491d26 0x251a072c0d90052)) (q (w 0x33c07281750076 0x19ac33d80d9004e 0x38a2014c0450052 0x2152067c8fd081a) (w 0xd0c08c82db01aa 0x3f0c46580cf122e 0x1fa067c6251222 0x33a03fc045040a))) (q (q (w 0x11401482ab054a 0x174c635819a819f 0x366067819481ab 0x245c2cd88c71595) (w 0x3641c086250f52 0x2222067c0cf1222 0x202c30487eb097a 0x21d444881870746)) (q (w 0x30b441887e31066 0x244406cc7310b0a 0xac415282ab019e 0x33e3128029008a) (w 0x1f3400d81b714dd 0xa415188cb1212 0xcec5fe40e5808a 0xbac3c3821a81cf))))) (q (q (q (q (w 0x1c141df885d0a1e 0x1d4432b8ad111c6 0x9e42c280bd0e62 0x12fc43240bd84fe) (w 0x69c405860917b2 0x6c05e88311822 0x39c0148c29122a 0x6e3988585008a)) (q (w 0x33c01e86250326 0x54448540bd9222 0x244c48b88cb108e 0xf741f040cf922a) (w 0x2edc454870705aa 0x298443240ef83a2 0x20345ec814b01aa 0x33a001c07f0006))) (q (q (w 0x1fe022839b1f86 0x7bc23487b70169 0x23f402e8745083a 0x244403f89170f8a) (w 0xe6c05e86230eba 0x21d40d487ea80bb 0x18bc4b580d31946 0x1cc42c280d9185a)) (q (w 0x1fe15582a50562 0xa4022805d1222 0x187419e870a80bb 0xb9c3988a05122a) (w 0x2efc1cf885f0f0a 0x1614022801b03a2 0x17401e89110326 0x245a00dc05f04da)))) (q (q (q (w 0x9b400d8e81016e 0x138c09088be80bb 0x1aac65786eb1216 0x1f1447e842108d2) (w 0x1b0c01482a3008a 0xe8c1ce800280bf 0xd5442b8f650666 0x3f0c02f895901de)) (q (w 0x1cc402e801b0562 0x75c0148045054a 0x9b400d86c30eb6 0x1401e890e8007) (w 0xf40018910807b 0xec31280e48007 0xa4001807f108a 0x242201ec01b008a))) (q (q (w 0x1a0c01e81ed018a 0x1fc487801b0d86 0x1402280290006 0x1b9c344890a807b) (w 0x2efc34c89090f9a 0xa8c48980f103a2 0x1fc2c2801b0d86 0xf402280290006)) (q (w 0xa4022807f0326 0x102001c9110006 0x11433d867f0c96 0xc00d89cb121e) (w 0xf602b80028037 0x28401e80470035 0x206445a40038006 0x11401482b10037))))))))) (q (q (q (q (q (q (q (q (w 0x240c00140298006 0xc01380390052 0xc8413d82008007 0x6a470d8383075e) (w 0x243201cc3430053 0xe0c2ee40038006 0x1060e880a6807b 0x23f44cb85a308d1)) (q (w 0xf2022c75d131a 0xea4485827b0f06 0x6a41a18a790642 0xf60018045122e) (w 0x3c0b8801f0281 0x2c24185bf1416 0x42c4e481e51b86 0x1d742a3853f13e6))) (q (q (w 0x120200fc74b09f2 0xf400f40478692 0x24244888003008a 0x18dc1bd842a807b) (w 0x6bc02340578a8e 0x27b45038cd6808f 0x2b542a2810d029e 0x1e44122891480bb)) (q (w 0x1ccc0d483a90702 0x232c484858d069e 0x17402fc9171222 0xf42a2853707fe) (w 0xc02284f90eba 0x704010809880ff 0x14430584630102 0x18dc1bd8057116a)))) (q (q (q (w 0x242c46585170a8e 0xc2c48b875d0f66 0x27b2028c003008a 0x14dc7bb81df023a) (w 0x91c0288545183e 0x1d7403f87b31222 0x2422028c00309f2 0x245c01cc90b0072)) (q (w 0xc659809f008a 0x3222028c0511222 0x17422282df1332 0x14dc31189ed1592) (w 0x15e01f8ab51b86 0x11427c875d0a8a 0x144022801f0e96 0x71c0a0401f8006))) (q (q (w 0x31b43fe807b00f2 0x36e40058469001e 0x14fc08589c91b76 0x1d2c27c8547084a) (w 0x32cc028809f058a 0x31fa005c003003e 0x2c01e801f807e 0x1b4c320403d8006)) (q (w 0x56c3a386a903c2 0x1d743d980030cd6 0x2c001803d003e 0x3c0f38baa803f) (w 0x151c212853b023a 0xc65984f90eba 0xeba005c00b003e 0x7e1a18321076e))))) (q (q (q (q (w 0xf61208c931369 0x285c13884890de9 0xd4413482610582 0x1b245d787b90ef6) (w 0x11427c847b090e 0x1d74059854301b6 0xb140ba40518f96 0x2e001800b00a2)) (q (w 0x245a028c7470781 0xe403cc003008a 0x10ac703826880f7 0xfac2108a2680ff) (w 0xb1c03f86c31b76 0x14403d87cd0f66 0x370c08e800f0212 0x1d742a386370a76))) (q (q (w 0x1ee005800309f2 0x1adc48a898f1225 0x3c3e681e907d6 0xffc02e811d00be) (w 0x370c29b8a051d26 0x1514659803f183e 0x2c27c875d00f6 0x2332022c003008a)) (q (w 0x244202ec8d70732 0x12ec4334045808a 0x3c21d88b51482 0xf4403388cb023a) (w 0x11c29d8dc307fe 0x151c31b853f047a 0x1d743a584f90326 0x1e439680450006)))) (q (q (q (w 0x216202fc00b0cfe 0x17c4854067900e 0x1514659805680bf 0x15e3a584f90eba) (w 0xebc1d683871459 0x2fdc23088651946 0x1ee3c182d918de 0x1e43c0805700bd)) (q (w 0x11648880450006 0xd0c3e589f71211 0x144489867d138e 0xe8432f800f0212) (w 0x1e43c0854309f2 0x15e00580450006 0xf4421e80650035 0x2b243a583ff15ba))) (q (q (w 0x1d7405983a100ae 0x19fc00184f90a86 0x36c485800b008a 0xa005c003008a) (w 0x17c42f78469014a 0x41407d401b8016 0x20945c78140808b 0x17e2bb828c80af)) (q (w 0x17ac21780391221 0x15a01cc01b0016 0x151c0ce80590102 0x7d402680c680af) (w 0x26ac04081c10756 0x12ec3b0854706f6 0x170c3ae86070c06 0x13604f89e50f02)))))) (q (q (q (q (q (w 0x151c1bd89ab00ad 0xc2c2178e6b009a 0x6c00580030b86 0x17ac48840398072) (w 0x233201cc0390016 0x36e200fc01f1986 0x1d2c27c85470216 0x17bc2348039009b)) (q (w 0xe6001800b0be2 0x17c19887ef1245 0x7c45b8105008a 0x181c262846b00f6) (w 0x19fc2e186030aea 0x17c42f784690072 0x6c00185470016 0x1c3c532835a803f))) (q (q (w 0x147c6dc8bf9090a 0xe63e68105036e 0x13e43ae85471196 0x17c42f784690006) (w 0x181c25d8cc3085e 0x2c2e186030aea 0xb2200fc01b003e 0x5dc0b68247196a)) (q (w 0x138c04985b7020a 0x68c0d488b7119a 0x170c0ce84691cd6 0x4144788038808b) (w 0x151c07180398b6e 0x11a400184f90eba 0x17e00585f10bde 0x263400f8045085e)))) (q (q (q (w 0x2c2f885ef08d2 0x11a4001804d0006 0x244400585f10bde 0x28fa00fc00b0bd6) (w 0x28fc49a40458a8a 0x2144cf40799b9a 0x7c485407f8302 0x17bc234854700fe)) (q (w 0x24e001800b0be2 0x38451d83f31261 0x16d41a08db90a3a 0x246c49a88cf0e86) (w 0x2645f889168133 0x17bc23484f900f2 0x151c00f800b0be2 0xe6449840798006))) (q (q (w 0x233a04cc1050766 0x170c04c809f9986 0x2c2f885ef08d2 0x2660018547003e) (w 0x28659881bb15d5 0x1e400f80991235 0x170c661805c8133 0x26451f803f00f2)) (q (w 0x17c42f784690a8e 0x17604980030016 0x13e43ae8039013d 0x17c42f784690b86) (w 0xc2a3801f0016 0x271c3f789128073 0x6c01c803f147e 0x1742a3898d0126))))) (q (q (q (q (w 0x2c2f885ef08d2 0x32c4749401b8006 0xc00d80a1007e 0x2c2f885ef08d2) (w 0x50a00dc05d0126 0x6a448d40398352 0x3d5a01cc039008a 0x14d439e8139011e)) (q (w 0x20c26e84510836 0x17c1f38a3f00b2 0x17bc23480030a8e 0xe40ce800b0be2) (w 0x17bc23480030036 0x13400f800b0be2 0x17c42f784690006 0x2c2f589110016))) (q (q (w 0x20ac41b8c928017 0x250c7e188dc8037 0x175449b401f9252 0x157c49540398016) (w 0x1360058918808b 0x13202cc7d307f5 0x25f4653405d8baa 0x131a02fc8650e9e)) (q (w 0x1c0c38381fd0812 0x3974286825105de 0x17c19f81ab075e 0x219444f84610c06) (w 0x8545ef8607097a 0xf3a02fc7330e9e 0x3b7c09b8173188e 0x230c04089730116)))) (q (q (q (w 0x26ac4f281b700b2 0x181c25d890900f3 0x131425e824900be 0x13402e86070c06) (w 0x8c0b98136811f 0x25044b383811dbe 0x94c48e89ab00b2 0x6d416680c90116)) (q (w 0x12ec26288bb0102 0x1d3c04785d50c0e 0x94c48d4023809a 0x180c2c2893500b2) (w 0x24ac00589370072 0x3c400d40238046 0x6e2e385d10eca 0x22e0e087d301ad))) (q (q (w 0x273c46d8081059a 0x12f412488af119a 0x180c02f84bb098a 0x13402e86070fb6) (w 0x2c641405d8046 0x250c27b88d080bf 0x26ac045408f8016 0x204166808f123a)) (q (w 0x181c25d84c51176 0x250c51b894100be 0x8c02e88d10016 0x8e0058023008a) (w 0x16422040458352 0x1e202ec0451212 0x131448489e5099a 0x26b42ea85ff0976))))))) (q (q (q (q (q (q (w 0x8c02e804d033a 0x16449a4045808a 0x24d202ec91b0b0a 0xe44f28059099a) (w 0x6a448d89ab00ba 0x6740058045126e 0x8c071890d0046 0xe6129804c8047)) (q (w 0xd6c1e283811451 0x18840db8917003a 0x24244f280590ebe 0x8c3a78bab1386) (w 0xe60268039135a 0xeea022cfc31195 0x1664848917188e 0x2eac4e188cb146e))) (q (q (w 0x8c01c8045009a 0x2a5c2254023921a 0x4aa01cc9151226 0xe0413082d10952) (w 0x103438b87210ec6 0x27743cf83cf0796 0xdbc3b886a50e82 0x24240db8917188e)) (q (w 0x240438282fc808b 0x1614143801b04ba 0xe442380450eca 0x94c3a78733122a) (w 0x311c09089128037 0x6c0b4891700b2 0x6e026802304a6 0x1aa01cc1d10ed5)))) (q (q (q (w 0x212435c84030dfe 0x6e00d890a808b 0x314c076405990d2 0x7c4228fc312c2) (w 0x6c12985f911ba 0xd4a00fc0230016 0x1761e881c90662 0x145442f8211122e)) (q (w 0x21fc4898909108a 0x39f4466405f9196 0x7c01c805e80d7 0x7e011801b00b2) (w 0x24c449a805d1235 0x3f0c28a885f0422 0xbc4418397108a 0x8c00d801f119e))) (q (q (w 0x215c1f287ae8037 0x2edc44a81cf1926 0x26d419d871d033e 0x16243b2824105aa) (w 0x6d4795401f8af2 0x2ec2268468805f 0x249a01cc7d113d2 0x247402cc9210b0a)) (q (w 0x17e1a688f480bb 0x6fa03cc7d710f5 0xf4c649408b8a96 0x144428a878d09e2) (w 0x24e20c83bc811f 0x14204cc0f90061 0x3d401840518212 0x37aa04fc13f0276))))) (q (q (q (q (w 0x133c67040a18a96 0x29634484630222 0x29e0fc82430439 0x1d944c185970f1d) (w 0x2d62a987a48167 0x2de4b683b115e1 0x73205ec67710c5 0x1f5c04d40c58f9e)) (q (w 0x31e0c58b768137 0x2452064c5fb01d5 0x60c19240cf8ebe 0xcec16a8bf3071a) (w 0x2712069c7650e9e 0x96c58189e70866 0x19cc14d8527136e 0x1ccc04684050ea2))) (q (q (w 0x35e026890e81ab 0x3663e882290655 0x36e1a6869d1311 0x2432071c4bb0ad5) (w 0x7440e9401b8036 0x1aec1c789c481cb 0x3b60aa891681d7 0x2f74662888710c9)) (q (w 0x31a2077c1af068a 0x15e465389e70bfa 0x752078c7651092 0x59c05940f98c3a) (w 0x35443280f1070a 0x26dc2938b250186 0x1420287510536 0x3c61a186730e66)))) (q (q (q (w 0x2cd455580070191 0x19cc002840512f2 0x3ee0648518800f 0x14202867105e2) (w 0xe7a084c6730e66 0x101400b8f0301f6 0x3343398733000a 0x1042086c0070212)) (q (w 0x13042c4843b08ea 0x1d940558a5a8223 0x3540b080b28157 0x1ccc002829b0a4e) (w 0x39a059c3430ce6 0x19fc399874f003e 0xbcc0c4852c803f 0x38cc00f89a70fe6))) (q (q (w 0x19fc00282330b9a 0x10a401d86ce81ab 0x7c418403b8f96 0x7e33f80050466) (w 0xf403280a713cd 0xf633f89b70a82 0xf40e8819f0711 0xa6c4db8865003e)) (q (w 0x101433f80050a4e 0x4c35888b0803f 0x1ccc00287530a62 0x4e4198859080a) (w 0x19fc00984c111dd 0x5c0fd8862807b 0x67c2c4858d0192 0x1ccc002808d01ce)))))) (q (q (q (q (q (w 0x1502053c4050cfe 0x3e416980ab00ca 0x149c14d89b7003e 0x7e202867f000a) (w 0x1964ad800b128d 0x1aec0fc8ad10f55 0x39e00189428193 0x3e62e5824b0c0d)) (q (w 0x1f2208cc7f7106d 0x60401f880119d2 0x1ccc1a180c68237 0x11e402040c78e9e) (w 0x1d4c33d80df0dfa 0x10206fc3430e66 0x1ccc3a986fd1892 0x11a2020c67b03a2))) (q (q (w 0x16cc1bb844d029a 0xd8a090c7d10176 0x1624154412589de 0x3e416c83af18de) (w 0xd0c0d480891aae 0x243c18989108113 0x24545d580850cd6 0x49e054890e81f3)) (q (w 0x1c4245830d0911 0x4ae4d589e50fae 0x992097c2cf1b1d 0x10945c8800f109a) (w 0x79c25884f9049a 0x743c9854b0e8e 0x123a09bc75f0c42 0x12220a1c00b174a)))) (q (q (q (w 0x27943eb848b109e 0x35c0a189090297 0x1d7c310801d0016 0x7648780f91222) (w 0x36609b80d9122d 0x49c487801d1222 0x71403c401d81f2 0x7600e891481f3)) (q (w 0x47c0188289001d 0x12b204fc09f023a 0x1f5c1b4848903e6 0x214189412793ca) (w 0x2d6c48b4137858a 0x152c27c84251722 0x114c09088ca829f 0x24343e883d702a6))) (q (q (w 0x152c4858913122e 0x53c39981370ebe 0x7600e80d70286 0x1f5c0a58a810911) (w 0x2424005808b13ca 0x242209bc7810243 0x4dc0a1c91706ba 0x244448a890f003a)) (q (w 0x27e4d5809e803b 0x4be26985ed025d 0x3643c0831f0241 0x35c487801d0152) (w 0x2b7c00ec911122a 0x25c400e802b122e 0x242206cc01d0a52 0x26b43d48911024e))))) (q (q (q (q (w 0x7429480d912e2 0xb3c0ce80dc8243 0x33a423484df0fbe 0x10543e5875b0d86) (w 0x39c2a882c51232 0x9c09080e70056 0x55a06ec01d1222 0x39c48489190f9e)) (q (w 0x9c09080e70056 0x9e06e801d1222 0x2422062c1c50189 0x1d1c01584b10256) (w 0x36400e8911004e 0x1f2c097860e81b3 0x244406c82c31232 0x26409f4027804e))) (q (q (w 0x9c4b840998276 0x6b2013c01d0a52 0x9c48a40d986ca 0x37612980d6804f) (w 0xea2090c64b004e 0x29e40be83210566 0x173c6ab8c6f0fd2 0x3b41a181278352)) (q (w 0x192c01387330a52 0x5c17841218242 0x25d200bc73305de 0x2d2095c54709f2) (w 0x484484412f836e 0x4dc1858918826f 0x246446f84968297 0x192c01382c513ca)))) (q (q (q (w 0x4dc0a588cb0b1a 0xac48b864b004e 0x1d3c58c414b81ae 0x192c013814b0b9a) (w 0x6dc4f28121135a 0xed4376414f826e 0x3d0425984a70542 0x77436382030cc6)) (q (w 0x14a4465814f06b6 0x27941628121135a 0x9c0a58a37026e 0x4bc04b414f8c96) (w 0x9c0a5814f010a 0x4dc09089ad0c96 0x27a09bc02b122e 0x12dc290409f836e))) (q (q (w 0x4dc487414f9722 0x34bc04f88ca826f 0x192c01381370a8e 0x52e09089090296) (w 0x27940188c6d1299 0x5fc6da811d058a 0x245c3a185230a42 0x13e41bd80cf1722)) (q (w 0x192c0a581370a8e 0xc60908909135a 0xc4090c0031231 0x24340b48916826f) (w 0x192c013814b89a2 0x145209bc1370062 0x26ac144886910fe 0x35c17b83d102d6)))))))) (q (q (q (q (q (q (w 0xb2c20c8cdd121a 0x8c2a680a9010a 0x9c01881370a52 0x26c48840318c96) (w 0x9c01489328137 0x3ca014c3430062 0x401b844300ce 0x3ec08c4001819a)) (q (w 0x424000810d002e 0x620280070222 0x24241a18733024d 0xf440718618800f) (w 0x154432a81b90b5a 0x41741c180d8802f 0x5c4658131032e 0xf5414289190f96))) (q (q (w 0x18740ea863d1642 0x22ac6c84017880a 0x16b41e883f30876 0xde2a886550372) (w 0x2aac19085950025 0xd2c0d08c6f04f6 0x4e1a1818f032e 0x246448980371196)) (q (w 0x270c4858017080a 0x242401480071222 0x1e0768031143a 0x46a00bc42f0111) (w 0x1fc00b89111156 0xc448a8c7f1232 0x1c01f85530056 0x232a003c0ed1212)))) (q (q (q (w 0x1b1200bc30b1b02 0x2cd42e18aab0aea 0x2644e3811512f2 0x24440e28551025a) (w 0x245448c890b002e 0x1c4d5802b0062 0xde2e78cc2802f 0x244200bc01701d9)) (q (w 0x232c06280679b02 0x2144d5812f1232 0x243c0768007002e 0x1a7429389e6800f) (w 0x270c48580010536 0xd0c014885118a2 0x28e411984711212 0x141401887330b9a))) (q (q (w 0x1f9a000c0070eca 0x242c4c480f10166 0x401389090686 0x60158917000e) (w 0xa7441085271079 0x209c20286b9136e 0x173448a89c31216 0x4540a440178062)) (q (w 0x24440e285510132 0x26ac0038017004e 0x601589170002 0x26a00bc907000d) (w 0x5c4d5812f012e 0x3b40008085000e 0x6448c4001921e 0x2452003c0310002))))) (q (q (q (q (w 0x49413640178062 0x42e68017121a 0x3b40008971000e 0x34c4d988328003) (w 0x1ccc1c58b8d0bc6 0x243a003c3430eca 0x5ac02680018002 0xe2c0038b28802f)) (q (w 0xd0c4288b2508f2 0x743b280c3000f 0x14a4018800b1e32 0x1d9400340198002) (w 0x186422685d8800f 0x6e448882ad0176 0x152c5cb88cb0b66 0x5c48b80011222))) (q (q (w 0x429480d71212 0x5c00c8908803b 0x429480d7003a 0x6604f8000802f) (w 0x13e43a181e900c1 0x68c2ea87db121a 0x153404280191196 0x2c48c80171356)) (q (w 0x3264290401d8002 0x1d0c6e68b9100ae 0x8c2a384f906f6 0x246400b89ab003a) (w 0x232a00ec0010016 0x5c2a68019146e 0x245c000800b1232 0x32444654027803a)))) (q (q (q (w 0x151c1bd801900ae 0x7448b80270046 0x2c48c80171356 0x3b7404c401d8002) (w 0x7144d5837b06d2 0x74488854b002e 0x1f8448640238002 0x643b288cb0046)) (q (w 0x74488854b0286 0x2c00b839b1232 0x12a476340018002 0x32cc1f78f3b08a2) (w 0x5ac06b40178832 0x84a00cc9110a52 0x2ddc00ec001054a 0x8e0008b1f0e66))) (q (q (w 0x35c0008d9302b9 0x4ec6a1811d001e 0x152c2948001041e 0x9e00c81b902b2) (w 0x11a448b87d11681 0x83c09f82f90bca 0x47c05081b90a96 0xcc06380230662)) (q (w 0x4040008b1f001e 0x6401380e101ea 0x236a00cc52901ae 0x2b8400e8b97000e) (w 0x246400c876e800f 0x28a00cc9090016 0x24c051401d80fa 0x1a6413586408047)))))) (q (q (q (w 0xcc4415817b004a 0x23402f8b77128a 0x960008733104e 0x9448b836f0771) (w 0x640db86b301c2 0x324347806f0066 0x170c0058ef70002 0x153420d811f0a72)) (q (w 0x1814692866e804b 0x9e08980870786 0xa60058e691189 0x9c01480251229) (w 0x170c47c83f50032 0x3b1c25d806f007e 0x15c421187190e1a 0x1a3c22b84a90bea))) (w 0x47c29c800b00e6 0x96488854d0836 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,434216),(1,2089172),(2,6980034645),(3,1134992876527689781),(5,2089175),(8,257515709381282297887949234194),(9,2535558723118159757835332705755165),(10,1581108),(11,5152304035333489993619712894894213),(12,14429978677),(13,7933054824774252634165),(14,1040449724912574598),(15,38388006922701498959175721),(16,106114483101829),(17,70126220946839223790018694),(18,569521637339557593425591992373),(20,7932748539317191426128),(21,16980287575),(23,7933005261541938987153),(26,15435898921),(27,563003285573992477),(28,9335065933273747882199),(29,77077544427642687789269033),(30,170158299299396109553169408890705451253801),(31,15369674953),(32,309515538408402148892049055785),(33,436900845800923153),(34,4685936918815461417001),(35,563013731605815325),(36,574460400068223070638363279400),(37,1098981675520647220),(39,574473395282612384192801513524),(40,1031443076353794181),(41,14295007304),(42,1139541562978214089),(44,9298167925025503092800),(46,9298167936027263213632),(47,562979093499682836),(49,8052408797934819377209528872771625),(50,125352782102614),(51,123153691631645),(52,8560118007649551155240),(53,7084252355671836295232),(56,1099002018432221341),(58,110510717607976),(60,1013428127954116768),(61,4612122907727779668000),(63,972894631259349032),(64,9731907624),(66,13490004008),(69,123709488111773),(71,20771662175343271672196054804238532628),(78,563017030140862524),(80,123709488226439),(82,74357461274955829695029446),(83,20771276769945814154439625658484465687),(85,38388006895679900993626157),(86,4686036000755103023164),(87,27204041017111690512547879),(88,2576106207235092483328596299292701),(90,7859218300091178918024),(91,5172559200886179811323421951950993),(92,9408879935014238224577),(93,9445872500154771898583),(94,3800452665382795550758),(95,62569032400989367489888392),(96,8302034751047588880529),(97,4686036009553746206767),(100,38387748672796864155082793),(101,80273543839784),(103,16577650790),(104,311992023466418580665611681865),(106,2576175535504770949286672615178281),(107,1032278),(109,572025878931218477),(110,6510264385),(111,309515538408402148892384600105),(114,2535558722512368551839325109747720),(115,14228111444),(116,436884902009708561),(117,69827377815599),(118,1753212),(119,14942434710188626288669),(123,10000425012),(124,123709488275649),(126,9003024536647970824339),(127,117107988783156),(129,10537312308),(131,846777893941313576),(133,14295408692),(135,66498779175494311507755060),(137,954848892909838389),(139,990909029500354717),(144,1736830),(145,5213057168912366278167256118657157),(148,9408708775685859410080),(149,1040453574143418518),(153,4095636603756207259692),(154,77078245412926886963200178),(158,8302007711854417215540),(161,123709487546432),(162,77379997225455333127299232),(163,117112150016204),(165,117661972291681),(166,139103322087612),(167,604180029024783569124026228765),(170,2072790),(175,122607560253492),(178,1148544912062988454),(180,69827377766485),(182,66498963579883003948712076),(191,139103053717710),(192,15638011944),(198,53332488618047),(201,524340),(207,68723436593188),(210,35738288988177),(217,9445881489759491457181),(222,1139528367697559616),(236,968387732828618887),(237,14631444681),(238,1040432680737505320),(241,574473395282684441786839474205),(245,1139511872741154868),(251,8449410521610939695156),(259,9076838540037728886919),(260,95668719894569),(262,963886881375584320),(263,105565531840553),(273,91820295004200),(276,9335092958719869878472),(279,4280113054993776779309),(280,572025878461734959),(281,572025878663061551),(287,50033618231368),(297,8523620417),(298,38388006927186405009727526),(300,1148544912062472232),(305,1153049061915877565),(310,14363033704),(314,7969700587457328857233),(318,238715522013962260),(328,7084346956006177234985),(332,71939609662750368669941926),(334,88859885128365020432351272),(335,1144031959606591520),(342,17249050720),(346,534854476883351222128501760041),(348,11879702568),(352,15638241320),(354,15638257704),(357,128108608430120),(358,11879456808),(361,38388006927186405009727496),(364,68725987041312),(366,12550823988),(367,12013690932),(370,125904617898024),(374,32988905898004),(381,13422633001),(383,846777896022474804),(386,9002839868169239298100),(396,571992889958408224),(397,35667148993257142550298631),(401,1153061709118496958),(410,1819489987679600669),(412,77379554472072916932067488),(428,972891882211819560),(430,139103322169537),(432,139100906020916),(435,1035945575461928982),(441,9335083923479846879284),(442,139100905775156),(444,9445746393866841620625),(447,9445881507353623904449),(457,7969925795479599743112),(459,3726679198785985650717),(460,65289853135170858824146985),(466,69827377635407),(476,1139536613296578748),(481,9482599337519161180296),(484,42207532678108844313668475513769984137),(486,1153060609405583580),(490,4612154448320548937801),(492,563000536661114948),(495,1139536614907257008),(502,140202833731774),(506,1130522268155822230),(512,8265145769249046364316),(518,139103053660317),(520,68726725247036),(529,628947897159993720095716720790),(530,1040450275608510599),(544,138552692973661),(546,66498779337646440899985460),(549,463926291520200745),(557,562979093835259945),(563,76473339781261803480842292),(567,1062975419294580776),(568,4612235521360111845453),(569,563017031415865413),(575,1031448024156020882),(589,123709756710964),(591,139103322218702),(597,1153045214564884673),(609,563003284902903825),(620,38388006922695450907066412),(651,563003284634443793),(664,4021840609816753848364),(665,108313439240333),(668,999917878962077846),(684,123705862881296),(689,139103322169501),(701,29319882571365127322697757),(751,15101280465),(774,77681785940487371027021960),(778,3099179116718851145732),(797,123709689569425),(804,1153061708313116883),(808,287220224957064503152223617030),(810,123709353918621),(814,1753207),(819,4058752127208505663561),(823,1135023664799686749),(832,123709957939393),(847,127007486189734),(848,21103888027319925594447968272061415468),(849,302087596125729434168235507784),(857,968384431541878919),(874,633902075611568394063201288385),(877,562985690569449504),(888,959370087072415796),(890,12886466733),(891,9999908916),(905,35738154770449),(930,16980549684),(932,16443547700),(933,16443416628),(958,1044961022799355956),(972,121510330744989),(1002,972894630654926900),(1012,53332622811168),(1015,534854476883333206077973372969),(1016,562985690300915729),(1020,1139538264443338916),(1021,4280131070491999150116),(1022,9002997515050206601364),(1023,990910679572701236),(1033,1071983720276877513),(1043,69827377872990),(1044,216057927548972),(1045,69827377856604),(1046,217707194990636),(1047,4575283464424686755886),(1048,222105241501740),(1051,563017029805056045),(1058,68725181423645),(1062,8449622214436684669076),(1070,563017029335531597),(1077,68727664771132),(1079,572025877991931983),(1081,633901471001066607665733009607),(1082,3318097),(1088,563017030409134125),(1092,123315045737117300424278060),(1095,1013427027637182621),(1108,3837377668281373466665),(1110,127008694149255),(1124,9445872513900345131069),(1132,139654889046108),(1140,69825498578961),(1141,9445881507353825239200),(1145,1099005318040944749),(1148,139653010940109),(1151,9445602264933595324561),(1175,1026877344453140521),(1186,314474553005990655443782287404),(1201,463922444504809545),(1208,14363033696),(1209,936854835097075848),(1220,69827377856572),(1225,990910679573217332),(1232,119303454752840),(1236,8154023897611037483037),(1241,4612235521357964099629),(1248,14563311688),(1250,69827377872958),(1251,138548934582325),(1252,12415565864),(1253,8322211925),(1258,1153045214430568608),(1265,69827176415294),(1267,3320765255823988736044),(1271,77078282130749906077515828),(1273,120960709206068),(1276,37782510923160765480796201),(1281,125905154768936),(1284,1013427027905683508),(1293,8523368657784785150085),(1302,1842040971433844782),(1307,572025878662783005),(1310,702630267856863297),(1311,972894631259349149),(1320,77380661308242536762572960),(1322,139100905914420),(1326,1013428127953821748),(1327,117108525670452),(1333,240187571441019951737509085201),(1334,1040449725718405255),(1335,9445602264932790042685),(1338,972894631594852404),(1341,1022420481855488052),(1342,1022418281489924148),(1345,8117540287058696765492),(1349,77380550686333686760472748),(1356,7859141735599918260276),(1362,73751743860435316169031732),(1363,1013430876733325364),(1364,1139534415213010996),(1369,959367887646392372),(1373,1139536614906896436),(1375,7969961814928219332660),(1390,9002984003701568995476),(1391,69827377684545),(1405,4686036008453026578461),(1406,572025877857533981),(1426,69827377725500),(1427,121504558719036),(1428,69827377741886),(1449,9335151509363249086587),(1459,138548934615101),(1467,287220224957064504802296365062),(1480,14295408774),(1488,222657480679500),(1490,17046183999),(1499,454896551270432809),(1514,106113676836880),(1518,572010485097168925),(1530,69826908004411),(1531,53331616145440),(1547,3320778767723590647824),(1548,8523395679932775022793),(1558,563013731270271035),(1571,17247993920),(1591,68723839295520),(1598,69827377766462),(1602,12953460752),(1607,68725181653069),(1615,68725584339004),(1628,8523368657784785150088),(1629,604183655912936430039030988932),(1630,1153060608197230779),(1643,981902929958609095),(1646,574473094970082794893887996036),(1651,8523395679932774531204),(1652,9408974512256620175567),(1658,35667149065325183559393312),(1707,53332153073729),(1710,572025878461734974),(1711,9076770979996407218326),(1737,69823350775825),(1752,76473782561666368001384636),(1754,9076770979996205965462),(1766,139102651064477),(1772,4381525419301992269962623283429508),(1790,127008023060627),(1795,1049465172316979241),(1796,70126220906302428560302216),(1837,1139540462862344349),(1845,53332622778385),(1848,69824827367446),(1849,68723839320093),(1851,103912372183069),(1853,53332622876701),(1854,69825498677277),(1855,69825498619933),(1882,1153045214564909201),(1883,139101979811997),(1891,1144037465621504206),(1903,14429642884),(1915,2080887),(1936,8191327264454791561351),(1939,572004986935435337),(1949,120960574890117),(1951,572025878663061566),(1955,9076870068535266394247),(2005,66498188942734347585355909),(2085,139100905013276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x17c1c08a6f16ed 0x3b1c72d89171652 0x76436f86e10dba 0x41466e83fd08a2) (w 0x640db86b301c2 0x23e403980330012 0x106c08f85390b86 0x2c00087330a9a)) (q (w 0xf444974027804a 0xc62a6800115ba 0x1a6448b8c471191 0x7443fd8a370ca2) (w 0x439989131196 0xc407080190736 0xcc4888d5f0e1a 0x4064802507ea))) (q (q (w 0x14e42e1800b1dee 0xc62a6841b023e 0x108c30283cd0cdd 0xf0c0ce84bb0dba) (w 0x3764200845103b2 0xc466e83fd0226 0x244400c80c9004e 0x2400680011dee)) (q (w 0x14e447c85c300e6 0x2c2a6841b023e 0x245429480d7004a 0x245c82583b8801b) (w 0x641cd890d02d2 0x232a012c159007e 0xfc012890d1cfe 0x114403e8ede804b)))) (q (q (q (w 0x1c3420984cf1b6a 0x2e4408b8add0f32 0xe4a013c54d09f2 0x169c206805b19ae) (w 0x20bc75b8e5b043e 0x9c4868169122e 0x45fa854d0032 0x9e34c800b1dee)) (q (w 0x24343a18b9115b9 0x232c51b8397122e 0x3241e88475004e 0x17540e8844b0ff6) (w 0x3bdc2a680251226 0x35c00087330016 0x244400689150a52 0x76440983fc801b))) (q (q (w 0x339c21188f9096a 0x1534004811f14da 0x3eaa004c4190ebe 0x1a240528455081a) (w 0x232c82581b70202 0x17540b48e7b122e 0x641cd8911121a 0x3c00b84190ebe)) (q (w 0x34004801d1bfa 0x306200bc00b0a9a 0x76c01484ff0b86 0x255465c84bb09ce) (w 0x34004801d002e 0x232a006c00b0a9a 0x22c3eb89d51352 0x6400681c50e66))))) (q (q (q (q (w 0x341ae89170eca 0x3629480d70032 0x253a00bc001006a 0xfc445f806511d2) (w 0x286c22a84bb09ce 0x1064004800f003a 0x2c29480171bfa 0x3433d866b0a9a)) (q (w 0x22b401140098002 0x13942f481450daa 0x15340e286810fae 0x2c006866b0012) (w 0x38413e40098032 0x39f42ba857b0a42 0x13e46e687431196 0x3600589190002))) (q (q (w 0x3200bc0090035 0x2fd406480170a8e 0x245c48880450baa 0x3bdc00c839b0286) (w 0x242c00589190002 0x2362006c9150012 0xb4c07289450a62 0x2fd43c080190736)) (q (w 0x39ac413891501d6 0x1ccc77b85d508e2 0x246400687650002 0x6e004890b0016) (w 0x48c0108e071515 0x4e40a08edf00a2 0x22d4642801b00b6 0x39ac0db81050d6e)))) (q (q (q (w 0x28dc2ea88cb104e 0x1e04004890b0032 0x40058919001a 0x6c07c89108037) (w 0x22c465401b8032 0x243400b88451222 0x151c00d401d8032 0x4e2006c00d003a)) (q (w 0x1d7c6da812b0792 0x151c27c84251722 0x10940a788ca8037 0x151c27c8dcd0e86) (w 0x50c48b8911002e 0x246400680190736 0xcc447f40218016 0x244c0a081230fde))) (q (q (w 0x6c76f805100ee 0xe0445a8bd5020a 0x175473585471196 0x17e400b8a3718fa) (w 0x246400680010032 0x84004890b0016 0x8403c801c801b 0x344888019038a)) (q (w 0x26000800905f6 0x37c029400d81da 0x2448785050002 0xf6c18d8614802f) (w 0x22a4176870905ae 0x6600081d1176e 0x24241a189f9002d 0x340008009121e)))))) (q (q (q (q (q (w 0x246401d8914802f 0x1e0400080070026 0x232c4898009121e 0x14c01f874700e2) (w 0x154448483991226 0x410780171222 0x23ac1bf4007801a 0x20dc2bc80ae8027)) (q (w 0x7c06a80ab04aa 0x5e11987650002 0x21d41d281a70991 0x1e2c418818d053e) (w 0x10406d82b5033e 0x5c02989c103a2 0x8cc79f85cd08e2 0x141400087331222))) (q (q (w 0x1d943d48009121e 0x1c247934017801a 0x226c41686bf08b6 0x209c118801f00c6) (w 0x6e0008d5d071a 0x14c44789c70fdd 0x12ac2e1801b1216 0x197400b85510fae)) (q (w 0x1c00687810002 0xf200bc009121e 0xa14053870908b6 0x199c1b38963017a) (w 0x2444487800d0002 0x2405c891500a6 0x244c01f80171232 0x244448785cf000e)))) (q (q (q (w 0x2444b9401b8012 0x22d464280830252 0x17fc30184bb034e 0x271c3c581b70b9e) (w 0x270402082b50662 0x1e0428280011216 0x24644878007001a 0x6c0048911002e)) (q (w 0x24405f8798803b 0xcc41e58129016e 0x232c00c81050366 0x24643e6890f0a0a) (w 0x704642801d002e 0x67c072805b116a 0x1c1cd801b03a2 0x3400080090cba))) (q (q (w 0x342e78e6b00ce 0x740048911121e 0x7142a88012801b 0x5c48c87cd001a) (w 0x1e004826d000e 0x2942006c2531221 0x70c27480138f96 0x19fc02940178aa2)) (q (w 0x600080070cf6 0xc48c80090296 0x400489710002 0x272453e87f88003) (w 0x1e0008a030582 0x2f7407783350161 0x14c30484c10632 0x15d46e688cb035e))))) (q (q (q (q (w 0x245c4f9817f0922 0x2600589190002 0x1c004806b1251 0x373400a810b0c4a) (w 0x2c48b89f30aea 0x245c55489110002 0x32f2003c0ed0002 0xdf2004c00106c2)) (q (w 0x416082e50efa 0x6e00080148033 0x29f417f82dd0031 0x3fc18240199566) (w 0x6200ec00105be 0x1e0408580151392 0x660008a03000e 0x35c4c98b67164d))) (q (q (w 0x7e00087810326 0x40c9800d01ad 0x150c52e801e8043 0x243c27c80070042) (w 0x6a403d40218002 0x640c989110047 0x4003862500a6 0x10141038914804b)) (q (w 0x16c299843d021e 0xf44085813904ea 0x9e00087250e36 0x170c04a863b0c21) (w 0x9c08a852f02da 0x2a0c39484ed03ee 0x16b407e83f7154e 0x11a43a481b90caa)))) (q (q (q (w 0x126c2a8810b109a 0x4d448a40278002 0x24643b1843d080a 0x1f54592886b07a2) (w 0x3c2ba84fd05be 0x16c03680771506 0x2462014c001000e 0x1fc445a8e71002e)) (q (w 0x70c0148139022a 0x232c5b387f1116a 0x19fc0128551004e 0x189402981930216) (w 0x1d4c00c80070f02 0x20aa003c0010042 0x44e44019809e 0x12407b800e8043))) (q (q (w 0x29541b0802d0572 0x1fe42378a7b14fa 0x41608a030d4a 0x250c0f188dc804b) (w 0x17400c809c804f 0x1d942fc8007123a 0x40c940198002 0x28f2016c0dd0053)) (q (w 0x245c33780270b9a 0xb0401082e5004a 0xb400380031406 0x21bc35140278002) (w 0x13bc3b2867f047e 0x3b40aa826d0882 0x14a40038625121a 0x1c00180271232))))))) (q (q (q (q (q (q (w 0x280c00c4027805a 0x14a4106866b037a 0x24744e580031252 0x660008007002a) (w 0x20ac49283d111e5 0x1d2400c867507b2 0x13bc0018929041a 0x17e448e80591396)) (q (w 0x1c2948015037a 0x56013802d0002 0x6600089c90049 0x3da012c00114bd) (w 0x416f40278002 0xc60008744805b 0x1d22019c0010e95 0x416e40358002))) (q (q (w 0xf600083748077 0x1bda01fc0011325 0x453a40418002 0x1260008a54808b) (w 0x2a62026c00113dd 0x4552404f8002 0x14e000844480a3 0x2afa02bc0011575)) (q (w 0x452e40598002 0x17600086f080b7 0xdca02fc0010ffd 0x408540618002) (w 0x1960008a0880c7 0x126a033c0011551 0x4081406b8002 0x1be00081ea80db)))) (q (q (q (w 0x12a008c0010021 0x4172404b8002 0x1de000846680e7 0x4f203cc001020d) (w 0x4034407b8002 0x6000815e80d3 0xb401380610499 0x15423f80090526)) (q (w 0x327c350400987be 0xb64448a2d1312 0x1b1c3d6804916a5 0x1a9403b82290d6e) (w 0x4ca024c007006a 0x2ca44e28337068e 0x9dc1044055815a 0x1adc3308f4700aa))) (q (q (w 0x1d8c6d84055938a 0x170c2f289e308d2 0x2bf201ac49f006a 0x245c465806196ce) (w 0x1c486801900e6 0xbc6c988b48033 0x6423f811d004e 0x22013c0151222)) (q (w 0x2600a8911055a 0x2448b8b6715f5 0x243439880271196 0x13cc0084009800e) (w 0x21742398c8f011e 0x26cc35c802d0b1e 0x1d9439889c51652 0x15c48b80c3174a))))) (q (q (q (q (w 0x1ea477b862502b2 0x2434004890b0cfe 0x6400a8911000e 0xde401a8eb48023) (w 0xea445a83310386 0xab41c581a1034a 0x6400a89110a96 0x245a013c0111196)) (q (w 0x44465802700c2 0x245a008c007121a 0x1a0c1c580550092 0x4448a80cf0c42) (w 0x1ea477b80190012 0x5400389710052 0x932003c0070242 0x3448440098076))) (q (q (w 0x105c007400d8036 0xd6401f805f028e 0x462a9807f1e76 0x13a00ac87308d1) (w 0xb140ee80690012 0x663948cba8013 0x1c2013c0071225 0x243a016c0330042)) (q (w 0x7a017c91700ce 0x16c48784f90a86 0x7e006802f121e 0x6e401c800102f1) (w 0x16cc01e806f00da 0x3a000c54b0042 0x1e402584690142 0x2ec0108031029a)))) (q (q (q (w 0xce2007c54b0fa2 0x232a017c7d10176 0x34000800f1cee 0x70c0a6802e8003) (w 0x6841d488b50662 0x232c2a5838b034a 0x243c000800d0ac6 0x1640654001922e)) (q (w 0x1b40dc807b1e42 0x170c465854b0042 0x341c58e731652 0x342fc89710002) (w 0x82414c400f803e 0x279c48a8277083e 0x30b4234869b09b2 0x18442ba85a11056))) (q (q (w 0x1b427480c11e42 0x170c25085db116a 0x2ca42ac88cb0d6e 0xe2c0d28e73138a) (w 0x9c3b2872f1102 0x3c000800d0a96 0x7c00685f912e2 0x2b7c07640018052)) (q (w 0x601480010a52 0x42006c01506b1 0x139403180850c1a 0x1ac032800d0a9e) (w 0x1c2a7818109ca 0x8404280b4801b 0x5600080d6801f 0x6200fc9170056)))))) (q (q (q (q (q (w 0x1c010805d00f2 0x39c4e580d68033 0x14200fc001003e 0xd6422c8171082e) (w 0x1ff423484cf0022 0x154c51f800f010a 0x60401280330042 0x2fdc16c80d0801f)) (q (w 0x242c1ea80010352 0x18740388911001e 0x140738033003e 0x84013866d002a) (w 0x2e8414e400f8002 0x20c420283d51042 0x31bc485822f1052 0x6840068cf5075e))) (q (q (w 0x232c5b380471222 0x1e0430e8021001e 0x39c3a9801f0e6a 0x54013866d000a) (w 0x448c40058002 0x2e005890e801b 0x59434f879900a5 0x1d427e801d0446)) (q (w 0xc019800904b2 0x67401b400f8042 0x10bc4e080850282 0x4601085050082) (w 0x1ac23484e51c11 0x232c008891100ca 0x27041658085001e 0x1414002842f122a)))) (q (q (q (w 0xc00a802b122e 0x204004400f801a 0x842e78043116a 0x242c465802d1222) (w 0xc00a8005122a 0x1ba2004c00f001a 0x1a6416286c3059a 0x182420888b50976)) (q (w 0xd242c681af0a2e 0x177c13183228023 0x1ac00c87cb058a 0x13400889110aa2) (w 0x245448580210082 0x245c007800902b2 0x141cd80150056 0x3400180330a0a))) (q (q (w 0x39a002c01b1212 0xb6453540098002 0xcdc0d884c31aae 0x6c436d800501d2) (w 0x3e002800101ae 0x355c16c87e9182d 0x124400781a90b9e 0x232c3fe8a3f08d2)) (q (w 0x27043978041008e 0x244c01480d71216 0x2400f80331222 0x12e2007c0070002) (w 0x1ad422386eb0522 0x33a432486f5008a 0x1f2c00b83ed0d92 0x11a42f684e50036))))) (q (q (w 0x1c002806b00ca 0x17e44d0800b0056 0x24485800d001e 0xac0118916800f) (w 0x1c0028911002a 0x600080e70052 0x6e45b387131169 0x154400b85df0026)) (q (w 0x54002802b00d6 0xa4000800d0012 0xc00640018a0a 0x2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h60 h64 h76 h91 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3415,(R u1 Z3 1),(R u1 Z3 1)⟩,Z968,Z1770,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨(R u76 Z184 76),Z3747,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1140 21),(R u101 Z1934 101),(R Z2670 u56 56)⟩,⟨⟨(R u76 Z496 76),Z4042,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1336,(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨(R u15 Z727 15),Z1553,Z2339,Z3158⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1016,Z1809,(R u121 Z2516 121)⟩,⟨⟨Z345,Z3825,Z345,Z345⟩,Z1180,(R u37 Z1972 37),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4070,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,(R u21 Z1464 21),Z2166,(R u121 Z2940 121)⟩,⟨(R u15 Z780 15),Z1614,Z2359,Z3207⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3598,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1046 21),(R (R Z1844 u44 44) u164 164),Z2589⟩,⟨⟨Z401,Z3911,Z401,Z401⟩,Z1219,Z2022,(R (R Z2830 u53 53) u56 56)⟩,⟨⟨(R u76 Z617 76),Z4122,(R u76 Z617 76),(R u76 Z617 76)⟩,Z1512,Z2222,(R u121 Z2977 121)⟩,⟨(R u76 Z820 76),Z1650,Z2380,Z3262⟩⟩,⟨⟨⟨Z153,Z3649,Z153,Z153⟩,(R u85 Z1103 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2642⟩,⟨⟨Z459,(R (R Z4018 u27 27) u91 91),Z459,Z459⟩,(R u121 Z1280 121),Z2052,(R u120 Z2904 120)⟩,⟨⟨Z684,Z4167,Z684,Z684⟩,Z1533,(R u37 Z2287 37),(R (R Z3050 u91 91) u124 124)⟩,⟨Z922,(R Z1734 u33 33),(R u15 Z2401 15),Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3425,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z983 u81 81) u91 91),Z1775,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z272 u5 5),Z3769,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1145 21),(R u101 Z1939 101),(R u120 Z2679 120)⟩,⟨⟨(R u76 Z500 76),(R (R Z4050 u27 27) u91 91),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1340,Z2124,(R u57 Z2928 57)⟩,⟨(R u15 Z731 15),Z1562,Z2343,Z3175⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3517,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1021,(R Z1813 u97 97),Z2548⟩,⟨⟨Z354,Z3870,Z354,Z354⟩,Z1190,(R u101 Z1986 101),(R u120 Z2792 120)⟩,⟨⟨(R u76 Z600 76),Z4078,(R u76 Z600 76),(R u76 Z600 76)⟩,(R u85 Z1481 85),Z2170,(R u121 Z2944 121)⟩,⟨(R u15 Z787 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2366,Z3211⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3604,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),Z1849,Z2593⟩,⟨⟨Z405,Z3944,Z405,Z405⟩,(R u120 Z1224 120),(R Z2034 u56 56),(R u120 Z2840 120)⟩,⟨⟨(R u15 Z634 15),Z4126,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1516,Z2254,(R u121 Z2981 121)⟩,⟨Z883,Z1655,(R u15 Z2386 15),Z3294⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3665,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1107 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2646⟩,⟨⟨Z476,Z4024,Z476,Z476⟩,Z1296,(R u120 Z2057 120),(R u120 Z2908 120)⟩,⟨(R Z692 u142 142),Z1539,(R u101 Z2304 101),(R u57 Z3112 57)⟩,⟨Z926,Z1750,Z2413,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3471,(R u1 Z37 1),(R u1 Z37 1)⟩,Z990,(R Z1788 u33 33),Z2483⟩,⟨⟨Z287,Z3810,Z287,Z287⟩,(R u85 Z1158 85),Z1958,(R u120 Z2686 120)⟩,⟨⟨Z505,(R (R Z4056 u27 27) u91 91),Z505,Z505⟩,(R u76 Z1437 76),(R (R Z2140 u44 44) u170 170),(R u121 Z2932 121)⟩,⟨(R u15 Z736 15),(R Z1575 u27 27),Z2347,(R (R Z3181 u64 64) u190 190)⟩⟩,⟨⟨⟨Z87,Z3524,Z87,Z87⟩,Z1031,Z1819,(R Z2562 u178 178)⟩,⟨⟨Z370,Z3900,Z370,Z370⟩,Z1199,(R u101 Z1996 101),Z2796⟩,⟨⟨(R u76 Z607 76),Z4106,(R u76 Z607 76),(R u76 Z607 76)⟩,Z1500,(R (R Z2194 u44 44) u171 171),(R u60 (R u57 Z2949 57) 60)⟩,⟨Z797,Z1633,Z2370,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1077 21),Z1866,Z2610⟩,⟨⟨(R u1 Z414 1),Z3950,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1228 120),Z2044,Z2850⟩,⟨⟨Z654,Z4134,Z654,Z654⟩,Z1520,(R u76 Z2262 76),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z898,Z1712,Z2390,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3689,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1111 85),(R u37 Z1908 37),Z2651⟩,⟨⟨(R Z480 u12 12),Z4032,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R Z1311 u28 28) u154 154),(R u57 Z2070 57),(R u57 Z2915 57)⟩,⟨Z713,Z1543,(R u101 Z2317 101),(R Z3129 u53 53)⟩,⟨(R Z932 u81 81),Z1754,Z2425,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3493,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1011 u28 28) u148 148),Z1799,Z2487⟩,⟨⟨(R Z298 u69 69),Z3820,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1168 85),(R u37 Z1962 37),Z2753⟩,⟨⟨(R u15 Z530 15),(R (R Z4064 u27 27) u91 91),(R u15 Z530 15),(R u15 Z530 15)⟩,(R u21 Z1455 21),Z2156,(R u121 Z2936 121)⟩,⟨(R (R u15 Z746 15) u143 143),(R (R Z1605 u79 79) u91 91),Z2353,Z3193⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3551,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1039,Z1831,Z2580⟩,⟨⟨(R Z377 u136 136),Z3906,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u120 Z1215 120),Z2009,Z2823⟩,⟨⟨(R u76 Z613 76),Z4114,(R u76 Z613 76),(R u76 Z613 76)⟩,Z1506,Z2218,(R u57 Z2953 57)⟩,⟨(R u76 Z816 76),Z1643,Z2374,Z3258⟩⟩,⟨⟨⟨Z139,Z3641,Z139,Z139⟩,(R u21 Z1082 21),Z1870,(R Z2618 u179 179)⟩,⟨⟨(R u65 Z437 65),Z3954,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1254 57),Z2048,(R u120 Z2888 120)⟩,⟨⟨Z671,Z4146,Z671,Z671⟩,Z1527,Z2276,(R u57 Z3013 57)⟩,⟨(R Z906 u17 17),Z1727,(R u15 Z2395 15),Z3317⟩⟩,⟨⟨⟨Z179,Z3742,Z179,Z179⟩,(R u21 Z1130 21),(R u37 Z1913 37),(R u60 Z2661 60)⟩,⟨⟨(R u76 Z489 76),Z4038,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1319,(R u121 Z2093 121),(R u57 Z2919 57)⟩,⟨Z720,Z1547,Z2332,(R u121 Z3143 121)⟩,⟨Z943,(R Z1760 u97 97),Z2435,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3417,(R u1 Z5 1),(R u1 Z5 1)⟩,Z969,Z1771,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u76 Z185 76),Z3749,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u21 Z1141 21),(R u101 Z1936 101),(R u120 Z2674 120)⟩,⟨⟨(R u76 Z497 76),Z4043,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1337,(R u121 Z2109 121),(R u57 Z2925 57)⟩,⟨(R u15 Z728 15),(R u15 Z1556 15),Z2340,Z3166⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1018,Z1810,(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3854,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1182,(R u37 Z1974 37),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R u76 Z592 76),Z4071,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u21 Z1467 21),Z2167,(R u121 Z2941 121)⟩,⟨(R u15 Z781 15),Z1620,Z2361,Z3208⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3599,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1050 21),Z1845,Z2590⟩,⟨⟨Z402,Z3916,Z402,Z402⟩,(R u120 Z1221 120),Z2026,(R u120 Z2837 120)⟩,⟨⟨(R u15 Z619 15),Z4123,(R u15 Z619 15),(R u15 Z619 15)⟩,Z1513,Z2250,(R u121 Z2978 121)⟩,⟨(R u76 Z821 76),Z1651,Z2382,Z3263⟩⟩,⟨⟨⟨Z157,Z3651,Z157,Z157⟩,(R u85 Z1104 85),(R u101 Z1889 101),Z2643⟩,⟨⟨Z465,Z4019,Z465,Z465⟩,Z1288,(R u120 Z2053 120),(R u120 Z2905 120)⟩,⟨Z687,Z1536,(R u37 Z2290 37),Z3105⟩,⟨Z923,(R Z1735 u33 33),(R u15 Z2402 15),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3445,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z984 u81 81) u91 91),Z1782,Z2476⟩,⟨⟨Z284,Z3773,Z284,Z284⟩,(R Z1154 u151 151),(R u101 Z1940 101),(R u120 Z2680 120)⟩,⟨⟨(R u76 Z501 76),(R (R Z4053 u27 27) u91 91),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1431,Z2126,(R (R u57 Z2929 57) u185 185)⟩,⟨(R u15 Z733 15),(R u15 Z1563 15),Z2344,Z3178⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3519,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1026,(R Z1814 u97 97),Z2551⟩,⟨⟨Z359,Z3871,Z359,Z359⟩,Z1193,(R u101 Z1987 101),(R u120 Z2793 120)⟩,⟨⟨(R u76 Z601 76),Z4103,(R u76 Z601 76),(R u76 Z601 76)⟩,(R u85 Z1482 85),(R (R Z2191 u44 44) u171 171),(R u121 Z2945 121)⟩,⟨Z791,(R (R Z1630 u64 64) u160 160),Z2367,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3609,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),Z1855,Z2594⟩,⟨⟨Z406,(R (R Z3945 u27 27) u91 91),Z406,Z406⟩,Z1225,(R Z2035 u56 56),(R u120 Z2841 120)⟩,⟨⟨(R Z643 u5 5),Z4131,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1517,(R u76 Z2256 76),(R u121 Z2982 121)⟩,⟨Z894,Z1656,Z2387,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3666,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u85 Z1108 85),Z1905,Z2647⟩,⟨⟨Z477,Z4025,Z477,Z477⟩,Z1305,Z2059,(R u120 Z2909 120)⟩,⟨(R Z695 u142 142),Z1540,(R u101 Z2310 101),(R u57 Z3117 57)⟩,⟨Z927,Z1751,Z2414,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3475,(R u1 Z39 1),(R u1 Z39 1)⟩,Z992,Z1796,Z2484⟩,⟨⟨Z288,Z3811,Z288,Z288⟩,(R u85 Z1159 85),(R u37 Z1959 37),Z2689⟩,⟨⟨Z510,(R (R Z4057 u27 27) u91 91),Z510,Z510⟩,(R (R Z1442 u91 91) u124 124),(R (R Z2141 u44 44) u170 170),(R u121 Z2933 121)⟩,⟨(R u15 Z741 15),Z1583,Z2348,(R (R Z3182 u64 64) u190 190)⟩⟩,⟨⟨⟨Z88,Z3525,Z88,Z88⟩,Z1036,Z1821,(R Z2563 u178 178)⟩,⟨⟨Z373,Z3901,Z373,Z373⟩,(R Z1205 u56 56),(R u101 Z1997 101),Z2797⟩,⟨⟨(R u76 Z609 76),Z4107,(R u76 Z609 76),(R u76 Z609 76)⟩,Z1501,(R (R Z2195 u44 44) u171 171),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R Z803 u12 12),Z1635,Z2371,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1078 21),Z1867,Z2613⟩,⟨⟨(R u1 Z415 1),Z3951,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1229,(R u120 Z2045 120),Z2851⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4139,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,Z1521,(R u76 Z2264 76),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z899,Z1723,(R u15 Z2391 15),(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3690,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1112 85),(R u37 Z1910 37),(R u60 Z2655 60)⟩,⟨⟨(R Z481 u12 12),Z4033,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R Z1312 u28 28) u154 154),(R u57 Z2074 57),(R u57 Z2916 57)⟩,⟨Z714,Z1544,Z2325,(R u121 Z3132 121)⟩,⟨(R Z934 u81 81),Z1755,(R Z2430 u79 79),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3495,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1013 u28 28) u148 148),Z1800,Z2488⟩,⟨⟨(R u15 Z308 15),Z3821,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1169 85),(R u37 Z1969 37),Z2770⟩,⟨⟨(R (R Z536 u12 12) u27 27),Z4067,(R (R Z536 u12 12) u27 27),(R (R Z536 u12 12) u27 27)⟩,(R u21 Z1456 21),Z2161,(R u121 Z2937 121)⟩,⟨(R (R u15 Z748 15) u143 143),Z1606,Z2354,Z3204⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3557,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1040,(R (R Z1839 u44 44) u164 164),Z2583⟩,⟨⟨(R Z378 u136 136),Z3907,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1216,Z2011,Z2824⟩,⟨⟨(R u76 Z614 76),Z4115,(R u76 Z614 76),(R u76 Z614 76)⟩,Z1507,Z2219,(R u57 Z2954 57)⟩,⟨Z817,Z1645,Z2375,Z3259⟩⟩,⟨⟨⟨Z141,Z3642,Z141,Z141⟩,(R u21 Z1083 21),(R u37 Z1873 37),(R Z2619 u179 179)⟩,⟨⟨(R u65 Z443 65),Z3959,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1256 u17 17) u27 27),(R u120 Z2049 120),(R u120 Z2889 120)⟩,⟨⟨Z677,Z4147,Z677,Z677⟩,Z1529,(R u37 Z2278 37),(R u121 Z3036 121)⟩,⟨(R Z908 u17 17),Z1728,(R u15 Z2398 15),Z3318⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3743,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u21 Z1131 21),(R u37 Z1914 37),(R u60 Z2662 60)⟩,⟨⟨Z491,Z4039,Z491,Z491⟩,Z1331,(R u121 Z2096 121),(R u57 Z2921 57)⟩,⟨Z721,Z1548,Z2333,(R u121 Z3144 121)⟩,⟨Z946,(R Z1761 u97 97),Z2437,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3418,(R u1 Z9 1),(R u1 Z9 1)⟩,Z972,Z1773,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u76 Z187 76),Z3756,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u21 Z1142 21),(R u101 Z1937 101),Z2676⟩,⟨⟨(R u76 Z498 76),Z4048,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1338,Z2117,(R u57 Z2926 57)⟩,⟨(R u15 Z729 15),Z1557,Z2341,Z3167⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3505,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1019,Z1811,Z2541⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3866,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1187,(R Z1983 u167 167),(R u120 Z2790 120)⟩,⟨⟨(R u76 Z597 76),Z4072,(R u76 Z597 76),(R u76 Z597 76)⟩,(R Z1470 u157 157),Z2168,(R u121 Z2942 121)⟩,⟨(R u15 Z785 15),(R (R Z1627 u28 28) u160 160),Z2362,Z3209⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3601,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1846,Z2591⟩,⟨⟨Z403,Z3917,Z403,Z403⟩,Z1222,Z2029,(R u120 Z2838 120)⟩,⟨⟨(R u15 Z621 15),Z4124,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1514,Z2251,(R u121 Z2979 121)⟩,⟨(R u76 Z822 76),Z1653,Z2383,(R u120 Z3292 120)⟩⟩,⟨⟨⟨Z160,Z3661,Z160,Z160⟩,(R u85 Z1105 85),(R u101 Z1891 101),Z2644⟩,⟨⟨Z466,Z4022,Z466,Z466⟩,Z1293,(R u120 Z2054 120),(R u120 Z2906 120)⟩,⟨Z689,Z1537,(R u37 Z2296 37),(R u57 Z3106 57)⟩,⟨Z924,(R Z1737 u33 33),Z2409,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3447,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z988 u81 81) u91 91),Z1785,Z2477⟩,⟨⟨Z285,Z3774,Z285,Z285⟩,(R u85 Z1156 85),(R u101 Z1941 101),Z2683⟩,⟨⟨Z503,(R (R Z4054 u27 27) u91 91),Z503,Z503⟩,(R u76 Z1432 76),Z2135,(R u121 Z2930 121)⟩,⟨(R u15 Z734 15),(R u15 Z1569 15),Z2345,(R (R Z3179 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1027,(R Z1817 u97 97),Z2553⟩,⟨⟨Z363,Z3872,Z363,Z363⟩,Z1194,(R u101 Z1988 101),(R u120 Z2794 120)⟩,⟨⟨(R u76 Z602 76),Z4104,(R u76 Z602 76),(R u76 Z602 76)⟩,(R u85 Z1487 85),(R (R Z2192 u44 44) u171 171),(R u60 (R u57 Z2947 57) 60)⟩,⟨Z792,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2368,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3610,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1861,Z2600⟩,⟨⟨(R u1 Z408 1),Z3946,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1226 120),Z2042,(R u120 Z2842 120)⟩,⟨⟨Z650,Z4132,Z650,Z650⟩,Z1518,(R u76 Z2258 76),Z2999⟩,⟨Z896,Z1657,Z2388,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3668,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1109 85),(R u37 Z1906 37),(R u60 Z2649 60)⟩,⟨⟨Z478,Z4026,Z478,Z478⟩,(R (R Z1309 u28 28) u154 154),Z2064,(R u120 Z2910 120)⟩,⟨Z698,Z1541,(R u101 Z2311 101),(R u57 Z3118 57)⟩,⟨Z929,Z1752,Z2416,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3488,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1001,Z1797,Z2485⟩,⟨⟨(R Z296 u69 69),Z3816,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1166 85),(R u37 Z1960 37),(R u120 Z2692 120)⟩,⟨⟨Z512,(R (R Z4058 u27 27) u91 91),Z512,Z512⟩,(R u21 Z1449 21),(R (R Z2143 u44 44) u170 170),(R u121 Z2934 121)⟩,⟨(R u15 Z743 15),Z1588,Z2349,(R Z3183 u190 190)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1037,Z1822,(R Z2565 u178 178)⟩,⟨⟨(R Z375 u136 136),(R (R Z3902 u27 27) u91 91),(R Z375 u136 136),(R Z375 u136 136)⟩,(R Z1206 u56 56),(R u101 Z1998 101),(R Z2804 u117 117)⟩,⟨⟨(R u76 Z610 76),Z4112,(R u76 Z610 76),(R u76 Z610 76)⟩,Z1503,Z2214,(R u57 Z2951 57)⟩,⟨(R u76 Z814 76),Z1636,Z2372,Z3247⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),Z1868,(R Z2615 u179 179)⟩,⟨⟨(R u1 Z420 1),Z3952,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1242 57),Z2046,(R Z2858 u117 117)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4140,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1524,(R u76 Z2267 76),(R u57 Z3010 57)⟩,⟨Z901,Z1724,(R u15 Z2392 15),Z3306⟩⟩,⟨⟨⟨Z177,Z3694,Z177,Z177⟩,Z1128,(R u37 Z1911 37),(R u60 Z2656 60)⟩,⟨⟨(R u76 Z486 76),(R (R Z4034 u27 27) u91 91),(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1313 u154 154),(R u57 Z2076 57),(R u57 Z2917 57)⟩,⟨Z718,Z1545,Z2329,(R u121 Z3137 121)⟩,⟨Z936,Z1756,(R Z2432 u79 79),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3496,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1014 u28 28) u148 148),Z1801,(R u57 Z2490 57)⟩,⟨⟨(R u15 Z317 15),Z3823,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u85 Z1170 85),(R u37 Z1970 37),Z2771⟩,⟨⟨(R u76 Z542 76),Z4068,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u21 Z1458 21),Z2164,(R u121 Z2938 121)⟩,⟨Z777,Z1608,Z2356,Z3205⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3560,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1041,(R (R Z1842 u44 44) u164 164),Z2586⟩,⟨⟨(R Z379 u136 136),Z3909,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u120 Z1217 120),Z2016,(R (R Z2827 u53 53) u56 56)⟩,⟨⟨(R u76 Z615 76),Z4116,(R u76 Z615 76),(R u76 Z615 76)⟩,Z1510,Z2220,(R u57 Z2955 57)⟩,⟨Z818,Z1646,Z2377,Z3260⟩⟩,⟨⟨⟨Z147,Z3644,Z147,Z147⟩,(R u21 Z1085 21),(R u37 Z1875 37),Z2626⟩,⟨⟨(R u65 Z447 65),Z3960,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1268 121),Z2050,(R u120 Z2897 120)⟩,⟨⟨Z678,Z4152,Z678,Z678⟩,Z1530,(R u37 Z2284 37),(R u121 Z3037 121)⟩,⟨Z920,Z1729,Z2399,Z3319⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3745,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u21 Z1132 21),(R u101 Z1932 101),Z2663⟩,⟨⟨Z492,Z4040,Z492,Z492⟩,Z1332,(R u121 Z2100 121),(R u57 Z2922 57)⟩,⟨Z723,Z1550,Z2335,(R u121 Z3150 121)⟩,⟨(R (R Z957 u17 17) u27 27),(R Z1763 u97 97),Z2439,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3420,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z981,Z1774,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z190,Z3765,Z190,Z190⟩,(R u21 Z1144 21),(R u101 Z1938 101),Z2677⟩,⟨⟨(R u76 Z499 76),Z4049,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1339,Z2122,(R u57 Z2927 57)⟩,⟨(R u15 Z730 15),(R u15 Z1561 15),Z2342,Z3168⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1020,(R Z1812 u97 97),Z2547⟩,⟨⟨Z353,Z3868,Z353,Z353⟩,Z1188,(R u101 Z1985 101),(R u120 Z2791 120)⟩,⟨⟨(R u76 Z598 76),Z4077,(R u76 Z598 76),(R u76 Z598 76)⟩,(R u85 Z1475 85),Z2169,(R u121 Z2943 121)⟩,⟨(R u15 Z786 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2365,Z3210⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3602,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1060 85),Z1847,Z2592⟩,⟨⟨Z404,Z3943,Z404,Z404⟩,(R u120 Z1223 120),(R Z2032 u56 56),(R u120 Z2839 120)⟩,⟨⟨(R u15 Z622 15),Z4125,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1515,(R u76 Z2253 76),(R u121 Z2980 121)⟩,⟨(R Z827 u79 79),Z1654,Z2385,Z3293⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3663,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1106 85),(R u101 Z1895 101),Z2645⟩,⟨⟨Z469,Z4023,Z469,Z469⟩,Z1294,(R u120 Z2056 120),(R u120 Z2907 120)⟩,⟨Z690,Z1538,(R Z2299 u173 173),(R u57 Z3111 57)⟩,⟨Z925,Z1749,Z2411,Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3449,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z989,(R Z1787 u33 33),Z2482⟩,⟨⟨Z286,Z3795,Z286,Z286⟩,(R u85 Z1157 85),Z1957,(R u120 Z2685 120)⟩,⟨⟨Z504,(R (R Z4055 u27 27) u91 91),Z504,Z504⟩,(R u76 Z1434 76),(R (R Z2138 u44 44) u170 170),(R u121 Z2931 121)⟩,⟨(R u15 Z735 15),(R u15 Z1573 15),Z2346,(R (R Z3180 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3522,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1030,Z1818,Z2560⟩,⟨⟨Z364,Z3896,Z364,Z364⟩,Z1196,(R u101 Z1995 101),(R u120 Z2795 120)⟩,⟨⟨(R u76 Z604 76),Z4105,(R u76 Z604 76),(R u76 Z604 76)⟩,(R u85 Z1493 85),(R (R Z2193 u44 44) u171 171),(R u60 (R u57 Z2948 57) 60)⟩,⟨Z793,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2369,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,Z1865,Z2606⟩,⟨⟨(R u1 Z411 1),Z3949,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u120 Z1227 120),(R u120 Z2043 120),Z2849⟩,⟨⟨Z651,Z4133,Z651,Z651⟩,Z1519,Z2260,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z897,Z1658,(R u15 Z2389 15),Z3300⟩⟩,⟨⟨⟨Z174,Z3670,Z174,Z174⟩,(R u85 Z1110 85),(R u37 Z1907 37),Z2650⟩,⟨⟨Z479,Z4027,Z479,Z479⟩,(R (R Z1310 u28 28) u154 154),(R u57 Z2067 57),(R u120 Z2911 120)⟩,⟨Z700,Z1542,(R u101 Z2313 101),(R u57 Z3124 57)⟩,⟨(R Z930 u81 81),Z1753,Z2420,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3491,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1010 u28 28) u148 148),Z1798,Z2486⟩,⟨⟨(R Z297 u69 69),Z3817,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1167 85),(R u37 Z1961 37),(R Z2697 u124 124)⟩,⟨⟨(R u15 Z525 15),(R (R Z4063 u27 27) u91 91),(R u15 Z525 15),(R u15 Z525 15)⟩,(R u21 Z1452 21),Z2154,(R u121 Z2935 121)⟩,⟨(R (R u15 Z745 15) u143 143),(R (R Z1600 u79 79) u91 91),Z2351,(R (R Z3184 u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3547,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1038,Z1824,(R Z2567 u178 178)⟩,⟨⟨(R Z376 u136 136),Z3903,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1213,(R u101 Z1999 101),Z2806⟩,⟨⟨(R u76 Z612 76),Z4113,(R u76 Z612 76),(R u76 Z612 76)⟩,Z1504,Z2217,(R u57 Z2952 57)⟩,⟨(R u76 Z815 76),Z1638,Z2373,Z3257⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1081 21),Z1869,(R Z2616 u179 179)⟩,⟨⟨(R Z429 u137 137),Z3953,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 Z1245 57),(R u120 Z2047 120),(R u120 Z2886 120)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4141,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1525,(R Z2270 u124 124),(R u57 Z3011 57)⟩,⟨Z903,Z1726,Z2394,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3696,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1129,(R u37 Z1912 37),Z2657⟩,⟨⟨(R u76 Z488 76),Z4035,(R u76 Z488 76),(R u76 Z488 76)⟩,(R (R Z1314 u28 28) u154 154),(R u57 Z2080 57),(R u57 Z2918 57)⟩,⟨Z719,Z1546,Z2330,(R u121 Z3138 121)⟩,⟨Z942,Z1758,(R Z2434 u79 79),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3498,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1015 u28 28) u148 148),Z1808,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R Z323 u5 5),Z3824,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1171 85),(R u37 Z1971 37),(R (R Z2774 u53 53) u56 56)⟩,⟨⟨(R u76 Z547 76),Z4069,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u21 Z1462 21),Z2165,(R u121 Z2939 121)⟩,⟨(R u15 Z779 15),Z1609,Z2358,Z3206⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3561,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1044 21),(R (R Z1843 u44 44) u164 164),Z2588⟩,⟨⟨Z400,Z3910,Z400,Z400⟩,(R u120 Z1218 120),Z2020,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u76 Z616 76),Z4117,(R u76 Z616 76),(R u76 Z616 76)⟩,Z1511,Z2221,(R u57 Z2956 57)⟩,⟨Z819,Z1648,Z2379,Z3261⟩⟩,⟨⟨⟨Z151,Z3645,Z151,Z151⟩,(R Z1102 u150 150),(R u37 Z1879 37),Z2641⟩,⟨⟨Z455,Z4017,Z455,Z455⟩,(R u121 Z1271 121),(R u120 Z2051 120),(R u120 Z2902 120)⟩,⟨⟨Z683,Z4153,Z683,Z683⟩,Z1532,(R u37 Z2285 37),(R u121 Z3039 121)⟩,⟨Z921,Z1732,(R u15 Z2400 15),Z3321⟩⟩,⟨⟨⟨Z183,Z3746,Z183,Z183⟩,(R u21 Z1133 21),(R u101 Z1933 101),(R u60 Z2667 60)⟩,⟨⟨Z495,Z4041,Z495,Z495⟩,Z1335,(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨(R u15 Z725 15),Z1551,Z2336,(R Z3155 u117 117)⟩,⟨(R (R Z962 u17 17) u27 27),Z1765,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3412⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
