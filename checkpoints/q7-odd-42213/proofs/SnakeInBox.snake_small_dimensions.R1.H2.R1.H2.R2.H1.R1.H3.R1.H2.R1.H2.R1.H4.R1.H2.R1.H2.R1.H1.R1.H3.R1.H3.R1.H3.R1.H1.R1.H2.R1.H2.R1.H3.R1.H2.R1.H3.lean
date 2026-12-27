import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (lf 155653) (lf 4228358203) (lf 8855486620552901755048) (lf 3539313)) (node (lf 7674638256168252833928) (lf 581699) (lf 958515) (lf 1376419)) (node (lf 123705863954589) (lf 14966972615) (lf 141304358904033) (lf 139650191573046)) (node (lf 12684992677) (lf 141302345490593) (lf 3424567) (lf 139654083887216))) (node (node (lf 13221601413) (lf 68723570810925) (lf 139104396091621) (lf 3441021)) (node (lf 3691175943) (lf 47834057990151) (lf 8121147479) (lf 15436374118)) (node (lf 10773132750418740527108) (lf 123709085556937) (lf 3195139) (lf 1925187)) (node (lf 16040452239) (lf 128108474179749) (lf 3342661) (lf 16040452239))) (node (node (lf 13356032135) (lf 35738356244511) (lf 69826438291535) (lf 105562780467216)) (node (lf 17044376608787) (lf 1044949476249747592) (lf 8523833403) (lf 15436415078)) (node (lf 127004935774343) (lf 991319) (lf 3293463) (lf 876630)) (node (lf 3959857203) (lf 1071984270166769830) (lf 3178845) (lf 3959857203))) (node (node (lf 918828891648401540) (lf 140200686117051) (lf 13577312605488510992432) (lf 126454307012636)) (node (lf 1302559) (lf 14027432133) (lf 14093884496544902398014) (lf 131953475846196)) (node (lf 1417379) (lf 69825498701915) (lf 3162411) (lf 131956697071716)) (node (lf 11437512784544503578662) (lf 132506789404873) (lf 3359079) (lf 11437512784544503578662)))) (node (node (node (lf 1335431) (lf 12685107355) (lf 1007723) (lf 3252619)) (node (lf 1220629) (lf 13758963909) (lf 1007715) (lf 12215148598)) (node (lf 123708011454621) (lf 8781650092566125265038) (lf 141304224751841) (lf 123158187999296)) (node (lf 15906218125) (lf 1153045214564843680) (lf 3277117) (lf 15906218125))) (node (node (lf 1006706695) (lf 139101174472891) (lf 139104396091565) (lf 3359103)) (node (lf 47832446984211) (lf 127007486189767) (lf 8523800631) (lf 16644333688)) (node (lf 125905424130181) (lf 123709085556881) (lf 3318163) (lf 17046683715)) (node (lf 35737416605713) (lf 1062977070777794724) (lf 3162443) (lf 35737416605713))) (node (node (lf 1140924421) (lf 69823350956087) (lf 132507192058063) (lf 131951059927056)) (node (lf 10404369013426501148690) (lf 745551) (lf 14020088513050675216444) (lf 16644374648)) (node (lf 8486322024707295297670) (lf 6376104027) (lf 3522841) (lf 16912449622)) (node (lf 1482805) (lf 66527500755045) (lf 3342685) (lf 1482805))) (node (node (lf 87420906365063) (lf 140200551768223) (lf 141303419363565) (lf 139648446742556)) (node (lf 1318945) (lf 15906480269) (lf 140754603065566) (lf 105565330604086)) (node (lf 1925295) (lf 69825364451359) (lf 3309867) (lf 131956831289446)) (node (lf 104465886920854) (lf 128108608430249) (lf 3506535) (lf 104465886920854)))) (node (node (node (lf 2483101701) (lf 33539064504349) (lf 68727060930661) (lf 3449251)) (node (lf 10537312389) (lf 13490495621) (lf 8389599349) (lf 13422362659)) (node (lf 319523) (lf 62127843418129) (lf 141303956250849) (lf 15772155968)) (node (lf 4228243495) (lf 106993846205060452603936802) (lf 3375425) (lf 4228243495))) (node (node (lf 4764917767) (lf 139101174472861) (lf 9298240007368015970476) (lf 3473791)) (node (lf 10604437638) (lf 126457663250566) (lf 2039929) (lf 12080971828)) (node (lf 8412526037914533249156) (lf 1613973) (lf 3449251) (lf 126457259802696)) (node (lf 97318524493969) (lf 108203214782563847118798918) (lf 3293515) (lf 97318524493969))) (node (node (lf 110512261111943) (lf 34638576148511) (lf 131407143362735) (lf 11275567132)) (node (lf 85835946946058649289785356) (lf 15705161932) (lf 140754468831420) (lf 105565196386356)) (node (lf 11879653541) (lf 68725987057693) (lf 3490077) (lf 15033262176)) (node (lf 11363716799950764785684) (lf 66528037642341) (lf 3514795) (lf 11363716799950764785684))) (node (node (lf 927837191354310790) (lf 11806208975238779502624) (lf 141303419117745) (lf 105563719991326)) (node (lf 4362346527) (lf 7449747535) (lf 140203706269886) (lf 123157516910646)) (node (lf 1417261) (lf 69825364353055) (lf 3375413) (lf 16108052592)) (node (lf 16711688375) (lf 136904835899593) (lf 3211631) (lf 16711688375)))) (node (node (node (lf 10000343173) (lf 35738221977629) (lf 68727060930605) (lf 3219847)) (node (lf 3691175955) (lf 1630279) (lf 8389566517) (lf 15033172003)) (node (lf 1368227) (lf 132505178595529) (lf 9482770506747171700928) (lf 139650862661696)) (node (lf 12819243183) (lf 107598678076773038304280644) (lf 3522881) (lf 12819243183))) (node (node (lf 13355786375) (lf 7084401006900703232156) (lf 62129856897103) (lf 86871082516496)) (node (lf 270359) (lf 110514274869385) (lf 8523849851) (lf 13423149128)) (node (lf 56628540137479) (lf 5839052823) (lf 3227913) (lf 139651399532616)) (node (lf 132504104607917) (lf 130857454854342) (lf 3408215) (lf 132504104607917))) (node (node (lf 110512261177481) (lf 69823216672799) (lf 62129856946281) (lf 109961632350236)) (node (lf 720662262378037388) (lf 7315529805) (lf 2089087) (lf 123157382692916)) (node (lf 385069) (lf 12839492374438441861148) (lf 3178789) (lf 138553498501216)) (node (lf 12685058197) (lf 136904835916005) (lf 3391845) (lf 12685058197))) (node (node (lf 7674566190327676371080) (lf 1441187619047604256) (lf 9445818464106941382832) (lf 131951999451166)) (node (lf 53330676293661) (lf 14027448519) (lf 141304359002305) (lf 15772074038)) (node (lf 7315234853) (lf 140202833862815) (lf 3506485) (lf 17046683755)) (node (lf 16711590057) (lf 136905372803241) (lf 3408241) (lf 16711590057))))) (node (node (node (node (lf 9518817198302440767492) (lf 4094124083) (lf 893035) (lf 3359091)) (node (lf 1543675923) (lf 811075) (lf 1007735) (lf 12080021539)) (node (lf 123705863954577) (lf 16040714439) (lf 141304358904001) (lf 12885450816)) (node (lf 11611185293) (lf 140752589668560) (lf 3473719) (lf 138555109113976))) (node (node (lf 11074183301) (lf 68723570810909) (lf 132507057823949) (lf 3473789)) (node (lf 5838659591) (lf 56630687883271) (lf 8121147447) (lf 1925283)) (node (lf 10773348923200854310916) (lf 132505178579145) (lf 3227907) (lf 16107044931)) (node (lf 1450033) (lf 130307497435301) (lf 3211591) (lf 1450033))) (node (node (lf 7305658333200028598407) (lf 69823350956091) (lf 69826438291503) (lf 109960827043856)) (node (lf 10404224882845128286226) (lf 1044949476249731208) (lf 2072701) (lf 1376363)) (node (lf 127005875364007) (lf 794697) (lf 3375385) (lf 1925206)) (node (lf 3557187603) (lf 130857387475110) (lf 3195229) (lf 3557187603))) (node (node (lf 918828892453707908) (lf 140200686117039) (lf 13577312605488510795824) (lf 131951865233436)) (node (lf 52229017165847) (lf 15906513101) (lf 14093884496544365527102) (lf 136351522422836)) (node (lf 1925293) (lf 69825498701911) (lf 3195179) (lf 136354743648356)) (node (lf 11437512784544503578646) (lf 132506789404841) (lf 3408231) (lf 11437512784544503578646)))) (node (node (node (lf 10872733828) (lf 1548349) (lf 1941739) (lf 3375481)) (node (lf 3556941843) (lf 125907840344261) (lf 1007667) (lf 12885426211)) (node (lf 123708011454609) (lf 1712209) (lf 141304224751809) (lf 125357211287616)) (node (lf 3288719399) (lf 1153045214564843680) (lf 3211583) (lf 3288719399))) (node (node (lf 2617319431) (lf 139100906021045) (lf 139104127590605) (lf 3383707)) (node (lf 47832447049751) (lf 113812943986823) (lf 7986798679) (lf 16912449571)) (node (lf 125906229502117) (lf 132506252353737) (lf 3326211) (lf 13422477384)) (node (lf 62126769446957) (lf 127558718357668) (lf 3195211) (lf 62126769446957))) (node (node (lf 9740205138888510980100) (lf 35738356146207) (lf 140203907735759) (lf 136349106503696)) (node (lf 102815008792731) (lf 12175328519692063703106) (lf 14020088513050138345532) (lf 16912810108)) (node (lf 11342766245) (lf 12765696389844770185242) (lf 3244315) (lf 17046683734)) (node (lf 33538661834789) (lf 57731273498697) (lf 3211615) (lf 33538661834789))) (node (node (lf 113809185431687) (lf 7084410014100092207262) (lf 141303419363537) (lf 11275583518)) (node (lf 2214846493) (lf 1695823) (lf 140754603065534) (lf 12214362166)) (node (lf 1532067) (lf 69825364418639) (lf 3326251) (lf 136354877866086)) (node (lf 12282405033) (lf 136905372803301) (lf 3539303) (lf 12282405033)))) (node (node (node (lf 2483200005) (lf 68723570860085) (lf 62129722662989) (lf 3473785)) (node (lf 12147990677) (lf 125907571875973) (lf 8121131109) (lf 13423108168)) (node (lf 417827) (lf 62127843385361) (lf 141303956250817) (lf 131954281152576)) (node (lf 7449468967) (lf 1876069) (lf 3408193) (lf 7449468967))) (node (node (lf 4765048839) (lf 139100905971885) (lf 9298226494919463764140) (lf 3506559)) (node (lf 12215107735) (lf 1646665) (lf 1693419988264583272) (lf 12215189558)) (node (lf 8412526040113556504708) (lf 1605780) (lf 3514795) (lf 131954818023496)) (node (lf 132503030849705) (lf 108203214782563847118798886) (lf 3342667) (lf 132503030849705))) (node (node (lf 92918464454789) (lf 69823216705591) (lf 8855513644349823500462) (lf 98966515908636)) (node (lf 85837127663781805736280084) (lf 1679437) (lf 17181941948) (lf 12080144436)) (node (lf 11342749833) (lf 68725718491165) (lf 3359007) (lf 15772418144)) (node (lf 11363716796102272647188) (lf 62129454227529) (lf 3195235) (lf 11363716796102272647188))) (node (node (lf 1187857) (lf 1441187619047702576) (lf 9445818464107210014928) (lf 109961766567966)) (node (lf 4362346525) (lf 6375989319) (lf 141304359002361) (lf 125356540198966)) (node (lf 3288703013) (lf 105784551419033653416149022) (lf 3391797) (lf 16643981419)) (node (lf 16711606441) (lf 136904835899561) (lf 3285391) (lf 16711606441)))) (node (node (node (lf 11074084997) (lf 68723839311925) (lf 68726792429645) (lf 3375485)) (node (lf 5838659603) (lf 56630151028807) (lf 7852564533) (lf 15033720928)) (node (lf 1351717) (lf 114912858284177) (lf 9482770506746634698944) (lf 13422362691)) (node (lf 16040468655) (lf 107598678076773038304280612) (lf 3547567) (lf 16040468655))) (node (node (lf 11208351879) (lf 9298023808194401697964) (lf 62129856897071) (lf 11275468816)) (node (lf 270357) (lf 1044949476249747652) (lf 8389615707) (lf 1376342)) (node (lf 10846928735012479320070) (lf 12618104422856248573974) (lf 3293449) (lf 15033172054)) (node (lf 132504104607913) (lf 130857454854310) (lf 3424599) (lf 132504104607913))) (node (node (lf 42333143965709) (lf 69823216607263) (lf 62129856946225) (lf 10469687324)) (node (lf 846764701413228684) (lf 6241755205) (lf 69826438225983) (lf 125356405981236)) (node (lf 483373) (lf 12839492372788972978204) (lf 3227941) (lf 139653010145376)) (node (lf 103366241058964) (lf 128108608659657) (lf 3424613) (lf 103366241058964))) (node (node (lf 7674638247921714299016) (lf 1441187618913386528) (lf 9445818463007429755056) (lf 136350046027806)) (node (lf 4362346513) (lf 14966989007) (lf 141304358969585) (lf 131953610063926)) (node (lf 7315365933) (lf 139652943691934) (lf 3522869) (lf 17047576702)) (node (lf 16711688361) (lf 132506789159081) (lf 3441009) (lf 16711688361))))) (node (node (node (node (lf 1106053) (lf 8254906427) (lf 909419) (lf 3391859)) (node (lf 3422773267) (lf 1613893) (lf 974947) (lf 12080930868)) (node (lf 123708011454623) (lf 16040845519) (lf 141304358772929) (lf 109964048269376)) (node (lf 15906218149) (lf 123709957996704) (lf 3506487) (lf 139654620758136))) (node (node (lf 13221798021) (lf 68723570745373) (lf 132507057823917) (lf 3506557)) (node (lf 5838921751) (lf 98530627489893313900199942) (lf 8523800679) (lf 16107462768)) (node (lf 125905692598437) (lf 114912724066449) (lf 3252619) (lf 16643981379)) (node (lf 35737416622097) (lf 129757943210180) (lf 3227975) (lf 35737416622097))) (node (node (lf 1122313) (lf 35738356211759) (lf 110620845065368920025317422) (lf 9664380944)) (node (lf 10404369013426501156891) (lf 647245) (lf 14020088513050675347548) (lf 1925288)) (node (lf 127005875298439) (lf 991329) (lf 3408153) (lf 16107044950)) (node (lf 3959873587) (lf 1908841) (lf 3277149) (lf 3959873587))) (node (node (lf 1171471) (lf 140200551866551) (lf 13577312605488242360368) (lf 136349911810076)) (node (lf 86441664369572614550798358) (lf 15906480325) (lf 14093884494345342271550) (lf 138550545711156)) (node (lf 1433763) (lf 69825498701903) (lf 3244331) (lf 139653278580836)) (node (lf 11437512780695877238806) (lf 136904835915977) (lf 3424615) (lf 11437512780695877238806)))) (node (node (node (lf 1089541) (lf 35738222026805) (lf 1958123) (lf 3408249)) (node (lf 3557007381) (lf 112713432342661) (lf 811059) (lf 12886237248)) (node (lf 864779649745649808) (lf 62127843434513) (lf 141304224686305) (lf 126456722931776)) (node (lf 4228259887) (lf 140752589553824) (lf 3277119) (lf 4228259887))) (node (node (lf 4764803079) (lf 139100906021021) (lf 139104127590573) (lf 3408255)) (node (lf 84023517546408279781031942) (lf 127007083520135) (lf 7986798647) (lf 16912769148)) (node (lf 125906229436549) (lf 123709085524113) (lf 3350935) (lf 123158724870216)) (node (lf 62126769446929) (lf 1892455) (lf 3244363) (lf 62126769446929))) (node (node (lf 92918464454791) (lf 69823350956079) (lf 140203773452495) (lf 138548129792016)) (node (lf 1286173) (lf 1695949) (lf 14020088509751603462204) (lf 17047027838)) (node (lf 11879653543) (lf 68725718605853) (lf 3293467) (lf 125359358771296)) (node (lf 11363464594523139899412) (lf 66528037642343) (lf 3244383) (lf 11363464594523139899412))) (node (node (lf 96217938927759) (lf 1581121) (lf 141303419363505) (lf 98966650126366)) (node (lf 35736342749213) (lf 5436465223) (lf 140754602934462) (lf 109963377180726)) (node (lf 1925307) (lf 52232641437727) (lf 3178801) (lf 138553901154406)) (node (lf 16711606453) (lf 132506789388489) (lf 3211625) (lf 16711606453)))) (node (node (node (lf 4630683653) (lf 68723570860061) (lf 62129722662957) (lf 3539321)) (node (lf 12147925125) (lf 15369609413) (lf 8121131061) (lf 704547)) (node (lf 811043) (lf 101553310987325458780586000) (lf 141303956119745) (lf 136352327729216)) (node (lf 7449600047) (lf 59930430972003) (lf 3440961) (lf 7449600047))) (node (node (lf 9597689991) (lf 139100905971869) (lf 1957999) (lf 3539327)) (node (lf 2214780949) (lf 44535120453701) (lf 17249018089) (lf 12886278208)) (node (lf 1368103) (lf 6376054855) (lf 3547567) (lf 136352864600136)) (node (lf 97318390276241) (lf 108203214755541699262988326) (lf 3211601) (lf 97318390276241))) (node (node (lf 110510650499205) (lf 69823216705567) (lf 9372026984762365821102) (lf 100066027552796)) (node (lf 85837127663781805736230924) (lf 5436448837) (lf 16980476092) (lf 109963242962996)) (node (lf 15637749925) (lf 12839492374438441861196) (lf 3490079) (lf 131956428636256)) (node (lf 93091568025196665124454420) (lf 66528037642313) (lf 3342691) (lf 93091568025196665124454420))) (node (node (lf 26939175854089) (lf 1441187619047702560) (lf 9445818464107210014896) (lf 10603905054)) (node (lf 6509830173) (lf 7449862223) (lf 141304359002353) (lf 126456051843126)) (node (lf 4094042157) (lf 140202833862863) (lf 3424565) (lf 16644923512)) (node (lf 12953493673) (lf 128108474212521) (lf 3342703) (lf 12953493673)))) (node (node (node (lf 13221568645) (lf 68723839311917) (lf 68726792429613) (lf 3391869)) (node (lf 3691241495) (lf 56630687899719) (lf 8523817079) (lf 15301640227)) (node (lf 55528894341157) (lf 132506252353743) (lf 3162371) (lf 704579)) (node (lf 16040452263) (lf 107598678058756990325784612) (lf 3178821) (lf 16040452263))) (node (node (lf 13355835527) (lf 1564735) (lf 69826572574799) (lf 98965710602256)) (node (lf 1261025489326342152) (lf 936859236700815496) (lf 8389615675) (lf 15033761888)) (node (lf 10847144907794593103878) (lf 794711) (lf 3293455) (lf 15301640278)) (node (lf 132503030800529) (lf 1071984270166769830) (lf 3490135) (lf 132503030800529))) (node (node (lf 86321394720901) (lf 96111964126363120197550110) (lf 62129722695729) (lf 123155772080156)) (node (lf 846763051944411276) (lf 7315497029) (lf 14093884496544902529118) (lf 12080472116)) (node (lf 10994736881380318609442) (lf 12839492374438441746460) (lf 3211559) (lf 126459138850916)) (node (lf 1499191) (lf 128108608659625) (lf 3457381) (lf 1499191))) (node (node (lf 7674638256168252850316) (lf 12953559201) (lf 974965) (lf 139648580960286)) (node (lf 6510092321) (lf 16040730831) (lf 141304358969569) (lf 136351656640566)) (node (lf 12685025453) (lf 1843297) (lf 3359031) (lf 136355548954736)) (node (lf 105565331554472) (lf 136904835670185) (lf 3457393) (lf 105565331554472))))) (node (node (node (node (lf 1335429) (lf 12819341499) (lf 876643) (lf 3539315)) (node (lf 10109040946669330530323) (lf 11953832472922519257092) (lf 974899) (lf 12214255651)) (node (lf 123705863938193) (lf 16040714383) (lf 141304224751857) (lf 12885606464)) (node (lf 15906349229) (lf 140752589668512) (lf 3522871) (lf 139654889193596))) (node (node (lf 1105927) (lf 95509714816837451367415836) (lf 139104396091597) (lf 3539325)) (node (lf 47830836371475) (lf 98531217785703672605851654) (lf 8523800663) (lf 16643981347)) (node (lf 125906229469349) (lf 132506252353741) (lf 3293443) (lf 16912449603)) (node (lf 62126769446959) (lf 129757943210148) (lf 3293511) (lf 62126769446959))) (node (node (lf 1140924423) (lf 35738356211743) (lf 140203907735783) (lf 123154966773776)) (node (lf 10404369013426366930962) (lf 745549) (lf 14020088513050675347516) (lf 16107503728)) (node (lf 6715398561535624495238) (lf 991305) (lf 3490073) (lf 16643981398)) (node (lf 3691405331) (lf 62129454243941) (lf 3293533) (lf 3691405331))) (node (node (lf 9961593105863934074886) (lf 140200551833775) (lf 13577312604388730732592) (lf 138548935098396)) (node (lf 86441664369572614550765582) (lf 13758931085) (lf 141304358756543) (lf 139650057355316)) (node (lf 1532079) (lf 69825364451415) (lf 3260715) (lf 15772467302)) (node (lf 11437512784544503480342) (lf 136904835915945) (lf 3457383) (lf 11437512784544503480342)))) (node (node (node (lf 872488965) (lf 68723839311931) (lf 1941613) (lf 3424633)) (node (lf 3556941829) (lf 15369576645) (lf 13651140118578578866226) (lf 1335363)) (node (lf 303139) (lf 62128917192781) (lf 141304224555201) (lf 12885778496)) (node (lf 7449485359) (lf 6913040483) (lf 3309887) (lf 7449485359))) (node (node (lf 2617434119) (lf 139101174472877) (lf 8855504637150434525356) (lf 3441023)) (node (lf 100615985488007) (lf 113263121064070) (lf 7986667575) (lf 17046986878)) (node (lf 6641602578041397330052) (lf 132505178546321) (lf 3416479) (lf 125357748158536)) (node (lf 11216124826914795126800) (lf 57731273252903) (lf 3260747) (lf 11216124826914795126800))) (node (node (lf 110510650499207) (lf 69823350956063) (lf 140203773452463) (lf 139647641436176)) (node (lf 51131384602653) (lf 1925327) (lf 17181941996) (lf 100067638165556)) (node (lf 11342766217) (lf 68725987057741) (lf 3440925) (lf 126458870415456)) (node (lf 11363716799950764785700) (lf 62129454243913) (lf 3318163) (lf 11363716799950764785700))) (node (node (lf 113810124972175) (lf 35738356260913) (lf 141303419347153) (lf 100066161770526)) (node (lf 2214846481) (lf 6376005711) (lf 1153061708313116862) (lf 12214517814)) (node (lf 1053944579064430754) (lf 69825364418591) (lf 3211569) (lf 139653412798566)) (node (lf 12953510057) (lf 132506789388457) (lf 3309933) (lf 12953510057)))) (node (node (node (lf 4630814725) (lf 35738221977645) (lf 68727060930637) (lf 3187075)) (node (lf 98966516703364) (lf 15369543813) (lf 8389566565) (lf 1335382)) (node (lf 1351843) (lf 123709085573321) (lf 141303419248833) (lf 138551351017536)) (node (lf 11879702695) (lf 59930430971941) (lf 3506497) (lf 11879702695))) (node (node (lf 11208302727) (lf 139100905906333) (lf 69826572574823) (lf 85771570872336)) (node (lf 188437) (lf 114912455614661) (lf 17181909224) (lf 1376323)) (node (lf 56628540203047) (lf 6376054807) (lf 3383707) (lf 138551887888456)) (node (lf 132503030833321) (lf 128108608413863) (lf 3359063) (lf 132503030833321))) (node (node (lf 110512261111941) (lf 69823216672815) (lf 1974385) (lf 105563585773596)) (node (lf 103914654638229) (lf 6241787981) (lf 140754468831420) (lf 12080300084)) (node (lf 8560081976655523119240) (lf 12839366271999406604316) (lf 3522847) (lf 136354475212896)) (node (lf 11363716799950764670996) (lf 13282160193960349040712) (lf 3375461) (lf 11363716799950764670996))) (node (node (lf 6493974569610265067656) (lf 11806208975238779502624) (lf 8892402629997261095088) (lf 123155906297886)) (node (lf 35736342732817) (lf 7449731087) (lf 141304359002337) (lf 12214689846)) (node (lf 7315267629) (lf 123710025097375) (lf 3473717) (lf 16913358972)) (node (lf 16711688373) (lf 136905372803273) (lf 3375473) (lf 16711688373)))) (node (node (node (lf 11074117765) (lf 68723839311901) (lf 110016382146554406048989228) (lf 3416479)) (node (lf 5838725143) (lf 56630687948871) (lf 8121147495) (lf 15435874339)) (node (lf 55528894275589) (lf 123709085573265) (lf 3187075) (lf 15033172035)) (node (lf 16040583343) (lf 130307766132933) (lf 3293509) (lf 16040583343))) (node (node (lf 13355901063) (lf 35738356244535) (lf 69826572574767) (lf 100065222246416)) (node (lf 1269787) (lf 1044945627757707400) (lf 8523833435) (lf 15302197348)) (node (lf 127005875314855) (lf 712777) (lf 3490067) (lf 15435874390)) (node (lf 3691421747) (lf 127558852591782) (lf 3359067) (lf 3691421747))) (node (node (lf 112710479126669) (lf 96114251522628260181950494) (lf 13577312605488510992464) (lf 125354795368476)) (node (lf 846764701413179532) (lf 7315628109) (lf 14093884496544902529086) (lf 15772057652)) (node (lf 1433773) (lf 1826911) (lf 3227943) (lf 15772450916)) (node (lf 11437260579116744491030) (lf 136905372803303) (lf 3539301) (lf 11437260579116744491030))) (node (node (lf 7674638256168252850312) (lf 565315) (lf 1007733) (lf 1376291)) (node (lf 88521357631633) (lf 14027448463) (lf 141304358969537) (lf 138550679928886)) (node (lf 15906250925) (lf 141302345490641) (lf 3408183) (lf 138554572243056)) (node (lf 136352328237236) (lf 9150666052579048063144) (lf 3482023) (lf 136352328237236))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e26076824704e9 0x9643c5c4b909c1 0x98c0b7478d8952 0x14141c6426184c2) (w 0x176630f85d884c7 0xb9c030478f8bf2 0x1e4631585b680c3 0x18723c9c62b0af9)) (q (w 0x156409147958c3e 0x48e001851d0a3e 0x78a3cbc43709bd 0x161427087998916) (w 0x16f429885330c5e 0xddc16845bb8b76 0x1e760df81e28f37 0x18ac314479f8156))) (q (q (w 0x13843d1c61b0f43 0x12e4253836f0992 0x1e9e3ca85f88f4b 0x1c223d4c08d03a1) (w 0x1c5a3d5c50b0a12 0x1eae3d587590a2a 0x182a3d6c38f0761 0x134a3d7c6290c56)) (q (w 0x41438a47b189f2 0x153a3d9c7570cf6 0x164a2a7c5750c22 0x18642d547b58c3e) (w 0x1ee619583828f6f 0x14de29b8603091d 0x180e27b823309a5 0x15d23ddc4f3096d)))) (q (q (q (w 0x1e4c2b847bd8c22 0x1f0622384ea8f7f 0x7523e1c3f50749 0x15ca0eac0d50a9e) (w 0x12e426e454f8f6a 0x1f1e25c84de8f8b 0x16423e4c24909c1 0x13dc26947cb8c56)) (q (w 0x1f3e315861a8f9b 0xcca3e8c7930b21 0xcac1c647d38512 0x1f5e0df81d28fab) (w 0x7360eb84810399 0x15020ebc62b0bed 0x1f4413c45298a52 0x14ce29985508a83))) (q (q (w 0x16c22a8c61f0bf1 0x57416585690b9e 0x574296856a8fb3 0x15cc30f860c8ad7) (w 0x1f7611a84d28fb7 0xb023efc4a70f09 0x15ca3f0c2bf05c2 0x1aa400547e38c3e)) (q (w 0x996132816e8fcb 0x9e43f3c7cb0c51 0xe061c084d28fd3 0x16543f5c6110c1d) (w 0x9e43f6c4b30b2b 0x1fc631585e08fdf 0x18a22b4c56902b9 0x18a626f81d783ae))))) (q (q (q (q (w 0x11ca3f9c51708f1 0xaa439547f585ca 0x1fe63e882748fef 0x7443dec7bd0c41) (w 0x2341a882230992 0x184431047fb8932 0x1ffe3de84c88ffb 0x200637681f30d71)) (q (w 0xaba401c0950015 0x104426648058082 0x13ec3a4874506a2 0x9d4124874b09e6) (w 0x14bc29885930c42 0x6fc0e885730aea 0x4fc0fd86ef0e0e 0x1c1a298c6bb0936))) (q (q (w 0x88c10c87490a16 0x201e01183328aeb 0xeac0a58185025e 0x14c439e828f074a) (w 0x46436b808d0aea 0xb4207ac0f5096e 0x46407a88030fa6 0x24419940f58e86)) (q (w 0x14c6168800b0512 0x20143a180f50cb6 0x10408c83430fee 0x153c0e840f5876e) (w 0x20163c9861a8aeb 0x782404c24903c1 0x202e25482490ff2 0x9d43dac7b50c39)))) (q (q (q (w 0x203e14783aa901b 0x3d2408c5350c4d 0x1edc2f840f5867a 0x204426345f18596) (w 0x18442c048118b0e 0x182429145818c5e 0x10c2409c0030aca 0x20561d283ab030a)) (q (w 0x8ce115823302dd 0x131a40bc1bf039d 0x12241cd48198c3a 0x207621583a49037) (w 0x12a440fc1bf03c1 0x8b411b816e9043 0x8de296852a845b 0x2082295c5d10b79))) (q (q (w 0x12e4264452d8492 0x20860fd86ba8b7b 0x208e37984110df5 0x744412c54f04e9) (w 0x11e40bf8472904f 0x1e7e257879e9053 0x11ce23988290865 0x5360cb814d028d)) (q (w 0x9ec0cbc7b5098d 0x131a414c21b0932 0x14bc40c482b8832 0x20b622d84c69033) (w 0xa2a4c5350a91 0x1cca291c5250a46 0x1312292c72f0822 0x68c13c482f85ba)))))) (q (q (q (q (q (w 0x161e29a85869063 0x5722bdc5350af5 0x7ec35848139026 0x15962b2815c9067) (w 0xe6241ac48d03c1 0x16b416548378912 0x1ed63da84cc8b5b 0x18022fec5ff0bf9)) (q (w 0x14d62cc84670a6a 0x12a412485411011 0x10b621683a68a83 0x2026254809d03cd) (w 0xa41cc48b09c1 0x202228ec51f0a3a 0x4640a6451f84b2 0x79c24381de829b))) (q (q (w 0x79e04f866e83bf 0xeaa2dbc7cb0b6d 0x14c415747cb852e 0x1322404c0410232) (w 0x187441dc1d10916 0x1942297c52f0ae6 0xa5c19945738ff6 0x18942bc883a8ff7)) (q (w 0x20940e746258932 0x20ee20884c4904b 0x20f620c8221098d 0x172e16587b70b95) (w 0x742104c2090475 0xedc25b423b8f7e 0x2342988668876f 0x15f4315857103a2)))) (q (q (q (w 0x1d2c25780a503ca 0x10408c81350552 0x1c6410d84990ef6 0x1d6c28487870a2a) (w 0x1c040df83b701ea 0x1d2a298c6cd027e 0x14c42bec739067e 0x1ede17283a68a63)) (q (w 0xa14199483f8756 0x1b9c0fc86cc9083 0x6c16145318a62 0x234404865c8037) (w 0x9ea404c0f50ea6 0x792421c21f01e6 0x86c0df88090476 0x13cc3ac81350932))) (q (q (w 0x4fc37884ff0e12 0x14c427e80f50d7a 0x7e436c4809876e 0x1bc425780a51012) (w 0x13f407a86bd027e 0x202615483b70a62 0x1cec404833f0e59 0x3d41db853109fa)) (q (w 0x14c60fc86bc876f 0x1382242c4850731 0x1182404c36f049e 0x1b403f46298c52) (w 0x211621b84dc80db 0x18ba423c1d708c9 0xf641df48498c22 0x21363fe85da9097))))) (q (q (q (q (w 0xde4276484f898e 0x131c3e785e090a3 0x125c1c784110766 0x1f3e18184548bc3) (w 0x214e22084430fb1 0x179423086110bf5 0x10dc2f045fb8766 0x1e3c23045e18972)) (q (w 0x215e24483b090ab 0x176a42cc3210719 0x21242f245db8c22 0x1b7c3cd866c9093) (w 0x179e2ff85e68f37 0x177242dc411098d 0x1ff430745dd8bfe 0xefa307c4c90bff))) (q (q (w 0xb8c1c647fd8072 0x217e174806290bb 0x1e9211bc2370005 0x99c13247a5849e) (w 0x9dc3f384e484cb 0xe3c1d94277886e 0x218e15682c090c3 0x154630e855108c1)) (q (w 0xed22ccc59b0b31 0x1876255829d071e 0x219619583e10581 0x1792433c33f0e69) (w 0x8a40b745e58c22 0x166c2ab4229845e 0x166e25087de8aaf 0x2022308c2ad10c9)))) (q (q (q (w 0x87c32a47df8972 0x8f427648098dfe 0x1fa2434c48b03c6 0x1e2a3f4c7df049e) (w 0x84030486b86de 0x114e206845280c3 0x5220a3c119028d 0x103422a41498232)) (q (w 0x10be205842e88ab 0x10ca218c40b0861 0x45c09744338816 0x4c608b8130825f) (w 0x1f3a099c1170265 0x100c20f47cf881a 0x4ee088813a883f 0xa9209ec1110279))) (q (q (w 0xa0415342a58502 0x4860878120854f 0x1112143c27f050d 0x101c1c84445880a) (w 0x101e24a87d68723 0x1e5a30ec3cb0c39 0x127427047d7894a 0x1f2625487c890db)) (q (w 0x21aa3efc4a70fbd 0x12a42dd486b894e 0x17861e385e08b77 0x1fa213bc4a504ed) (w 0x101442947e9894e 0x21a6241886890a7 0xa091c10f0245 0x148400145278a4e))))))) (q (q (q (q (q (q (w 0x21e29f80868007 0x572290c56102b9 0x159c0ae453f8ac6 0x15862d482ca82bb) (w 0xb2a2b1c5ab0595 0x16c416545678b5e 0xb2e2d982ca8b53 0xe421a5c5bf0695)) (q (w 0x174c1c845ab8baa 0x16be302848e8723 0x154a247c607091d 0x18ac1a545538c56) (w 0x16be30f85ae8697 0x15522a3c5d10a8d 0x174404345558ba2 0x148630b8520810f))) (q (q (w 0x170a2b0c6170ac1 0x186400145b18c32 0x14fe30c853e8007 0xe422b1c6190ac5) (w 0x182429c43918c32 0x156e304855a8a73 0x16922afc6090abd 0x17cc0ae45a58c12)) (q (w 0x159e2f9856682bb 0x14f229dc5cf0a75 0x173c2a6453d8b9e 0x167e2e7859e8a9b) (w 0x171a2d3c5cf0b4d 0x173c29345b38b9e 0x16a62e785a88a4f 0x16aa2dfc6a305a1)))) (q (q (q (w 0x4541c845ab822a 0x170e340800a8723 0x2a2e3c6930015 0x1abc00545cf8d1a) (w 0x174e352800a8ba3 0x2a2eac6970015 0x1a8400545f38d12 0x181e34d800a8c0b)) (q (w 0x1782304c6850015 0x1fb413d45e1894a 0x186612787ee8c2f 0x187e19982910015) (w 0x18ae10c821b0ccd 0x199e0e181c11025 0x216a342c77505a1 0x4fc1df4689892e))) (q (q (w 0x1a861ba82d08d1b 0x10bc351c18709a5 0x133c19982e50fdb 0x12cc3ed81d09027) (w 0x165413a47db837e 0x216e10c86168b2b 0x93c2cac5950965 0x93c123870090df)) (q (w 0x1fbe0d687ee90e3 0x21ce10d821f0ca5 0xe0a3f6c7ed099d 0x1bb243ac375063a) (w 0x1e7a43bc673048e 0xeea3cfc1bf0476 0x10d426f4879827e 0x16762ce828690f7))))) (q (q (q (q (w 0x1e541cd84890989 0x10ba43ec4970bb2 0x264291487f830a 0x220e209845e9103) (w 0x221604c81c703c5 0x89e113815d0b11 0xb42031c2e700c5 0x15404042e78ef6)) (q (w 0x10dc1d8458980ba 0x1a72444c38f110f 0x45608781150736 0x78a050c0a11101) (w 0x155c0724881813a 0x10441cc488b8c6a 0x223e25c8688911b 0x854448c4bd0991))) (q (q (w 0x6340c784de842b 0x6340c784e49127 0xa1c11b85a0912b 0xed200ac27f002a) (w 0x62c43040318062 0xbc0184897831e 0xb5616a82868063 0xe6244cc44708f1)) (q (w 0x101426e489b871e 0x1304436489d8812 0x31c072486d8486 0x10740ba84c6818f) (w 0x227e121827481cb 0x9d2450c837098d 0x392451c20f0482 0x2182072c41d1036)))) (q (q (q (w 0x1c4416848a5893e 0x22a626084de914f 0x107a455c09d03c9 0x111220fc5a90bde) (w 0x83c44f45ef8bea 0x227e0a183ba8beb 0x97a456c74305a1 0x120c271425f8b1a)) (q (w 0x9e43f384e389ca 0x163642484e289cb 0x1e840f1848b0f91 0x98427548af8f26) (w 0x13820dcc5030372 0x21341cc48b18f42 0x203640685bc909b 0x161c2f548b38492))) (q (q (w 0x9d245bc1e1116b 0xd842d64197832e 0x1fdc1e0436186ca 0x12a426f43c18892) (w 0x22e63d0878a8fef 0xb4245dc5470179 0x1e4c0f148bd8ee2 0x12a445748bf8b22)) (q (w 0x230614682c2915f 0x1ed413d48c3864a 0xb023dac21d0832 0x92445748c5809e) (w 0xee40ce8146915f 0x15446148c7877e 0x13c19782c09187 0xa3419282bc9193)))))) (q (q (q (q (q (w 0x112c239405580aa 0x232e21384ce8897 0xb0227dc4fb096d 0x27433a48cd8532) (w 0x234617e8454919f 0x78a469c89704f1 0xa9246ac09d048e 0x91c07348d78066)) (q (w 0x4dc0f048d9813a 0x7920f0c4ad048a 0x149c05088db8272 0xec246ec5690aca) (w 0x9ea178c2f105da 0x5e409041a98352 0x27412381de91bf 0x237625688dc91c3))) (q (q (w 0xede1dc83b70775 0x86c26348e389b2 0xddc18b838a91cb 0x23a622984ea91cf) (w 0x18a2475c3010561 0x133a314c4110972 0x108426748ed8a1a 0x6e622381b891df)) (q (w 0x13323fec0370ff9 0x126c10d8411109a 0x13e627c84ea909b 0xec2478c0390b85) (w 0x138a14dc4390536 0x3d41dd48f3886e 0xf641d240f58772 0x23de253878a91eb)))) (q (q (q (w 0x212a47cc33d0d75 0xf6407a48fb828a 0x2116252884491fb 0x22361c784971119) (w 0x21140ebc1d708bd 0xd0c35c48ff886e 0x240e19f86b89203 0x1aea482c32b08f5)) (q (w 0x212426f49078682 0x242e19f86ba9213 0x24361c783c70735 0x243e36981f90d6d) (w 0x137a488c33d0e3d 0x18b430d8273105a 0x86c2d785370b26 0x92425c8283037e))) (q (q (w 0x2441488332905b 0x245615483b89227 0xdd42774917889a 0x246630684b289df) (w 0x134a48dc185025d 0xd0438e491d8462 0x248614783a8923f 0x742491c3f709f5)) (q (w 0x220229bc5370ae2 0x13cc2764881837e 0x249e1f284b6924b 0x4d408d81a302ad) (w 0x24ae1fe86b69253 0x1f22496c8bf04e9 0xf7c25b47c98972 0x24c61ec84b6925f))))) (q (q (q (q (w 0x12da499c2591101 0x24ac38d493589fa 0x40c1c5471b867e 0x24de172842e9257) (w 0x117a49cc101070d 0x20b23c7c3990f1e 0xe7c25b482d8932 0xb421cfc4cf0666)) (q (w 0xe9249dc321062e 0x12640e8493d851e 0x2240e8493f837e 0x250e10c81d09283) (w 0x76a4a2c3190585 0x3cc13a494782aa 0x252e0df81d09293 0x9d24a6c3210709))) (q (q (w 0x2546123894f81e2 0x10c24a9c28f0665 0xddc1c249558312 0x2566124827292af) (w 0x133a4adc7e303a1 0x12a4416495d85c6 0x1c9c3918703105b 0x142428885150e52)) (q (w 0x1c6c25b470389fa 0x247c39287030e3a 0x17c06d46eb8dd6 0x1c0e10e882a81b7) (w 0x243a38dc1010709 0x1bae48f87250dd6 0x1c9e0df824903c5 0x1192415c3791255)))) (q (q (q (w 0x2442487c1ad0626 0x86c0e746eb8dd6 0x1bae375871c9223 0xb02495c05f0101) (w 0x8f40f4495f8552 0xeac48d83a492c3 0x258e19582c29237 0x108621084f5099d)) (q (w 0x221a4b2c4f7099d 0x4ba140c2830502 0x86c13a48878306 0xb3418e844a92cf) (w 0xe4158444b8a02 0x25a615d82c30606 0x25ae12982570fb1 0x4ea4b6c025025d))) (q (q (w 0x25be1d883b50326 0x78a14dc3cf0535 0x13524b8c48108fa 0x13dc4284973845a) (w 0x25de13284ea92eb 0x133c0c3820702dd 0x199c0e8497989a6 0x68418384528ccf)) (q (w 0x25f60fc867e92f7 0x126408781131221 0x1a6619e86989223 0x25fe10f80ed0b29) (w 0x7924c0c3410d4d 0x16341d94983814a 0x26162c084de8b1b 0x25f634a897d1301)))))))) (q (q (q (q (q (q (q (w 0x261e1dd8303055d 0x24464be89110d05 0x1a2c33f81fb1301 0xefa345c7e31222) (w 0x12da488c141055a 0x7cc33f498989fe 0x262e1a086a78d4e 0x4444c589830d0d)) (q (w 0x1a2e345857f0226 0xe924c1c2e30585 0x111c471498b85c6 0x263628484b691c7) (w 0x21024c7c68b0d56 0x263c34c49918112 0x82c20784d48d33 0x17640e78115131f))) (q (q (w 0x18742f585e30af6 0x1a4434e869f0936 0x4441fe83f307ce 0x25f4341810f0226) (w 0x1a641e2868b0d56 0x6c4036410f8cfe 0x44617d838c80db 0x2602089c2d706b5)) (q (w 0x1a9c343410f821e 0x43e08784af0942 0x1a5208ac3df11c5 0xf34259410f821e) (w 0x1876424884485f7 0xe422d5c2830b55 0xba44aa42838506 0x19fe27a87c08723)))) (q (q (q (w 0x2292341c50110e9 0x129414046878792 0x1a2e1e388888503 0x112a348c0f111b1) (w 0x128c3ed42cf859e 0x1a5624a885a8897 0x186234cc49d10dd 0x125c4504619893a)) (q (w 0x3960b980e48d3b 0x1a2a34fc1ab0f69 0x13cc269468b894a 0x112e24a844a8d4f) (w 0x192a072c49701c9 0x1f92355c6c900b2 0x1f6e36487b580a2 0x74a2c6c4a50b19))) (q (q (w 0x13dc274485b823e 0x21d6196838c90df 0x1daa41ac8350765 0xec2444c4a10956) (w 0x66c468429d853a 0x2286015813a8337 0x145c19581090719 0x128425186ee914b)) (q (w 0x1bf4257874691b3 0x206c34448e391b2 0x44608883869037 0x25560c5819308c9) (w 0x9ca0d4c0fb0351 0x12a40df88bf917e 0x1ebc259497d8492 0x211e42384e28f5f))))) (q (q (q (q (w 0x260612c80ab03bd 0x264e25f836709b9 0x43c1b3836b0fb1 0x214e0878852932b) (w 0xa28ec10f0a39 0x43c11b4003821e 0x148e0878522846f 0x15a2293c10f0a4d)) (q (w 0x43c2b54569821e 0x159608785648ad7 0x14fa290c10f0a41 0x43c0ae453f821e) (w 0x1f6608787d882bb 0x52113c10f044d 0x43c0504015821e 0x237608788dc8143))) (q (q (w 0x199a4b5c10f12d5 0x93c4a7410f821e 0x20e624388388ccf 0x44c2b3c5670b89) (w 0x1cac407873c8227 0x253e0f986ee8b8b 0x7cc37a49978d76 0x18d42cc82749333)) (q (w 0x10dc1e3858c9337 0x157c09d458d871e 0x1d4c168499d8aca 0x268624683b2933f) (w 0x110c12b8985103d 0x61c06f4985826e 0x17041ab49a38312 0x4c09145c18ac2)))) (q (q (q (w 0x117a091c1cf03a2 0x1e8421e84dd05de 0x137630985fd0c16 0x59e0af81670471) (w 0x1e22222c18f0889 0x91c0f189a58fa2 0xccc00c82bc934f 0x2940f149a98522)) (q (w 0x26b60df84af1357 0x26be1dd80410771 0x18a23cbc4b90f2d 0xda44294629886e) (w 0x12ca4d8c4df0f16 0x1f62307c4b90c1e 0x25b41d249b38832 0x102c0b1896d874e))) (q (q (w 0x26d6078861882c7 0x1d0a43cc40d10f1 0x26e63a989b7867a 0x18a24ddc54f04e5) (w 0x3f413c4629878e 0x26fe24984b2937b 0x156e090855b0ac9 0xe9a4e0c43b0fb1)) (q (w 0x7cc36249c38816 0x271e0fd86c4938b 0x13a23fcc7f91359 0x131a4e4c40d06f2) (w 0xcf43a949cb8972 0x1b124e6c4b70a12 0x27343a149cf83f2 0x78c0418122939b)))))) (q (q (q (q (q (w 0x1a2409c81bf03a2 0x126410d852d0e06 0x18d42bd85870972 0x9243cb862d0f2a) (w 0x1be409a852c8107 0x21e620688790776 0x26e625b84fd1371 0x274625480830ecd)) (q (w 0x7cc2c386f910f2 0x86c34486c50c4e 0x1c4439089cf0dbe 0x26e43bd84b9138e) (w 0x14443b889cd0eee 0x21e625b89b70ea6 0x52c37c83bb13a1 0x273c36f816303e6))) (q (q (w 0x1dc443c875f1386 0x1dec4db87530a22 0x1c444e687771372 0x1c8420684b7138e) (w 0x1dc41fc86c482c7 0x9bc3eb475f82c6 0x17dc318868908c2 0x178c3f885e70f2a)) (q (w 0x17de25c84370822 0x9aa3b8c4fd1391 0x26dc3a98771138a 0x1dec275816d02d2) (w 0x271c2068163096a 0x12d420584ce82d3 0x1294041416d82c6 0x1d9c37c86df0107)))) (q (q (q (w 0x1c841f381f303f2 0x1c443af816902c6 0x1b140b68777138e 0x5a604588dc82c7) (w 0x5b61ce88df0731 0xe121ccc2431151 0xd24262440b865a 0x84c263440d8976)) (q (w 0xd043ba46c5897a 0x1f620b1c74302c6 0x12e442246df82ea 0x12743d7878a8df3) (w 0x14e42b247118922 0x3f44b347218096 0x1d4e29f855c8e87 0x105c26282d708bd))) (q (q (w 0x184c2fe860d0f2a 0x1d4e3a9813c898b 0x1d7e12682430ad1 0xeca3b3c0910ff5) (w 0x6541d947718912 0xbbc23247758322 0x3ec3f742ef85ea 0x1dee081838c8eef)) (q (w 0x131a3f7c41d098d 0x4740e647fb897a 0x8743f74879842e 0x237e0a286068fdf) (w 0xefa3fdc20f0ff5 0x10fc2714967828a 0x130410084e0936f 0x7e00f88869373))))) (q (q (q (q (w 0x21a054c0a9010d 0x21ba043c0c1014e 0x58c13040a7889e 0x5be0b1816e8183) (w 0x2052116c1630459 0x58c239426182c6 0x9960b1826488e7 0x8ca114c1630451)) (q (w 0x58c168423382c6 0x1a860b186a085a3 0x25e20dcc1630371 0x58c4bb481582c6) (w 0x24ee0b1893a910f 0x15a20b1c16312e5 0xc842174973848a 0x180c1c184cf0656))) (q (q (w 0xc5c173460389ee 0x16415e49778642 0x49421283a692f3 0x86c26643ef87de) (w 0x270e24581ce884b 0x9ca4e2c3dd0755 0x271e0e7812302e6 0x272610682170ad1)) (q (w 0x18da4e6c21f0ca1 0xe3c1ce463781f6 0x6cc0db816e873b 0x4040848670836f) (w 0x27461c7896e939f 0xac4180830309d1 0xcac1fd847893a7 0x85c08e81ce93ab)))) (q (q (q (w 0x27660d3827293af 0x275209ec1910279 0x6460dd83fb12d2 0x4ca4edc43f09bd) (w 0x55c2c480810306 0x137c222827293bb 0x16419689dc888b 0x277e449827293bb)) (q (w 0xefa4f0c43f08c1 0x1f3c1dd4987930e 0x99e133881493c7 0xa36190828d0579) (w 0x1a22216c1250859 0xca434247a78f4e 0xddc34249e5863e 0x27a628688ee93cf))) (q (q (w 0x20ea42bc43710ad 0x1040a44837906e 0x27ae2cc86008293 0x50426f84350775) (w 0x1d6c38486070492 0x27be45a886093db 0x10ee21d81370765 0x26524d9c4171365)) (q (w 0x64c26f49f1883a 0x21be226886e93e7 0x277a4fac3750d09 0x69c4f049df849a) (w 0xb0c17c82b093c3 0xc8434249f7857e 0x15ec4e349f9862e 0x9344ce49c78b32))))))) (q (q (q (q (q (q (w 0xf9c1fe873093f7 0x2426484886093fb 0x1bd24e3c9c70c69 0x24e24ffc4ab095e) (w 0x694272493986f2 0x25ce11f8972834b 0x23ca116c22d0f99 0x6b413b4a01849e)) (q (w 0x9340d5899c84ef 0x12341d84a038486 0x13ac18284ec940b 0x28261f884b6940f) (w 0xef214ec4ab0539 0x10a41324a0b8892 0x4b41d544298cfe 0x113c27c4a0d8526))) (q (q (w 0xa4c09489c489f3 0x27164f183be8527 0x13e2507c2a90779 0x306114822f0182) (w 0xaf2011c0230261 0xaa45054229808a 0x13e6145881c845f 0x20e240ec4491229)) (q (w 0x202c13a89158fce 0x3cc32e4a0b8492 0x113e22788869423 0x2176267885d0fd9) (w 0x23ca42ac8551219 0xb8c3f648878b02 0x2856083807e9427 0x8e2474ca0711d1)))) (q (q (q (w 0x284c2674a07840e 0x285e0d389c89427 0x209a4e0c4391381 0x26ec0e84915922a) (w 0x18a4ddc1bf0492 0xf8411740638042 0x264e2538992845f 0x252a393c4a90e4d)) (q (w 0xf8440e494b892a 0x216e24d885a903b 0x17da314c4a50c51 0x12943cb45f7878e) (w 0x20f624c883c8f2f 0x275a054c1c70151 0x126447241c78936 0x109624c842491cb))) (q (q (w 0x10ea41dc4971075 0x12a44c2443b895a 0x26ce20189b2930b 0x21524e0c4051381) (w 0x41c4ee4855878e 0x2776284892693af 0x29e27680a71029 0x280250cc31f05a1)) (q (w 0x5ec2304a1b86de 0x245648a827482f7 0x179439383390d15 0xce631a862f0b0e) (w 0xcdc1d888b50e4d 0xf1c19c88f3066a 0xce6124838f086e 0x287628489270d71))))) (q (q (q (q (w 0x9aa114c2990451 0x9ae0b388e9040e 0xe2250fc38f0ed5 0x24ba1c4c10113ce) (w 0x161c3934a218a0e 0x255e18b89569447 0x134a512c2490d65 0x12dc39a42338466)) (q (w 0x73408f810e944f 0x2452514c49b10f2 0x27743a64a2b8ebe 0x26343aa4a2d8ec6) (w 0x14245134a2f8efa 0x287435e4a278e5a 0xcf450ec33f0d92 0x28ce18f83849463))) (q (q (w 0x1f2a060c0c10f61 0xe1a14bc297100e 0x1ecc33d885913ce 0x1ec638a87570a1e) (w 0x1dea351c6a3099d 0x285c13c477b865a 0x28c250bc75f04ea 0x24406f4a318682)) (q (w 0x57412f4a3580ba 0x6660cc816e82bb 0x28c419e81f30ead 0x97c19e86f084bf) (w 0x15c4fc82c284bf 0xcdc05e49f98522 0x1f94156868c866f 0x1cd41f481f313f2)))) (q (q (q (w 0x2632346c1f3067e 0x97c34686fd07ce 0xcf43ab425f9462 0x28c60d5875e8d1b) (w 0x113a094c1290f95 0x8b627b822d0d46 0x113e13a8a3104f5 0x29a213c42711d9)) (q (w 0x2722053c4f706f2 0x56650b844f02b2 0x245212fc34104bd 0x7040e848ed849e) (w 0x28c619682c2942f 0x247404b4a37851e 0x2476147850f0666 0x58c06580db085d))) (q (q (w 0x32e0da81b102de 0x6c406589e31095 0x55c0de83e702ae 0x46c51a86070282) (w 0x1a6c0e881d30416 0x5cc13d40cb87ce 0x138206dc217039a 0x7fa0b1c5870c6a)) (q (w 0x1fe20b7c25f03ba 0x27b20d8c24701e2 0x11fc24d8a2d0526 0x191c32e80590196) (w 0x6fc07480fb01e6 0x12dc3d585090f76 0x27b20dac4c307ce 0x3fc0658a3508fe)))))) (q (q (q (q (q (w 0x1140d6865d0c8e 0x2f413c820b0432 0x6fc25781b50ff2 0x1f8c1248a21145e) (w 0x16442c285470afe 0x1c9c2c386350f26 0x1eac3dd85090eb6 0x29426183e7096e)) (q (w 0x1d429e80668197 0x138c44a802905ee 0x39c05e827902b2 0x32c33b80f106de) (w 0x151c2aa85910c6a 0x9242c287930b0e 0x1eac3ad87510e4e 0x12dc5138a2f0a12))) (q (q (w 0x5bc1f38a210f76 0xd0405284af0986 0xa619f833d04be 0x1e7c033c20b09a5) (w 0x247412c87630936 0x3044fc87b10f0a 0x1d5c39a850f07d2 0xa413681fb0d52)) (q (w 0xd0412f833d067e 0x1d619e86d88053 0xa437183e7131a 0x7740fe40298682) (w 0x1b22065c02904be 0x6d601480e78682 0xa41a0837d1439 0x97e493872c8053)))) (q (q (q (w 0x142c014833d067e 0x195a014c0cb036a 0xd0443340cb939e 0xbde14a82d0836b) (w 0x134a217c3410dc5 0x199434682310a1e 0xa4046816f0682 0x24c4409416f885e)) (q (w 0x16fc00542318a12 0xaa415682910512 0xf94217c2c10586 0x1ff408c800a8a7b) (w 0xccc00e82b9077e 0xefa00ec3e50a7a 0xccc15b829111be 0x97c39684b5003a))) (q (q (w 0xcfc19e82310de2 0xa40b780891442 0xefc0a086068a7b 0x740fe8291056e) (w 0x1cb425a850b0666 0xcfc19e823104be 0x22429e81dd1442 0x204a014c16f0052)) (q (w 0x2940f3416f92a6 0x8c60d6863a83cf 0xb4203cc06900f1 0x15ac2f7425f85fa) (w 0x14f621582d0896b 0x12da134c2691029 0xc9c168455587ee 0x16fe13e838d0222))))) (q (q (q (q (w 0x98a2f7c08d1295 0x4141bd426384fa 0xc5c1c146778706 0x1e7e19083828d53) (w 0x134a11dc23b1359 0x9f41c645bf8b7e 0x9f62df84d31426 0x21ba267c53d099d)) (q (w 0x6ac4b9453d86ea 0xd6a2dfc27b04ea 0xa7c3d6435b8ace 0x10dc4c944398872) (w 0x1ec618d895e8f57 0x2672433c1cb1219 0xfd4407486f834e 0xb8c17083a4912b))) (q (q (w 0x2476052872691bf 0x257e27b826912e9 0xaea4bac48d0ee9 0x23ca01cc2c30072) (w 0x1fc43d0868b066a 0xc6419182d093c7 0x27e6083840a93db 0xb0a391c2810e45)) (q (w 0xfa44884a1d82a6 0x21fe43f81da944f 0x15b2516c8590fd9 0x1b32517c1af0a42) (w 0x86c0cb4a25944a 0x17fe2ff84b2946b 0x28e636e88e50e1d 0x28d6078824f1469)))) (q (q (q (w 0x239251dc3e50771 0x14443bf4a3d881e 0x116c4724a3f8eb2 0x15ec3d0862709be) (w 0x6fc0e889bb0ae2 0x290625484b90932 0x28ca521c28f11e9 0x4dc4844a3386ee)) (q (w 0x51a484c4a904ae 0x51e1dd83b90082 0x118a499c4a91265 0x86434c446393d6) (w 0x29161a0870693d7 0x18e607d80f10c71 0x18e433880ef0c81 0x18e60f786ba81df))) (q (q (w 0xd040f881ef0d91 0xd1c39546418d76 0x7be0f78640948f 0x1332320c25b13b5) (w 0x138a265c4cb08fe 0x17ba1b2c365087a 0x1f444b844cd8446 0x17be124880d04ea)) (q (w 0xee23e8c973117d 0x7ec2e148bf87b2 0x176c24284b292e3 0x2462242c4930fd6) (w 0x1a7426385d90906 0x121624286210926 0x1642187c30f1105 0xf641d547eb9162))))))))) (q (q (q (q (q (q (q (q (w 0x122c51e83a89107 0x86c0e681d10236 0x8ee0df823a8753 0x24ba458c3410dad) (w 0xf9c2e149198a22 0x292610d8272947b 0x12e424e87af09bd 0x244c347af8922)) (q (w 0xb7c2e049878232 0x172e2e583729497 0x203a526c2f30fb1 0x20fa527c11707da) (w 0x7e42e1483f822e 0x22a22e1c009000e 0xcf42ea4a5184a6 0x2956004800714a7))) (q (q (w 0x235e1d988d70761 0xd3c2b585a1050d 0xfc408b880e8b43 0x240038970822f) (w 0x295e49a87ce92e3 0x29661ec884b0776 0x115c1dd8a57077d 0x295434d81650232)) (q (w 0x4660048007147a 0x10dc25c87a708c1 0x17ca0b2c411078e 0x1814347808303e6) (w 0x25c42e786810232 0x1a5a08cc009000e 0xff42e385cf867e 0x46435784fd096e)))) (q (q (q (w 0x1c3408a550d36 0x1ab42e186090012 0x28b208cc009000e 0x134c0ec823901ae) (w 0x173c34981171026 0x25c40b5816108ae 0x295434d81190a12 0x4661a087e4822f)) (q (w 0x45e0048007022e 0x58614284110909 0x5ae0d680fb04f5 0x1c00481170ba9) (w 0xf3421b87ae822f 0x170e1fe87ba8473 0x171e0df821b1259 0x11522e7c32d12f1))) (q (q (w 0x11561df83b9033a 0x231a2f9c5a511ad 0xfc4130460587ca 0x88408e89c28d1f) (w 0x2a349c49b107a 0xfcc130469b822e 0xa7621b829c8d5b 0x9823d3c0f10fd1)) (q (w 0x26dc2b449719316 0x89426349798ebe 0xa112c56b1366 0x225c13840038116) (w 0x18542cc838f0eea 0x234a138c60b0fe2 0x24e244bc38f0eea 0xc8416848d389fa))))) (q (q (q (q (w 0x13c03c4939871a 0x230c1f288ea809f 0x1e54265405580aa 0xcf43a540798b26) (w 0xc7c19482e69187 0xe7e1cf881285cf 0x1f624c5c33d0eb5 0x7e437349c386a6)) (q (w 0x4c2516c6cd0f0a 0xcca1d0c0250742 0x8e1d083f10046 0x246a012c025100d) (w 0x940988023051e 0x20417f80768047 0x4c621183a480ef 0x86c41242ff87d6))) (q (q (w 0x55425b43a18932 0xfae0fd871882ab 0x15f2403c7850d9a 0x4cc3ad83f3146e) (w 0x60c1738080904b 0x5ac3278103104a 0x1c0440b87e30b26 0x46c0f9815302a2)) (q (w 0x126428887810392 0x1d6c28487870436 0x122c344415182aa 0x17742bd8623039e) (w 0x1264208890d0bbe 0x230c012815082ab 0x1e1451686cd100e 0x1d2c284898a804b)))) (q (q (q (w 0x21c403387f882a3 0x5443a581f30e02 0x1b343c283eb01e2 0x6fc1d041518cfa) (w 0x3c40f9870110e2 0x5443c381fb0e32 0x19f436687850236 0x1d2a012ca2d004a)) (q (w 0x37a012c0250682 0x9ea06cc0d90412 0x9f207bc21f01ee 0x1e541d441518a1e) (w 0x82630a860d0af6 0xeaa13ec46f0585 0x732173c28f07e2 0x209a1d0c17502e6))) (q (q (w 0xea60df80f3011a 0xfae10f84990492 0x1ac2237c5011131 0xcf436b480783e6) (w 0x21c619f86d6904b 0x22664d3848b032d 0x2862461c2950665 0x16044c0498b8652)) (q (w 0x1c60d080709303 0x203203cc07901ed 0x28b610f8a19849e 0x12da51ec5f70d15) (w 0xcfc36a4a5587fa 0xd8425f884494af 0x296e2d185a50ac6 0x15522f9c5f30ac9)))))) (q (q (q (q (q (w 0x26343724a5d8a0e 0x297e36a86b107fa 0x209652f88250db1 0x1b3a52fc005012d) (w 0x179441a4a618492 0x21c441248358b0e 0x21c6083838c904b 0x1b8a531c3c71135)) (q (w 0x155436a48339066 0x18ba532c6d7067e 0x12a426f8635106a 0x296e52d88d6906b) (w 0xee41dd80410299 0x1c61838070829b 0x1fda183c28f04c1 0xa3c34743b98492))) (q (q (w 0x124424e860e8d1f 0x1fde01888da8c1f 0x26723ccc7990771 0x87412e40338066) (w 0x1f140ca89b90fb2 0x16a42c784b909c2 0x236e24889ca8b1f 0x13a2465c4f51195)) (q (w 0x13a62768815033e 0x1a7240ac1070709 0x17e434ec5d90f2a 0xf4e20883d308be) (w 0x1a2a4dcc24904f1 0x220a424ca011092 0x53c0a983bf0572 0xb7c2d442b987e2)))) (q (q (q (w 0x131c264836b0ebe 0x189c4c987c509be 0x129c2b8857b0f42 0x23c00149938972) (w 0x81c0be81988007 0x13e192804e82fb 0x21d20ccc08d0cb5 0xb1c1ac4207820e)) (q (w 0xab44b3435986ba 0x227c0cf81e886bb 0x61c0ed41438286 0x261a0cfc12b074e) (w 0x21d608b86a5149e 0x112417b813105a1 0x1f2e3e5800a8263 0xeec0a2800b025a))) (q (q (w 0x1a6c2e9489f90ea 0x4b63e5812d0ba7 0x4ac0cf83310755 0x50c0f487cf04ca) (w 0x4b40a283bf007e 0x227c098889f10ea 0x45e08b86a4807f 0xfc1ee83d901cd)) (q (w 0xfe01f83dd0d76 0x1d1c073c341148d 0xdbc272412b836a 0x1bc18f807a825b) (w 0x4c617b83a480df 0x50e14483230585 0x17c20cfc28f0f85 0x183c263844505be))))) (q (q (q (q (w 0xd2425c849d0922 0x18542cc84b90992 0x182c3d0860d0f2a 0xbd4248849d0966) (w 0x79217bc7af0e22 0x1f1209ec1e3027a 0x45a0cac8f7032a 0xf74094431f949e)) (q (w 0xcc624c86c48253 0x29421cfc509073d 0x20b404143ab8952 0xefe25584388107) (w 0x12d214ec3cf0539 0xb5c0894439880a 0x1e610f80788227 0xce2222c4ad0fed))) (q (q (w 0x126451a43398956 0x132644e858e896b 0x11ba2c7c28b0585 0x10f43e245f18656) (w 0x3640c080de8d4b 0x268c06c401f803e 0x100c51c40d98722 0x6063fa847281bf)) (q (w 0x205a0dcc1b908dd 0x124411088db02f2 0x18343ca86150af6 0x11ce3f3866688df) (w 0x5cc1cd46c58fbe 0x1f2e25c883a8f87 0x1ea624c82230f51 0x80e101820103c5)))) (q (q (q (w 0x11da027c05f009d 0xf1420787a110f6 0x9d42ca81970b22 0xee23efc4910972) (w 0x1fd607982491336 0x1c043748a3d0de5 0x93c09647f78dfe 0x20b648e8748825b)) (q (w 0xef41bf814f0581 0xf9c14c873714aa 0x1db421a833b067e 0x161c31a88f309c6) (w 0x16162c2852b06be 0x1cda3b6c3f9096d 0x28fc3b64875867e 0xdf412485850efe))) (q (q (w 0x1e0c36584a9014a 0x1616372882d0682 0x1e62416c8bb0af1 0x17ac2f385870c62) (w 0x6fc41347998492 0x3ec0d689b890f7 0xe141968874913f 0x24b431581071177)) (q (w 0x1b940df81fb0e2e 0x1d2425780a503f2 0x18ae36581f30dfe 0x193431580e91175) (w 0x24743c98591113e 0x1d240fc85850dca 0x1c5c0f986ff0492 0x21d2315c6cb03f6))))))) (q (q (q (q (q (q (w 0x18ac3c384fd14aa 0x1cda315c6cb0e92 0x1e1c2c2833f0f72 0x7e40fd8717126a) (w 0x28fc0f986ff0e92 0x18ac3bf83f906fa 0x8142d745858d96 0x148428e81c5110a)) (q (w 0x4c0bc816d0ab2 0x17641c7839d1136 0x6860d0807a82db 0x8d43e9887f09a9) (w 0xaac16042358126 0x624174843289ab 0x147628087b885d3 0x65a07bc1ad01ed))) (q (q (w 0xd3424081c51366 0x17bc496843f087a 0x12e412480a50fea 0x18ae079821f094e) (w 0x1c0c112875f13b5 0x16442c987a10f2a 0x12e42d482cb089e 0x8961a68353043e)) (q (w 0x2312227c5610b39 0x167c16a4561855a 0x71449642d58ad2 0x67c36d459d841e) (w 0x12040cb840f0822 0x12c441986d1125a 0x1d4a326c8250972 0x1e840ef89db0f2e)))) (q (q (q (w 0x275a36dc4b90f26 0xcb451b82c10082 0x9e444f81a30c7a 0x193410e86db0b22) (w 0x244c2e9802700a2 0x24d4373862b0ca6 0x167419f86d507fa 0x1b4422b86d30dba)) (q (w 0x12bc05284b11066 0x1b6441286b10d9e 0x1e6c1c2462b867a 0xcfc36a832d009e) (w 0x262c1c2464d8cda 0x1b5402a86088cdb 0x19b43cd833f0c9a 0x3c4079863d0ca6))) (q (q (w 0x1b6431580e901f6 0x12c441986d1067a 0x29843734055900e 0x295c1fe893503e6) (w 0x15425888330da2 0x144453240558d62 0x15636b80550dc2 0xb444f680571181)) (q (w 0x8e011880e8c13 0x15636b805500e9 0x1d628b81050fa9 0x1b8a315c10300fd) (w 0x217a02ac0551162 0xde438d41898312 0xb8c17c88ac8c7b 0x194e17983b08c9b))))) (q (q (q (q (w 0x6e2336c3d10e79 0x6420dcc32b07c2 0xb6c41741918656 0x1b3e1ba88ac8d63) (w 0x107a368c33d0e79 0x137c17a87d913b6 0x215c422441f8f16 0x1b560fd86c68da7)) (q (w 0x249a36bc33d0e89 0x2841b046d98a2a 0x1b6e0fd86b886c3 0x8ea36ec5130aa9) (w 0x23e435e46e184b2 0x1b9619e86bc8dc7 0x1b5436dc6dd0db5 0x1df41a087448dab))) (q (q (w 0x4241c346dd8daa 0x24cc2c0878c8dcf 0x1c5e15582ba8e07 0x88c2ffc5ff11b5) (w 0x127c39f477f892a 0xd0431c44a18942 0x1e1e19887d88c73 0x236c0bcc1790399)) (q (w 0x96c3ec478d8442 0xd0439d425584aa 0x1e6e1a0873e84b7 0x52403c3410e79) (w 0x162c12e401585ba 0xcb4157425d8a7e 0x40c037808108aa 0x189c2cc816b0c7e)))) (q (q (q (w 0x23943378141029e 0x146c25c84b514b2 0x1bec0af89310e02 0x5fc20783ef0722) (w 0x1bfc10d8125074e 0x7e402a83d9085a 0x1bb2037c1fb0dd2 0x1bc444a814f8686)) (q (w 0xf64092806f126a 0xe9c14a843080df 0x53a092c3d91106 0xe8c21882e30586) (w 0xe94147814e82ff 0x1bc4092815302fe 0x1bc1ec89350f76 0x23943de81cc829f))) (q (q (w 0x4c4461840f0112 0x1bfc10d84b905a2 0x7ec37481f900aa 0xc0c08d814f0e02) (w 0xf640a583bb1096 0x53e01486ee8297 0x4920a5c1f90296 0x1bc0fc814b029e)) (q (w 0x11a4224813080df 0x1bc28886f101ea 0x1be359893107b2 0x23e2092c46304f5) (w 0xf6414b414b83e6 0x7440458122829f 0x5fe0a785d28247 0x1ba157c43112d9)))))) (q (q (q (q (q (w 0x122c4ad414b8296 0x5fa16ec8290b26 0xc0e0af87cf11f6 0xfc1ec8509055e) (w 0xa428d43919262 0xb941c843a38e76 0xb94181896c85cb 0x7c41ec89310746)) (q (w 0x122c47242e5807e 0xb9427e86bc8607 0x53c09742e59262 0x220c01f88f5030a) (w 0xa4284873a807f 0xeec0a2817e829f 0xfe1ec803f05ca 0xfa0a2c5850eb1))) (q (q (w 0x12d201fc06f0296 0x246435e417f8972 0x1bc0f9814b007e 0x1bc419e86ee807f) (w 0x84005406f83e6 0x16419682c30102 0xcfc3774021944e 0x1f3c0a6414b8dda)) (q (w 0xcb4010806d0582 0x18fc081814b00b2 0x189c337859902d6 0x104410d88e5096a) (w 0x1c0402a86ff0972 0x12dc49a81f90a12 0xfc37983e7022e 0x7cc0fd86e90df6)))) (q (q (q (w 0x244c34d402180de 0x1be194838c80db 0x7b40a5c0210d65 0xb9618181d0829b) (w 0x240a181c90b0d71 0x15821c8c4fd124e 0x240c1f2806d065a 0x189c2cc816b0c76)) (q (w 0x1aec1c886cd111e 0x1ad21c8c6bf0436 0x840a5839103e2 0x7b402a4391807e) (w 0xe460a583910747 0x28c05e8045085d 0x15ec1968a290d76 0x189c11881a70a92))) (q (q (w 0x1b3425c888f1052 0x242c35c83e5126a 0x88c0f886b501e6 0x1afc3288411011a) (w 0x52c01f86c30d6e 0x53402a83910042 0x16144ee8302807f 0x843638021007e)) (q (w 0x52e01088f8807f 0x125c2ec87951035 0x52c35e414d8822 0x1bc2010c021007e) (w 0x1b1201fc6bd03e6 0x3c4476414b8436 0xfbe28884b68723 0xcf401083df007e))))) (q (q (q (q (w 0xfe0f986ef0043 0xf7e39b80290e55 0x86010803f0d75 0xdc160846b11a1) (w 0x7744258605033a 0x15c2e840378042 0x25dc28d403f80a2 0x2c14882c30c12)) (q (w 0x249c35782ad0552 0x7e43a5802903f6 0x66a0cec03f07ca 0x5040ab83bd08e2) (w 0xb0415f82910016 0xf9401286af033a 0x15f4366803f124e 0x676289892e8337))) (q (q (w 0x125c2ec8795106d 0x8fc2ce442d8822 0x10c6488806c885f 0x1e1a224c1f900a9) (w 0x91c4964455907a 0x11a61248a4088c7 0xda238c9310d7d 0x840ee81470f9e)) (q (w 0x13ba01bc93107b2 0x8c41394147889a 0x1044420869c896b 0x144e3db888289df) (w 0xb0a2bec7fd10c5 0x7e447c458b864a 0xc8418b88a68ba3 0x182605288ce8c0b)))) (q (q (q (w 0xf942be88030039 0x15448c81171276 0x1a6e19e8748803b 0xafa357c6d70ea9) (w 0x181a36bc2ad0ffa 0x273436546ff94a6 0x742e885308f0f 0xcfc382401d80aa)) (q (w 0x166425a86c68a63 0x12d61dc82490c6a 0x7e435d81f91205 0x65a00ec055003a) (w 0x194424b841101e6 0x1ad435f8a250d8e 0x1e1e3c386b48ba3 0x1ede383821f0cb5))) (q (q (w 0x1ba2e8c7870ba1 0xca440a406f820e 0x172e25f85ca8653 0xee2289c3d90a25) (w 0xd4c4ca47cf8b02 0x200e10c83a88ffb 0x4c6098842b1159 0x10c440ac3430e55)) (q (w 0xa43a286bb07ce 0x206e510801d0392 0x77425b83e703f9 0x209600e81c90042) (w 0x2402417c20d104d 0x20ce285892703f6 0x1c1c32d82491005 0x20cc41284f30336)))))))) (q (q (q (q (q (q (q (w 0x126c0e480290042 0x1af240dc81b003a 0x20ce1c981fb02a2 0x20de31a85871265) (w 0x20cc0a7c14f1049 0x206e00e81c91036 0x53e00e81c9029d 0x142c49881510e99)) (q (w 0x142c238414f829e 0xa439e415183f6 0x1752238c01d0392 0x4c422889c50282) (w 0x288400e81c90052 0x23f40fe812907b2 0x54441284f308e2 0x72401081dd029e))) (q (q (w 0x1ab2094c81b003a 0x13fc0fe8129051e 0x72401081dd1262 0x260c47a4131803a) (w 0x7f415c81310516 0x72401081dd09fe 0x4c649883e5003a 0x144c171801b025d)) (q (w 0x57c157896d0516 0x4c428d81fb006e 0xf94094801d0392 0x9f447a401b9262) (w 0x7f415c893107ca 0x72401081dd033a 0x11ac45f4037803a 0x15f437f412f856e)))) (q (q (q (w 0x7f41498037025e 0x774498801b033a 0xf94010801d0392 0xbf42be88c68037) (w 0xaa428d8a3b03f6 0x249c168881d122e 0xf94094802103ba 0x740df8572806f)) (q (w 0x512097c4b90042 0x1bfa098c1290d36 0xdc14486d700ae 0x1044092414f87ca) (w 0x1d1407e821b035a 0xc9419e87070c8a 0x53c161830b0646 0x7407a84350512))) (q (q (w 0x4c40fd803707ca 0x1c9a07ac01b0da2 0x162a0a7c4b90f9e 0x1a4c3ec415180b2) (w 0x12ec18687e30f2a 0x5ac41481250b26 0x4543aa8411035a 0x774375814f0336)) (q (w 0x7410d87510042 0x10d41db411581f6 0x10bc12281150492 0x54432380fb125a) (w 0x6fc38482890436 0xdc16983e5003a 0x12bc00d874d0262 0x8407a873b014a))))) (q (q (q (q (w 0x1b5c036401b83f6 0x6c35e40f58512 0x3d4097819a822b 0x6c01b83e51312) (w 0x4c408a82b30daa 0x72401081dd03fa 0x290a00dc01b003a 0x1a24263870b081e)) (q (w 0x1ea4111857b0c4e 0x6fc38984310cae 0x7740fe89190932 0x12e400e81c90042) (w 0x16141f289350336 0x223a01bc1290036 0x1a3c2bf865f0f2a 0x196c044891d0fa6))) (q (q (w 0x86c48c84311482 0x24d40cd82491006 0x6c2c2849907ca 0x3d6010801d0252) (w 0x198c4898a270ba5 0xdc124880301ea 0x246449a81fd0336 0xf940e4802103ba)) (q (w 0x4a400d85850932 0x6e00d86d9003a 0xde49a83e70d75 0x24c428a83eb0e0d) (w 0x189c3a2888f0e7a 0x840df87a90af6 0x3d648c801d0446 0x1cec07a80370335)))) (q (q (q (w 0x205201bc129028a 0x288a01bc0370036 0x2d60cb8627016a 0x290207ac21b08d1) (w 0x12e4124888f016a 0x1aec1f389350336 0x86c24c80210822 0x1d2448c8745003a)) (q (w 0x2d641087070252 0x290426f808b138d 0x12a425c8249086a 0x17540cd8027135e) (w 0x1cf41ec8767126a 0x86c48c8745016a 0x77437588210e0e 0xdc32d8021037e))) (q (q (w 0x7409487490932 0x131c3de893e806f 0xd0c39d40b58932 0x6c3958037022b) (w 0x24b2097c33f006f 0x1c140cd821b0492 0x740df81fb126a 0xdc05284af0036)) (q (w 0x1cb2098c3e70042 0x6c0988151867a 0x4bc35c812f006e 0x116c40841318036) (w 0x86c4be891d029e 0x53e25c8499014a 0x66a0cec2230169 0x444168419b91a6)))))) (q (q (q (q (q (w 0x2340ce406f80de 0x9f619e8036833b 0x53c339819b0cb1 0x8410d81b101e6) (w 0x4bc0988037003a 0x7ec382401d8036 0x6c35c801d0043 0x6c0978151025e)) (q (w 0xd0c0a2401d806e 0x4a400d801d0e6e 0x1ccc48c872c803b 0x7400d827d025e) (w 0x7619f87328037 0x1f3201bc23d0475 0x514409885d01ae 0x21dc33980f10b8e))) (q (q (w 0x13f4376837d11a6 0x21a434485848253 0xde43c98627124a 0x8f443b85710af6) (w 0x23410c823b03a2 0x126c0df81290cb2 0x13f40fc80a500aa 0xfcc39783f90e66)) (q (w 0xff40f986ed095a 0xff4395893513fa 0x24d41fe8021126a 0x1cc404180208253) (w 0x112409487390036 0x4be39981f30dda 0x1e54472840f033d 0x1ba425c88450c5a)))) (q (q (q (w 0x15437a86fb0e02 0x7ec00d81f903e6 0x1bcc10f888e8263 0x1c020a8c1f30dd2) (w 0x5460a8819b83e6 0x1e840cd86f91331 0x4c40fd81510c36 0x4a41af8585025e)) (q (w 0x7cc37d41518036 0x223a0a8c151033f 0xa4e37c827d8f46 0x197c33481ed10e6) (w 0x195433186570cc2 0x4a400d813102a2 0x161409781fb06be 0x21cc1d486608263))) (q (q (w 0x126400d80830492 0x181450e415180aa 0x223c385828f112a 0x1be4111862d0f2a) (w 0x1540a8870d0cae 0x16140fd83fd0036 0x1614097835f03f2 0x153c0b541518262)) (q (w 0x87c02c864f0f52 0xa2418082d083db 0x7b44bb82c30582 0xff40fc8055037e) (w 0x54433481fb0e32 0x4c42c2812f0252 0x198c1f58448825f 0x4c409787130f02))))) (q (q (q (q (w 0x4be2c2812903f6 0x22f419680591255 0x3a407d83770c92 0x9cc13a86790346) (w 0x86c224413192a2 0x18d42cc813102a3 0x67c1af82490f92 0x1b5439987130f02)) (q (w 0x4c609785850252 0xcb402c858f05a1 0x19bc31f86f306ee 0x1e54333816b111e) (w 0x1be431a862d0b32 0xff40f986f50e02 0x4a4098835f0036 0x7cc376419f8b0a))) (q (q (w 0x5462c28151033e 0x5440fd81f30dd1 0xcc408f82d482a3 0x243448488ff14c6) (w 0x12642ec84370822 0x18b43ca84b9107a 0x144158419f8df2 0xb4414582bb0586)) (q (w 0x24cc33883770c0a 0x161c1fe81510e16 0x4a438c86f90c6a 0x16140fd801b0e1a) (w 0x67a0f6c13106be 0xd7c0f6819f878e 0x1c340a881310b0a 0x7ec38c870f0036)))) (q (q (q (w 0x1f220f6c4490252 0x264453142a984fa 0x18842bd85db03a2 0xcb450a42af8c4e) (w 0x6b40ab864f0076 0x270215bc0510346 0xae6230846705ae 0x17e42bd894109dd)) (q (w 0x12ec15b82b90c02 0xabc47284cb0ff6 0x55408d811d00da 0x1044154876f078e) (w 0xff40ee86eb0036 0xaa610d81bf0932 0xaa43b280251129 0x4c40a881ed0892))) (q (q (w 0x4bc094835f0b0a 0x1d740448952855f 0xabc04182491482 0x7b4224821b0552) (w 0x16141af81290036 0x4be0a88131025e 0x1cc40a880830891 0x4a409787390036)) (q (w 0x4bc01081310b0a 0x161c48e872a8043 0x1c1412484e30c6a 0x7e40fd86ed00aa) (w 0x1ccc39c843703e6 0xd7c094801b0e62 0x924443891c825f 0x142452a812e8263))))))) (q (q (q (q (q (q (w 0x14443b640218042 0x1cca010c021025f 0x6c3988083025e 0x7ec38281f900aa) (w 0x4a439c81f30dda 0x1ccc2c8889e825f 0x190c48e831d0f26 0x25744c5872b05a2)) (q (w 0x4bc0a285090706 0x7ec37680550e0a 0x841be81f303f2 0xb0a097c1290e72) (w 0x4a409783fd12ee 0x7b628887b882a3 0x239416b84bb0b81 0x1544218467109a))) (q (q (w 0x4d40ab81f90346 0x17e431183b5077e 0x17642ee85990fe2 0x104453185df0bae) (w 0xf1c1c784ad092e 0x51428483828553 0xdf416082990552 0x1ca400d876f07fa)) (q (w 0x943bc81fb0e32 0x7b44bb874b0f02 0x544142828f0eca 0xfc094812f0042) (w 0x4a40cd8129025e 0x199c3f38796804b 0x20c379403f849e 0x1c2a0a8c75d0ec2)))) (q (q (q (w 0x1e5a0cdc19d0822 0x24cc12c85870c6a 0xabe12485c68553 0x1ba4389819b0cad) (w 0xade07986368337 0xae60df8249104d 0xb5602b80510ba5 0x5940cb82a31405)) (q (w 0x208c3fb84970bc2 0x1bec25c84c30de6 0x24ec16142e38dee 0x3cc17142fd851e) (w 0x1bd437786551012 0x1ff42f742e38986 0x29424b87ef0b3a 0x110c3a286630ec2))) (q (q (w 0x1e2c2c987950fae 0x1e841dc84050952 0x12e412482750b22 0x1da4344875c8603) (w 0x9d42c987950602 0xada180c2490972 0x21ca15bc0e90816 0xb8c15b830103f2)) (q (w 0xade0fd86eb0036 0xbf415b819b0891 0x12e41fe81f305aa 0x18141c2419b83f6) (w 0x1ba438982a90196 0x32e066801b0e1a 0x1fe415bc0bb0475 0x92410d84990e8a))))) (q (q (q (q (w 0x20c0a7873e85ab 0x24a40aa414f85aa 0x1bec37a85e102ca 0x32c10d8151029e) (w 0x14417e81f900aa 0x6c0cd89130ba6 0x7cc01281fb0252 0x7b4010812f07fa)) (q (w 0xb42012c021025e 0x1424065c79f0d52 0x841be8025028a 0x24ec26a4021825e) (w 0x47442a402585a2 0x296a094c1ab082a 0x1e842fe8365061e 0x12942b885770fe2))) (q (q (w 0x4be1e3838f086e 0x53e25289ef0a59 0x17ac31a836511ad 0x1ad20a8c437094a) (w 0x1b6a0cdc66b01e2 0x239c49c41ed9216 0x41448586b903f3 0x274c4d442d58a2a)) (q (w 0x4240fb809714be 0x1e7c42c87d306f6 0x145400d82d10642 0x20dc47942e385aa) (w 0x1b3412c81f700aa 0x6c360835f06ea 0xb5433581ed0d8e 0x14541c181f10d66)))) (q (q (q (w 0x7b618182e3062e 0x4dc21d88b51155 0xf1c44641f1895a 0x1aec0f686e483ef) (w 0xb5648386c883db 0x25ac26442e383da 0x1efc26643018f16 0xa5c478430f9102)) (q (w 0xc7614782bb0586 0xa921b2c3e10be1 0x1b1435d437785d6 0xabc02a80930f0e) (w 0x9b425484c3013a 0xb8c35a437b81e2 0x104444c437b86f6 0x3c404e82470d8e))) (q (q (w 0xc0a1d4c4970d6a 0x13f435f83a90aaa 0x194400d86c1095a 0x1b340fe80930f0e) (w 0xdec17184c303ba 0xb8c1f8830285c7 0xb541bd86cd126a 0x24e049805485ab)) (q (w 0x1ad426187870436 0xb5616a86e285c7 0x146421b801b0d81 0x14ba1bdc6cd0d8e) (w 0x22e42c843a98932 0x6ac3fd87d8876f 0x177413d88970c46 0x13bc44d85930bc6)))))) (q (q (q (q (q (w 0xf6624b83c70822 0xd0435c85550d91 0x14441f2c6bb067e 0x26744d0812287cf) (w 0x3cc04680da8247 0x10161fa86c881b7 0x25a0edc1db00a9 0x76402a40978392)) (q (w 0x25604a805483b3 0x1520fac1f500a9 0x8ac02a41eb83d6 0x49e09380548457) (w 0x7fa0fec1c903f9 0x72409941ff8392 0x102e0e4891a8267 0x59a20ac7dd00a9))) (q (q (w 0x180c02a41678392 0x114650680548863 0xa2135c1c904d5 0x72450340298392) (w 0x11a64a3805488cf 0x7a119c23300a9 0x72406f401f8392 0x11ae0e48a5e81bf)) (q (w 0x8a06cc1c901b1 0x8d402a40238392 0x7260e483de80ab 0x8d61b8836904a9) (w 0x1502057c0af0ba9 0x237212ac137034e 0xc4c42343df8756 0xe0c322835f035a)))) (q (q (q (w 0xd0c39d8a1310e2 0xe4c24d88030cb6 0x92421b83cf08ae 0x12da189c0830e92) (w 0x4ac0ee81fd07e6 0x1c1c189873d0566 0x11c6159812a8727 0x1cec23885090725)) (q (w 0xe4e38380830e92 0xf141e883070e79 0x224c36f430788ae 0x1374230840d0402) (w 0x17f430687950bfe 0x1e843e287af0c26 0x127425984c50c16 0x27aa100c4b90922))) (q (q (w 0xfa43d8440d892a 0xe7c2c2446180b2 0x1e0c27b816e88e3 0x1014130416f88e2) (w 0x5bc261828f0d1e 0x164c07b42618fa6 0x1c54332821f09de 0xa44156800a88e3)) (q (w 0xf1c16182c10ed6 0x11c63258471078a 0x1f4c36484610d09 0x13263e9868488c3) (w 0xd4c1a6848307b1 0x177431184cb098e 0x87c208849714c6 0x1324175884101e6))))) (q (q (q (q (w 0x45c23884610ed6 0x1d8c3be87250ee6 0x5bc38a866504c2 0x1b2402b87b487b3) (w 0xf6418b868488c3 0x1daa18bc7d308c2 0x13bc53183c50afa 0xf6620884970bb2)) (q (w 0x24ec1ec859302d5 0x192c199828500da 0x1c543e989f513f2 0x113442a876a87b3) (w 0x11a41ff4461886a 0xd401d80250786 0xaac08d84610612 0x1b449d82d103b6))) (q (q (w 0x6b41ec820b0436 0x1c5418b89f90c96 0x104424b87d313ea 0x5bc3be82610ec6) (w 0x141435484c88077 0xee3e989f50076 0x13f416883750d51 0xea201dc7d30076)) (q (w 0x5aa0b7c4c30f0e 0x86c07d81ad05ba 0xb76241877084c3 0xc26110811d02a9) (w 0x1f9218bc33d0e8d 0x1e5417243c39226 0x2332172c4990fc6 0xcec1f486ab065a)))) (q (q (q (w 0x192c1b6809f0256 0x6ac36487d90e8e 0x210c0c685b902d6 0x234172859304ea) (w 0x12ec204848301e6 0x1d5c3928353097a 0x15ec31384cb06a2 0xdb624582190f52)) (q (w 0xdb43be85010f81 0xb942c98275047a 0xd443ab80f3011a 0x1ea42bd86270996) (w 0x12e43c282190916 0xcec144822886db 0xc9c04f812b017a 0x13b41af89f50e8e))) (q (q (w 0x173a114c4830a02 0xc9e4fa88eb0512 0x57c03182b10579 0x13c44bd845300f6) (w 0xcb4355846b064e 0xbac14d87350076 0x5ac0d5864b0fb2 0x1dac114877d0d92)) (q (w 0x16e42a280cd06da 0x6340d1823d0bc6 0xb942c982751086 0x102424180f3011a) (w 0xd4c25e84bb0912 0x1d5c25c87850e4a 0x15ec31384cb06a2 0x18e24582190f52)))))))))) (q (q (q (q (q (w 0x6ac0ae81dd03fd 0x9b442885010efa 0x9d4421818d047a 0x3cc04682e50b26) (w 0x18c33d84bd0812 0xd443ab84b90f0a 0x1ea42bd86270996 0x2a031c2190916)) (q (w 0xbf44a9846b0032 0x1cfc1b2874483ff 0x7fc39e83c907a2 0xd041e280e70d2e) (w 0x12cc1a0873b0e96 0x183424c80cd00c6 0xb942c988430346 0xd4425c8483011a))) (q (q (w 0x1ea42bd86270996 0x19ea031c2190916 0x1832114c7850722 0x26c214dc4b30752) (w 0x1b7438942bd8972 0x5de0bb87c285d7 0x10b410a80170ab5 0x856208879510fa)) (q (w 0xd62193c1bf03c9 0x7bc52240cf819e 0x95c1a083598dde 0x12744ed4365849a) (w 0xf6624e864086db 0xa2c21183ed0749 0x1c9c10182268517 0x12a42cc858704ea)))) (q (q (q (w 0x86449642278492 0x13e416843ff837e 0xa3c16182bf05f2 0x135c283874485f3) (w 0x4cc42d8185025e 0x1eec3a582f90e7a 0x9bc10d808f0e92 0x1d040ab81fb0e0e)) (q (w 0x1cfc00681a30e3a 0x6fc010873b0036 0xff415981f30dde 0x9be02885d4825f) (w 0x1cf2006c00d025e 0x46c46e82e7038e 0x11fc15c81cf011e 0x1d0421b87d70732))) (q (q (w 0x26440581370e3a 0x1cfc25681bf125a 0x16443d087930036 0x92413a85930fc6) (w 0x26452e87448133 0x1cec3dd874b01fa 0x1bbc0fd87070042 0x4be1fe82b303e6)) (q (w 0xb0c15f864d0749 0xa3c173802302a6 0x8c22486ba8047 0x54e41087068047) (w 0x1e5a0e7c4370e89 0x5f423a427d84fa 0x22c00a417d89d6 0x124c1cd8407073a))))) (q (q (w 0x9ba00ac38f0792 0x5408d815700ae 0x39c15983fb03ea 0x1fc434381350272) (w 0x1834305857b0bb2 0x124c1e484b30c2a 0x1c1c0dd86ef11b2 0x1d14223873f086a)) (w 0x2b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950940997263366),(6,41376298598652378541774285171623075845),(10,5172606239282314706837626478575680),(13,2040039),(14,131954818023511),(15,623979814438022351425937506357),(16,136904298537032),(17,1121523865933652054),(18,8560302672281066340487),(20,139103723774005),(24,108203214755541699262603271),(25,32039153918684608174850087),(27,57730487923069800329682964),(28,1044949476249731207),(29,9408920465210988462200),(31,38388006967746290789089311),(39,61964864567030738534408327),(42,9335133490565417771060),(48,108313439240333),(49,74958013056127568376668189),(51,17181941821),(54,110511455780977),(55,1153045210403676305),(56,131402243891334),(58,1085491218744877215),(59,7637744768020833730696),(60,37782916774043986040168465),(65,38388006967746290789048373),(67,129660504112334830194294803),(73,10537312308),(74,10000310324),(75,85771907268661),(76,41376298447606765835909658890159431712),(80,1787965339640979460),(83,9408979015306289889439),(84,15827698258648691277843),(87,824246153117728854),(90,37783433354932895636430868),(96,1148557008704118946),(99,389329884951174371177438968872876080545810),(101,140752589668553),(103,12839492374438441623585),(108,623994324093630006337891106869),(109,11807303351597028188189),(111,14020390255875379257397),(114,114861087508177387602190381),(115,1638521),(119,105563720646689),(122,38388006967725399397015572),(123,11806479219254303629329),(135,419247152002633912475140212974032112369668),(136,140752589545632),(137,307041169708493862060008423452),(138,15033090121),(139,1966243),(140,136348435513431),(144,1315079681447600132),(145,147288125382348640397221569075339567587887553327610505297796628486),(146,279807698323392388059114111008),(147,125905424130100),(148,287236245327359959558202499117),(149,2031816),(150,38387453448309597328900127),(151,76473745474490442262741045),(152,314470925933343368480821796917),(153,1026915284114505781),(157,1324087980348203014),(158,767611684758568444479169282054),(161,1085495067304075400),(162,138555176222816),(163,9445881510652964102334),(164,1035937327917416615),(165,4686035992508765741087),(166,126035128889807458127020068),(167,2576138397908276721660621614391334),(168,588062098656355725735044572228868287037502),(169,16710811712),(170,37783101291044111051563044),(172,1000352270494138392211066626080),(174,311992928758686608703401328670),(176,59544208847036598541131836),(177,11474446838078146068542),(178,38388006967746293205008432),(179,864795044049289269),(180,3456759802610970293228846919682433648594952196),(181,1441214007528095761),(182,2556434542484047939486829555799135192709772438290716336134),(183,1032500027402157290500185825300),(187,107598678058756990325628973),(188,11363685274753373151252),(189,111225344864159680141066285),(190,633902378027517763355500060834),(191,4686036004053637832735),(192,633901471333153050184327495877),(196,130302598029444),(200,633898146381262176492753264809),(202,115457101809206639326847023),(203,309521886338974364513270726688),(204,85767678763029),(205,105564391850017),(206,4612235516959246426141),(207,21104030014092485154350854717103857717),(208,72240992360238507778736264),(210,314470018906806646047871598609),(212,1441187618913361937),(216,3210026235790281318431),(218,16644636759),(219,1085469776657326242),(220,77077913371531360362569890),(227,11363649248705133297709),(228,1040441473407451189),(230,1387141674136010772),(231,1080933737007210582),(234,19275672069133640936976286897315938316),(235,14130714927699797540944),(236,12684795956),(237,103365100077108),(239,1396149973036613654),(240,11437445232199360462895),(243,100066162040855),(245,12282306612),(246,16711688360),(247,1581239),(248,279805884750276584673319968799),(250,12953395252),(251,13134644792563942072388),(252,1153045213155164319),(254,105565331456053),(255,70126147159854679057465397),(256,2576175541247758991868556340953154),(257,11437512783995016241174),(259,1153045213155139729),(260,7647042893973143025903810782863380),(266,4649875534353193507883145869481268954156859421),(274,11602063203521503361984686988318010814540187697181),(275,589390163516779758046256718972248668733462),(276,42208019294978109047797618029327982612),(277,139100906020916),(278,77078356093389128183595165),(279,1085494517682479270),(280,756683909819277361),(281,1153060604506030132),(282,314468810017930061362114166815),(283,1842008532686258180),(284,4686036011203685048382),(285,35062058781549237465686036),(298,314470925933212746498435309600),(301,15033376864),(302,262462633466165444101101944862),(303,16040730828),(304,309520072839564478126647050257),(305,1148541613997826237),(306,1148522920622260386),(307,9445881522745310109858),(308,9445881522745309937823),(309,42540468473846978284891310307377643573),(312,7646760605861822893731833157378080),(315,2576145825245948775514051426123793),(318,38388006967746293205024828),(320,13208440776058102145091),(321,216060880781411),(323,1459208065542299652),(325,132506520756425),(326,8301958181607116439685),(329,38388006967746293205286972),(331,15571132549),(333,2535600817613557656701536076996628),(334,108203546837467422681391177),(338,12027664488512367419398),(339,12027736546106405347334),(340,38388006967746290117943327),(343,314474553264073912597447180310),(347,35062058781549237465686049),(348,314471831225602389870454767636),(350,519972560685220443149892958278675641761823),(357,15053020595190753755202),(359,77078319244940828349309135),(360,1687756),(362,756686659403571231),(366,13208422760010325221414),(369,864783497432113213),(370,126035128867268016761905172),(372,138554371768461),(373,131948912115776),(375,13577312602189103489072),(376,108203214755541699263078479),(379,172884214037719771400932070998304895778876),(381,13872496543863466238055),(382,1044961022732476552),(383,1121528813736009924),(384,34894767858756205590257700058195897279868710518814),(385,1638568),(387,76169853812593764642660438),(388,4612194981816908029997),(391,309521584181099266069793857565),(393,42537872010942554140046338652155338805),(395,16643981409),(398,1044961021591625896),(399,15369576611),(403,11437512780696078565398),(404,1013431975707648145),(408,1711436585125765173),(411,10330604571072852557832),(412,314470925933374893678213390389),(421,15237560095721850101786),(428,66526225367094),(429,307041169708493860410606764060),(430,1044962120633344135),(432,2576128492272046993798201084141572),(434,69827109052463),(438,115457101795697490987040815),(443,12028209428465325760518),(445,77682855991268429306069103),(448,1139534415749677217),(452,633900261816902501809832304760),(456,314471832295536066892524675092),(457,3894537114827054073773003104510005),(460,14093884494345342033979),(463,1139547611030364308),(464,1387137825576951828),(465,16711606324),(468,15385147558008749203476),(469,1720444884026351671),(475,11843381721201604542526),(476,14093884496544365289527),(479,108203030288100962368938063),(480,72846340961476933524832328),(481,1117003219043663992),(489,309519166034487785762796896316),(492,115457101795697490986917919),(495,34896808379662800849669149034555489482536300724228),(498,17181843624),(499,136905372737704),(501,4686035980413466746909),(503,136905372795105),(511,292173496603562474858977927190),(514,1117020816062095480),(515,11363739315200122454036),(517,8560320682279314686005),(518,314473343821745462803484106781),(522,140754468184116),(527,285857938298936282707408083334315654616395251412582444),(528,140204713058533),(530,14020088505352482988085),(531,139104395993293),(532,77078356138431724748464290),(535,37783285587324972227100694),(536,77078356079878331919048756),(537,1135037413527748780),(540,33854018585804027250196524),(541,108203030288100962167349295),(546,886458763716739102561779728391),(548,16711491636),(549,4464580473187998277652),(551,262470492037476336092465086468),(552,1044961021121306676),(554,4237311749177297981555786200275051154778791982),(561,292173496529775496914872295446),(563,7084410015748688412725),(565,85771907293237),(567,113945944534689999508381741),(569,1724948480633831455),(578,37783396461468940560269372),(583,15938536383718563266610),(592,15436030071),(602,4868194296255616318140710971211831),(610,933444573054567718107344601165),(613,1711436585126035516),(614,11363757365882650009629),(615,140754468774094),(618,8560226112736668483719),(625,1720444884026638398),(626,38387453479834795660148768),(628,1153061709319749794),(637,140204444623080),(654,1148550411231936713),(655,1396185707164516383),(656,1751958533056086060),(657,1787965337157812228),(658,8855464086055177527368),(659,1823994134176776196),(660,3318039),(661,3514711),(662,11437553318590417379366),(664,109964048392256),(665,3514653),(666,11843318661460032880688),(667,302093037177397429489044439060),(668,3252489),(669,3318025),(670,1148557008704381135),(671,1769972931565568044),(675,3514649),(676,3547417),(678,3318043),(680,14056927951404959334448),(681,3383583),(683,3547423),(687,3252519),(688,8560329696077853892743),(689,14499618272979467206722),(690,1783483730447679532),(691,12876304794493026664514),(692,1819512527466643500),(693,1842030525603495980),(698,11843332145867213127700),(701,3547445),(704,3137847),(706,138555177050236),(707,3547447),(708,62871559003799854209179781),(710,38387564200851427920691238),(714,299617157098853693286393544736),(716,3547457),(717,139654620700759),(719,3318085),(720,20771337609745775394498664061647290372),(722,3252551),(723,3318087),(724,14942340130748496445506),(725,224307217989731),(726,14610298737421724516418),(727,15385134061507276718130),(728,3219805),(729,3318109),(731,2810177),(733,12655038443398636167190),(734,14020097521899197399100),(735,1000352269977598010409483690016),(736,262472305979671133941301526556),(737,1148557009912144041),(738,1044925280215023688),(741,21103989431939094691250178431488901150),(744,42208100627671333898712746491858886778),(745,16107225220),(746,8993669206),(748,3416421),(750,3481957),(752,38388006967746293205008422),(754,3449191),(755,3481959),(761,32702415028987521927355516848328005818250493804588),(762,11806488233050628382752),(763,108505778346419773397311553),(765,2393604140929220610521119093817382),(766,3481969),(767,314474553374993101358751350844),(771,123154295980128),(772,10603651095),(775,4686036011203080978492),(776,8892371098750474584199),(779,299617157098853693286259228704),(780,314473344264642967556124311583),(782,13245334269153927553118),(783,110511791440006),(786,15790975927630359339028),(788,38388006967746293205024816),(789,68009751991578509574258824),(796,12953510009),(798,1148541613997547677),(809,886400735498763035597200941135),(819,1441221704109490207),(822,1026887243078115414),(827,77380624414749990827073697),(831,1148557009375518910),(833,140203907621071),(834,136353267941496),(837,13208440776058035019846),(838,136354475212887),(839,9298280541413594202313),(840,10551960984264655495182),(841,114859316620751259287593005),(842,299617156655956188533887336477),(844,314473344264642967556929617951),(846,126035128867289459990233148),(847,37783212016539602115731488),(848,140202833862860),(849,17181941933),(850,115457101809206640601972815),(851,140204713124028),(852,1153045214564835529),(855,16107962480),(856,14020088513050675093573),(866,4686035992508765798431),(871,1148541615004549206),(873,7748766872050815147554488925798470),(880,314471832037259129113675030548),(881,1835176),(883,1153045214564720797),(885,1491011),(892,14093884498193834369118),(897,4686035996356385349663),(904,4686036011203080994878),(907,8560226112736668975239),(909,1013431975908991133),(912,2150113698883855842732078723547140),(913,13208949690512576405571),(929,11806479210458210877493),(937,32040297616812779986280454),(943,14905541226988472623148),(947,15369216133),(954,108203214755541699262930991),(955,299617157098894247123717963793),(957,1153045213155156113),(959,314474553374993096960435986461),(963,1135012670489198653),(964,11806208974138932191261),(966,940927521831035346569444827156),(967,2353039321721917269672125079879748),(968,3383639),(969,3383607),(970,3416445),(971,14093884498193834369086),(972,108505778314892924187762710),(973,15436030054),(974,11437512784544503603222),(975,1153045214564819145),(976,3383679),(978,314474553190408551085539557407),(979,4686035992508765700127),(980,1387177408264028189),(981,14093884491596093415511),(982,108203214782563847118823494),(983,4686036011203483729982),(985,9150310206077084893214),(987,864776898751414333),(988,1153054010859307209),(990,3121461),(994,14093884498194169970782),(995,14093884498194169970750),(996,14093884498192558989367),(997,14020097521898996146268),(998,140204712927420),(1000,67128407373934418065678652638176313366),(1001,13758963860),(1002,1153054010859135136),(1003,14093884496544566927422),(1004,262470492037476332793191841836),(1005,1117003217701470328),(1007,328066765209693651387457608235826188615712),(1008,1044947826982305928),(1009,3416373),(1010,136348435513464),(1012,38388006850631808615448607),(1013,11843381719552337100862),(1014,1153060608935755980),(1015,114852565098911131977130029),(1016,3383655),(1017,72846562326919316090921136),(1018,38387896273750158593155101),(1019,5152356030023180206816579912515638),(1020,26296534932603932728795168),(1021,14020088509751603241019),(1023,11400650854583918886972),(1024,136902620020790),(1026,3121463),(1027,15301812324),(1030,314474553190408538990710325280),(1031,127558718398628),(1033,1153060608935755924),(1034,13422567510),(1035,11363716799950899028004),(1036,15385147574505182167100),(1039,11437512784544503603238),(1040,16711688278),(1044,37783433354935644281241632),(1045,9445881507353287975057),(1046,1391629878520086536),(1047,287221736446438968159098896404),(1048,1441249191900200992),(1050,314473646274736963220564008998),(1052,1720444882952634419),(1053,14020088513050473963612),(1054,14020088513050473570349),(1055,127558718431395),(1056,1212485),(1057,1441220604597764125),(1058,14093884496544566927454),(1059,314470926191642825358326612016),(1060,314470925933374897526839713823),(1063,13171538285660035973180),(1064,1153061707440439455),(1065,314470321470415540720478142508),(1068,1153045213423935648),(1069,11363649242107861958661),(1070,9445872508401713160352),(1072,108203214782563847118823462),(1074,8892371098750475092104),(1075,7220825055145248243908484553678899),(1076,93701196901639459355156502),(1077,14093884498192089202719),(1078,14093884495993535733819),(1079,2292174748148151892795913272614918),(1084,11363649248705133256724),(1085,287221736446443472858439221268),(1092,136354877857879),(1093,115758115495227372037423126),(1095,14020097521898996146236),(1096,14020088509750529458235),(1097,14093884496544902029359),(1099,7261894955399589720474234959290400),(1101,107598678076773038438522948),(1102,1720444884563615838),(1103,11806488226453558583313),(1104,1324087980348203017),(1105,11806479192865621934111),(1106,1085491218744877213),(1108,14093884494345342009403),(1111,15237582613718174720022),(1113,314474553190408538990576066592),(1115,13245293703768039637030),(1124,8892375589155761168519),(1125,140204713058509),(1129,1148554809277931677),(1130,11437512786193771020319),(1131,59489565169092874325779411905010057288),(1134,421967749342159459622661963987299036446724),(1135,127558718464205),(1136,1396151622304055327),(1137,16644489335),(1138,14020088513050138124341),(1140,9445881515601101832366),(1141,126458804101254),(1143,140754468872421),(1145,14093884491596093440062),(1147,14093884498192559169598),(1148,1376353),(1153,13423149143),(1154,77380144848956865694474416),(1155,1376377),(1156,314473646274736963223181254703),(1158,107598678099293235598630948),(1159,111225344864159680946511889),(1161,13490167941),(1162,2576153250165031468994611160285204),(1163,1148545463832142025),(1166,11437553330685716389941),(1167,991299),(1168,1062977070777835684),(1169,140204444623049),(1174,292173496603584993957834391574),(1177,1396185707164639263),(1178,140204444549345),(1179,1080994217999245484),(1181,15101206729),(1182,129757943210185),(1183,11363757332347545362452),(1185,93091568047714663261249556),(1186,8892375592454497796232),(1188,1441187619047702557),(1189,11363739317949035880468),(1190,1013431975708008608),(1191,136900539760694),(1192,1441187618913443871),(1193,15369576596),(1194,13577312602188096593959),(1195,1013423729102028959),(1196,11806488200064943972400),(1199,1148557008301211807),(1200,100616455241791),(1201,8892375602350102446216),(1202,140204713017569),(1204,8818588628804513112260),(1205,2576128490155799620174094440783916),(1207,7261830582517546880698291272990726),(1208,9298240004618901397700),(1209,14905446628856175190060),(1210,108203214755541696914022447),(1212,8195039304452853096163089016373292),(1215,2535600817613557656686692804059165),(1216,14130777965446639697951),(1218,4686022490505305563183),(1220,140204444549313),(1221,15101206673),(1222,139104932921569),(1223,16979435581),(1225,420610109544301462175157514935315024281644),(1226,2576128491667288936085707345477676),(1227,16710811702),(1230,32038674285319895036256262),(1231,123159128408160),(1234,11474167580812160262173),(1235,292173496529775496914805170198),(1236,114362699792517),(1237,11437512798288868728882),(1238,1396163717401862197),(1241,309519165997544756919495245870),(1242,38387859407305049750503455),(1243,14093884491595489198127),(1244,11806488200064608370720),(1245,314471831225602389870454898708),(1246,1441205211435089968),(1247,1693419988264484965),(1248,279808000370424893023302664236),(1249,20771337599841348607198328976205774877),(1252,14905446628856040955950),(1255,1013398437381013534),(1256,7261830582517546880699940540432390),(1258,77380144857960215047700649),(1260,11806425149670295044143),(1261,115457101795695841719599151),(1263,945882908765622199109221318703),(1264,111225861386506744799698991),(1265,124826276857168574034927678),(1266,1117016416672948344),(1267,9150598493085333971064),(1268,139104396026081),(1272,172884213794315999365151217887529065201710),(1273,115457101795695838296924199),(1274,9408956494009484279928),(1275,8560325188629600206982),(1276,1013431975439212689),(1277,2576128482599459764189059174686726),(1279,126456051982423),(1282,108203214782563847118569523),(1284,140754200338633),(1285,38386863053417298511839264),(1287,8781695141206782714022),(1288,1008892084880941089),(1289,1153060608935755985),(1291,11363716799951167463444),(1292,314474553190408538990575878175),(1293,115457101755155196991250463),(1295,1117019159478968419),(1298,1144014372185055295),(1300,51177428023221085793878941840464576518),(1301,549917408791691628220373091261464644419604),(1302,314474553190408538988696821789),(1303,33853833920188962826453008),(1304,8560302670631463428232),(1305,1013423726350557329),(1310,38388006967746293205090369),(1314,12885893184),(1315,13422764118),(1316,11806479192865823432752),(1317,269902968640626434001976442908),(1318,2150170653798176453410861072367660),(1326,139104932995273),(1329,107598678099293235598630980)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1414781910e75 0x111c00a873d01ce 0x563a287070a06 0x39c1a289d50e75) (w 0x1c1c28181bb002a 0x1c1c31c86bb0e8a 0x6464108746802b 0x131a00ac707002a)) (q (w 0x8c3a3426f8916 0xccc14b809685cf 0xb4217cc3ed051e 0x2c1458051128a) (w 0xa3c18f87670816 0x1c5a145c2f907da 0x2a17cc2d10632 0xc8c01c4319863e))) (q (q (w 0xa3c18c82f985f2 0xa2e1f6828b08a2 0x79e0f386090ddd 0xa3c19980190fb5) (w 0x1d5c20282fc8033 0x99a00cc019062e 0x40c1c2426789ce 0xc7e31d830b0633)) (q (w 0xb8619982e105a1 0x322191c4951285 0x34c2a681d1010a 0x1d7c4c982430f56) (w 0x1a7c406862d0a66 0x1adc361816f0c4a 0x10dc35d81ed0d6a 0x241c364801b0d82)))) (q (q (q (w 0x2812042c4990ca2 0x179413d81d108ba 0x18bc2cc857b05ca 0xa7c42286350c5a) (w 0x10dc25c84ab06d6 0x264c3d440d38932 0x34c112815b0382 0xe8c24c808d010a)) (q (w 0x194407987f50d66 0x7b435a86b70d86 0x10dc25c86bb0956 0x241c364801b0d82) (w 0x9341518122810b 0x9ec447845d0762 0x1e5417285e504ea 0x18d4316862f0b32))) (q (q (w 0x70424684370956 0x1ae2091c49903a2 0x178c118829d13f2 0x6c36082e51052) (w 0x1b2435d81ed0d6a 0x17020adc4b9120e 0x106420b81230f56 0x1b0c0e8848d02b6)) (q (w 0x1264066837d0d6e 0x7b435a86bb01a6 0x241c364801b0d82 0x264c313883c8247) (w 0x5be24c84b90af6 0x9340ad87ab1365 0x203424681c10c5a 0x34c09181d10752))))) (q (q (q (q (w 0x1b0421b816f0932 0x7b435a86bb0036 0x1b0c35b89070d92 0x1ae41e986be81a7) (w 0x7c49d8285074e 0x130c0f6833301b2 0xc2c48386c908ae 0xca451982d0803f)) (q (w 0x34c07d863b01b3 0x7741d1801f0112 0x1b0421b81ed0d6a 0x21408083850036) (w 0x7e48386c901c2 0x7c35980d90969 0x7b435a80850202 0x10dc22b84b901c2))) (q (q (w 0x241c364801b0d82 0xa7424689aa803f 0x161c2f283f10d72 0x9f431a862f0d7e) (w 0x1ad43598a250772 0x136435d84ab03da 0x6c36084370972 0x1b22042c9070d92)) (q (w 0x117a069c9070746 0x16642fe816b063e 0x26cc26386270c46 0x137c3d5836b049a) (w 0x1ad435b88450732 0x12e435d84ab03da 0x1b2400d86c1086e 0x2140698499120e)))) (q (q (q (w 0xe1206cc01f078a 0x40c519808905c2 0x243c246863b03a2 0x1afc1f886b9053a) (w 0x1e542f285fd111e 0x364316862f0c62 0x214069849902de 0x1b0c21b801f078a)) (q (w 0x1ad400d86c10d6e 0x241c36486bb03da 0x2163dc8902803f 0x241c36485110d76) (w 0x240a00fc01f0d8e 0x4041c280d39276 0x1aec0f6801f0f0e 0x7e26189070d92))) (q (q (w 0x1aec069c0d30705 0x1b2400f86cd09fa 0x1424069401f920e 0x1aec00f858501a7) (w 0x1b2200fc9070d92 0x34e35d890701a6 0xe0c01f84fd0d99 0x1b044fc832d0f0e)) (q (w 0x1b2c0f686b50036 0x1b3427e80ca807f 0xc0c01f82310fd2 0x1ad436380d30d96) (w 0x241c36486bb03da 0xfe074801f0cd6 0x1aec01f85110109 0xffa01fc9070d92)))))) (q (q (q (q (q (w 0x8c2042c2470156 0x1ad435d812d1316 0x3c448386c903da 0x14441bd86cd0d8e) (w 0xe141c3850909fa 0x1b240f686b5007e 0x1b8c00f866b120e 0x1634106899c803f)) (q (w 0x2634371403f834e 0x2ae48386c907e2 0xe340fe81d90701 0x7b4284839f1276) (w 0x241c3648457003e 0x26a400540cb8dc6 0x1a04080846b11d6 0x14241c6801f0036))) (q (q (w 0xfa069c9070d92 0x93c09683910546 0x126c21b81291092 0x35c0b388e8807f) (w 0xfc36687cd04ce 0xe3407480d30cd6 0xe7c1d180891276 0x77447c86bd0a12)) (q (w 0x1b0c05586bf0196 0x1ad400d86c10d02 0x1aec48386c903da 0x240c22b801f06be) (w 0x2974481403f8d76 0x1b2435d803f0d8e 0x7b40fe403f920e 0x8c2055c9070d92)))) (q (q (q (w 0x1b1c2e88629040e 0x23e435e801b0d82 0x1ae425c8a250d7e 0xfc36586cd067e) (w 0x241c36481ed0d6a 0x3a43ea40cb8d76 0xa14022816d017a 0xfdc19582bb0582)) (q (w 0xcec14c83af0196 0x1ae40ef8139026e 0x18b419f85430b0e 0x23dc45785bb0c6a) (w 0x1adc36186cd144a 0x1b0425581ed0d6a 0x1af400f835f0036 0x29448386c911f2))) (q (q (w 0x125c05586bb0d66 0x2ae01f86cb0d7e 0xb4416a87d31205 0x2ac1bc83750cd6) (w 0x1b2c00f86bb0d66 0x2ae01f88f90d7a 0x11414c828d012d 0x18ec05e833b040e)) (q (w 0xb9413085450b72 0x1004208803b0112 0xb4404f83e50d8e 0xde41ba866b0336) (w 0x6c36086bb0956 0x1afc24b801f06be 0x2ac1d1821b096e 0x7b435a88f90d7a))))) (q (q (q (q (w 0xfc36589070d92 0xa4c1f386c6812f 0xe8c10d80970d9a 0x6c36086bf0156) (w 0x7c1af81ed0d6a 0xfc47c86bd0d96 0x240a04bc9070d92 0x241c36486bb1412)) (q (w 0xfc418e4097812e 0x23e435e809706fe 0x2ae00f89070d92 0xa4c0fb82e31081) (w 0x1f1431685d90d8e 0x1b3428881ed06f6 0x23e435e809709fa 0xfc365801f06be))) (q (q (w 0x6c36086bb0956 0x240a00fc9070d92 0x1aec00f86bf0156 0xfe1068a16803f) (w 0x205a04bc24d136d 0x168c46b40ab82e6 0x22a426f853f0912 0x62c16e40cb894a)) (q (w 0x1ee2069c4a51126 0xbc3ce40d98a1a 0x840f64123903e 0xacc3a583410f0a) (w 0x24ec13187cc826f 0x7d400f4137826e 0x5b60dd89d482b7 0xc140b682cd0fd9)))) (q (q (q (w 0x7fa0b9c50f0d52 0x5b408b817307ea 0x1aa408883050212 0xe32088c15b0a1e) (w 0x444287893b0cee 0x44600f813709b2 0x39a08bc1fb003d 0x4440da41378222)) (q (w 0x44608b81370322 0xc4c3a5837904d5 0x284c3a280d70706 0x134c1fc839f10ba) (w 0x142422484b70e7e 0x1c1c0ee87470036 0xcfc1a381110e7a 0x3b40424137803e))) (q (q (w 0x59c2694085895e 0x1874345416791d2 0x1e844f9881e82db 0x5ce12b84a90f26) (w 0xd5a0c8c1eb003d 0x25fa0cdc56b0b92 0x4fc00f41eb8922 0x6fc0468322827f)) (q (w 0x7d609b872a83db 0x7a0fdc1f3003d 0x141c25b41fd8892 0x1bba112c01f07f2) (w 0x170c00f423183de 0x1cac428811484c7 0x253a08ac4f304c6 0x19d44108707048e))))))) (q (q (q (q (q (q (w 0x99e00f823d022a 0x99c353820b1259 0x12b40f3867501e2 0x1bbc0df801b0e7e) (w 0x9a20f3c01f03e6 0x79c08a84f30d2e 0x45600f844902a6 0x1caa0ebc1d709bd)) (q (w 0x7f400f8343025e 0xe4c4a7412f8416 0x1cec088802103cf 0x4543a5801f025e) (w 0x6c39f82250e8a 0x34050412f83fa 0x4d42cc82271372 0x53c2b285a702a2))) (q (q (w 0x85c4e4838f078e 0x26439e8219041a 0x6fc12482550046 0x10dc38e87410986) (w 0xff4097801b0e7e 0x8439d80fd0e56 0x1d2c0fe88210e0e 0x8943a2801f022a)) (q (w 0xd0c006c01f129e 0x7f4410800d03ce 0x1d1400f81150e96 0x3600d873f044a) (w 0x1caa010c88b09c1 0x232c09b86cf0a3a 0x71c11540238842 0x64c4ea8753036e)))) (q (q (q (w 0x20e4271802f086a 0x1e8445787e310da 0x16442c983c90d76 0x82c13a85951416) (w 0x92428686970e82 0x1cf424981110e0e 0xd7c26981370e56 0x1cac3ea87b901d2)) (q (w 0x12c4471850d026e 0x23bc37780230e96 0xf8c00f40238a1a 0x2661fd801e805f) (w 0x7a08ac3f3003d 0x49c00f412f8282 0x12042458818824f 0x50613a892d0b26))) (q (q (w 0x7a0a7c0190ec5 0xd44265415187fa 0x12ec2d441b78446 0x79e17a8438838f) (w 0x7ce24588390772 0x172a112c36513b5 0x58c3ce422785b2 0x6c39f41638952)) (q (w 0x8ae0ee84ad11c6 0x99e1e783d50ed5 0x191a134c0fd1421 0x3c433d426b81fa) (w 0xa760798664851b 0x7a166c3410cb5 0xfe400f415782ae 0x8ae257822a85ab))))) (q (q (q (q (w 0xefa135c0fb04d5 0x102406f42d9878e 0x13e07f804e81bf 0x1a3a07fc4a3064d) (w 0x129c0ca42e18516 0xb8e24b87ee832b 0x2422091c4a30245 0x12a43cc43038886)) (q (w 0x9fe13f844e860b 0x17fa185c49d0efd 0x41c0374313893a 0xc3e251830e80df) (w 0x1032094c49b0251 0x63c06940ed81da 0x63e10d82e481a7 0x1b4a172c4b913bd))) (q (q (w 0x13d40be431d894a 0x82624c820882fb 0x1f7a18fc1bf0fa1 0x6ec00f4327893a) (w 0xca61ee801e8377 0x7a1a1c3f5003d 0x6f400f435187d2 0x6ce0d9801e837b)) (q (w 0x7a02cc059003d 0x13400f405380a6 0x146028801e809b 0xaf200fc057003d) (w 0x22741804057894a 0x85624b8214857b 0x181a180c403083d 0xb5425b4357867a)))) (q (q (q (w 0x4642e9851106cb 0x1e3412e41198baa 0x175408c835684bb 0xd5e4498a2e8233) (w 0x77c0e2819303e5 0x9241dc82e303c6 0xd043a441df8972 0x18cc2f4831c83e7)) (q (w 0xdd610d893e863b 0x27da1bdc5750b7d 0x86c114437f922e 0x12a40f142298f06) (w 0xf3c3a243818492 0x1cfc17382ff0e56 0xa541e287470036 0x1d141ea872a85cf))) (q (q (w 0x237c00584230072 0x20fc14a83a5052e 0x1f2005c2e7078a 0x21ea01ac081006a) (w 0x98c0a2407d848e 0x153406280a8852b 0x25cc2bc811f11ba 0x15fc10284bb048a)) (q (w 0x2d411d837502aa 0x86c0c781b1037e 0x7ec38486f10612 0x1c7c20881511312) (w 0x1d5400d874f0ea2 0xe2054c4991246 0x1d341f8828f12e2 0x24c04881190152)))))) (q (q (q (q (q (w 0x1d5c49180cd0112 0x14415f40918986 0x7c1bf40c58556 0x1bc2062c0c50232) (w 0x7ec13a852712e6 0x86c045808f0176 0x9c0fe80a90612 0x166406687510e3e)) (q (w 0x3141428a630bbe 0x1d3c4cf89890e12 0x248c3aa84110036 0x1f4c170874d092e) (w 0x1d5c14a80910986 0x96c39d833f0e5a 0x1cb4491875500da 0x96c3ab873b067e))) (q (q (w 0x1cec19f872d02a2 0xa6a048c25b0eae 0x4bc1de40a9892a 0xca414b40c5855a) (w 0x3441a680c8840b 0x4008800f03aa 0x2f407b81390096 0x151c299859303ca)) (q (w 0x1f8c29d854d0f26 0x8fc1bd85710af2 0x1fe405281bf06ea 0x7ec07986f10362) (w 0x12640a889890e12 0x1d3c25587510446 0x1cb449187550036 0x98c3ac4001811a)))) (q (q (q (w 0x7f4396873b0002 0x1cec1a0833f0eae 0x1d5a000c0910cba 0x1c2439d8341022e) (w 0x1e543d081de801f 0x1854306860b0b0e 0x9e44f185908023 0x7f412d87568123)) (q (w 0xd040fd87568193 0xc944cf40d18e76 0xb0c44f82ab0c8e 0xa3c3aa89f7057e) (w 0x1d5c00d828b07e2 0x24743c985910682 0x43ad80d10de2 0x3de064873b001e))) (q (q (w 0x55c03d81830265 0x23240de803d0082 0x1d6201ec005065e 0x29425382af14ba) (w 0x3dc3a683390eaa 0x1d6c00780d10de2 0x1d5c00d874f0002 0x106064873b0682)) (q (w 0x6f401e85890c0d 0x3a41358269065e 0xce40a887550082 0x34437880f70e9a) (w 0xd043ab801b0e9e 0x324000875b0e76 0xcfc39d4001801e 0x24b2000c0010e5a))))) (q (q (q (q (w 0x6fc12482b9016e 0x14400f8606801f 0x1cec000833f0e5a 0xf621b816e8003) (w 0x2932020c213142d 0x137c3d687c50eea 0x12e4252838f10a6 0x107408e839a8193)) (q (w 0x107442780d18932 0xb4207bc4990442 0x1a841c34133828e 0x1ac168413990b2) (w 0x262c01a807f00be 0x7444ba815c806b 0x128c37a406b8082 0x34446e4147893e))) (q (q (w 0x576336874481a3 0x13d4214817d09a1 0x4fc1dd416f888e 0x2592017c02f088e) (w 0x1b3c1c5417d8856 0x75627b88591276 0x174a0efc2131121 0x462026c04d00a6)) (q (w 0x3fa003c0070012 0x70441740098142 0xc601880ac80a7 0x1f404e847d134d) (w 0x2b60468219037e 0x99c1e3814f0e69 0x27423141e58ed6 0x98e1db8742848b)))) (q (q (q (w 0xabc131808f06c1 0x86c12484a90572 0x5a2131c0fd0932 0xdd411f81ab0026) (w 0x1d0c13d81e1102e 0x86c2cc85870af6 0x912009c1bf0932 0x9d20b4c1bf095a)) (q (w 0x17408c41e18fd6 0x1340838077006a 0x20402f82d0806b 0x13408389e5006a) (w 0x1e0c24c8228806b 0x129421b81d6809b 0x1fc43d080c880bb 0x20f41d0855080bf))) (q (q (w 0x7bc37e40778832 0x3261b887d88103 0x75e256843b0be5 0x8a624c87ff127d) (w 0x99e10982210ac9 0x9a610d84991165 0x88c046882d127d 0x996003826484d7)) (q (w 0x30213cc0070c3d 0x1c05340c1800e 0x8b6003822c814f 0x8ca14ac00712bd) (w 0x1c2744233800e 0x6e600381b8852f 0x5ba0ffc00703fd 0x2741354007800e)))))))) (q (q (q (q (q (q (q (w 0x45608a84b682df 0xa1414dc0591461 0x1ea43de81b68557 0xafe14d810c836f) (w 0x88c3d487bd111d 0xb7c16d878e85c3 0x1a32089c35b0226 0x1c543a387830222)) (q (w 0x10403b87d885cf 0x126422a86270af6 0x17840c5816480ef 0x1704046822300ee) (w 0xf1c20884370972 0xb6c16b878e80ef 0x1dcc392807682cb 0x10441e3838f02ca))) (q (q (w 0x1de24c8785086e 0x12e414f836b02d9 0x176443385ae85af 0xd9c3d582930c5a) (w 0x10441c782d700ee 0x1d1c2cd80190ec6 0x1de3c284b90932 0x104425c819d0101)) (q (w 0x24ec1c242938ec6 0xbfe084835f05af 0x1c0c33d89570d09 0xbfc04083258212) (w 0x1dcc39285c105a6 0xca633287570f0a 0xcbe4d685810f8d 0x15ec3ca86930335)))) (q (q (q (w 0x18d4316825704a6 0x10f41b587c502c6 0x1bf40528329058a 0x643b1829303de) (w 0x12e43a3859b0ee6 0xb9c38a83170f0a 0xf0a0b1c77d0256 0x1bf419282890072)) (q (w 0xd9c49d866503de 0x1dac1a88163069a 0x1d1c18b875700ee 0x1e1409582e70e2a) (w 0x159c1aa40778efa 0x59616f816482c7 0x66e1a4836302c5 0x3e410c808d1455))) (q (q (w 0x59408985a902c6 0x16c42da40f98936 0x9cc07d8315019e 0x69c44b8955137a) (w 0x704430899d049a 0x16642d785e50bfa 0x18b431786310546 0x12fc3d5816d0c6a)) (q (w 0x4a40cd813101f2 0x10dc24d838f02ca 0xcf42d98354819f 0x179c260863112f2) (w 0xa7c16c836b02da 0x4a40b280cf0592 0x643b1849b071e 0x79421b812b0566))))) (q (q (q (q (w 0x1c943c180290ed6 0x1e143a3859b0ee6 0xcf43bd8756819f 0x16640b5864b01f3) (w 0x643b1888f0c4e 0x1e1410d86c50cf6 0x130c28c812b0e8e 0x1df403b80cf04da)) (q (w 0x19ec196831880ef 0xd7c1b1836f0eae 0x19ec08082d6819f 0xd7c1b1836f0eae) (w 0x6b418881248227 0x279c18c412581f6 0x17ec4fd84e482c7 0x4a41c780fb035a))) (q (q (w 0x21bc2c64165886e 0x19ec146824f025a 0x594325832d02c6 0x1d7c0d68090825b) (w 0x44c2d4864b053a 0x1dcc392836b019e 0x1f62048c0190ec6 0x93412187f105b2)) (q (w 0x3ec0b582770b22 0x4ec151868a819f 0x211c31781a70bca 0x1d7c18a88f30b1a) (w 0x158c2d4855f0b6a 0x74209dc4370b5a 0x122c2bd833b016e 0xc740b685eb0a56)))) (q (q (q (w 0x33c09d829f05b2 0x166c3b987250122 0x4a424d82b303ca 0x1e1419c833d086e) (w 0xa43b580190ec6 0x11cc50d40918e8e 0x192c19681630cf6 0x2441698413024a)) (q (w 0x1e14014876b086e 0xcf400080190ec6 0x263c0b240918e8e 0x643b1859b0ee6) (w 0x8643328113041a 0x58a05bc7470f0a 0xa7c424867b009e 0x2dc325813b065a))) (q (q (w 0x4a415987730e4a 0x44c21b80190ec6 0x1d1c3c282190cca 0x104c09640b7804e) (w 0x1b401380b705a6 0x83410c86650226 0xcf419c80010122 0x4ac00c87630252)) (q (w 0x10dc0f2859b0ee6 0x1d1c3c180290ed6 0x24617387850efa 0x2de4ce824d13b1) (w 0x2dc0e5898f1219 0x21842d782a30382 0x126c1c7812902da 0x17642f280190ec6)))))) (q (q (q (q (q (w 0x18b431787350b32 0x1eac19f81310c6a 0xb9c04884bf06ce 0xa43b581e5086e) (w 0x1e143be87730f06 0xcba048c7470b36 0xdac4ca896b087e 0xc9205bc2210426)) (q (w 0x94c08e87d3132a 0x26b440b80890eae 0x1c941148173067a 0x12e424c87470ee6) (w 0x199404080190ec6 0x15ec2c3861b0526 0x643b1883b0c4e 0xaf2067c7850972))) (q (q (w 0x88449980b70d4a 0x161c3d080cf0102 0x1d8c41d86270c36 0x166c3b987250032) (w 0x1dc3c284b90e8e 0xc9205bc0910efa 0x1bf419e875705fe 0x1d1c149866503de)) (q (w 0x24400c877d0f0a 0x1c5409580b705a6 0xb1c0678714816f 0x27c04d80c2819f) (w 0xf0c01382a70676 0x99c2b485a50a9a 0x1e443d0834b032a 0x643b1883b0c36)))) (q (q (q (w 0xd9c16484b90ee6 0x88410982b30e8e 0x4ac06782230cca 0x1dc3a3859b016e) (w 0x26e3be87850122 0x53a061c01704fd 0x1eac31687950f96 0x1d1c04d812b016e)) (q (w 0x1df43c2809100ee 0x4ac07c87468137 0x19ec2cc816b0c96 0x16f428c87a50c4e) (w 0x126404d826d0436 0x1e1403b80910986 0xda03bc77d0e8e 0x22433281330446))) (q (q (w 0x4ac01d86e70f3e 0x1d1c01487830932 0xde38a80770a0a 0x9ac02283510585) (w 0xa2407481090cca 0x14143a380a50272 0x1d5c01b89f51276 0x1c5403b86fd062e)) (q (w 0x1dac01487830256 0x7bc38a40378e8e 0x34201bc0370123 0x9443c985dd010e) (w 0x1242b885770af2 0x88c13587a90476 0x2240f886650c96 0x3a43d981090216))))) (q (q (q (q (w 0x1d5c28281390076 0x7943b1838f067a 0x1df43b987250032 0x2940df83ad0e2a) (w 0x1d1c01b82e70932 0x1bf201bc0770256 0x18f201bc0370122 0x27e433240879276)) (q (w 0x2d413080630c96 0xec3b180890822 0x19ec1bc81b50032 0x1e0c24c821b0362) (w 0x6c414a867a80c7 0x18c3a387cd0416 0x1dc3be87470dfa 0x18e18b8757006e))) (q (q (w 0x5f442e80d71025 0xa5c13289f502ce 0xa427b87cd0d46 0x1d5c01b826d0e8e) (w 0x24603b8063062e 0x68c0d680350c95 0x14d413d40358efa 0x2d61bc83188137)) (q (w 0x4fc2b080b103d1 0xa8c02540b186a2 0xe3c0aa83b5023e 0x2c43b5888903ca) (w 0x159429c855f1142 0x2f411e824b0356 0x27c451827504f6 0xcb405a867b051a)))) (q (q (q (w 0x192c2c985450bc6 0x2242088261031e 0x6d400c803b0ec6 0x1e0c24c821b067e) (w 0x1dcc03181dd0122 0xdc03b877d0e8e 0x1f5201bc3170eae 0x1d5c3d980370a2e)) (q (w 0x4ac0708715062e 0x55c0a482c08097 0x3ac37e816f008a 0x10cc0af818503de) (w 0x12c33d89690512 0x199414581110f06 0x6ec23c8905114a 0xc5c3ab85170656))) (q (q (w 0x6d401b80990e2a 0x1b8404040638e8e 0x19ec03181b90f0a 0x88c04684990096) (w 0x6d401b88a50cca 0x1d5c08887830e8e 0x270a025c715062e 0xdac2de82e501b6)) (q (w 0x1e843ca821b06ce 0x1042a385970a86 0x1ea42438499011a 0x352031c5450fc6) (w 0x16b41a986250a66 0x1de10d836706d6 0x12e42de8a4b098d 0xb2c02d80768103))))))) (q (q (q (q (q (q (w 0x58c325405b8a46 0xd9c11b805a80ef 0x184450f405b86d6 0xdc0e187e50a6e) (w 0x23402582190256 0x11c024805a8123 0x1dc0468063066e 0xa2414887630122)) (q (w 0x19ec2538963051e 0x12e424c832b06de 0x1e0c0318337008a 0xd7c1b1875701b2) (w 0x1c943b980370256 0x12c14e8665011a 0x4ac01b80990e8e 0x16e28e8756808b))) (q (q (w 0x1d1c0228785067a 0x1161af812b006e 0xd7c1b7871b0cf5 0x1d1c1b187570656) (w 0x11601b812b008a 0x1143c2831700b5 0x11601b812b06be 0x1e1433d849b0721)) (q (w 0xa2c4fa89e70ec6 0x4ac01b80d9084e 0x2340258219008a 0x16e18b87570cca) (w 0x28c3ec82a10675 0x36c514841b069a 0x63c1d487910b2e 0x15142a185470fc6)))) (q (q (q (w 0x1daa031c08d0432 0x103c23b885307c2 0x10d40d18353069a 0x210c2de82e311ca) (w 0x1e842c986270f8a 0x1c942b887e30af6 0x1d8c18b87570656 0x166c01b812b0516)) (q (w 0x245412184b90e8e 0x16c3c184990f0a 0x2340258219053a 0x210a03bc0450cca) (w 0xb40d7833b0b6e 0x28c2b680bd008e 0x1dc43c8a290a42 0x2454126824300c6))) (q (q (w 0x1dcc39287850b36 0x86414e804508ae 0x1264332808d0096 0xa2c3b1805b0f06) (w 0xb601b812b0e8e 0xa2402dc0990535 0x1ee41bc89f5021a 0x1d5c01685010272)) (q (w 0x12c1368037062e 0x110c0d2402d8256 0x148c29385650ebe 0x19c1c840498092) (w 0x27d41c487850cf6 0xcac06c850d084e 0x1d8c24d83170eae 0x12c01b87830516))))) (q (q (q (q (w 0x18e01680450256 0x279c144809905f1 0xcac48983850fca 0x13408080370256) (w 0x18c261804b008a 0x13618b8757005a 0xe2031c9130231 0x27d414483c30132)) (q (w 0x1d5c195804d0a3a 0xb40958037062e 0x9d40d4875e809b 0x11e023804880cf) (w 0x154c25f84c1018d 0x27c127859103c2 0x192c105854b00ce 0x134c29185270cf6))) (q (q (w 0x143401389e7040e 0x1dcc392827901b2 0x1263e980cd0e8e 0x19e08089e70709) (w 0xa34024814b0f05 0xcac3e980670cf6 0x1e142cd83170eae 0x4ac02580370e8e)) (q (w 0x23c044802d008a 0x1472016c04d0116 0xc5c3ab87d313ea 0x4ac0268089005a) (w 0x141409c402d806e 0x223c4028380806f 0x1262268a0e808b 0x4025c33d1029)))) (q (q (q (w 0x1cf41f8893c809b 0x6fc0db840f0822 0xb400687490dde 0x1de0fd802c80cf) (w 0xcf4026874500ce 0x13419e865a809b 0x54c016404d8002 0x19c08b853080cf)) (q (w 0x262c4154091805a 0x131c1b589b2813f 0x189c37c87ab0756 0x7442b8857b0f42) (w 0x10dc0df8499130a 0x27c32240a38972 0x164c27e867502d6 0x12643f1874b00fa))) (q (q (w 0x1bbc0a2893f0106 0xb400d800d0e7e 0x3cc046821906fa 0x9240b38738813f) (w 0x1bb405283ff047a 0xdf40a28509067e 0x27c4ff80f304da 0xb400d804d0122)) (q (w 0x2de19f87308163 0x21a447281150a49 0x1e4c31384fd06f2 0x15c42bd87390ce6) (w 0x29449f8083010a 0x2c405b833f0dda 0x134016801b013e 0x216048808d0432)))))) (q (q (q (q (q (w 0x21400ec01d0e89 0x54425b408580ee 0xdf40a28509013f 0x2c6042804d005a) (w 0x1bac111808d0145 0x6c38689350e32 0x54408b87070dd2 0x1dc15982eb005a)) (q (w 0x1de058804d010a 0x66437780f50e95 0x1bd41f5876e8147 0x1bcc0418764816f) (w 0x1de4390826a818f 0x20c052823f088a 0x43a067c0f3037e 0x1c043fb803d0546))) (q (q (w 0x9d444b80cf0dee 0x47c2c9857f0bc6 0x5541848261031e 0x31c1c783c70822) (w 0x23407980b703fe 0x88c24c84c30566 0x28c4ff86eb04da 0x544026801b126a)) (q (w 0x1dc0588085005a 0x24d41f58780807b 0x2c4026803d0df6 0x214016815100ee) (w 0xb201ec02d03f6 0xcfc32d4077822e 0x21404f8658810b 0xb41be81450a12)))) (q (q (q (w 0x19a204fc03d009a 0x7ec49a86550106 0x1984042865902a2 0x1dc32b802d0036) (w 0xf4331804d013e 0x360068748807b 0x32026c33d0001 0x1de000802d067a)) (q (w 0x21614789710585 0x45426980d710b9 0x161401e839f0a12 0x19a03bc077005a) (w 0x14408c409f809a 0x54404280a3803e 0xb4418d84d4810b 0x10ec2d0404f809e))) (q (q (w 0x1fec212811f03ee 0xc242ef85eb0c4e 0xe3c1e3841102aa 0x1cfc377873d0026) (w 0x1264016801b0e82 0xcf437580fd0436 0x12c15981fb010a 0x1dc04f84c3005a)) (q (w 0x1b2009c6af0002 0x54401e8059009e 0x3bc0b4404b805a 0x13f4469806f0cea) (w 0x6c39f80830e96 0x86c01e8013005a 0x234c39c404f80ee 0xcfc39886730106))))) (q (q (q (q (w 0x45c00d804f0362 0x86c016803d0026 0xca037c0770122 0xb2048c24d0486) (w 0xcfc400409f932e 0x1be016806f013e 0x253404fc95705a1 0xaa41af89cf0ce2)) (q (w 0x1c343878719033e 0xacc00d86e90e16 0x1d74022876e8163 0xc4418681c6808b) (w 0x6b404d8829063e 0x193a05bc21b01f6 0x104418480b70096 0x31c3bc867d078e))) (q (q (w 0x2940d880450106 0x6c0df822b009e 0x24d4058821b0dd6 0x130c042811702a2) (w 0xf4009806f03f6 0x242022c077005a 0x1fdc13e85e10612 0x1bd437b86f30e02)) (q (w 0x24d4058821b008a 0x5440fd8085022e 0x1dc261803d0036 0xf6037802d0026) (w 0xadc157401d803a 0x1bec3c080a50492 0x12640a881fb126a 0x86c00d87690956)))) (q (q (q (w 0x1d1400e82b305d6 0x1dc0168013007a 0x98c1a782688027 0x1d0438e899701fa) (w 0x76033802d001a 0xb5400e83ef0e75 0x1d2a00ec02d0026 0x4c16a801d09f6)) (q (w 0xd94009401d805a 0x1444026403d805a 0x74009802d007a 0xaec01c82b08027) (w 0x15943a98008803b 0x260ee86eb0026 0x5ea016c1230ea5 0x444383403d82ea))) (q (q (w 0xec401983b2808b 0x11602287488067 0xca025c3470025 0x1ac52481a708b6) (w 0x9bc0e8404f891a 0xca033c013092a 0x127c245848d044a 0x543a5406b886e)) (q (w 0xcc452581de802b 0x19a037c013092a 0xfa033c22102f2 0x256201fc013092a) (w 0x85c00984950156 0x125423784b280ef 0xe3c07b40838026 0x70410881d0810b))))))))) (q (q (q (q (q (q (q (q (w 0x1cea048c013092a 0xb42964045808a 0x462016c0130492 0xd1411340ab840a) (w 0x26d423282ef06da 0x278421f8097049a 0x25e0d38013092a 0x2c600983450089)) (q (w 0xd4409f805902ad 0x46c09586ef0c8a 0x1a540b581cd0346 0x15ec2cc84b10432) (w 0x4c24a84b30c2a 0xd441ae8062816f 0x31e095865b0dde 0x12c406380f3016d))) (q (q (w 0xb405bc013093a 0x18542bd8587007e 0x4c24a849d0966 0x9c13c812a805b) (w 0x22c05d81590a4e 0x25c0168089011e 0x184c2cc87a10bfa 0x127425986150c16)) (q (w 0xb600984950962 0xd4449b80a30585 0x4ac35184cf1276 0x1d2c4b284f70a7a) (w 0x2c43cd8749005a 0x12c422b83450002 0xf04168402d8026 0x109c011813f012f)))) (q (q (q (w 0x12c409587450132 0x4c1a280010096 0x4c016879b0e92 0xd74055402d8e82) (w 0x3461a28012819f 0xab417e886502b9 0xf1448981190146 0x25e213809681ab)) (q (w 0xf443778745027e 0x864079873d001e 0x1cec06a82cd03fe 0x125424e80d1008a) (w 0x1c7401683c50026 0x1d24025872b0e7e 0x1d2c060870681c3 0xf44067873c8183))) (q (q (w 0x1d2c1e280070e8a 0x19d40cc807c800f 0x29c06a80e90416 0xd1400081d50f9a) (w 0x1d2c06080070dde 0x1cfc395874901c2 0x4c24a871d005a 0xd4406740078096)) (q (w 0x4c1a08006805b 0x3c05d89ba800f 0x3e00984a3092a 0x29c07482450ce9) (w 0x6ac007874b03aa 0x2c401182170e8a 0x6fc25183450002 0x12c0e4800703ba))))) (q (q (q (q (w 0x3e009879b0052 0x2c637781ef0e0d 0x25e1a280970001 0x3341e881ff0e79) (w 0x25c3a280c7016e 0x4fc1a8804b0962 0xd1400080290dde 0x25e01480b10026)) (q (w 0x25c044835d04f1 0x25e01486ef06a2 0x29c0ff8937057d 0x4116896503aa) (w 0x9940f7867f068a 0x3c37780970e96 0xd4400381710052 0x4c3cd804b0392))) (q (q (w 0x7fa003c01303e6 0xd043a0400f87b6 0x4c1a080448053 0x11c01880bc808b) (w 0xd5c019852909b6 0x70c03580d30ebe 0x1a5413a848b091a 0x36c19180ed0122)) (q (w 0x23410c80f303da 0x18542bd85490b32 0x182c3d087410fe2 0x4c24f84950966) (w 0x138c24486528063 0x9243a083b90196 0x25bc22082a4808f 0x15742b485a70066)))) (q (q (q (w 0x16942e6406b8a7e 0xec417988d706e6 0x138c4da8489097e 0x110c069824d09be) (w 0x12cc30587a10fe2 0x246009849f092a 0x73a035c87900d5 0x247403b80470046)) (q (w 0x15ec2c3859903ba 0x182c3d087f10c2a 0x4c24f84950966 0x1de1a182fc808f) (w 0x18542bd803f00d5 0x1254259860b0fe2 0x1ae1c78013093e 0x168c168837713a1))) (q (q (w 0x22400187d30aba 0x9c03b873d00d6 0x196c48980a30232 0x182c3f8872b0062) (w 0xa424f84950966 0x114009825b008e 0x242001c0130682 0x4c02280030682)) (q (w 0xe025800701a2 0x201c1a089e90e89 0xc1e483cd04b6 0xe00380d10026) (w 0x1caa018c91f0025 0xc400140478682 0x35c23381668007 0xe0c36788cb0fa6)))))) (q (q (q (q (q (w 0x13dc0ea81871276 0xd043a589650f9a 0x9b4009825b008e 0x34400183ad008a) (w 0x4a001c0070096 0x972001c00303e6 0x1e00984950082 0x19a018c3431241)) (q (w 0x18343ca86150af6 0x141408281f8808b 0x19d4395873b0e96 0x229438340678e0e) (w 0x15ac2d5848e80d7 0x11643d081730756 0x112c2b8857b0832 0x88c266819d05c2))) (q (q (w 0x12e4009849d092a 0xd442e24077837e 0xac05e40918e56 0x159400480a101fe) (w 0x185421f85870a92 0xf4442d89bf0402 0x88408d80910822 0x1254020894b080e)) (q (w 0x1cfc0df849d0e3a 0xc8401c40098026 0x1cf4183828f0156 0x1cac00983d1078a) (w 0x439f80030986 0x196a015c04b01a2 0x4f4013872b00c6 0x1594004855f0172)))) (q (q (q (w 0x84c2c3857b02e6 0x112c04186150c16 0x6fc03b802b0966 0x12e424e804b092a) (w 0x19c05880130006 0x123a004c0d10096 0xae1eb85ed0506 0x15ec0158395091d)) (q (w 0x88c266819d0896 0x12e4009849d092a 0x1ac32d402b837e 0x344000804b0e56) (w 0x10401583588083 0x19c001800905d6 0x26009804b01a2 0x273c015c7d3013d))) (q (q (w 0x1cac39d865b0cea 0x24044808d0096 0xc439e400981a2 0x101c018c11b0e56) (w 0x104420786150af6 0x1fc414084370402 0x127c24a84b30c16 0x74a020c013079a)) (q (w 0x1c3ba848d0062 0x80420784110082 0x15ec21b82390502 0x1fc430687950c2a) (w 0x12541e684b30c16 0x1e0338013093e 0x1cac38380750ce9 0x1c018c2eb0002))))) (q (q (q (q (w 0x6fc4c283de800f 0x182c3d086150b0e 0x10dc140883d0162 0x1c045808f0972) (w 0x1e54025800301a2 0x12cc30587f10c1a 0x2424f8495079a 0x12c03380310026)) (q (w 0x106c44d400781a2 0xd0400340098d62 0x1e00980290026 0xf442b585ab0b5d) (w 0x20f425983d900de 0xdc43ca860b0c6a 0x15fc3c9858706d2 0x9644998703061e))) (q (q (w 0x4c24e8495037e 0xf4418540298972 0x2c2018c0130822 0x1c06880030052) (w 0x6ec3f940298e3a 0x10d4395832b0e0e 0x12cc3e38001078a 0x1e4c2c3860b0c6a)) (q (w 0x127424a82591266 0x10617583590026 0xc009804b0052 0x2112014c00701a2) (w 0x1e8441e8723046a 0x182c26287950fe2 0xf3411c84b30c1a 0x127424a8457086e)))) (q (q (q (w 0xa402084b90026 0x34400180130096 0x2c39e4007800e 0x88c22583d1060e) (w 0xdc084865b0332 0x12c39584c30e96 0x34400180130e76 0x1c38380150462)) (q (w 0x1e00983410e82 0xfc022804f03a1 0x166410d8495031e 0x182c3f886150af6) (w 0x9b4306879501be 0xaa005c013079a 0xd0400940158202 0x19d400a81988053))) (q (q (w 0x1cf2015c72b0112 0x254c199830702c2 0x4c025872b0fa6 0xc003821b0986) (w 0x20201bc0890052 0x7843ca836906e2 0x5fc12785930806 0x86c24a80f10cce)) (q (w 0x12e4009849d011a 0xae025802a807f 0x1d2c3e986cf0a39 0xac01f872b0e8a) (w 0xc025871d006e 0x224014800701a2 0x202015c0d10002 0xda41b887950e3a))))))) (q (q (q (q (q (q (w 0x5fc1c885930806 0x86c00984950cce 0x2640a182d0806f 0x7e44ab80a30a32) (w 0x12c432d86750202 0x1cac26c826d0986 0xc0201bc013006e 0x1e540e6878d072e)) (q (w 0x14c1b487a10fc6 0x28642c8859305be 0x5fc127839101da 0x127410d84950cce) (w 0xfe07984b90026 0xa4007c00f0e79 0x2bc4b083268083 0x50c1dd801f08da))) (q (q (w 0x8bc1a8838305a2 0x10401887450656 0x19d439f813f019a 0x3cc15c86ef007e) (w 0xdc38e821b092a 0xc06880070056 0x13e01480130096 0x50c00f80af03d1)) (q (w 0xd7c0f082d1047a 0x8bc0278013093a 0x4fc02080310e8a 0x33425c873f06a2) (w 0x125407982b90dde 0xfc33a821b0026 0xa438e80d1006e 0xc003802b0096)))) (q (q (q (w 0x182c121805e803f 0x1654042834d06a6 0x12541e4860f0966 0x12e4009849d0436) (w 0x1d1410482fa8063 0x1cf41a1828b051e 0x1c7424e801f0062 0x34401b80f30e82)) (q (w 0xac00984950096 0x1cac0148003000e 0x34400080290096 0x12141558644803f) (w 0x125420883d104c2 0x3c018c21b0026 0xac003800306a2 0x1cac068873b0e8a))) (q (q (w 0x2a007c0290096 0x12841e684b30896 0x14743a2800f0e7e 0x86c24a867506f2) (w 0x1d2c0158003000e 0x12c39580d10e76 0x2e014801f0026 0xbc00e82890d9d)) (q (w 0xcac14582cf0a3a 0x1234019401d8132 0x1fc44e081d1005f 0xd4c0c682410af6) (w 0x18543058045069a 0x12cc05481eb0c2e 0x3c39f84a1079a 0x2b4377801d0e8a))))) (q (q (q (q (w 0x130c24a874b0016 0x1d0401580030436 0x1cec025872b0e3a 0x4c0688029003e) (w 0x2e00380f3019a 0xd4401680310e79 0x1f4377801d0e8a 0x1254043867501e2)) (q (w 0x130c3a580130436 0x74422d802e801f 0x9042bd818f0fe2 0x18343058045034e) (w 0x12cc30b85950c2a 0x3c39f84a1079a 0x1f4377801d0e8a 0x1d2c043867501e2))) (q (q (w 0x1d0410d84c3092a 0x1cec005865b0026 0xa4015801f0e56 0xc02580d1000e) (w 0x1e1a280008007 0x258c30882910231 0x56a005c0990146 0xc0c8400f8006)) (q (w 0x11c1a1880e8027 0x761a38003024e 0x4aa00fc00303f9 0x6600f801d0032) (w 0x24a00ec9a511c1 0xc0ec40298006 0xb600180948057 0x1052017c0030241)))) (q (q (q (w 0xc11940318006 0xde00180548067 0x85201fc0030861 0xc0ed40418006) (w 0x1164c0886a8007 0x1ebc107821d03cd 0x1c52023c2f70e22 0x17f401e404b801e)) (q (w 0x91412a80cb0b06 0x23cc245837111aa 0x3c412484a90fae 0xf621b809d060a) (w 0xb72027c1450f05 0x12a441a848b116e 0x156003874680a7 0x152016c02d0231))) (q (q (w 0xa02ac33d003e 0xa419980610306 0x17e1a989f08007 0x1d8a000c0550001) (w 0x6439e4055803e 0x56014801480c3 0x6402a834100c1 0xf24249800880c3)) (q (w 0xda402387d90013 0x1ebc388889305ea 0x1e842ec824f0c32 0x18542cc85f50c16) (w 0x12cc306879505c6 0x18425c849d0926 0x240e28056808f 0x11c071801103c6)))))) (q (q (q (q (q (w 0xb8c2ec86150b0e 0x92425c860d0f2a 0x12cc30587a10f92 0x2624e80610926) (w 0x1d2400081dd0045 0x196c3db89488023 0x185433a8599002a 0x127400084b30012)) (q (w 0x1d0438e80610926 0x1cfa004c7070492 0x400483c90016 0x12c4095801100c2) (w 0xb413c4009801e 0x2400986ee8023 0x7c3a340098e8a 0x10740c980c88047))) (q (q (w 0x1fd40f08353069a 0x28b42178197003a 0x3ac24b84b9043e 0x8a00ec259013a) (w 0x8e1a080098012 0x279c08681890341 0x241423c800500a2 0x109c00880d90faa)) (q (w 0x1cd40d9832b0132 0x143409b80330062 0x6400986fd001e 0x3740398002800b) (w 0x2fc2b78029035e 0x82c10e86650a7e 0x11421780210316 0xdbc3d386c5003a)))) (q (q (q (w 0x129c030867b051a 0x2405287250ee6 0x782001c4b90492 0x10bc459819700be) (w 0x129c332829d043e 0x92439287730012 0x7603084970972 0x74010c0150369)) (q (w 0x2405280010606 0x6d2018c0610972 0x1dac00080338016 0x1e0c0018031008b) (w 0x1c540008009000a 0x8c00986fd001e 0x87c22187f48063 0x1cd400a8665003a))) (q (q (w 0x29403080010796 0xc02284b90012 0x400480050f06 0x4c37e800f0e2a) (w 0xe00f80310046 0xc00483410ef9 0x640fa4003803e 0x1d4c01380108013)) (q (w 0xf40d381ab0406 0x1a6430c809d0a3e 0x2409b874101e2 0x18542c380010e92) (w 0xf44259860b0f42 0x343a384930952 0x7600c80030e7a 0x1a4079883100fd))))) (q (q (q (q (w 0xcb40088015059a 0x166400e86750206 0x12cc322861500b2 0x2424983d10eee) (w 0x400687490e8e 0x924254873d0006 0x41c1c3400d8032 0xc4c1af86450f6e)) (q (w 0x14641e887110eee 0x115c00084d90e8e 0x130c12484a904da 0xc0068411092e) (w 0x7da00ac0190e7a 0xbb42ec81d7056a 0x1740d5862d041e 0x17dc314879704fa))) (q (q (w 0x10dc1e3838f147a 0x104400a801b0e7e 0x1cf4001800d0972 0x1bbc00c82490e82) (w 0x1564017400d8026 0x3c38340158a42 0x5c00a400d801a 0x6e1a0800c802b)) (q (w 0x1a4200ec01900aa 0x10c31a80650aae 0x19ec059836f1436 0x6c37e800d0006) (w 0x1a4196862a8047 0x139444f81a30c96 0x44f183350b22 0x10dc124801b001a)))) (q (q (q (w 0x4d414c80230006 0xe3c02983050762 0x92400e84a7086e 0x115c01b829d014a) (w 0x4dc39a80110006 0x400d800d0dfa 0x1f8412f40238032 0xd4415680c50582)) (q (w 0x794011402780a2 0x4402880270ed6 0x7c37e81370e6a 0x6400080030036) (w 0x401a87a68023 0xc00d800d08ae 0x8c010867a8047 0x36006801b0002))) (q (q (w 0x199414e821f032d 0x7c37e8249001a 0x13c20884970972 0x41be801b0022) (w 0x12a000c01d0006 0x4c00f80010036 0x6440387628003 0x1c3e6874a8007)) (q (w 0x1bbc33a89510416 0xd04006c0010e92 0xde401f80088023 0x1d24377874b000e) (w 0x441a080010032 0x51c4df86150b32 0x1e00183c9075a 0x143ab40098e8e)))))))) (q (q (q (q (w 0xcf40044005867a 0x1f34015803a8023 0x1e1400280110eae 0x400387830012) (w 0x7dc3a240058256 0x1f4c16882850d06 0x43a580290666 0xb6c00b8286800f)) (q (w 0x10440fb890d0082 0xde42cf851d0e8a 0x9c40bb867512e6 0x3cc42187891292) (w 0x1d2c003865b0f6e 0x1d0424b838f04da 0x18342ec86150b32 0x415983c9137e))) (q (q (w 0xc1d68147000a 0x291c1a2873b0dde 0x83c11f8274800f 0x1c4174807a8013) (w 0x16c0de818108f6 0xcac04c810d00b2 0x1c3a340118032 0x50200bc341000f)) (q (w 0x147200dc77d0822 0xa43e9803b0d42 0x27d41448038803b 0x147404c81390022) (w 0x91c00d85010656 0x87c136867b051a 0x130c3c2801d0cca 0xd3406140118002)))) (q (q (q (w 0x53434e831105e2 0x164c04d80790fe2 0xe3c0b581ad0b22 0x6e20883c7043e) (w 0x6c325832d0169 0xa741bc851d0efa 0x13400e86650022 0xeb444480050006)) (q (w 0x1bf405287850ee6 0x41598007002e 0xe0098007036a 0x161a080010e95) (w 0x1d14051802500d9 0xd44014800b0fa6 0x53400a869c800f 0x104410f80e5034e))) (q (q (w 0x176407988430012 0x29c00640098f2a 0x18342cc80090e92 0x1d141e884b30c2a) (w 0x1cec003865b0016 0x1437788e3068a 0x124c001873f0e82 0xd0407380190e7a)) (w 0xcf4003c747000b 0xc019876a8013 0x140048757000e 0x17))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,127),(1,16643842113),(2,136351656648769),(3,136351656362049),(4,136351656452161),(5,136355616571457),(7,193),(9,183),(15,249),(22,1220742),(29,9408920465210988462200),(36,9408884439712907468966),(37,16643981376),(40,13490004103),(151,15503515783),(218,16644636759),(360,1687756),(424,15638257865),(1008,1044947826982305928),(1314,12885893184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (w 0x14402487e105a1 0xec016812f055a 0xc3b5878506a2 0x1400580090eae) (w 0x4c00381b50002 0x3c5228001803e 0xf80010096 0x0)) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h20 h44 h64 h76 h92 h105 h106 h110
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u107 := (R u121 (R u106 (R u105 Z2093 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2100 105) 106) 121)
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1449 21),Z2696,Z3832⟩,⟨Z405,(R u37 (R u1 Z1672 1) 37),(R u57 Z2918 57),(R Z3982 u20 20)⟩,⟨Z807,(R u101 Z1995 101),Z3298,Z4064⟩,⟨(R u85 Z1107 85),Z2471,Z3575,Z4164⟩⟩,⟨⟨(R u65 Z68 65),Z1518,Z2790,Z3876⟩,⟨(R u12 Z520 12),Z1783,(R u57 Z3002 57),Z4004⟩,⟨(R Z904 u20 20),Z2048,Z3319,Z4092⟩,⟨(R u85 Z1171 85),Z2583,Z3641,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1556,Z2823,Z3903⟩,⟨Z619,(R Z1869 u108 108),(R u57 Z3118 57),(R Z4027 u20 20)⟩,⟨Z972,(R u44 (R u12 Z2233 12) 44),Z3428,(R Z4127 u107 107)⟩,⟨(R u57 Z1242 57),(R Z2645 u123 123),Z3742,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z296 u69 69),Z1583,(R Z2881 u64 64),Z3954⟩,⟨Z724,(R u101 Z1932 101),(R Z3234 u64 64),Z4046⟩,⟨(R u85 Z1061 85),Z2385,Z3517,Z4144⟩,⟨(R Z1363 u28 28),Z2679,Z3784,(R Z1363 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1481 85),(R u37 (R u21 Z2720 21) 37),Z3854⟩,⟨Z459,(R u106 Z1749 106),(R u57 Z2923 57),Z3986⟩,⟨Z819,Z2009,Z3302,Z4070⟩,⟨(R u85 Z1112 85),(R Z2485 u110 110),Z3602,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z89 1),Z1530,Z2794,Z3880⟩,⟨Z528,Z1797,(R u57 Z3012 57),Z4012⟩,⟨Z925,Z2052,Z3326,Z4101⟩,⟨Z1196,(R Z2590 u113 113),Z3661,Z1196⟩⟩,⟨⟨(R u12 Z152 12),Z1560,Z2838,Z3914⟩,⟨(R Z644 u5 5),(R u37 Z1879 37),(R Z3181 u64 64),(R Z4031 u20 20)⟩,⟨Z988,(R u37 Z2278 37),Z3439,(R Z4131 u107 107)⟩,⟨Z1288,Z2649,Z3749,Z1288⟩⟩,⟨⟨Z331,Z1599,Z2887,Z3960⟩,⟨Z777,(R u101 Z1941 101),(R (R Z3258 u123 123) u125 125),Z4050⟩,⟨(R u85 Z1068 85),Z2398,Z3524,Z4150⟩,⟨(R (R Z1393 u89 89) u123 123),Z2683,Z3791,(R (R Z1393 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1506,Z2764,Z3861⟩,⟨(R u106 Z503 106),(R u106 Z1753 106),(R u57 Z2947 57),Z3993⟩,⟨(R u21 (R u1 Z842 1) 21),Z2027,Z3307,Z4074⟩,⟨(R u21 Z1140 21),Z2511,Z3614,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1542,Z2803,Z3884⟩,⟨(R (R (R Z560 u73 73) u76 76) u107 107),(R (R Z1817 u97 97) u107 107),Z3052,(R Z4017 u20 20)⟩,⟨Z933,(R u106 (R u105 Z2152 105) 106),Z3333,Z4107⟩,⟨Z1214,Z2615,Z3668,Z1214⟩⟩,⟨⟨Z177,Z1565,Z2851,(R Z3943 u20 20)⟩,⟨Z692,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R (R Z3206 u122 122) u125 125),Z4035⟩,⟨(R u92 Z1026 92),Z2345,Z3456,Z4135⟩,⟨(R Z1311 u28 28),Z2658,Z3763,(R Z1311 u28 28)⟩⟩,⟨⟨(R Z352 u69 69),(R Z1627 u28 28),Z2905,Z3966⟩,⟨(R u12 Z783 12),(R u37 Z1961 37),(R (R Z3263 u123 123) u125 125),Z4056⟩,⟨Z1076,Z2402,Z3563,Z4155⟩,⟨(R u92 Z1427 92),Z2687,Z3820,(R u92 Z1427 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1512,Z2768,Z3868⟩,⟨(R u12 Z515 12),Z1765,(R u57 Z2953 57),Z3999⟩,⟨(R u85 (R u65 Z868 65) 85),Z2043,Z3312,Z4078⟩,⟨(R u85 Z1157 85),Z2562,Z3619,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1547,Z2812,Z3897⟩,⟨(R u44 (R u12 Z572 12) 44),Z1848,(R u57 Z3106 57),(R Z4022 u20 20)⟩,⟨Z956,(R u44 Z2179 44),Z3353,Z4113⟩,⟨Z1223,(R (R Z2641 u113 113) u123 123),Z3718,Z1223⟩⟩,⟨⟨Z186,Z1572,Z2860,Z3949⟩,⟨(R Z719 u110 110),(R u37 Z1908 37),Z3211,Z4041⟩,⟨(R u21 Z1044 21),(R Z2352 u42 42),Z3488,Z4139⟩,⟨(R u92 Z1326 92),Z2675,Z3776,(R u92 Z1326 92)⟩⟩,⟨⟨Z401,(R (R Z1631 u28 28) u64 64),Z2910,Z3977⟩,⟨Z793,(R u101 Z1985 101),Z3294,Z4060⟩,⟨(R u21 Z1083 21),Z2418,Z3569,Z4160⟩,⟨(R u92 Z1435 92),Z2691,Z3827,(R u92 Z1435 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1452 21),(R u37 (R u21 Z2710 21) 37),Z3833⟩,⟨(R u1 Z408 1),(R u37 (R u1 Z1678 1) 37),(R u57 Z2919 57),Z3983⟩,⟨Z812,(R u101 Z1996 101),Z3299,Z4065⟩,⟨(R u85 Z1108 85),(R (R Z2482 u108 108) u110 110),Z3577,Z4165⟩⟩,⟨⟨(R u65 Z69 65),Z1519,Z2791,Z3877⟩,⟨(R u12 Z521 12),Z1785,(R u57 Z3003 57),Z4008⟩,⟨(R Z906 u20 20),Z2049,Z3321,Z4095⟩,⟨Z1182,Z2586,Z3644,Z1182⟩⟩,⟨⟨Z139,Z1557,Z2824,Z3906⟩,⟨(R Z639 u5 5),(R Z1870 u108 108),Z3158,(R Z4028 u20 20)⟩,⟨Z980,(R u44 (R u12 Z2241 12) 44),Z3432,(R Z4128 u107 107)⟩,⟨(R u57 Z1245 57),(R (R Z2646 u113 113) u123 123),Z3743,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z298 u69 69),Z1588,(R Z2883 u64 64),Z3957⟩,⟨Z731,(R u101 Z1934 101),(R Z3235 u64 64),Z4047⟩,⟨(R u85 Z1064 85),Z2388,Z3519,Z4145⟩,⟨(R Z1364 u28 28),Z2680,Z3786,(R Z1364 u28 28)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z1500,(R u101 (R u85 Z2736 85) 101),Z3858⟩,⟨(R u12 Z462 12),Z1750,(R u57 Z2925 57),Z3987⟩,⟨Z823,Z2011,Z3303,Z4071⟩,⟨(R u21 Z1130 21),(R Z2486 u108 108),Z3608,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1533,Z2796,Z3881⟩,⟨Z531,Z1798,(R u57 Z3013 57),Z4013⟩,⟨Z927,Z2054,Z3327,(R Z4104 u107 107)⟩,⟨Z1197,(R (R Z2591 u113 113) u122 122),Z3663,Z1197⟩⟩,⟨⟨(R Z164 u20 20),Z1561,Z2840,Z3915⟩,⟨Z647,(R u37 (R Z1888 u5 5) 37),(R Z3182 u64 64),(R Z4032 u20 20)⟩,⟨(R u92 Z1017 92),(R Z2299 u41 41),Z3445,(R Z4132 u107 107)⟩,⟨Z1293,Z2650,Z3752,Z1293⟩⟩,⟨⟨Z333,Z1600,Z2893,(R Z3963 u20 20)⟩,⟨(R u12 Z778 12),Z1958,(R (R Z3259 u123 123) u125 125),Z4051⟩,⟨(R u85 Z1069 85),Z2399,Z3525,Z4151⟩,⟨(R u92 Z1422 92),Z2684,Z3792,(R u92 Z1422 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1507,Z2765,Z3862⟩,⟨(R u106 Z504 106),Z1754,(R u57 Z2948 57),Z3994⟩,⟨(R u21 (R u1 Z847 1) 21),Z2030,Z3308,Z4075⟩,⟨(R u21 Z1142 21),Z2541,Z3615,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1544,Z2804,Z3885⟩,⟨(R (R (R Z561 u73 73) u76 76) u107 107),Z1818,(R (R Z3074 u28 28) u64 64),(R Z4018 u20 20)⟩,⟨Z934,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3337,Z4110⟩,⟨Z1215,Z2616,Z3670,Z1215⟩⟩,⟨⟨Z179,Z1566,Z2855,Z3944⟩,⟨Z694,Z1905,(R (R (R Z3207 u110 110) u122 122) u125 125),Z4036⟩,⟨(R u92 Z1029 92),Z2349,Z3460,Z4136⟩,⟨(R Z1312 u28 28),Z2659,Z3767,(R Z1312 u28 28)⟩⟩,⟨⟨Z353,(R (R Z1628 u28 28) u64 64),Z2906,Z3969⟩,⟨(R u12 Z789 12),(R u37 Z1969 37),Z3291,Z4057⟩,⟨(R u21 Z1077 21),Z2404,Z3564,Z4156⟩,⟨(R u92 Z1429 92),Z2688,Z3823,(R u92 Z1429 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1513,Z2770,Z3873⟩,⟨(R u12 Z516 12),Z1771,(R u57 Z2955 57),Z4000⟩,⟨Z883,Z2044,Z3314,Z4079⟩,⟨(R u85 Z1159 85),Z2563,Z3620,(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1548,Z2813,(R Z3900 u20 20)⟩,⟨(R u44 (R u12 Z578 12) 44),(R Z1865 u108 108),(R u57 Z3111 57),(R (R Z4024 u20 20) u107 107)⟩,⟨(R Z957 u20 20),(R Z2196 u41 41),Z3357,(R Z4124 u107 107)⟩,⟨Z1226,(R (R Z2642 u113 113) u123 123),Z3719,Z1226⟩⟩,⟨⟨Z262,Z1573,Z2863,(R Z3951 u107 107)⟩,⟨(R Z721 u110 110),(R u37 Z1910 37),Z3231,Z4042⟩,⟨(R u21 Z1046 21),(R Z2354 u42 42),Z3491,Z4140⟩,⟨(R (R Z1339 u89 89) u122 122),Z2676,Z3778,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z402,(R (R Z1632 u28 28) u64 64),Z2911,Z3978⟩,⟨(R u12 Z794 12),(R u101 Z1986 101),Z3295,Z4061⟩,⟨(R u21 Z1085 21),(R (R Z2434 u107 107) u109 109),Z3570,Z4161⟩,⟨(R u92 Z1438 92),Z2692,Z3828,(R u92 Z1438 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1462 21),(R u37 (R u21 Z2716 21) 37),Z3835⟩,⟨(R u1 Z423 1),Z1712,(R u57 Z2920 57),Z3984⟩,⟨Z813,(R u101 Z1998 101),Z3300,Z4067⟩,⟨(R u85 Z1109 85),(R (R Z2483 u108 108) u110 110),Z3578,Z4166⟩⟩,⟨⟨(R u65 Z71 65),Z1520,Z2792,Z3878⟩,⟨(R u12 Z522 12),Z1787,(R u57 Z3010 57),Z4010⟩,⟨Z922,Z2050,Z3322,Z4097⟩,⟨Z1190,(R (R Z2588 u113 113) u122 122),Z3645,Z1190⟩⟩,⟨⟨Z141,Z1558,Z2829,(R Z3908 u107 107)⟩,⟨(R Z642 u5 5),(R u37 Z1873 37),(R Z3179 u64 64),(R Z4029 u20 20)⟩,⟨Z982,(R u44 (R u12 Z2242 12) 44),Z3433,(R Z4129 u107 107)⟩,⟨(R u57 Z1248 57),Z2647,Z3746,(R u57 Z1248 57)⟩⟩,⟨⟨Z300,Z1592,(R Z2884 u64 64),Z3958⟩,⟨Z747,(R u101 Z1937 101),(R Z3236 u64 64),Z4048⟩,⟨(R u85 Z1065 85),Z2390,Z3521,Z4147⟩,⟨(R Z1365 u28 28),Z2681,Z3787,(R Z1365 u28 28)⟩⟩⟩,⟨⟨⟨Z35,Z1501,(R u101 (R u85 Z2742 85) 101),Z3859⟩,⟨(R u12 Z471 12),Z1751,(R u57 Z2927 57),Z3988⟩,⟨(R Z824 u76 76),Z2021,Z3304,Z4072⟩,⟨(R u21 Z1131 21),(R (R Z2487 u108 108) u110 110),Z3610,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1536,Z2797,Z3882⟩,⟨Z538,Z1801,(R u57 Z3014 57),Z4014⟩,⟨Z929,Z2055,Z3328,Z4105⟩,⟨Z1202,Z2594,Z3665,Z1202⟩⟩,⟨⟨Z173,Z1562,Z2849,Z3916⟩,⟨Z671,(R u101 Z1889 101),(R Z3184 u64 64),(R Z4033 u20 20)⟩,⟨(R u92 Z1020 92),Z2339,Z3447,Z4133⟩,⟨(R Z1309 u28 28),Z2652,Z3753,(R Z1309 u28 28)⟩⟩,⟨⟨Z334,Z1606,Z2894,Z3964⟩,⟨Z780,(R u37 Z1959 37),(R (R Z3260 u123 123) u125 125),Z4053⟩,⟨(R u85 Z1073 85),Z2400,Z3545,Z4152⟩,⟨(R u92 Z1424 92),Z2685,Z3794,(R u92 Z1424 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1510,Z2766,Z3864⟩,⟨(R u106 Z505 106),(R u106 Z1755 106),(R u57 Z2950 57),(R Z3997 u107 107)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2033,Z3309,Z4076⟩,⟨(R u21 Z1144 21),Z2542,Z3616,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z115 65),Z1545,Z2806,Z3886⟩,⟨(R u12 Z566 12),Z1819,(R u92 Z3096 92),(R Z4019 u20 20)⟩,⟨Z936,(R u44 Z2175 44),Z3339,Z4111⟩,⟨Z1220,Z2618,Z3690,Z1220⟩⟩,⟨⟨Z180,Z1569,Z2856,Z3945⟩,⟨Z697,(R u37 Z1906 37),(R (R (R Z3209 u110 110) u122 122) u125 125),Z4038⟩,⟨(R u92 Z1030 92),(R Z2350 u42 42),Z3465,Z4137⟩,⟨Z1313,Z2664,Z3774,Z1313⟩⟩,⟨⟨Z359,(R (R Z1629 u28 28) u64 64),Z2907,(R Z3971 u107 107)⟩,⟨(R u12 Z790 12),(R u37 Z1972 37),Z3292,Z4058⟩,⟨(R u21 Z1078 21),Z2416,Z3566,Z4157⟩,⟨(R u92 Z1431 92),Z2689,Z3825,(R u92 Z1431 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1515,Z2771,Z3874⟩,⟨(R u12 Z518 12),Z1773,(R u57 Z3000 57),Z4001⟩,⟨Z901,Z2045,Z3317,(R Z4083 u107 107)⟩,⟨(R u85 Z1168 85),Z2565,Z3632,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1553,Z2814,Z3901⟩,⟨(R (R u12 Z586 12) u28 28),(R Z1866 u108 108),(R u57 Z3112 57),(R Z4025 u20 20)⟩,⟨(R Z959 u20 20),(R u44 (R u12 Z2230 12) 44),Z3388,(R Z4125 u107 107)⟩,⟨Z1227,(R Z2643 u113 113),Z3722,Z1227⟩⟩,⟨⟨Z284,Z1574,Z2872,Z3952⟩,⟨(R Z722 u110 110),(R u37 Z1911 37),(R Z3232 u64 64),Z4044⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2355 u42 42),Z3500,Z4141⟩,⟨Z1341,Z2677,Z3780,Z1341⟩⟩,⟨⟨Z403,(R u92 Z1644 92),(R u57 Z2914 57),Z3980⟩,⟨(R u12 Z796 12),(R u101 Z1987 101),Z3296,Z4062⟩,⟨(R u85 Z1104 85),Z2435,Z3572,Z4162⟩,⟨(R u92 (R Z1441 u76 76) 92),Z2693,Z3829,(R u92 (R Z1441 u76 76) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1475 85),(R u37 (R u21 Z2719 21) 37),Z3841⟩,⟨(R Z429 u41 41),(R Z1734 u42 42),(R u57 Z2922 57),Z3985⟩,⟨Z818,(R u101 Z2000 101),Z3301,(R Z4069 u107 107)⟩,⟨(R u85 Z1111 85),(R (R Z2484 u108 108) u110 110),Z3579,Z4167⟩⟩,⟨⟨Z88,Z1525,Z2793,Z3879⟩,⟨Z525,Z1788,(R u57 Z3011 57),Z4011⟩,⟨Z924,Z2051,Z3325,Z4099⟩,⟨Z1191,(R (R Z2589 u113 113) u122 122),Z3649,Z1191⟩⟩,⟨⟨(R u12 Z146 12),Z1559,Z2837,Z3909⟩,⟨(R Z643 u5 5),(R u37 Z1875 37),(R Z3180 u64 64),(R Z4030 u20 20)⟩,⟨Z983,(R u44 (R u12 Z2243 12) 44),Z3437,(R Z4130 u107 107)⟩,⟨(R u57 Z1251 57),Z2648,Z3747,(R u57 Z1251 57)⟩⟩,⟨⟨(R Z323 u5 5),Z1597,(R Z2885 u64 64),Z3959⟩,⟨Z749,(R u101 Z1938 101),Z3247,Z4049⟩,⟨(R u85 Z1066 85),Z2394,Z3522,Z4149⟩,⟨(R Z1366 u28 28),Z2682,Z3789,(R Z1366 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1504,Z2753,Z3860⟩,⟨(R u12 Z473 12),(R u106 Z1752 106),(R u57 (R Z2929 u41 41) 57),Z3991⟩,⟨(R u21 (R u1 Z836 1) 21),Z2025,Z3306,Z4073⟩,⟨(R u21 Z1133 21),(R u57 Z2490 57),Z3611,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1541,Z2802,Z3883⟩,⟨Z555,(R (R Z1813 u97 97) u107 107),(R u57 Z3015 57),Z4016⟩,⟨Z930,Z2056,Z3331,Z4106⟩,⟨(R Z1205 u20 20),Z2604,Z3666,(R Z1205 u20 20)⟩⟩,⟨⟨Z174,Z1563,Z2850,Z3917⟩,⟨Z687,(R u101 Z1896 101),(R (R (R Z3205 u110 110) u122 122) u125 125),Z4034⟩,⟨(R u92 Z1023 92),Z2343,Z3454,Z4134⟩,⟨(R Z1310 u28 28),Z2653,Z3756,(R Z1310 u28 28)⟩⟩,⟨⟨Z335,Z1608,Z2899,Z3965⟩,⟨(R u12 Z782 12),(R u37 Z1960 37),(R Z3261 u125 125),(R Z4055 u107 107)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2401,Z3546,Z4153⟩,⟨(R u92 Z1425 92),Z2686,Z3816,(R u92 Z1425 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1511,Z2767,Z3866⟩,⟨(R (R Z506 u73 73) u76 76),(R u106 Z1758 106),(R u57 Z2951 57),(R Z3998 u107 107)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2042,Z3310,Z4077⟩,⟨(R u85 Z1156 85),Z2554,Z3618,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1546,Z2811,Z3896⟩,⟨(R u44 (R u12 Z569 12) 44),Z1845,(R (R (R Z3099 u108 108) u122 122) u123 123),(R Z4020 u20 20)⟩,⟨Z954,(R u44 Z2177 44),Z3341,Z4112⟩,⟨Z1221,Z2630,Z3716,Z1221⟩⟩,⟨⟨Z183,Z1571,Z2859,Z3946⟩,⟨Z709,(R u37 Z1907 37),(R (R Z3210 u110 110) u122 122),(R Z4040 u107 107)⟩,⟨Z1038,(R Z2351 u42 42),Z3467,Z4138⟩,⟨(R Z1314 u28 28),(R Z2670 u20 20),Z3775,(R Z1314 u28 28)⟩⟩,⟨⟨Z400,(R Z1630 u64 64),Z2908,Z3972⟩,⟨Z791,(R u37 Z1974 37),Z3293,Z4059⟩,⟨(R u21 Z1080 21),Z2417,Z3568,Z4159⟩,⟨(R u92 Z1433 92),Z2690,Z3826,(R u92 Z1433 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1516,Z2776,Z3875⟩,⟨(R u12 Z519 12),Z1782,(R u57 Z3001 57),Z4003⟩,⟨Z903,Z2046,Z3318,Z4085⟩,⟨(R u85 Z1170 85),Z2579,Z3639,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1554,Z2815,Z3902⟩,⟨Z618,(R Z1868 u108 108),(R u57 Z3117 57),(R Z4026 u20 20)⟩,⟨Z971,(R u44 (R u12 Z2232 12) 44),Z3408,(R Z4126 u107 107)⟩,⟨(R u57 Z1239 57),(R (R Z2644 u113 113) u123 123),Z3733,(R u57 Z1239 57)⟩⟩,⟨⟨Z288,Z1579,(R Z2880 u64 64),Z3953⟩,⟨(R Z723 u110 110),(R u37 Z1913 37),(R Z3233 u64 64),Z4045⟩,⟨(R u85 Z1060 85),Z2382,Z3501,Z4143⟩,⟨(R Z1362 u28 28),Z2678,Z3783,(R Z1362 u28 28)⟩⟩,⟨⟨Z404,(R u37 (R u1 Z1666 1) 37),(R u57 Z2915 57),(R Z3981 u20 20)⟩,⟨Z805,(R u101 Z1988 101),Z3297,Z4063⟩,⟨(R u85 Z1106 85),Z2469,Z3574,Z4163⟩,⟨(R u92 (R Z1443 u76 76) 92),Z2695,Z3830,(R u92 (R Z1443 u76 76) 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
