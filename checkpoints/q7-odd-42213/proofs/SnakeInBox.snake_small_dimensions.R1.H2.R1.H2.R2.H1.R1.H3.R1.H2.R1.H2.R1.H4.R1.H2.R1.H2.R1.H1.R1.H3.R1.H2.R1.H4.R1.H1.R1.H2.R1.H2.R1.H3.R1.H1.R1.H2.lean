import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2569932 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1925293) (lf 52232775721031) (lf 3539285)) (node (lf 7379454313395251101828) (lf 11363464594523139899412) (lf 57731273482279) (lf 10200834072)) (node (lf 100615985488019) (lf 140200686117047) (lf 1153051262549885104) (lf 11274715176)) (node (lf 123705863938201) (lf 99135754527527676485877828) (lf 3424537) (lf 139652339056726))) (node (node (lf 4630683653) (lf 15906250925) (lf 48934106505241) (lf 3539301)) (node (lf 82209907429036952849072136) (lf 31339772813353) (lf 7047274569) (lf 1335452)) (node (lf 84628054252196339615170568) (lf 11806208975238779568176) (lf 7986667575) (lf 13422362676)) (node (lf 3557105701) (lf 1925325) (lf 3195179) (lf 3557105701))) (node (node (lf 13355786375) (lf 16040583343) (lf 140202833862871) (lf 3187075)) (node (lf 3556941843) (lf 1548349) (lf 876643) (lf 10603626526)) (node (lf 981886983952621714) (lf 811075) (lf 141304358887647) (lf 139650191573046)) (node (lf 100617059377319) (lf 14027448519) (lf 3424567) (lf 100617059377319))) (node (node (lf 79791760605864921497911300) (lf 11879686289) (lf 140752589668512) (lf 86871082516496)) (node (lf 47830836371475) (lf 69823350956087) (lf 16040911023) (lf 12214255651)) (node (lf 18144022437905) (lf 56630687948871) (lf 3187075) (lf 15435874371)) (node (lf 89462576903014139050622984) (lf 123709085556881) (lf 3408201) (lf 89462576903014139050622984)))) (node (node (node (lf 1597573) (lf 1532067) (lf 103367511432038939215151126) (lf 3473751)) (node (lf 95118293082253) (lf 93696104730989123407855654) (lf 108203214782563847118798886) (lf 100065759117336)) (node (lf 118208171532423) (lf 105015911309471) (lf 1007715) (lf 13087604776)) (node (lf 106113677861009) (lf 99135754527527676485877768) (lf 3195163) (lf 17047486590))) (node (node (lf 13221568645) (lf 3288719399) (lf 14899962010) (lf 3457383)) (node (lf 7674638256168252850316) (lf 31339772715033) (lf 1908967) (lf 12886179904)) (node (lf 87971199107220) (lf 11806208974138999439392) (lf 1007675) (lf 876596)) (node (lf 95119098552453) (lf 1053962173398220994) (lf 3457325) (lf 95119098552453))) (node (node (lf 13355901063) (lf 35737416605713) (lf 140202833862815) (lf 3416479)) (node (lf 3556941829) (lf 35738221977645) (lf 1941613) (lf 13087522846)) (node (lf 846764701413179532) (lf 598085) (lf 1153061708313116862) (lf 117660629778496)) (node (lf 127004935774343) (lf 13893165199) (lf 3211577) (lf 127004935774343))) (node (node (lf 92919001325703) (lf 12953460881) (lf 843875) (lf 105562780467216)) (node (lf 47832447049751) (lf 34638576148511) (lf 16040927441) (lf 1335363)) (node (lf 1297071879269629968) (lf 127007486189767) (lf 3293443) (lf 17046683715)) (node (lf 89464347826477860678565896) (lf 14027399313) (lf 3539273) (lf 89464347826477860678565896)))) (node (node (node (lf 1335443) (lf 3288703013) (lf 122609976533143) (lf 3211615)) (node (lf 918828891648401540) (lf 93696104730988573316399126) (lf 131407277777095) (lf 109961363914776)) (node (lf 1253401) (lf 140200551833775) (lf 811059) (lf 126455112319016)) (node (lf 319523) (lf 8560226109437932765320) (lf 3309863) (lf 17046683755))) (node (node (lf 1543577607) (lf 7449468967) (lf 69825364418591) (lf 3285391)) (node (lf 1543675923) (lf 35737953443865) (lf 15638257833) (lf 14362574934)) (node (lf 1269787) (lf 1153027620231151792) (lf 208915397443644) (lf 12214362166)) (node (lf 56628003282983) (lf 15906480269) (lf 3375413) (lf 56628003282983))) (node (node (lf 22541666164743) (lf 106114751783081) (lf 140202699579599) (lf 3383707)) (node (lf 1237015) (lf 106115557187741) (lf 1957999) (lf 126454441230366)) (node (lf 105014032031895) (lf 112713432342661) (lf 17249067233) (lf 15772155968)) (node (lf 8486285992611741450374) (lf 14027448521) (lf 3375425) (lf 8486285992611741450374))) (node (node (lf 92918464454789) (lf 3557187603) (lf 7315726405) (lf 117657408552976)) (node (lf 100615582834835) (lf 69823216672799) (lf 17248886961) (lf 14362632278)) (node (lf 123705863954589) (lf 127008023109831) (lf 3383707) (lf 126457259802696)) (node (lf 1044931881915957412) (lf 5839151123) (lf 3293515) (lf 1044931881915957412)))) (node (node (node (lf 1409359877) (lf 7315365933) (lf 14430027926) (lf 3391845)) (node (lf 96217938927759) (lf 12752183446) (lf 130857454854342) (lf 10201423896)) (node (lf 48930482233365) (lf 9371810785588751483038) (lf 8523800663) (lf 12214255668)) (node (lf 1368227) (lf 181426532761666) (lf 3424553) (lf 1368227))) (node (node (lf 4764917767) (lf 16040468655) (lf 123710025195735) (lf 3506547)) (node (lf 84672462880915) (lf 4094124083) (lf 15638012073) (lf 1925276)) (node (lf 120407194837147) (lf 1597507) (lf 14093884496544902398014) (lf 15033876534)) (node (lf 56628540137479) (lf 7449747535) (lf 3506485) (lf 56628540137479))) (node (node (lf 22541666230281) (lf 106114751766697) (lf 141302345490641) (lf 3506559)) (node (lf 30238650343447) (lf 1564735) (lf 13503516619794991923246) (lf 11274616867)) (node (lf 8191075032088930599054) (lf 47834058006599) (lf 2105537) (lf 14362001475)) (node (lf 31338833174565) (lf 123709085556937) (lf 3522881) (lf 31338833174565))) (node (node (lf 110512261111941) (lf 29140480991253) (lf 1603340847951921188) (lf 15771762704)) (node (lf 118208171548823) (lf 106115691405471) (lf 1153052362330144944) (lf 15436374118)) (node (lf 123705863954577) (lf 8486466157489704943750) (lf 3522833) (lf 15034138710)) (node (lf 1044931881915941000) (lf 565269) (lf 3375445) (lf 1044931881915941000))))) (node (node (node (node (lf 1106053) (lf 1433763) (lf 48934106488855) (lf 3359063)) (node (lf 1155085) (lf 11363464596172608667668) (lf 61029808365607) (lf 10939990040)) (node (lf 118208171532435) (lf 106115691307167) (lf 1007735) (lf 100066832859176)) (node (lf 106113677893777) (lf 99135164195684672269221896) (lf 3473689) (lf 15436873830))) (node (node (lf 4630814725) (lf 15906218149) (lf 5973286937) (lf 3359079)) (node (lf 82209907429036952849055752) (lf 31339772813337) (lf 7047274537) (lf 11275567144)) (node (lf 84628054252200188107210760) (lf 11806208975238779568160) (lf 2105577) (lf 14362001460)) (node (lf 2751766533) (lf 1794255) (lf 3244331) (lf 2751766533))) (node (node (lf 11208351879) (lf 1450033) (lf 123710025162911) (lf 3219847)) (node (lf 29138736029701) (lf 35738222026805) (lf 1007723) (lf 100066161770526)) (node (lf 720662262378037388) (lf 1614019) (lf 140754603065566) (lf 12885450816)) (node (lf 127005338443943) (lf 14966989007) (lf 3473719) (lf 127005338443943))) (node (node (lf 84122371432583) (lf 106114751733905) (lf 1153045214564843680) (lf 10939924496)) (node (lf 47832446984211) (lf 35738356146207) (lf 17114718415) (lf 12215148598)) (node (lf 35736342749209) (lf 56630687883271) (lf 3195139) (lf 15436636262)) (node (lf 89464347826477860678582308) (lf 14027432081) (lf 3424585) (lf 89464347826477860678582308)))) (node (node (node (lf 1204359) (lf 1925307) (lf 103367511405016791359471638) (lf 3490135)) (node (lf 112710479126669) (lf 93696104730989123407855638) (lf 108203214755541699262988326) (lf 105563317338136)) (node (lf 118209782210711) (lf 140200551866551) (lf 1007699) (lf 109962437656616)) (node (lf 123705863905425) (lf 99135754527527676485861384) (lf 3522847) (lf 15435915366))) (node (node (lf 10000375941) (lf 4228259887) (lf 1826911) (lf 3506535)) (node (lf 7674638256168252850312) (lf 35737953542185) (lf 15638257865) (lf 1278019)) (node (lf 84122707067016) (lf 106115691421873) (lf 1007725) (lf 1925172)) (node (lf 94569074278532) (lf 14027432133) (lf 3440943) (lf 94569074278532))) (node (node (lf 13356032135) (lf 35737416572945) (lf 140202699612375) (lf 3441021)) (node (lf 86321931657363) (lf 4362575925) (lf 892973) (lf 109961766567966)) (node (lf 1302559) (lf 4899512325) (lf 2105599) (lf 15033958464)) (node (lf 127005875364007) (lf 1712209) (lf 3391803) (lf 127005875364007))) (node (node (lf 110511187370119) (lf 7084346957107568115856) (lf 7315726435) (lf 9664225296)) (node (lf 47832446984199) (lf 69823216705591) (lf 16040927409) (lf 13422362659)) (node (lf 88521357631641) (lf 127008023060679) (lf 3326211) (lf 17047249022)) (node (lf 128104984289447) (lf 15101206673) (lf 3162443) (lf 128104984289447)))) (node (node (node (lf 1597587) (lf 4094042157) (lf 14899929286) (lf 3318163)) (node (lf 1171471) (lf 105015642742935) (lf 131407277777063) (lf 117657945423896)) (node (lf 48929945346069) (lf 140200551833759) (lf 679987) (lf 11275165736)) (node (lf 417827) (lf 1044945627757707400) (lf 3326247) (lf 17047576702))) (node (node (lf 2617319431) (lf 7449600047) (lf 69825364353055) (lf 3482023)) (node (lf 10134659219) (lf 11511056563710617518104) (lf 128108608430249) (lf 1835164)) (node (lf 155033153003538) (lf 1153027620231151776) (lf 2089087) (lf 13087719478)) (node (lf 30239321546759) (lf 1062963875027648652) (lf 3391797) (lf 30239321546759))) (node (node (lf 40133852209159) (lf 11879702697) (lf 122609976598687) (lf 3408255)) (node (lf 17044108140563) (lf 106115557073053) (lf 69826438291535) (lf 10604077086)) (node (lf 122606218076311) (lf 109964384813188) (lf 17249067201) (lf 139650862661696)) (node (lf 8486322024707295297670) (lf 15101206735) (lf 3408193) (lf 8486322024707295297670))) (node (node (lf 110510650499205) (lf 3959873587) (lf 7315726373) (lf 15033565200)) (node (lf 118207768879251) (lf 96114251527134608856825886) (lf 15638077617) (lf 1835043)) (node (lf 88521357598865) (lf 127008023044231) (lf 3227913) (lf 13422649416)) (node (lf 8560081976655523119240) (lf 729171) (lf 3342667) (lf 8560081976655523119240)))) (node (node (node (lf 2483101701) (lf 90673421238059478307602444) (lf 122060220711062) (lf 3424613)) (node (lf 113810124972175) (lf 12282282134) (lf 130857454854310) (lf 15771828248)) (node (lf 84626873552489231146975240) (lf 1581121) (lf 8523800631) (lf 12885426228)) (node (lf 1351717) (lf 1695949) (lf 3457321) (lf 1351717))) (node (node (lf 4765048839) (lf 12819226791) (lf 140202833862875) (lf 3539315)) (node (lf 1220629) (lf 94905178124558541550665754) (lf 15638012073) (lf 17046929534)) (node (lf 837756402579759250) (lf 565315) (lf 14093884496544365527102) (lf 126456051843126)) (node (lf 88858040197222780681601030) (lf 6375989319) (lf 3522869) (lf 88858040197222780681601030))) (node (node (lf 40133852274697) (lf 97318390276241) (lf 141302345490593) (lf 3539327)) (node (lf 47830836387863) (lf 35738356244511) (lf 13503584176538449985582) (lf 11275624488)) (node (lf 8191210140627843104918) (lf 56630151028807) (lf 17248821441) (lf 14362894422)) (node (lf 22542605918217) (lf 14027432137) (lf 3547567) (lf 22542605918217))) (node (node (lf 110511187435657) (lf 11363464596172608782372) (lf 1603338648525766692) (lf 139647641436176)) (node (lf 100615582834823) (lf 140200686117051) (lf 1071986469257216176) (lf 1335403)) (node (lf 123708011454623) (lf 1646665) (lf 3211543) (lf 126458199326806)) (node (lf 10994736881380318609442) (lf 1531272257321074708) (lf 3391829) (lf 10994736881380318609442))))) (node (node (node (node (lf 1204357) (lf 1532079) (lf 103367511432038939215151174) (lf 3408215)) (node (lf 147335631970308) (lf 1499191) (lf 61029808136231) (lf 92369177608216)) (node (lf 118209782145171) (lf 140200686117039) (lf 974931) (lf 105564391079976)) (node (lf 123705863938193) (lf 99135754491495030974873608) (lf 3490073) (lf 1835115))) (node (node (lf 10000343173) (lf 15906218125) (lf 1549287205854838808) (lf 3408231)) (node (lf 6493974569610265067656) (lf 35737953558569) (lf 57731273269289) (lf 1278004)) (node (lf 84628054252200188107194376) (lf 11806208975238779502624) (lf 2097384) (lf 1835060)) (node (lf 3557138469) (lf 1925327) (lf 3260715) (lf 3557138469))) (node (node (lf 13355835527) (lf 35737416622121) (lf 140202833862863) (lf 3375485)) (node (lf 1677893637) (lf 4362575931) (lf 1941739) (lf 105563719991326)) (node (lf 846764701413228692) (lf 1630403) (lf 140754603065534) (lf 13087801408)) (node (lf 100616656707719) (lf 14966972615) (lf 3506487) (lf 100616656707719))) (node (node (lf 92918464454791) (lf 12953460905) (lf 1153045214564843680) (lf 92368640737296)) (node (lf 30238650327047) (lf 69823350956079) (lf 17114718383) (lf 12885426211)) (node (lf 35736342749201) (lf 98531217785703672605851654) (lf 3227907) (lf 1925187)) (node (lf 89464347826474012186542088) (lf 15101206729) (lf 3457353) (lf 89464347826474012186542088)))) (node (node (node (lf 1335431) (lf 1053944579064430754) (lf 103367511432038939215052822) (lf 3539287)) (node (lf 112710479093893) (lf 93696104703966975552176150) (lf 108203214782563847118569510) (lf 10201096216)) (node (lf 6715326495144419672198) (lf 140200551866527) (lf 1007667) (lf 117659019165736)) (node (lf 123708011454617) (lf 128107132035209) (lf 3244321) (lf 15772467302))) (node (node (lf 13221666949) (lf 7449485359) (lf 69825364418639) (lf 3539303)) (node (lf 7674638256168252833928) (lf 35737953542169) (lf 15638257833) (lf 1597596)) (node (lf 87971199107208) (lf 106115691323553) (lf 8255283261) (lf 17046683700)) (node (lf 1368103) (lf 15906513101) (lf 3178801) (lf 1368103))) (node (node (lf 7305658333200028598407) (lf 11215841098488869093392) (lf 122610245099679) (lf 3539325)) (node (lf 86321931657349) (lf 4362575917) (lf 15906480301) (lf 117658348077086)) (node (lf 86441664369572614550798358) (lf 4899512325) (lf 17249067233) (lf 126456722931776)) (node (lf 127005875298439) (lf 44535523123217) (lf 3277119) (lf 127005875298439))) (node (node (lf 110512261111943) (lf 3691421747) (lf 7047241765) (lf 13087408144)) (node (lf 84022336846697872777953286) (lf 34638307647519) (lf 17248936145) (lf 13423108168)) (node (lf 88521357631633) (lf 118210990497927) (lf 3350935) (lf 117661166649416)) (node (lf 128104447402121) (lf 712787) (lf 3195211) (lf 128104447402121)))) (node (node (node (lf 873787397950718084) (lf 7315267629) (lf 122060220711062) (lf 3514795)) (node (lf 43433863667727) (lf 104465886920854) (lf 128108608413863) (lf 15033630744)) (node (lf 18143619768329) (lf 140200551768223) (lf 13651140118577370775602) (lf 15771959336)) (node (lf 811043) (lf 1044949476249747592) (lf 3375401) (lf 811043))) (node (node (lf 4764803079) (lf 91277957943850287122137102) (lf 1576312102153994270) (lf 3359091)) (node (lf 10403094675) (lf 1531963) (lf 1908937) (lf 15436316774)) (node (lf 87421711769747) (lf 1153027620231053472) (lf 14093884496544902529118) (lf 109963377180726)) (node (lf 56628540153895) (lf 5436465223) (lf 3424565) (lf 56628540153895))) (node (node (lf 40134925950983) (lf 12953460911) (lf 140202699579551) (lf 3441023)) (node (lf 47830433718291) (lf 105565801365676) (lf 69826438291503) (lf 15771877406)) (node (lf 122606218043535) (lf 112163408068740) (lf 141304358772929) (lf 13422362691)) (node (lf 1384489) (lf 123709085573265) (lf 3440961) (lf 1384489))) (node (node (lf 92919001325701) (lf 3691405331) (lf 7315431461) (lf 126453501706256)) (node (lf 87421443301511) (lf 96114251522628260181950494) (lf 17248690353) (lf 1835171)) (node (lf 106113677910169) (lf 7896134315035445444742) (lf 3178765) (lf 15772221512)) (node (lf 1044928033423917192) (lf 729157) (lf 3178833) (lf 1044928033423917192)))) (node (node (node (lf 4630585349) (lf 11879686309) (lf 5973401673) (lf 3457381)) (node (lf 927837191354310790) (lf 104465886920854) (lf 127558852591782) (lf 139648178307096)) (node (lf 84628054144109948558278664) (lf 35738356260913) (lf 7986798679) (lf 548916)) (node (lf 29140078370853) (lf 1679555) (lf 3522857) (lf 29140078370853))) (node (node (lf 10134560903) (lf 11745419407) (lf 123710025195679) (lf 3252619)) (node (lf 29138736029715) (lf 12685107355) (lf 893035) (lf 10940039198)) (node (lf 981871590655615122) (lf 581699) (lf 14093884494345342271550) (lf 12214689846)) (node (lf 88859811084653856798556166) (lf 7449731143) (lf 3359031) (lf 88859811084653856798556166))) (node (node (lf 40134926016521) (lf 11879686313) (lf 140752589668560) (lf 83572547584016)) (node (lf 47830433718279) (lf 69823350956091) (lf 17114718439) (lf 426019)) (node (lf 8191210140627843072142) (lf 56630687899719) (lf 17248821441) (lf 1835075)) (node (lf 31338833174537) (lf 114912724066449) (lf 3227975) (lf 31338833174537))) (node (node (lf 110512261177481) (lf 11363464596172608782356) (lf 1603340847549022244) (lf 10470227992)) (node (lf 118207768879239) (lf 106115691372719) (lf 1153052362329948336) (lf 1925283)) (node (lf 88521223381137) (lf 40136939708425) (lf 3375385) (lf 14362173526)) (node (lf 1433773) (lf 1761367) (lf 3473749) (lf 1433773))))) (node (node (node (node (lf 1335429) (lf 1925295) (lf 103366625961301253300994070) (lf 3424599)) (node (lf 86321394720901) (lf 93694038668630720082395158) (lf 108203214782563847118798918) (lf 10200973336)) (node (lf 100615985488007) (lf 140200686117023) (lf 974899) (lf 11274838056)) (node (lf 123708011454621) (lf 99135754527523827993837576) (lf 3522841) (lf 1925344))) (node (node (lf 11074084997) (lf 8707709976289488437388) (lf 14967070875) (lf 3424615)) (node (lf 7674566190327676371080) (lf 35737953558553) (lf 7047028777) (lf 12215091254)) (node (lf 720660063086346376) (lf 11806208975238511067168) (lf 1040507) (lf 15435874356)) (node (lf 3557072901) (lf 1925339) (lf 3309867) (lf 3557072901))) (node (node (lf 11208417415) (lf 35737416605737) (lf 123710025097375) (lf 3391869)) (node (lf 3556974613) (lf 4094124085) (lf 1958123) (lf 10603749406)) (node (lf 846764701413228684) (lf 1613893) (lf 140754602934462) (lf 109964048269376)) (node (lf 127005875314855) (lf 16040714439) (lf 3522871) (lf 127005875314855))) (node (node (lf 110510650499207) (lf 11879653521) (lf 140752589553824) (lf 9664102416)) (node (lf 47830836371463) (lf 69823350956063) (lf 9372022478413690945710) (lf 12886237248)) (node (lf 35736342700049) (lf 118211393167559) (lf 3252619) (lf 1925315)) (node (lf 89464347826477860678582280) (lf 123709085524113) (lf 3490121) (lf 89464347826477860678582280)))) (node (node (node (lf 1597575) (lf 1417261) (lf 103367511432038389123694614) (lf 3227993)) (node (lf 112711552966797) (lf 93696104730989123407757334) (lf 108203214782563297027211302) (lf 13087473688)) (node (lf 7896026205551422750854) (lf 105015642808479) (lf 811091) (lf 15033761832)) (node (lf 303139) (lf 1044949476249747652) (lf 3211559) (lf 139653412798566))) (node (node (lf 13221798021) (lf 4228243495) (lf 52232641437727) (lf 3211631)) (node (lf 1204243) (lf 31339638497305) (lf 15638257865) (lf 13423050824)) (node (lf 87971199090824) (lf 141300197744817) (lf 892989) (lf 105565330604086)) (node (lf 30239724216359) (lf 15906480325) (lf 3211569) (lf 30239724216359))) (node (node (lf 1122313) (lf 11215908654132681342992) (lf 140202699612319) (lf 3359103)) (node (lf 85771907383428) (lf 4094074925) (lf 130307833036972) (lf 15033679902)) (node (lf 105014166282391) (lf 565253) (lf 17249067201) (lf 12885778496)) (node (lf 6715398561535624495238) (lf 184723389923344) (lf 3350935) (lf 6715398561535624495238))) (node (node (lf 84122371432581) (lf 3959857203) (lf 7315677221) (lf 109960827043856)) (node (lf 87421443301523) (lf 69823216672815) (lf 17248936113) (lf 14362001443)) (node (lf 106113677910173) (lf 127007083520135) (lf 3547567) (lf 15034024008)) (node (lf 128104984289417) (lf 679955) (lf 3244363) (lf 128104984289417)))) (node (node (node (lf 1089541) (lf 7315234853) (lf 14899929238) (lf 3375461)) (node (lf 87420906365063) (lf 12752183462) (lf 131407143297191) (lf 126454038577176)) (node (lf 48930482233367) (lf 7084410014100092207262) (lf 8523800679) (lf 139649252048936)) (node (lf 1351843) (lf 1044949476249731208) (lf 3408169) (lf 1351843))) (node (node (lf 2617434119) (lf 11879702695) (lf 1576329145188204574) (lf 3391859)) (node (lf 10403111059) (lf 4228358203) (lf 1908905) (lf 1278059)) (node (lf 102815008792731) (lf 1153027620096835744) (lf 14093884496544902529086) (lf 117659958689846)) (node (lf 56627600613383) (lf 6376005711) (lf 3473717) (lf 56627600613383))) (node (node (lf 40133852209157) (lf 11879702673) (lf 9371950412022486253726) (lf 3473791)) (node (lf 17044108140551) (lf 103916332482716) (lf 61029808201775) (lf 139648580960286)) (node (lf 122608365592719) (lf 1630279) (lf 2105569) (lf 13423370312)) (node (lf 26940786663461) (lf 14027448465) (lf 3506497) (lf 26940786663461))) (node (node (lf 110511187370117) (lf 31339638579237) (lf 1603340847951921220) (lf 9664552976)) (node (lf 100615985504407) (lf 106115691405495) (lf 1153052362330144976) (lf 15435874339)) (node (lf 123705863954585) (lf 8486430125394151096454) (lf 3440913) (lf 139651399532616)) (node (lf 1044931881915957384) (lf 729109) (lf 3293521) (lf 1044931881915957384)))) (node (node (node (lf 2483200005) (lf 12685025453) (lf 5973401625) (lf 3506533)) (node (lf 1187857) (lf 35737953558581) (lf 1908841) (lf 10604478494)) (node (lf 84628054252200188107210772) (lf 96716463925156082222497824) (lf 7986798647) (lf 1597492)) (node (lf 29139809902597) (lf 1794253) (lf 3162411) (lf 29139809902597))) (node (node (lf 11208302727) (lf 16040452263) (lf 123710025162959) (lf 3449251)) (node (lf 1677893651) (lf 12819325083) (lf 909419) (lf 92369580261406)) (node (lf 981886983952629915) (lf 680003) (lf 115457101795695841518534718) (lf 15772074038)) (node (lf 88859811120685952352403462) (lf 7449862223) (lf 3408183) (lf 88859811120685952352403462))) (node (node (lf 40134926082057) (lf 12953460909) (lf 123709957996704) (lf 10470162448)) (node (lf 47832447000599) (lf 35738356211743) (lf 16040911055) (lf 1335348)) (node (lf 1318945) (lf 47833655336967) (lf 3162371) (lf 1835203)) (node (lf 31338833158153) (lf 15101206733) (lf 3375433) (lf 31338833158153))) (node (node (lf 110512261243017) (lf 11363446580124630417428) (lf 1892455) (lf 86871619387416)) (node (lf 118209782161559) (lf 106115691372703) (lf 1153052362061512880) (lf 17046986878)) (node (lf 106113677893785) (lf 48933166948361) (lf 3408153) (lf 15772336214)) (node (lf 1417379) (lf 52232775721043) (lf 3490133) (lf 1417379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbc43cac5270a71 0xfb420447978a36 0xbec182820c8f33 0x1ac03b801485f7) (w 0x1e7632486188f37 0x101e2068505080d 0x103613680c704f9 0x180a228c4510825)) (q (w 0x1e862ef879f8ca2 0x15f43d1c6510b79 0x31c136811f0516 0x1e9e32486468f4b) (w 0x1ea606f841f023d 0x50c0a482bd0281 0x5263cf857c8287 0xaf6223843d0751))) (q (q (w 0x111e074826d0515 0x193a3d5c0f9082d 0x3d400a47ad8ca2 0x3a420547af81de) (w 0xfb4290841d0f63 0xbe4181820c8f67 0x1ed6234848685f3 0x1ede30186510bf1)) (q (w 0x17b23dcc6490ba5 0x5d436747bb8c86 0x1edc1fd47bd831a 0x15c431a85148f6f) (w 0x1efe2a685248c6b 0x18222dac63f0b69 0x1f0e31487c18c66 0xa523e2c7a30b61)))) (q (q (q (w 0x12ec29247c78626 0x1f2e32485fa8f93 0x16ca3e6c1c70939 0xdac20c47cf8f72) (w 0x1f4e22184168fa3 0x1323eac2e10a71 0x19442e8404d8392 0x162632185888faf)) (q (w 0x1742076c57b01d9 0x16d4141457b8f46 0x12d429247d98baa 0x1f7612c820c8fb7) (w 0x119a3efc5bd0511 0x184c2f847e187ca 0x1f8e0fd83990b4e 0xcd23f2c1c50535))) (q (q (w 0x10620bac175060e 0x144423d47e786da 0x115622a87aa8fd3 0x1eae1c983ab0729) (w 0x123a3f5c6490b65 0x18542dc448f8a2e 0xfec13f87ed8bfe 0x1fc6136829f0fdf)) (q (w 0x1fce30e86330bf9 0x8323fac47b07f6 0x1f5c327430b8616 0x17fa3ebc3270c9f) (w 0x63438d45ff8c2a 0x6343a447f78e4a 0x5fc3a547f98ef2 0x5ac36747fb8302))))) (q (q (q (q (w 0x194431147fd8302 0x122c400c6170fff 0x201628983fa9007 0xea22d3c5a703f5) (w 0x7240fb48078872 0x4e40ac48098966 0x202e1e384e682b3 0x52406c2650669)) (q (w 0x3cc364c6bd0d92 0x1b32407c0f901fa 0x203c378875b0f5e 0x66414d86e28f5f) (w 0x3ec0788014901f 0x15ee2bd83229023 0xca22dac5b50c95 0xa22409c24302be))) (q (q (w 0x1744191481585c2 0x3340658014902f 0xb842bd82889033 0x1ee4323481b8a36) (w 0x16cc32485968c8f 0x33409747b983c6 0x3c4408879b103b 0x4a4065879a9023)) (q (w 0x17523cdc811025a 0x18322ccc5990c7e 0x20462e3840f0ade 0x13641cc87bb0c5d) (w 0x207e31f860689b3 0x208e20288218caa 0x1702412c2e7064d 0xa242e0c6550c7e)))) (q (q (q (w 0x17432e48278a72 0x20a631e85648cbb 0x17ba415c0010b46 0x20a61cc80011052) (w 0x1782416c26d04f5 0xa222fdc5fb0c92 0x20c614f882f84da 0x68423d48338a36)) (q (w 0x15ae2b6856a906b 0x17142b6c6150c15 0x20de0d081e28c17 0x209a419c2e11065) (w 0x129c23d483985c2 0xbdc199483b8342 0x20fe1a48746907b 0x21061f685210809))) (q (q (w 0x9f4421c7cf0645 0x13fc11084f6908b 0x21263058406908f 0x133a223c521088d) (w 0x14c2423c4f7108e 0xb2c19486478c8e 0x2136305828c9097 0x213e335816d0d55)) (q (w 0x161a428c6150bcd 0x113420b45878ade 0xcd416982f890a7 0x242ac16f066e) (w 0x1f7a2b2c5670aca 0x68414145678ae2 0x1f7e1a487768ae3 0xcc242bc1a104fd)))))) (q (q (q (q (q (w 0x133a42cc23b046e 0x216e27c84ff075a 0x56a42ec4a7070d 0x10ac20b4137826e) (w 0x17c42e415b81a2 0x217e1a4872090bb 0x1672430c3490e15 0x15bc2e3459d8ade)) (q (w 0xa8c136827e8b8f 0x15bc2dd4863818e 0x16ee41581fa8adf 0xe1a2d1c5a303f5) (w 0x17bc1cc482b80be 0x219602781248bdf 0x16ce2d986490afd 0x165a433c79d0bc1))) (q (q (w 0x1f1440a48698f3a 0xa9c38c486b8a36 0xa8c38d486d855a 0x9fa436c86d0e5e) (w 0xbc43d2486f818e 0x1792438c51b01b2 0x21d62c188738c66 0xfea43bc0c70d49)) (q (w 0x175419345fb8bf6 0x146c06c828e90f3 0x21f6286853890f7 0x157e2b0855f0001) (w 0x16c22b0c2f110f5 0x18cc2cd487b8f3e 0x102a43fc5830b37 0x213420548818292)))) (q (q (q (w 0x221618085449107 0x21ba443c56f10dd 0x1602444c18f0326 0x222e2ea85818c7e) (w 0x141c143488d823e 0x16cc13f4287851e 0x223e4458122851f 0x22460d084a703c9)) (q (w 0x48a449c0890151 0x984054487590ea 0x2e609a80b8912b 0x1d2209ac6510bbd) (w 0x20e244bc70d0556 0x165241cc26d0a36 0x16f62de88998ca2 0x4ba441c5211105))) (q (q (w 0xb7c418489b82be 0x210e421827a913b 0x1eee1cc87bb0c21 0xca244fc07f025d) (w 0x182c20548a18496 0xe02451c5210522 0x3fc20b48a58bbe 0x22a60d0870c914f)) (q (w 0x22ae343841f0e45 0x1dba456c7c504f9 0x11042a148af8846 0x22ce24a85249163) (w 0x22d645985570f11 0x185a446c88d0651 0x5ac44f48b78ca2 0x22cc2a588b4913f))))) (q (q (q (q (w 0x10c417385389167 0x22e607b8298916b 0x22ee13f851108f1 0x228e17880e91145) (w 0xeb627f83ad09f1 0x13e615482af0e31 0x1c6c45ec55b0fb5 0x104c39148bf855e)) (q (w 0x217429f835d0856 0x145c2f086531183 0x177c32a88c09187 0x188c31386510c7e) (w 0x186423d81d90912 0x129415788c30c92 0x89a460c51708d2 0x474041887705a6))) (q (q (w 0x18cc2bb85830146 0x178c2f281610c7e 0xf2c1f5838b0cce 0x11ec264819b09fa) (w 0x20e12f842308ee 0x104c21f84cd100d 0xd741e5872309fa 0x19242f0885d0716)) (q (w 0x230426880830c32 0x1cac42f871f04be 0x12942ad842300be 0x149c39384690e42) (w 0x1b04106872d055e 0xbfc17b82fd0602 0x1cac38d80d105b2 0xabc14d82970dbe)))) (q (q (q (w 0x7642454083917e 0x185430f862b08f6 0x217c1c384690bce 0x14fa051c721094a) (w 0x101a08ec4870a12 0x766210835d0862 0xaa415780830e31 0x89e31f86548107)) (q (w 0x1c62284c2970e31 0x10fc209453f85fe 0x20c254849c8aef 0x87c168820c8107) (w 0x1a940c383350666 0x156c39581990396 0xcd40c382d6843f 0x81411b88590bc7))) (q (q (w 0xa4c10f81d103fa 0x1c8c2ad8419008e 0xabc0cc81d50e36 0x10e4209421f8106) (w 0x201e08284188527 0x216618084410a8d 0x22fe02f80590cdd 0x832460c6150c55)) (q (w 0x1a94461c2d105a6 0x151a462c1990e56 0xabc46248c78892 0x8dc11d85e2918b) (w 0x156c46281fd040a 0x18fc32a87948bc7 0x44445587990c0e 0x36c218851907fa))))))) (q (q (q (q (q (q (w 0xbfc18086c10e5a 0x61c352460785b2 0x178c3038333118b 0xfea2f1c2af0ab6) (w 0x23042f34607907e 0x87c2f1871a8bcf 0xcda041c083055e 0x20c38c421f830e)) (q (w 0x1c8a041c2a9055e 0xa5a42cc55b10b2 0x1cb418088590bc6 0x102a27cc2af09f2) (w 0xa6a2f1c5e50f82 0xe1a2f2c0490096 0x13543f147c190ce 0x108c05144d589a6))) (q (q (w 0x1f6c157872100be 0x13e41ab87270a2e 0x20e157855b0106 0x149227cc5e3070d) (w 0x20c2ad85e38952 0x219e3d083868107 0xdec1f6883f09f1 0xabc041871a9183)) (q (w 0x232611d81d08107 0x232e17582ef0fc5 0x1062466c03f0259 0x179446448cf81fe) (w 0x3fc20c829b0532 0x4ac0c080ce9193 0x2c001803f025a 0xa6c14c823b03a2)))) (q (q (q (w 0xd7420e88c091a3 0x1e6c0978747009e 0x3ec35481811032 0x1d2428e88d101a2) (w 0x1c6c150872f1192 0x1d34373874503aa 0x1e6e24f80830d16 0x1492460c4310f2d)) (q (w 0x1e6e3cd88d38aae 0x18941c381dd0915 0x20ec30c86490bc2 0x20ee2ad85248c33) (w 0x11a41a4841d0c31 0xbf446146198a3a 0x20f246ac335066e 0x97c12a820d1186))) (q (q (w 0x235e0c3883d91aa 0x1a6c341855b0cfa 0x236634382a10d12 0x1dd230dc63f0c35) (w 0x1fcc23b4775896a 0x89e11386268fe7 0x1c7c39582bd0d81 0xcdc12f82f8857b)) (q (w 0x18cc31448db8666 0x1c8c22184648c53 0x28c1c2841d0796 0x177c30b847b03be) (w 0x217c24586230ca2 0x104a46ec46906f6 0xd5c1ae87230886 0x6d429f850891bf))))) (q (q (q (q (w 0x21643964509835a 0x147c28e85170e32 0x237c28488dc8a7f 0x1e5c39645098ab6) (w 0x232421584410e32 0x10741e5872308ca 0x11ec0ef80a3070a 0x18fc2ef86170caa)) (q (w 0x75431186270ca2 0xdec42f86df031a 0x2324391465188d2 0x6d40518719083a) (w 0x754328848b03ba 0x77623486df06f6 0xea4328c3df08cd 0x1c8c2098439087e))) (q (q (w 0x1b040ee835706ba 0x1c7c395853f0a12 0x18620eec55b031a 0x2324358450986ba) (w 0x203a29fc6a70d42 0x2166464861981fe 0x23261e9843f08c9 0x2164399873f0752)) (q (w 0x1dfc41e873691bb 0x10e423048df8de2 0x237c32888dd11c3 0x6340ea85090a7e) (w 0xf2c233453f8542 0x1514275833491bb 0x127c29f48df8602 0x83417b82968a7f)))) (q (q (q (w 0x238e12a825f03a2 0x156c24f853f03b9 0x14fe44c862283bb 0x1e6c46c81dd1075) (w 0x235435748998106 0x1cd446880fb11c6 0x12d439086ed0542 0x156c3ba818d03aa)) (q (w 0x8dc07d81d091a3 0x238e14b82990332 0x1cb2472c0771039 0x2342473c7410542) (w 0x20c41d88d91132 0x235435a48998f36 0xbdc17e820d04be 0x1be439382a10e76))) (q (q (w 0x23662ad818d0f1a 0x238c39382a10e75 0x156c0ea88d9066a 0x226434b88d9831a) (w 0xa5a3cdc0830f36 0x124e18085450926 0xa6a44cc42b08c1 0x3fc24ac419092a)) (q (w 0x6b4068829a91c7 0x1876319861c91d3 0x23ae09680250251 0x1e6c476c5570bc5) (w 0x23be11b83348f37 0x832478c1870cf9 0xcdc17b82fd04be 0x20843cc48f38666)))))) (q (q (q (q (q (w 0x23de180829691eb 0x23e6234834708f5 0x11ec301c8b70c05 0x11a41ae83490816) (w 0x10c447a88c0916f 0x1272460c52101d2 0x15ac00048f58082 0x23ee20e88c08ad7)) (q (w 0x23be17e88ef052d 0x572246c35d0919 0x13740e848fd8132 0x23fe2a2829709ca) (w 0xa5a185c3110615 0x11a42444901847e 0x240e22084168913 0x43e0028003021d))) (q (q (w 0x241632c856d081d 0xc942ecc5db0bb1 0x11a424549078cb6 0x2084204490986ba) (w 0x149c485c431116a 0x1474484490d8a32 0x188c09a83869213 0x1e6209ac9090692)) (q (w 0xdf41fd4623883a 0x189e31f862686fb 0xb5a30cc2850c31 0x1012102c1fd040a) (w 0xd7405142d786ba 0x28e390841d0a3a 0x60435282ab0d51 0x241c45a463f831a)))) (q (q (q (w 0x241e28c82e70a4e 0x28c20e81df116d 0x12d439387210a3a 0x3441f6849f11da) (w 0x206435240a38a4a 0x4a4096829b007e 0x18fc38f80a303bf 0x1d3428487468147)) (q (w 0xaac24f88ed096a 0x1a92051c5250146 0x774468450991aa 0x18fe29288ed11b2) (w 0x176c2c540a38146 0x28e2ab80a28b17 0xa1429288e310b1 0x229c22d81de9033))) (q (q (w 0x1c7c39180ff1032 0x20620efc0a303aa 0x7540ef88970aae 0x156c31f40a38146) (w 0x1c82051c0a303bf 0x23b425a872703ba 0xa9438d855b0a4a 0x1cd222dc0a30e32)) (q (w 0x23b425a873b03ba 0xa84397855b0a4a 0x149c29b41dd8556 0x28c0ee845a8c7f) (w 0xac4462871a8147 0x1c64121855b0a12 0xac415480830e36 0x20e05186870e56))))) (q (q (q (q (w 0xabc15588f10d15 0x19f20eec0a30106 0x90c34d81dd11aa 0x156c15086890f36) (w 0x28c15782ab0d16 0x77c34140838106 0x1b7c15582af0dce 0x149c45a40838106)) (q (w 0x28c17387d68147 0x834186854683bb 0xc3626384e683bf 0xdda1bcc34506f1) (w 0xd141ba4377868a 0xd561a1835486eb 0x73a1a9c34306a5 0x6640e941cf8332))) (q (q (w 0x7460cc81d083a7 0x6aa22dc4c5099d 0x131c40541ab832e 0x139e2ab87da899f) (w 0x6fa0ddc1910375 0x6440de41bf8322 0xd9619e8364837b 0x103226dc4bf09b5)) (q (w 0x1b4404440d8546 0x1e6e25089088a13 0x20523eac51b0fa9 0x36c0ec47d78a36) (w 0x28e28c80a283b3 0x1e92404c2a310e1 0x146c41347a58546 0x47628b811c9017)))) (q (q (q (w 0x13520eec51903b9 0xa1442c44d5897e 0x206628e88b6902b 0x22b4c5690001) (w 0x167c0fd40018ac6 0x167e2d081fa8ac7 0x86a0fdc5a503f5 0x16ac11a421b8b52)) (q (w 0xaee2e582ba846b 0xe622d0c5eb0731 0x17c41cc45a58bda 0xe662f983988b53) (w 0x14522d5c6370a29 0x18e428a45cb8c76 0xaee32482ba8a2b 0x86a2d5c6490b55))) (q (q (w 0x18542c2421b8c66 0x15e62ed85788b0b 0x16822b1c6410ac5 0x190c00045a18c82) (w 0x167e321859e8003 0x15ca2d2c6430b49 0x18f42ee45738c7a 0x177631e860e8bb7)) (q (w 0x17da0fdc63103f5 0x184c2b445eb8c26 0x16a630985a88ad3 0x522c9c5cf0b25) (w 0xd0c00a45cf8ece 0xce619c80148687 0x521a2c3450029 0x1c2400a439d873a)))))))) (q (q (q (q (q (q (q (w 0x17c63ab80148bdb 0x522f9c7450029 0x1d6c00a45f78ed6 0x184e39980148c1f) (w 0x5230ac7630029 0x1d7c00a46318d1e 0x18de38f80148c67 0x5231cc66d0029)) (q (w 0x4c1d440158d5a 0x2600483a88027 0x173a007c00f0751 0x1ba419c43a98dfa) (w 0x173e36d85ec8673 0x17ca2f6c6ed0be1 0x1bfc2fb45f18dce 0x17de378860e8be7))) (q (q (w 0x1852307c6e30c25 0x1a0c31846138df2 0x18c637a86328c2b 0x18e2319c6df0c6d) (w 0x1a8400a46378cc6 0x18e62a988de802b 0x22ea31dc4a11031 0x1fa413d463d8342)) (q (w 0x9bc2dd46418342 0x9f40cf864384e2 0x1e7432046498506 0x3c41a146418fd6) (w 0x3a4145466381f6 0x171c145466d85be 0x87610e81aa8d1f 0x724259850903ea)))) (q (q (q (w 0xc2e18582988a13 0x11e425e82150fc5 0x1c841ae87268d43 0x198c1a283928d5b) (w 0x1172331c0f101f6 0x111a371c44507a6 0xb7c14f826d115a 0x3ec07885ce8dcf)) (q (w 0x3ec07886328dfb 0x1c7e0e3849a8e13 0x20a2399c3050669 0x201413e43ef87de) (w 0x16ea3a2c7eb0f96 0x12223abc1b1036e 0x63c0f1475b836a 0x9d4145475f8322))) (q (q (w 0xbfe17f829884eb 0x11423b1c1b50915 0x4c2f8445186ce 0xe2a3b3c009001e) (w 0xa323b5c05f0692 0x3c2f947e98366 0x2b2402c7930012 0x53240cc08700e6)) (q (w 0x130c298414d8b16 0x7ec2e6458b897a 0x14da179c2b705e6 0x16b2413c22b045a) (w 0x17d2127c24f0ac6 0x130423c45638b42 0x16b611582888b43 0x12222fac0390915))))) (q (q (q (q (w 0x121a414c22d0452 0xdc2fa4859877e 0x21c626e84fe8beb 0x126244bc46908ed) (w 0x17c1c448b586d6 0x168625e85a0916f 0x18d245dc2dd0645 0xd0a462c52b08de)) (q (w 0xb6c19148d1805e 0x7c0f248d9858a 0x49443f81e8803f 0x23460cb88d090ff) (w 0x1d9a46fc10b0539 0x9a433d47678ea2 0x23c6009834491c7 0x169a45dc2c51175))) (q (q (w 0x126a123c245048e 0xbd20e5c4e10396 0x16640f342f58b9a 0x175419145cd864e) (w 0x222c09245d58b02 0x14f4281853a9213 0xa2c28687d48a07 0x1d6a29dc7a30f5a)) (q (w 0x14fc0f3453d8a3e 0x160c439838a8a7f 0x97c17d8544921f 0xd341c349118aa6) (w 0x11ec43481e49227 0x14e248ac469036a 0xef424549178f5a 0x147c23484a30eb6)))) (q (q (q (w 0x2424193475b836a 0x104c024810c9233 0x24762e3862c9237 0x1652323c6470645) (w 0x166418f45678ace 0x1e4c0098804863f 0x201628d85368b33 0x122a48fc7ad0f29)) (q (w 0x11a428f81b50a7e 0x161408d453f8946 0x954106411b8b8a 0x60c19b425f84be) (w 0xd9c1b688f08307 0x248628f876291e3 0x248e2e887a30515 0xe5a29dc51b0a75))) (q (q (w 0xe4a1a8c3dd06a2 0x14ea3d5c7ab06aa 0x8fc0e7453b85c2 0x21e20e7c49d0932) (w 0x1cc1a845818b02 0x19c1f4839486a3 0xe54014838e90f3 0x249e1aa838e924b)) (q (w 0x14da2e6c1b50b99 0x246c20b49298f5a 0x24ae29385349237 0x26612b80990151) (w 0x2a627283150a89 0x121a18ac35b10b1 0x136a272c3b9076a 0xe043aa44db8c5e)))))) (q (q (q (q (q (w 0xca2317c33d0676 0xb7c14348598492 0x22cc24d492d81b2 0x14c224cc5330932) (w 0xf1c1bb492f8596 0x2dc0a044918922 0x12d42ac85249263 0x14941c684669267)) (q (w 0x173c06586a2871b 0x1c1414f8702926b 0x1742181c303061e 0x194a48fc325123e) (w 0x235435149378b56 0x4b408780ce91ab 0x604351410f825e 0x125624a88149273))) (q (q (w 0x24d614d803f1269 0x24d4096493b8dfa 0x13e249ac6fd0252 0x23b4388851d06ba) (w 0x127c1f6841d0692 0x13e602785570a4a 0x13e409780cd0d45 0x23ac06880ff0e1a)) (q (w 0x1c0414f8703126a 0x13e649c84e70e16 0x1c1449ac49f1075 0x13ac41d493d89f2) (w 0x1b6c27c87051222 0x12442a1493f8e2a 0x43c00184410826 0x4bc09680b3019e)))) (q (q (q (w 0xc0418288c31076 0x24fc0ba8335066e 0x24e427386db0e2a 0x43e27c87050aba) (w 0x1b6c38a88c30d45 0x3f447d870c9283 0x81435f80cd0b9e 0x1c2c38189410606)) (q (w 0xcd4087871709ce 0x13e4382855d066e 0x24e4097812d0166 0x1b6c38a88d50e02) (w 0x13e4382855d1272 0x20ec2798466821f 0x43c27c87050aba 0x23741c5410f9272))) (q (q (w 0xd241fd85fd10e6 0x13c2ad83ed083a 0x139c09480bb0e16 0x43c27c87051272) (w 0x181423485aa8607 0x1c421c5c35d0816 0x1c04136838b11da 0x1c2c20e85190a4e)) (q (w 0x1c0c06883ed09ce 0x2181c30301ee 0xfec1c380c106be 0x181430487cb10e6) (w 0x5c47580d10f32 0x4a200bc3ed083a 0xd2400b86fd1276 0x1c0c15985c90e02))))) (q (q (q (q (w 0x24e408887070db2 0x1afc2188519009e 0x139c385810f0606 0xc0c35f88fb09f2) (w 0xdda00bc4e70e16 0x105c20c843f0082 0xddc14980088567 0x3cc2e788c90ca2)) (q (w 0x23b438a82b3007a 0x156c087893909ce 0x5c38684f90e0a 0x3c0048080802f) (w 0x23d2040c3eb07be 0x24d400b42b3807e 0x1eca00bc4f90e0a 0x1c0c1ae86bf10ce))) (q (q (w 0x24fc31c871102ea 0x10741a4883b11da 0x13c49c84e70e16 0x13e43828555021e) (w 0x43e00b8717127a 0x43c386844108c1 0x24e400b87170aaa 0xa0200bc4f90e0a)) (q (w 0x4aa087c19b0ade 0x7420bac29b007e 0xa06025823f092e 0x124c07d823f03a1) (w 0x22142928299052e 0xe2e2a585248607 0x124e20b83c506ed 0x153c2a344f98832)))) (q (q (q (w 0x188e07486228b93 0x18e606580cd0b9d 0x1e5237ec30f1171 0x5c38748d58a32) (w 0x23761208900802f 0x1c0247ac51d0f31 0x11c0e848fb855a 0x101c3e184869203)) (q (w 0x24e63e1848a926b 0x1fd247dc8fb0e09 0x11a4250893b8692 0x24a64948644927b) (w 0x24fe38781870d45 0x1a8a4a0c3e50a01 0x1c54387855b11ae 0x1a1438082a30e06))) (q (q (w 0x14da46bc6db002e 0x1fcc1fd4227844e 0x1a1446b88fa8fe7 0xf942324017802e) (w 0x6440c9828891af 0x250e06f840a91f7 0xfac1c1805b0cd5 0x251619d833d0796)) (q (w 0x251e08681390d55 0x251a4a4c55b08c1 0x109c20b80b70222 0x252e0c68948928f) (w 0x6044a6c55708c1 0x1d74213894f8d56 0x20724a3c9470d1a 0x12c41bb495180ea))))))) (q (q (q (q (q (q (w 0x31c1fd49538976 0x18143e5871d12ab 0xcf43aa84211286 0x1d64290833b067e) (w 0x1d0c0b3866a92af 0x57c22f894907ce 0x2566213894c9293 0x1b1c16f87a50e39)) (q (w 0x148420f86ab0272 0x4e6213894901be 0x4e43a181870d55 0x1d644ab875d12b2) (w 0x1a344a7875c8273 0x251c21387310272 0x28c21889048273 0x148419f833d01d2))) (q (q (w 0x251e0bb8460920b 0xcfc19e841f1285 0xf9422e49498a42 0x255e1f58462929f) (w 0x205a4acc3e50ea9 0x1da429382e10c6a 0x117c22e815f0aa2 0xb2c1368341067e)) (q (w 0xcfc19e87b088bf 0x5360a6860c8f63 0x4f4004808d0285 0x4f2046c7650672) (w 0x103a0a1c18102ee 0x53619f833d029a 0x138e27184450a91 0x152600980090671)))) (q (q (q (w 0xcf43b1481787a6 0xf7c40b47638682 0x249e4928926902f 0x18324a2c94512b1) (w 0xcec41a468f8d1e 0xf5423249598682 0x256e2b7862087ab 0x257620b83c50831)) (q (w 0x9f24afc18d0251 0xa2a4b0c6350b62 0x9b406c89638546 0x259e491832292cb) (w 0x205a193c24b064d 0xafc2a348178eca 0x25ae0c0846092d3 0x25a44a3854d027e))) (q (q (w 0xf64317413f8a9a 0x119c04683cb0026 0x1aac0c083fb0176 0x181430487cb10e6) (w 0x1b1c3ac85210f62 0x4fc22484450882 0xcec19f87650a9a 0x1e5c1368936811b)) (q (w 0x146c1a0833f0e3a 0x1f5209fc6c70a4e 0x23ac19c43d98a4e 0xf643a1895f016a) (w 0x1d64202856d0cb2 0x4fc221817702a6 0x146c19f833d0856 0xa7c40b845e827f))))) (q (q (q (q (w 0x21cc1c341538a36 0x1ec60a9871c8c5f 0x252c3a1496d827e 0x2343b4813f12da) (w 0x25b63df8768811b 0x127c41d87430f62 0x25bc09f896c92df 0x2042046c08d093e)) (q (w 0xb7c07484470a42 0x112422086c70eb2 0x4fe215833f067a 0x146c293893707b1) (w 0xcfc215813f0ed2 0xc5a09fc26d0682 0x150c2a38241128e 0x1d7418d854d12d2))) (q (q (w 0xc5c3d88768862f 0xc5e39881390eba 0x1c743d8c29f027d 0xc5e3ae8731062e) (w 0x1d6420e84e70ea9 0x2d44af49378882 0x25a418389310282 0x2d62ad89370b92)) (q (w 0x1d8438386250ec5 0x9b447684b70b56 0x1da428d85270e3a 0x1d0c41d849f016a) (w 0xd0419f808d062e 0x2363ae81390e62 0x1b1c21084430eb1 0x171c428856110ba)))) (q (q (q (w 0x1d8c0da862d0c56 0x12dc3aa87070106 0x146c19d833d096a 0xc5e13685aa816b) (w 0x2d62ab80b50a49 0x2d605a88ed0ec1 0x2d42b0c55708b9 0x37c2074761902e)) (q (w 0x1d7409c8760881f 0x1d86398808d0d1a 0x103e19f833d081d 0x1b1c3b1c2f112c9) (w 0x171c20787590886 0x9b428a85cb0ada 0x149c28d8341067e 0x24c638e83418856))) (q (q (w 0x1c740a9883b0e85 0x1cc43b0849f1262 0x234346875d0272 0x151c0a8810c8273) (w 0x2de4818441016e 0x1d644a4841f0f6d 0xcec19f80c7016e 0x1534046868d0e62)) (q (w 0x1c743ae81390ed2 0x2de0bc8464811b 0x110448181091235 0x436088808d0016) (w 0x4e62098049082d 0x4343b4849f016a 0x2d63ae8731011a 0x1ac040855708cd)))))) (q (q (q (q (q (w 0x50c21f812d00d2 0x109c07e800b0eca 0x2d434681390eba 0xb2c2064081811a) (w 0x14942ab875c816b 0x1272040c081021b 0x11c20c415386e6 0x5c42304761893a)) (q (w 0x53416f87429207 0x3a4290815f030e 0xdbc15987aa829b 0x2552159c003095e) (w 0x246e38e833b067e 0x3a498c42b08b9 0x119c21383c307be 0x16c091493788c2))) (q (q (w 0x5e43a1866b054e 0x161c49b815f02f6 0x37c21089430c1a 0x148419f8765067a) (w 0x1a340bb8936928f 0x1da24a3c765128e 0x1d0c15f89050a8e 0x6040c684270276)) (q (w 0x4f209dc6c70286 0x4c42158427029a 0x251422e41318d8e 0x250c30488730262) (w 0x24dc09d868d0842 0x1d9419e8557128e 0x1d74290800b067e 0xf9422f41318eb2)))) (q (q (q (w 0x148438e829f027e 0x4ec45e87428277 0x1d643ae81310eaa 0x206398808d0102) (w 0x236136829f04f9 0x205a098c1630645 0x3c2a4413b801e 0xf4c3b2813a827b)) (q (w 0x4f63b2813c8277 0x1d0a09fc439087e 0x155c233818d0f62 0x246a0a1c5610e3a) (w 0x103c30287cb083e 0x1da422087590a42 0x1174398842b0682 0x1cc40a1868d0aae))) (q (q (w 0x60423341438e3a 0xafe170828a829b 0xbc40748811088d 0x10ec21e87690d8e) (w 0xd06215833f067a 0x50c04084290275 0x14841a0871c881f 0x4fc1e18759027a)) (q (w 0x50c3988083081e 0x4fe25b8524827b 0x204214434188b2 0x4f438381430682) (w 0x50c1ef81430276 0x4ee165827a8103 0x4f60cd87eb04f5 0x73a0a1c7ff0915))))) (q (q (q (q (w 0xd06257836b0ec2 0x103e1f1808b0159 0x4b2040c0810eb9 0x10a607d842780d6) (w 0x16aa0bac0fb02e9 0x254c24a445984f2 0x106421f85e5021a 0x20407f875d082e)) (q (w 0x6041c6812c821b 0xfec20e86ab0eaa 0x1c1a19fc33b067e 0xe3624f8959096e) (w 0x2ec09481810d55 0x10741c3433f867e 0x4bc472804f0eaa 0x33419d833d0302))) (q (q (w 0x3ec07883390d56 0x187c42885ff067e 0x1d7424f8523071a 0x1c7408687590102) (w 0xe5a086c75d11a6 0x71c14d433980fe 0xa4016812a867f 0xe3602088ce8053)) (q (w 0xd5222fc15f0259 0x12561c78925075e 0x1322a4c0c70f51 0x1f72026c373012e) (w 0x76c1c3437384a2 0x6ea355c79b06ba 0x6ee243848b0462 0x1cc606080c90ad5)))) (q (q (q (w 0x2400780130c29 0x190c13e47618d36 0x6a412d81f28c87 0x3fc20a41a980e2) (w 0x63c0c9813a83e7 0x1ea62ab86f2882b 0x101a31dc3ed0c75 0x1ec61ae879b0f86)) (q (w 0x24622eac5d5023d 0x1f0e15880590496 0x63c3eec34908f5 0x1640924195832a) (w 0x136032804c9023 0xdd2032c3011019 0x1052406c49b078e 0x126220ac6dd0556))) (q (q (w 0x20040ca449989ba 0x12a437586f70f36 0x149424f8191096a 0x234c37941918f52) (w 0xcc240bc4b70de7 0x9ec16c82430582 0x16742b788fb0ebe 0xa840c781930b8e)) (q (w 0xf0c233418f8dba 0xcc625484988327 0x1b640ca895b0829 0x127c25a84b70dd6) (w 0x65625381948787 0x10564a0881308cd 0xf0e3d483c30a49 0x63a24cc559027d))))))))) (q (q (q (q (q (q (q (q (w 0xabc444418f8a3e 0x205434046dd8dba 0x15bc0c786e10dba 0x1bac37b81950c42) (w 0x1bcc24f84b50952 0x1b942ac81910dde 0x63e40b86d90786 0x255a0c8c0f30fa1)) (q (w 0xb0419b41958316 0x436086868c8787 0x24b2340c5510dc5 0x424026468d854e) (w 0x42625e8398809b 0x13e2336c5210cd9 0x14844a144f98016 0x152615185488db3))) (q (q (w 0x142231dc41d0c75 0x129c3b545098006 0x1b860b387c28dbb 0x14f2371c4a31229) (w 0x1b4284453d8946 0x142621186dc80db 0x1b761c9802d0f55 0x1a42372c4691069)) (q (w 0xfea32ec8bf0cba 0x17d42dd46eb88b2 0x9ec11582b70162 0x20bc14681e304fe) (w 0x9b42e3859d0ade 0x16ee0c781b50a3e 0x16ec0f1821304f5 0x6d4136859d0ade)))) (q (q (q (w 0x8cc2b381e28427 0x6d428f84a31052 0x2c42b442338a7a 0x11ec14680210bea) (w 0x1fac3ce87a304fe 0x20413685970b2a 0x68428f8469050a 0x860c781b50946)) (q (w 0x15bc109801904fd 0x84e142808104da 0x78c10986210d41 0x2042d3802103ca) (w 0x6d4251875b050a 0x684136823308d2 0x860c7853d097e 0x63c29483ef0b95))) (q (q (w 0x188423c82150042 0x1d6c14280810426 0xd40f1853d097e 0x6d4251848b03ca) (w 0x255a109c4690a3e 0x1fb414142338aa2 0xfc406a840a87df 0x14741ae842107e3)) (q (w 0x9fc4ad847a8a7b 0x47c0a487988acf 0xadc15c82888b77 0x11a41ae8486856f) (w 0x121e06f81208573 0x1a8603481c503e9 0x2e0058003019d 0x10de2d28611086d))))) (q (q (q (q (w 0x184628e835d0815 0x1bbe07a80ef0c61 0x3c00480130c6d 0x64c23046378cf2) (w 0x1bce1ef84628327 0x18f237bc307118d 0x59c42c463d8f3a 0x9b449183208ebf)) (q (w 0xa1a3b5c2e10a36 0x1f8a143c2f101d2 0x48a3d4c18f085a 0x13523e1c0db02c6) (w 0x63c32444d5831e 0x1d5e0c787568c93 0x22afc18f0abd 0x63c2b54001831e))) (q (q (w 0x15960c785648ad7 0x169a2b4c18f0ad1 0x63c2d145a7831e 0x167e0c7859e8b47) (w 0x1f8a0fdc18f03f5 0x63c12347e3831e 0x93e0c7824e848f 0x232a179c18f05e5)) (q (w 0x63c3214813831e 0x63e0c787308c87 0x21f2098c2e70261 0x16440de47318a0e) (w 0xaac00b48178ad2 0x20d62b485a69053 0x211242cc0ff067d 0x13ea43ec2ad018e)))) (q (q (q (w 0x11a449d4889861a 0x148406f85ba917b 0x240078630917f 0xe62465c7870026) (w 0x230c10f48fb8ad6 0x24160828416843f 0x9e0fb802703e1 0x119a48ac4230e15)) (q (w 0x1f0423b4919831a 0x1f0620f879888ef 0x54a076c00101d9 0x37c14541538392) (w 0x72613685210546 0x146421880db0811 0x248e1a483fa9237 0x1c52496c32f0bc5))) (q (q (w 0xc043c9493784ca 0x176c1b2493b8e7e 0x2cc09743658bde 0x16f40f340b3825a) (w 0x1c5415081b5105e 0x127c121804f03de 0x2440a345bd8a3e 0xcb41d0820104c6)) (q (w 0x1f1413f40918656 0x1c5415081a10516 0x3d40a080cf0122 0x2cc06880bb0752) (w 0x147c2de812d025e 0xb641d3820b04da 0x1cac496878d065a 0xea2048c32f0a4a)))))) (q (q (q (q (q (w 0x742067c0f101f6 0x4b414d803f03de 0x1494048873f019e 0x24b4197832d040e) (w 0x68431d8774807f 0x24629288eb01a2 0x1c54067c9510d71 0xcbc07f877f0122)) (q (w 0x23ac395892d0f1a 0x33a048c32d007e 0x20da067c03f065a 0x166c0da8243093e) (w 0x9b4150828b0b86 0x149447580d10a3e 0x24439f80cf0e2a 0xcbc19682d9007e))) (q (q (w 0xfe395892d0f1a 0xa840da87b904fd 0x6d4417409184da 0x147c28b893a819f) (w 0x86426a85368283 0x11e43c9850d04de 0x1eb4180886f0506 0x165439f87eb0f3a)) (q (w 0x31c0f480910b2e 0x16439582af0342 0x9a413286370e2a 0x1d8416c87650486) (w 0xe841d283a7007e 0x24b43c684690282 0xfc2518936807f 0x48201fc92d0f1a)))) (q (q (q (w 0x153c2a24091818e 0x820a0c03f098e 0x33c13d82eb0432 0x1e8c3f5851704da) (w 0x1e7423c85950ffe 0x128c23481a10b2e 0xa5c480829883df 0x11fc01f82070433)) (q (w 0xcae0f781e2807f 0xfc39f81b50542 0x128c121872b0342 0x9940a087930e2a) (w 0x8e0118282807f 0x1e320a0c4af0a49 0x1e1a01fc03f0952 0x1b6201fc03f1076))) (q (q (w 0x5a196c28d0a26 0x11c466432f8106 0xe864768786808f 0x1e1a1d2c4c71161) (w 0xac0a243a78f7e 0x5441d486b9028e 0xc640808107029e 0x80414b829b05aa)) (q (w 0xc82015c20b040e 0xb2c20681458f9e 0x1d4415382430e56 0xac39f82e1007e) (w 0xfc1d387930ea2 0x134c0c781088057 0x14dc13e85310372 0x1eb43f587a71062))))) (q (q (q (q (w 0xc842e885d30f46 0x145c170829f04da 0xc620a3c2cb0a4e 0x81c14b829b01ee) (w 0x51c395414f8416 0xfc3a882430eca 0x53c39f83a10f1a 0x1e4c01f802b0d36)) (q (w 0x155c3c3402b874e 0x6d40d0832a829f 0x9c43ab41518946 0xd2437242a784de) (w 0xcae2a6878685ab 0xb521d3c313118d 0xfb439584050c06 0x1dfc1ae851d083a))) (q (q (w 0x12dc38a87750753 0xcac1d285430856 0xe843c684c70f0e 0x1b52195c02b093e) (w 0xea42158431016e 0xcac3c9849f07fa 0x13cc278826b0e2a 0x81c01f82010eea)) (q (w 0x2de1d0878d0056 0x1e1a1d2c8290e55 0x1e7416a40b7816e 0xea60d081e90b2e) (w 0x1cfc14ac0ff0529 0x1cac22181510632 0x1e34121820b032a 0x1c5419587930742)))) (q (q (q (w 0x13c41d2878704d6 0x1d4401582070402 0x2de05b877f007e 0xe843c682430751) (w 0x17c3a883a5093e 0x1dd438a80b70d36 0x12dc395802b007e 0x42c20d402b8056)) (q (w 0xac0f58524816f 0x21a441b41eb829e 0x90c24f877505aa 0xac0d683a10f1a) (w 0x1d440f588290e2a 0xfac3c3402b807e 0x9ac26284c709ee 0x8040f58207007e))) (q (q (w 0xae395814f0056 0x1e1a01fc57b0391 0x15a42c8414f91a6 0x233c3bf41eb8376) (w 0xd5c1ae873f0d36 0x21441c286e30a12 0x68433c861f00ba 0x1c541e583eb0dca)) (q (w 0x1dd425b84fd0692 0x127c01584c5098e 0xe843c6802b829e 0x8063c3855b0e56) (w 0x53c25b832f0f0d 0x12dc0a742018402 0xac39542078e2a 0x8043a883a50f0e))))))) (q (q (q (q (q (q (w 0x12a43c6820703aa 0xae0a78523029e 0x17320a7c1a104f5 0x1141bb420185c2) (w 0x31c1a48744808b 0x82e2b183ce840f 0x68e0d1834f08f5 0x9ae06a80dd0ad5)) (q (w 0xcae29482c70a61 0x37c01a80330659 0x6f42cf858e865b 0xb9416e85a6870b) (w 0xe9607585648743 0xc8441781d704f5 0x75e2ec85c70ade 0x4821d4c0c90ac9))) (q (q (w 0x102a028c05101ba 0x106e135856b06c6 0x574021823d03a1 0x11240b887c70626) (w 0x10141de892a8087 0x1124119423d885a 0xef626585308467 0x7940f48229037d)) (q (w 0x131601d81e4837f 0xa0a263c5290a61 0xef2278c2c9034a 0xd6447d42cd859a) (w 0x73424e43bd8696 0xbf40cc820c839b 0xac14c829b05ee 0x7e00c801e89e7)))) (q (q (q (w 0x130e26184c10c69 0xa0a284c58f037d 0x1f82286c19d0592 0xb8c2d145238302) (w 0x17ac1e742db85b6 0x1d040bf883c879f 0xac34e86ff0d76 0xef61af83bc8ac7)) (q (w 0x13122d1c1770d3d 0xc40f244c5806a 0xc6262840b006e 0xe1a14bc199052d) (w 0x9d2262c35f00aa 0xac17d427581c6 0x836015820c85f7 0x215217cc02b05f1))) (q (q (w 0xac42d45a78056 0x176e01588c28b7b 0x236a2f5c02b108d 0xac47946378056) (w 0x77e01581de8cf3 0x22185c02b0615 0xac00740098056 0x4e0158012801f)) (q (w 0x97a34dc02b1221 0xac41e425f8056 0x1b5601588f08d73 0x87a1b9c02b06e5) (w 0x2c4076402b8056 0x5ec33f40b1821a 0x1aca076c7bd0d2a 0x18ca0bdc17f031a))))) (q (q (q (q (w 0x23dc307421f8012 0x1f8c17484368e2b 0x4c307472b9026 0x3c309473f8012) (w 0xe023a8c0090026 0x87a3b0c3bb076e 0xbea10fc013001e 0x1d96199833704b2)) (q (w 0x1c00681990e29 0x4c2e747158022 0xdcc19a47758012 0x2a40ef42fb85f6) (w 0x77e23484788153 0xdce33f80c70d81 0x1c920ddc5f50375 0x102a3bfc695018e))) (q (q (w 0x11a423d478786be 0x1e4e43b867c8f1b 0x168e3fe85a30d65 0x1ee613384b903ed) (w 0x1d9416882d305f5 0xd403042d18aaa 0x4840b08349069e 0x15cc06d811f0816)) (q (w 0xfb41fd85ef086e 0x32c066863080c3 0x5c40c386c485f7 0x1e1e07387868ae7) (w 0x1ef618783090419 0x150a058c0c90161 0xde41e283c7878e 0xb240d2827a878b)))) (q (q (q (w 0x6040c5865e834b 0x1dd600787748cbf 0x83239fc00f0e7d 0x96417c47c785ee) (w 0xbe617e87c684b3 0x18c23e3c34b11f5 0x15aa080c101020e 0x9ea083c0bf018a)) (q (w 0x157435c4217842e 0x1ef409b820c8abb 0x1f3e4138320826f 0x204e06080c91069) (w 0x209e1ae88670809 0x4a241ac20f09a9 0x127241ec0f702ee 0x4a2406c4b1101a))) (q (q (w 0x36c48648478302 0x1c84273872490ab 0x1ee603e87b890b7 0x1b62433c4e10935) (w 0xfac23348699272 0x22c6077860e90df 0xe5a461c4b711a5 0x1eac1cd83c106aa)) (q (w 0x23364618724918f 0x48a2c0c5810245 0x21cc1c44123921e 0x18a432c811c91b7) (w 0x134c20286090ada 0x219a478c361085a 0x61c2ed83350476 0x18143e586ea90cf)))))) (q (q (q (q (q (w 0x10741f686110c76 0x11ea375c4690692 0x1e742d583fb04f2 0x63c45e48f38f96) (w 0x6b40fa83990336 0x1e6c2fa804f09ca 0x178431283870702 0x11a4375835d11e6)) (q (w 0xd2420e88cd07da 0x63c0d387f08beb 0x1bae2f783990aca 0x9c4216841b0211) (w 0x17e40d388c50f82 0xfec3fa87f30c0a 0x11a429383ed11e6 0x11d449747f1818e))) (q (q (w 0x18142b787a70506 0xd9223ac2cb0c1a 0x1f04205842d006a 0xfb42bf86050242) (w 0xd6441183d8806b 0x38c07586eb085a 0x1bae1a4841d07da 0x190c3e7c2e50f9d)) (q (w 0x15bc14184f1034e 0x1d142e986530c02 0x34448647f387f6 0x3740298120917b) (w 0xd2410387f30afe 0xd23f9c2ad07da 0xde201ac7450fe2 0x1fc61c983970782)))) (q (q (q (w 0x146421683611269 0x20360e3880c918b 0x22c2479c7bd0531 0x3bc2f948b181ea) (w 0x243436748f781ea 0x7e2480c3ed0f12 0xa2c12185bf027a 0x9b417080750ed6)) (q (w 0x1e243188521053e 0x3dc07a80ef0e72 0xb2c25b854b1202 0x3be2ab80d1119a) (w 0x1e3a09ec5a30259 0x243e28c851d067e 0x1fc09587e505f5 0x1acc2fa87e58ede))) (q (q (w 0x149c3c18111021a 0x12dc4878789067e 0x9ec23785308beb 0x11be3f587a70b56) (w 0x7dc03f86eb0edd 0x1f5c1458243035a 0x11bc2e985bf0642 0xa7c136852705c2)) (q (w 0xfb439c87890a42 0x17d4088810d0596 0x3bc2ab88cd096e 0x16cc08f40ef8a96) (w 0x19cc0cd81670506 0xe4427a83e903f2 0xd1c23a840b06ae 0x1fcc3b7803500f2))))) (q (q (q (q (w 0x240425b85270202 0x1d7416583ed0f12 0x34446682ad0aae 0x152c3c440358a96) (w 0x12222fac51908eb 0x1ef410784d5044e 0xa6c14c81ad05b2 0x1b3c234896104de)) (q (w 0xcfc29388550f06 0x1bd43ae82cb0f12 0xfb401a854b055a 0xd646685570bea) (w 0x1b6417083bb00c1 0x16142ff81c90f82 0x16c42dc87a30f3e 0xd439c80df081a))) (q (q (w 0x1d7434a82ad0bea 0x155c0ea83ed0efe 0xd607788cd0596 0x231c1e08029072d) (w 0x8dc0e9406186f2 0x126c277802681df 0x9dc19141d3838e 0x1e742d5815f08f6)) (q (w 0x194c1fa89510bb2 0xb9c05186b30cb6 0x107c34a83ed0a4e 0x147423484750596) (w 0x198c36781d30f06 0x1fc46686f501ee 0x1dbc25d841f0d2a 0x2c03041d3883a)))) (q (q (q (w 0xcfc3f2812b0dba 0x1fc25d83fd03a6 0x107c34a841d0ede 0xb7c2bd866c80c3) (w 0x227c09786cf02be 0x12409e41d380fe 0x2ec36e82fb0dce 0xa7c13686b303a6)) (q (w 0x12ec03f80610e72 0x107434a876f0596 0x23342ab8035083e 0x155c2ac874a806b) (w 0x1d2a01ac03500c3 0x11bc2df413d9186 0x146416583ed0516 0xb84136829f0a4e))) (q (q (w 0xb9412487a883a7 0x175444685bb05ba 0x89e4848322841f 0x47a0e9c0df03a5) (w 0x12c4292423782c6 0x1474290873a8493 0x11be224890285cb 0x11d63d9860b0cd9)) (q (w 0x11ee0b182df0f49 0xcda01ac035027d 0xb4209fc18710ce 0x12c441d42d1830e) (w 0x1fec2ed87648913 0x176c19b457b8636 0x94419a45bb82fe 0x7c2182c57b060a)))))))) (q (q (q (q (q (q (q (w 0x6aa0cbc1970332 0x5fc18241ab804e 0xd8c1b088fa860b 0x17d634787988af7) (w 0x6e60dc83631105 0xafe136829f057d 0x8da305c7bd0539 0x964199423781b6)) (q (w 0x84a12cc16f0b4e 0x16c41a783338ffe 0x11a40f7827f0ace 0x9fe150826d0342) (w 0x6e2336c84d0811 0xd7c44141b981d6 0x1674199435f8366 0x68423c86210c2e))) (q (q (w 0x1a6a199c26d08d2 0xabc00b447989d6 0x1a3e19d87c689d7 0x3a421882f10be9) (w 0x18a40d182128beb 0x16fc2e1879d0b36 0x68e13681a108d2 0x33a2d9c5b30505)) (q (w 0xb84251869b8346 0x77e25181de8dcf 0x22e2375c64f0e61 0x19741c347318f7a) (w 0x10b408381088cbb 0x1ef40ae410781ba 0x9fe251827e82bb 0x4b23b2c17108cd)))) (q (q (q (w 0x59c43f47a581ee 0x181401847a980b2 0x2e42f940318b2e 0x5ac093807700d6) (w 0x49e13787e28173 0xa0a16bc51d05ad 0x1bac42247b3828a 0xd7e075835e8dd7)) (q (w 0x1b923e0c0f71161 0x155437b46e58946 0x5e60bc82328aab 0x1432119c52104e9) (w 0x146c15f42758556 0x14362ab88d6857f 0xb5215cc51d0571 0x147c06742d5894e))) (q (q (w 0x5461508150819f 0x1922aec1870ab9 0x31c05840658aa6 0x8615080208163) (w 0x22fa37bc29f0ed5 0xa840f7476b883e 0x1f1e19e836483df 0xef2103c423040d)) (q (w 0xcf42bd43bd867a 0x11ee06c847a867b 0x17d22bdc51711e1 0xa840d145f58a42) (w 0x1f5e28e89348347 0xcb201fc2a3007d 0x128c199432d8a42 0x19b6290866c8667))))) (q (q (q (q (w 0x84a355c4a10d55 0xa9410042138342 0x106e28e841a8403 0x33a15cc4a10571) (w 0x128c0d140cf8542 0x84e15082128347 0x1daa243c05f090d 0x119c22e815f0856)) (q (w 0x59c02d81248ed7 0x50e0a185b08fcb 0x3dc21482fb0251 0x84a214c6cf0ffa) (w 0x122a3f9c7ff0b36 0x23f409b433d867a 0x247424541378f7a 0x1bae37583228ff7))) (q (q (w 0x148443485111105 0x107c34a47fd81be 0x1640b38580909b 0x215620e876e8b03) (w 0x2a433c0db1215 0x1fac31e400b8302 0x21a60cc829a8c7b 0x1243e6487f91e6)) (q (w 0xbd2024c4b1101a 0x236c2c141fb83f6 0x160e1a287cc85eb 0x9f23e6c2e70dd5) (w 0x844194480d84de 0xfa108c2c90506 0x215a01fc2df02c6 0x15cc35442c984da)))) (q (q (q (w 0x600085088ae7 0x142617781af105d 0x29a417c0f1067d 0x3ac3f44097812e) (w 0x5160a2814e8fd3 0x82446c26d029d 0x212422340219002 0x5a424c2f101d2)) (q (w 0x7c42b489f8542 0x77c310859d0ade 0x9b425181a10666 0xbd4092401f836a) (w 0xcce43a838885eb 0x220c146850f0ff5 0x21d619886f88713 0x1ff63fe85130711))) (q (q (w 0x1e6a458c95b0505 0x23a43cd48bf836a 0xd743cf87ff080e 0xf461e8839491af) (w 0x1ff2424c4311091 0x1ff60da835d01be 0x121a46dc8ad0391 0xc3427e428f851e)) (q (w 0x108429087fc89fb 0x95c10647fd894a 0x102401c87c684af 0x38c1d24039880a) (w 0x12fc15c878a874b 0x169411884da91d3 0xae647482b90f36 0xafa26dc35d1055)))))) (q (q (q (q (q (w 0x1041c745a581be 0x15c489482b872e 0xd7429e81ea91d3 0x14f621582d683d7) (w 0x7ae3cf87ff03d5 0x69c2cf82c304f5 0x6940de88170b1e 0x20c4119828b01d6)) (q (w 0xa7c13685c70ade 0x154c26e854481d7 0x61423141a58602 0xdac259849c837b) (w 0xa2e16586468467 0x1fd2161c54f1109 0x129c1a485670a26 0x12d424844b38342))) (q (q (w 0x149420981390a86 0xa2a248c4410a9a 0x1682145c16305ce 0x128c0d087b51002) (w 0x43447d44bf897e 0xde01b881689bb 0x13941db850f0809 0x10642298376876f)) (q (w 0x12dc1c54545882e 0x163e28d87628aa7 0x168628d84310c45 0x10741f685ff1245) (w 0x67c1a587ee8c47 0x1d8e09c8376833f 0xf5240bc349112d 0x180c16b43d5887e)))) (q (q (q (w 0x180e1f6841d102e 0x117a418c9170ba1 0x156435c4885809e 0x17418f81e8912f) (w 0x5fc44b431f8496 0x5d40058046912f 0xa6414d823b03a2 0x15341d3400b9186)) (q (w 0x22860b388a082eb 0x23c6268842b1255 0x6ec315885111d1 0xe6c1d588888377) (w 0x18ae13688da8757 0x7d435080750b05 0x248a350c82f038e 0x65a444c4b30a1e))) (q (q (w 0x139c37a419784ca 0x23a62a587da91b7 0x6840a7895b0fb9 0x21d42e784690946) (w 0x3400380110aa6 0x18cc136829f0596 0x17b42f886190c1e 0x44006800711b6)) (q (w 0x230c37385ce8aa7 0x34319829f0a36 0x1be243ac011000e 0x1bd4307887511da) (w 0x80c0cc8319052a 0x17c42a986ff0412 0xa5600680070022 0x23ce37c88ed0de9))))) (q (q (q (q (w 0x203c47988750de9 0x442f8829501f2 0x154c37f800d000e 0x154e48e88be852b) (w 0x230c37a480f819e 0xb8440786db10eb 0x21a43e0831891e7 0x1c008860f052e)) (q (w 0x80e1048203001a 0x80c47988db0dd9 0xa5437885f10dfe 0x44003800d0c66) (w 0xae418a82d68407 0x20a432086050c4a 0xfb420e80350b9e 0x23a42f684a10692))) (q (q (w 0x18cc37d86e90596 0x11fc0088007001a 0x80c29984690a3a 0x3414a86f10be2) (w 0xdd2101c011000e 0x127424d84df11b6 0x66410186f90952 0x666341800d052a)) (q (w 0xe02101c7bb0869 0xea2104c4e506b6 0x1f4c37a42958182 0x3400885f70d7a) (w 0xae634180070f5e 0x9b428f81a30519 0x20ec37a4315836a 0x67c47d43198332)))) (q (q (q (w 0x1bec374895f0176 0x38c1f6826d0372 0x1a0c2e7831501a2 0x3400385ed0332) (w 0x12d437a82b90022 0x127c01a40e38632 0x38a18ac6fb0632 0x38e15c8315113e)) (q (w 0x1a6c16a82e90041 0x1bb2010c51f094a 0x8415cc5590fb6 0x173c44f801f0996) (w 0x34003801110ea 0xdda010c19901c6 0x2ec09740e38782 0x684027837f0ace))) (q (q (w 0x6d423481ef1122 0x17b425b85cf113e 0x20ec0c6849f0fb6 0x3400380110ab6) (w 0x1bd4341819904da 0x38c20943158dfe 0x17dc0c6844108ca 0x23a42f6841d0dea)) (q (w 0x4401083150a9e 0x664341800d000e 0xb6446a402188fe 0x101c2b68659052e) (w 0x7fc27980d1083a 0x66430c86f106ba 0x1b2421882b90d06 0x1bfc0ff84f30f82))))))) (q (q (q (q (q (q (w 0x66430c86f10e2a 0x4400680070c1e 0x1b7c01081ff8d06 0x1d6c40082d48043) (w 0xae446186da8573 0x3400380110c66 0x8637a81ff0042 0x1bd401084e70dd9)) (q (w 0x7fe06388888043 0x9b42d887f30b6d 0xc5643d86d88573 0x218a0ffc42303fd) (w 0xc660d081ff0fda 0x4da1bac1671021 0xb2c4b3437f8216 0x233c30743a984da))) (q (q (w 0x24602f80908783 0x2102203c26d12c5 0x24221ac3590ec2 0x10e409c4091855e) (w 0x12760b281dc8273 0x137e07880fb0bed 0x18e03780630bed 0x103204bc067012d)) (q (w 0x139620f83ed062a 0xda62578369124d 0x13ce12581650651 0x15c029851d03d5) (w 0xa3e136828e83d7 0xe222fbc2cb1085 0xe2629081b506ba 0x159a1b8c3710aed)))) (q (q (q (w 0x19c1c8457788d2 0xeec3e3406786de 0x15de0d085768c1f 0x200a2b0c3d30ac1) (w 0x128c23486e5036a 0x18641a682b88c33 0xd3628f826d029e 0x111e16f829f088d)) (q (w 0x21c2193c165064d 0x108426d46198aa2 0x1b541b3800889b7 0x119c1ef82bc86cf) (w 0x18ce0bb814b08c2 0x119a341c8e50d49 0x1c9a0c5c3eb0316 0x1740b284a90b9a))) (q (q (w 0xb7c390849f0496 0x1af60c086a48b9b 0x197c40e46838d06 0x209c027805d0d4a) (w 0x1c8424f83ed083a 0x1c9c28b88c30e02 0x10ac42f88d30952 0x534352465f8d06)) (q (w 0x1b5610f86c987be 0x197c391843f0872 0x7cc391465f8aae 0x17341258719093a) (w 0x65438d83770cce 0xc32f894b0ac2 0x1c0446984a90d06 0x18cc36088c3065e))))) (q (q (q (q (w 0x13a42a141958aae 0x10ec36a41f388ba 0x654396868103e6 0x1b220cac8d30aae) (w 0x111410f872d0a9a 0x216a0f9c72d0876 0x20c0da82870aa6 0x1116125849c850f)) (q (w 0x1c8c47682870e4d 0x64c1ef821f0872 0x230c38081f308ce 0xa1e2ab86330d82) (w 0x1fdc1ec864f064d 0x7cc21582f1050e 0x1b04461832f0e02 0x155c0c586670c66))) (q (q (w 0x2e476800a83e7 0x6540f987190e12 0x65435e8460832b 0x179c42e41958aae) (w 0x11a4252848b03e7 0xf4c1ef821e850f 0x11842338439093b 0x2092274c6a5030e)) (q (w 0x156c274454382c6 0x1c642ae86a489d3 0xcbc27387210ffa 0x65434386df0e02) (w 0x13a43918727119a 0x816102821889d3 0x15360bf87330b75 0x16f22a9c5590bc5)))) (q (q (q (w 0xb4e2ed82d309c2 0x95631b82550bb5 0x13a2270c5a702de 0x1592274c7250aa6) (w 0x201202bc05700a6 0x12e419c45bb85c2 0xdfe0b6837e8673 0x87a25cc1050535)) (q (w 0x182a2dec439087e 0x6a60e384ad0352 0xc8a02bc0570bdd 0xed41db44ad8c9e) (w 0x25e1ee8096876b 0x223a0e6c36f0399 0x1b3a1b7c54302c6 0x1f521dbc67302ca))) (q (q (w 0xe4a1eec8411042 0xd0e1a283430956 0xfea0dec3eb0379 0x3fc26f43ef87de) (w 0x7e150801e87f7 0x1422255c2a90ff9 0x14843f444df8542 0xc6615483188a13)) (q (w 0x7fa2a1c2b11141 0x129426d41ff855e 0x246211809089b7 0x84a1bac2b106e9) (w 0x134c462421384da 0x4de0b681368b9b 0x18aa243c2a9090d 0xebc1d545e38546)))))) (q (q (q (q (q (w 0xebe28e83b48757 0xd321b4c39b06d1 0x128c2bb434d8542 0x6a600381a8876b) (w 0x219a2bbc24b0f51 0x147c34d45e78a32 0x18ce28f86e68c57 0x5122c0c24b0b01)) (q (w 0x12941c441458556 0x67e064819e8713 0x3aa0f5c05f03d5 0x5c41b940eb8a42) (w 0xd141e043738f26 0x18de37287828783 0x197e051864f0261 0xeca340c55710dd))) (q (q (w 0x78a047c08f099a 0x230407641e38b5a 0x3f431840ed8222 0x22c04b43b381e6) (w 0x7400c8566812f 0x7bc41681e50572 0x684234826d036a 0xeec117872a8033)) (q (w 0x1b640e4828d0812 0x148413687a30f3e 0x6d430745ad81be 0x142414686d90812) (w 0xfb42be87a30f3e 0x9b406f8521083e 0x6d41dd83648a13 0x1e7c14686d90812)))) (q (q (q (w 0x14841f687550f46 0x1dcc284805104da 0xd9620f80c701be 0x31c1b285b110ad) (w 0x183c204436584da 0xeee06f85210db2 0x1c2c15483650e41 0xd9622184608553)) (q (w 0x10261f687b70c21 0x248a307c7630825 0xde2341c3ed083a 0x1e743ee469b918e) (w 0xbfe07b82fe8d4b 0x1fac42b80c30425 0x170c314859b0b7e 0xa3a2e1c28d0187))) (q (q (w 0x524048428f8842 0x136a0a4c3ed0c22 0x1a3a2fdc3ed0bf6 0x144444346bd885a) (w 0x6840ff84b30c02 0x180621181ff818e 0x1fd2364c41f046d 0x218a36ac7ef0a22)) (q (w 0x161c2b7812103b6 0x31c3cc866d0c1a 0x9b429083ed01be 0x1b9e1a782b88cdb) (w 0x151a374c7eb10ad 0x1f2c341444f889e 0x3f607e84268a8f 0x134c1ad81f30f69))))) (q (q (q (q (w 0x18020f9c517094e 0x1c8c1adc1d509d6 0x8941d8845a884f 0x87c1bb8292844b) (w 0x1bee28c823c8763 0xa1c05f80c50ead 0x217c2fd84770996 0x129c1bd871d0e52)) (q (w 0x1ab428e846900be 0x124439188ab018b 0xdec46984a90e4e 0x108406246ff8222) (w 0x1f8a062c47f06f6 0x11dc14384cb0362 0x108c234805f094e 0x91c1e781228363))) (q (q (w 0x1b041b781630496 0x104c20c844301a2 0x108c0f981b106ae 0x145c062872310be) (w 0x129c1bd871d0e52 0x1cb4274871b00be 0x23b439340c58dfe 0x237410c40c5818a)) (q (w 0xff40ca88aa8247 0x247c08386468363 0x59c12585810dc2 0xb7416285190a4e) (w 0x7ce1308256820f 0x13242688929098d 0xfac0f9850109fe 0xb1416e81070cce)))) (q (q (q (w 0x1a1c38e86df056a 0x1c040d88557032a 0x1c6c29388cd065e 0x1cb4062851909d2) (w 0x65434384a90662 0x41e466832f0e02 0x1b0415e809302b1 0x284068887706e6)) (q (w 0x15e419983750f86 0x17a40b3824b0b0e 0xf7c24e88b70cce 0x1a1c02f83cb07d6) (w 0x1c9c252837b0d5a 0x36c44087c28127 0x1e7c29e84628143 0x136c2fd85df06e6))) (q (q (w 0xfb4049885f0142 0x6c42ab84e90e36 0x654343805f065e 0xdec35688cd0e02) (w 0x216c08387270a3a 0x4e447683b08127 0x2860498723043e 0x24c39185bd08b9)) (q (w 0x193c46c41078aae 0x58c17380c50f2a 0x110c39686c10a2e 0x1c9c307842b0882) (w 0x13a438d872111da 0x24c39181950d0e 0xcbc38081070736 0x282049c4e71186)))))))))) (q (q (q (q (w 0x24c1f283df07a6 0x286258871e8127 0x2252049c0930e49 0xf2402240c58112) (w 0x171c2ce81e2808b 0x8f401c4107835e 0x56649987768073 0x656180854f0605)) (q (w 0x1aba0d7c2550b4d 0x620d8c6ed112e 0x78e0a882430786 0xb0419b817f0d5d) (w 0x54444f82430032 0x154c3b880930e16 0x156429284b7093e 0x11e42a686ae82ff))) (q (q (w 0x6c439a817f02b2 0x24cc37685590a4a 0x5062ad814082b3 0x9b442b86e70769) (w 0x6c602c824e82ff 0x170a0f9c5590f91 0xadc0d8421f836a 0x79425e821509be)) (q (w 0x5440f780c30032 0x145c0d084a3003e 0x33a0d8c1b504da 0x172a061c26d0186) (w 0x53c179852d020e 0x32414682b901d2 0x5fc0d1862b0996 0x6d423484a3003e)))) (q (q (w 0x148413683ed0342 0x6941808204820f 0x156435c8679034b 0x8562ac87e0840b) (w 0x1e0a127c6950d22 0x1c3c19880c702fe 0xa8c2ac87e10f12 0x230c385425583e6)) (w 0x31c198877102fe 0xa8c12a876f0eee 0x9560ac8093049e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3300651863796167059305211869282711465090924548),(4,119860593524869),(5,123707340300438),(7,119860593524871),(9,119860593524883),(10,85771705958532),(11,11274756136),(12,314468205850096096134746775593),(15,486445388296265769),(16,10939588632),(17,93089834031255385895239685),(19,1044931881915957381),(20,108312164221061),(21,77379554359460933263442077),(24,69122249362666984037601406715074740231),(26,92915846938711),(27,252559716987521837669197955076),(28,520008283728171982878934310459205120311368),(31,26296534923593984560586777),(33,631418941572030865646854316182),(34,126457260597391),(35,91819959591047),(36,8523359642337515217047),(38,8523364128893101547655),(40,693273021577830168731614085127),(43,32039412240662230179397641),(48,2105408),(49,7895895594564756512854),(50,1148524020133863584),(51,70126220870269782511984775),(54,127007083274375),(64,1491011),(65,15099961385),(70,11363487116369903132692),(71,936861435589664925),(72,10330505473189956755478),(73,52),(75,61964864567030738534408327),(76,7674633752569565028492),(80,130857387352233),(81,1720444882482896927),(84,9445881505701604638879),(88,1992487067235100303366),(89,87971199082632),(90,1387144423049437209),(91,999917328065290399),(92,628934294346180579468625739902),(97,31132127503573660492701721),(98,7674624745370176069774),(103,11437445230550093045801),(113,1035942826683719814),(117,589386673847030769942861214550203983839272),(118,58336611337118160037535799),(119,1035927981732978822),(126,968384431541919879),(128,1008906932516479108),(131,2555846084481488850842325155749929),(132,224307687571522),(134,548888),(135,15975623494759893843988),(141,93996048654502607250948104),(142,7748766872050519959116362566647870),(145,1076486767530926248),(147,32039412209129887707283500),(152,96718751334932021088870425),(154,257522661258232984157601185800),(155,549700692145365843257385468049),(156,123709756727431),(157,11363487114170745634852),(158,12886286400),(159,633895426335061527325140336797),(160,127008694149313),(161,93393873465262491872837670),(162,19647332235247982129578025),(163,38387195099316973690331184),(164,255042247670882119209132957718),(166,1153045213624901785),(167,11363464596172608782377),(168,4685936895723972198441),(169,1044962121572753543),(172,12953264200),(173,14429184023),(174,549700692145365843807275499662),(186,140202833535135),(188,140202833338513),(189,12953329817),(191,3800281511003427250196),(193,9445602263833278390417),(197,140752589103249),(199,1842008535035191302),(200,1040449724912705683),(201,140752589545632),(202,1148524020133855385),(203,127556302217379),(204,12886237208),(207,217902232587005893761468538885),(209,1400676112652476457),(210,9408708776236084953244),(212,69822218352271570802712709),(213,8560081978304991903909),(215,9445602249538553503901),(216,314467902179777139779708461081),(220,255042247670922653255986462727),(221,26856408471496634866208231671424183775909734703109),(222,1153045214564425873),(223,49187399129987718734583325122975825926),(228,11437373172956055117849),(229,127558852468911),(230,1044962120633344135),(231,8560329690579020873862),(232,1035923583082487942),(233,4685864843627626668057),(235,71946858757142748189193566066825379881),(236,103367843513964111937658905),(238,38386604798998067085049887),(239,1603340847884345380),(241,42539210766350012508794769075708796969),(245,68623504908040331697814292930874253321),(247,10957937993564689965097),(249,13490462889),(253,311992928758686608703401328670),(255,3246955750535561814041),(256,2576123542324171682469133957726216),(257,3911137632875260166174),(258,9408708772936543387808),(259,15384913353235671457817),(260,59489605733910268203474826212166672452),(261,477426095957229584),(262,102266259734690),(263,95043462222439236134270605723859234619559124962279441),(264,792374714829082662683344633876),(265,108209781791901948936790020),(266,123708548587680),(267,93091309770781282659614765),(268,1035932380182200488),(269,128452353101016640017170444),(270,11879620740),(271,2393579365805980753533592160903190),(274,1941645),(275,1785012996067018162277865350135816),(281,1040449724912836774),(282,126941269622481847775969294),(283,693273021577870709375000322068),(286,945889557857612048679974879311),(291,14905446628855839596585),(292,17181761705),(295,869282699213864984),(298,869282697469034551),(300,77378373745318368619258013),(303,106115355779234),(309,15089828501747556081668),(314,11363487112520941248532),(319,4685936895723972141076),(320,131404995559591),(325,314473646200774320701130924057),(327,1764750391690421847569785285713940),(329,123709756727494),(330,1787965339506745350),(331,12752183459),(339,2150190453584401461496005454520324),(340,7379454282054806986777),(345,15503794311),(348,11400551738554248929284),(349,126035017979635242799349786),(351,11437553318590417379350),(353,140203706032311),(356,11363446581224343412756),(358,208915397091373),(360,9408852893622244491421),(361,633895426334917409938041225373),(362,1603338097092108329),(363,103366958029716727928602697),(365,14610298723676822274079),(370,126456051982423),(378,17281748995341499459411999600389816328),(380,869299743725289634),(381,1008892638462648454),(383,106115154305177),(386,77380661164101506740494489),(389,1148518521837469846),(390,1144045712428351662),(394,93392766584045328883179545),(395,126035018231857714196570165),(396,328793012924915737),(399,17281444722055918590855415388765945873),(403,96716463925153882192470033),(405,208914457518133),(406,6937351633872806237982882082660359),(407,15100870713),(408,2089191),(412,936859236566376601),(414,59485346398182940409836670139309899780),(415,127005875314838),(416,1040449724912943272),(417,69822882403525879189782660),(418,896305396087570564),(422,31132533394996425799409705),(424,1044947826981871749),(425,13423386756),(426,13691822212),(429,40135731519513),(431,1785067471473855432441669295087623),(434,1153045214094688415),(435,8043748802220925706402),(436,127007553347785),(440,127008694264015),(442,84628054292737532555853841),(443,1035941177416278150),(444,1035945575865442438),(446,102761941663535759114797065),(447,549710363957796167558068674705),(450,262474118076930293647676858374),(452,2089306092919866334079714331009046),(453,2089192),(454,968374535467376775),(460,224307486244930),(462,923326993851793540),(464,14905541226988472623148),(466,14647106643980540108804),(467,1153061707440382111),(468,292173496603566979559526236182),(469,76775349870719781284741294),(470,1153052362061488304),(471,886468435123296014099766976591),(473,1008924524299870340),(474,31132348864501445294366740),(475,1008893187613794337),(477,56826647007789508236054591737902080006),(478,3911101596930945884178),(480,64985740238497216365363254),(482,9445881510102470025350),(483,1153061707239252167),(488,1044948926493933704),(490,9445746393866841620625),(492,1720444882952658999),(494,314473645684369086472264359991),(503,217902232402556469072351232020),(504,103367511405016790553796627),(509,824242854582845526),(515,93696104730988573517619222),(516,31133086873886978448998420),(518,1387141674270367769),(519,7563957791726800871560),(522,53174312712632994285989643549135044664),(525,67963718123630520544414784668303507460),(531,963817604156563481),(532,8265046669162831880222),(538,6937396204549960823244228378787895),(539,4649056940367345631262),(546,38386604798998066615279633),(547,11437373174605322559519),(551,1153061707037786271),(552,140202162643145),(554,140202162249881),(556,1032478869355378394698168442901),(557,15906472108),(559,84122706968609),(567,1153061707440185501),(570,215423632314701069900019286047),(572,1148546011037573282),(573,35666558598352749440786457),(579,693273021577906737622934560788),(580,127008694083753),(582,886400735498763035596462563366),(583,108203546823956623799140390),(584,17114603735),(585,8486470657790797070470),(586,1067480668995920070),(588,1581225),(597,3800421132487614603289),(598,14130498728526183071776),(601,29621929536308950342115348),(604,118209782268051),(607,4353913543185129709609),(609,1860051524471373874),(610,812120101089538250969568321543),(615,1144045712428294318),(618,4685972950910142726188),(620,4095654622004349780014),(622,3911061037592707383300),(624,1153027618351866013),(625,1153061707440578750),(626,3210048753788418170905),(627,1843401),(629,92362802372633),(632,11363487114170745593876),(633,96716463916146682937729041),(636,1035946125218201747),(638,633902075611559374769184178350),(641,1720444884026638398),(644,5699619568211241049744074210615321),(646,123709957939360),(650,15790962431127678763058),(657,1153045213155139737),(669,124826276771579287373799446),(671,31132422651478839509983240),(673,11806208974137992618001),(674,8486470657788112715910),(675,229254013460500),(676,10330568524685056933913),(678,77380661164105355031191705),(681,1892545),(682,140202833617055),(686,1013416031312691357),(687,1751936540138848260),(688,15101313231),(689,9445876986155970773016),(690,1787965337157812228),(691,257521149362949080337843781652),(692,1823994134176776196),(693,1842008532686258180),(694,3514711),(695,3547445),(696,11363464596172608708628),(697,1013415480079679518),(699,2109588495873798739760253547741201),(701,314468205850222213968555532350),(705,574474000446768720772995268740),(706,3514649),(707,3547417),(708,3219739),(709,25502244924),(711,11437553313092724842521),(713,3350823),(716,1144034165945630846),(717,3481897),(718,3547433),(719,1769972931565568044),(720,12618144951403664564255),(721,10805780510),(722,93696436884977388666396697),(724,222658218803266),(725,15385134061506068627506),(726,562164084209401963250408004945467362607129),(729,10367340416192292880404),(730,3121461),(733,14093884496544365289527),(736,3137847),(739,3547447),(740,140202632290494),(741,15938536383717355175986),(742,314468205850267250514920595478),(743,756685010740740136),(746,1785012996067018162277865350152212),(748,3547457),(749,869298643609600157),(750,3252569),(753,26296424243129542303227924),(754,13356163207),(755,314473645463003651239007477785),(757,1153052362061512908),(758,900800198816596040),(759,217710416478274),(760,864771401797632064),(761,1143994578694602878),(762,38386641791565406776213535),(763,19647332217233583619997728),(765,255042247670882127455470166036),(767,3514709),(768,328793562680729625),(769,3984965150913667457097),(771,102766074229612476140879892),(773,6752283041383941660822),(775,1035949974515990728),(776,103366958002694580072947734),(777,1035908187637710950),(778,684627416702812184),(780,9408884439714115485872),(781,3449189),(782,3481957),(785,235851083227156),(787,3449191),(788,3481959),(789,31435871618513509623963689),(791,128452205653178585480462344),(792,123155101302916),(793,38387195094808426260635689),(794,15237560108916392214578),(795,13135117731545362112553),(796,6198813158030546354216),(797,463918595274211350),(798,126034501659950163855482900),(799,1720444884563640382),(800,126034353923870186818412585),(801,419245489656327940694835022079388746301444),(803,36876222287734175758221344),(804,419245489656327940694835022079390155702278),(808,140752589529248),(814,54502404685479578232721733377042448425),(815,38386604799000266645168153),(817,574464933503090080909326614660),(822,232759326963668714167600488473),(828,9445602263833748193440),(832,15100805265),(833,186922815791124),(838,11437274089914821238809),(839,3911061064534164914182),(845,574473699359156085214063673476),(848,70126220757662197494333593),(850,1878058225795407908),(853,7261914757906156095120428235038757),(860,9445602261083559821469),(862,314468810017979604806708379654),(868,84628017399257631876653076),(874,257518127564962922673771675668),(876,103366404595866019574505497),(878,1044945627757322376),(881,31132348864502544201973768),(882,1603338096756564009),(884,15384836788193312710676),(885,2576098772038480030582613546893332),(887,1008893737974292612),(889,1153045214564819104),(891,38385793119740276307787798),(893,115465033918149040544563279),(894,100617059295385),(920,824253300681728153),(927,981897982156128310),(930,126033763628059828112760852),(936,1035947774888738918),(943,96716463916146683206115345),(946,1153045213624918173),(947,981897982156210240),(949,633893309865705402260200300564),(954,981897982156013608),(959,15033630741),(963,846786653429897554816993058823),(966,1603338648861311012),(969,10470227989),(970,1720444884563509310),(971,1720444882952577055),(973,1612345297286537254),(974,3416421),(975,3383639),(976,2810185),(977,3383607),(978,824246703410585736),(979,3416445),(981,1044945627757215876),(982,3383679),(984,31133308239327159508058134),(985,160950945671164982053652693012),(986,13208400242012188368966),(988,110512261349521),(990,860288145685758111),(991,17114661089),(994,2548021),(996,17181515945),(997,3416405),(998,2576098772038406225590269522468884),(999,7748672788607977055102741042888751),(1000,127008023060630),(1002,14093884496543291547703),(1003,2231322579063310946033274303594518),(1004,11843079942089057009684),(1005,2097353),(1006,1603338648525807652),(1007,139651399532613),(1008,140752589496480),(1009,3911061060685136248876),(1010,693273021061361875310730182673),(1011,118210990096519),(1013,3416373),(1016,70126184003803232857030790),(1018,31435687268180657363517460),(1020,963858841211682880),(1021,93998336375069806460190758),(1023,3383655),(1024,2941285),(1027,118210789040275),(1028,38386641647448567889256473),(1029,314473645684251975838515740710),(1030,11363464597822077575188),(1031,31133049917342388060594217),(1033,262463237744585288282276012038),(1034,1035946124077498521),(1035,1603340847951962185),(1036,62871559003799854209179781),(1037,314456417236916848212670988320),(1039,3449175),(1041,115759001083088888255889478),(1044,92363339276341),(1045,1044949476249731207),(1046,11363464596172743024676),(1047,1040432130579177619),(1048,11843381719552337100862),(1049,11437553318590417379366),(1050,6383145467685989007418),(1051,89464347826480609927438374),(1052,314473645684265486637397876774),(1053,15571099841),(1054,1013410532143866004),(1055,109964048244800),(1057,160950945671164982053786910752),(1058,160950945671164982053786877972),(1059,1013396238090027156),(1060,314463369556566863255616004127),(1061,36876222287730876753510432),(1062,123155503587415),(1063,88521356894224),(1064,3514697),(1065,120410952949910),(1066,123158724812887),(1067,11363446580124630458388),(1068,1040449723704877209),(1072,109962437632040),(1074,84629862177247794328444948),(1077,93394205330989591768219686),(1078,105565330546713),(1081,3481929),(1084,1044945627757289607),(1086,19647332235247982129446937),(1087,100616857968790),(1088,84931392655893696445202454),(1089,1785067471473744751977227037753366),(1090,84122706124809),(1093,2629913),(1094,11363464596172743024681),(1097,62870636653085369849487502),(1099,869295344269369497),(1100,140752589160543),(1101,84122572750881),(1102,93696104744499372399837215),(1103,92362802389045),(1105,2576083923407838528698169916964895),(1106,124523196739434889154707524),(1107,122060220588185),(1108,963862685005815845),(1110,11474145060614866092052),(1111,123158724812825),(1112,13171245515396144726036),(1113,127006949040254),(1114,1071984270166909129),(1115,812120101089506725772310945817),(1116,104465886863513),(1117,11806488200064876871712),(1118,45641635559811575039139871),(1119,13208332675371313324073),(1120,572005537026596895),(1121,1843369),(1123,1044948926493425796),(1124,1153045214095073440),(1125,123159933731020),(1126,1384500),(1127,118210789040281),(1128,108312969494662),(1131,124828342847463884556263497),(1135,968378385771577503),(1136,1153045214363574432),(1137,1144020420103487504),(1138,905311496569036933),(1139,1144014369366417449),(1140,2089161),(1141,87971199107205),(1142,1892577),(1143,1153027619761283232),(1144,1720506464261365878),(1146,12618036868861905264662),(1147,9371662145907978174590),(1148,1603389776219398180),(1151,77380661150598404842471558),(1154,122060220588179),(1155,38386604799000266108305439),(1158,38386641791579701098307606),(1162,900812290423848985),(1164,1153045213625196697),(1165,103367843446410118131081241),(1168,108202698242201285109932073),(1169,1531272257321115668),(1170,1044949476249747589),(1171,1044949476451098822),(1173,1720444884563640414),(1175,1711434935858372661),(1176,140752589553759),(1177,1646785),(1180,103669742931986839857840166),(1182,3800425641036252217364),(1183,106114147688488),(1184,9445795942809799827632),(1189,123709957873817),(1190,15101313184),(1191,140752589668553),(1192,761196308493181061),(1198,14430101654),(1199,1013416029299327124),(1200,2474746155116483258299711521964052),(1203,2393485284176568275008928950255638),(1205,1153045214564425881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569932,get4 s2569932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae433c80650349 0x156437687770e6a 0xc0414b820480cb 0x1f8439c41a583e6) (w 0x6962ac81a5040b 0x1940d284e70f11 0x1ae4359406584aa 0x6962ac84e70dea)) (q (w 0x8160d285590409 0xc6c0d883410f05 0x87a12ac70f09d6 0x37c387826d09d6) (w 0xd5c18a885684af 0x73c06383ed083e 0x1de412b87830566 0x9b427584b504aa))) (q (q (w 0x81410a870f0a36 0x24c12781f3034a 0xaa20d2c06502b2 0x93c0d2876f1186) (w 0xd9436541f382b2 0x215c2d887a30b1e 0x1c2c0f9876d018e 0x1564151826d1186)) (q (w 0x1940ac8093049e 0x1aba032c1a50ede 0x1bb403287350d72 0x1dba032c559034a) (w 0x19603286af030e 0xfb42a484c30a11 0x15242be852104da 0x1964998064834b)))) (q (q (q (w 0x87a083c89f020d 0x7ce13682a30a3e 0x8162c785c10f2d 0x24a10ac44b082d) (w 0x10e44a7421f818e 0x97c26684fc849f 0xe6c17b82f905fa 0x95e411892a84ab)) (q (w 0x119a12fc5b5125d 0xd6c3a3428787c2 0xaa61ad86ae852f 0xade259850f0da9) (w 0x21e41f489250c61 0x1fac2e985430ce6 0xdac40382cb0506 0x12a430080c70ede))) (q (q (w 0xaf60ea88290342 0x165c191888503c9 0xd240d686410ba6 0xb6414d82cb094e) (w 0x3fc3e882990ede 0x20a40d082bd0d2a 0x150a15ec73903aa 0x75441480c70fb2)) (q (w 0x111421486b28583 0x1a54414854b0f12 0xb160ea82cb0582 0x1dbc1f486730fb6) (w 0x1b3c0af81dc85bb 0xa401680f7025e 0x5cc48386ce83bb 0x7741a180b302be))))) (q (q (q (q (w 0x1e92059c07b0dea 0x1aca0b9c07b02e6 0x5cc04e80ab02fa 0x1ec1cb80b30486) (w 0x1e240e681cb0ce6 0x1f6c1988369058a 0x1dbc41484a90d2a 0xb2c39c81a105ba)) (q (w 0x27615e877903aa 0x22427d82810c15 0x20640568101044a 0x17ba059c16d0dea) (w 0x182c2b288b30df6 0x1bd41a28101015e 0x2be1f687850eba 0x22cc21585190071))) (q (q (w 0xe623f860b026e 0x14643c4854b0151 0xe406881550816 0x9840578087014e) (w 0x1bd41c883570166 0x19c1f687850e72 0xe60b6876f0952 0x78410d822f03f5)) (q (w 0x24bc12385270f66 0x6fc04284710656 0x15a42af85910aea 0xe4027812101aa) (w 0x193436480510d9e 0x1e7c3d6859b0b0a 0x15bc3598347069e 0x19cc2d885b70b72)))) (q (q (q (w 0x107c160828307de 0xfb4165809d018e 0x20a43c2875d08fe 0xaf43bc82dd03aa) (w 0xe6201cc7390342 0x1e240c78519047a 0x18143298331098a 0xb2c1f786410bc2)) (q (w 0x1d741f6841d0692 0x75441481a10f0a 0xaf43bc8039094e 0x19e44b86b28073) (w 0x1d2c032835b0d2a 0xe639c86f50072 0x13408581a90b05 0x4c43f286cf0ce6))) (q (q (w 0x81c21185d30afe 0x1bd434a877f055a 0x134119876e809b 0x71c25484b910b2) (w 0x13619887890596 0x1dfc1568167041d 0x1e143ae8695109a 0xce2042c5190596)) (q (w 0x1f2446880a109da 0x19cc04286a1105e 0x12a43b787b900da 0x1de41988789038e) (w 0x1ce4026833f01a2 0x1b601c870f0dea 0xcfc036837b0091 0x1ce401c870f009a)))))) (q (q (q (q (q (w 0xe42a9874a8073 0xaa433e40398126 0x13614b868a8093 0x1b63bb835b0d39) (w 0x1c5a042c5b3046d 0x23b401c406d80da 0x24bc26484148073 0x1fac2b785d30c9a)) (q (w 0x21e165852707ca 0x53204ec1630f99 0xb2c04940a187be 0x129c0d082b6814f) (w 0x155c12440a98692 0xcb409040af8f12 0x1e8c3cf85850776 0x31c20685b10b72))) (q (q (w 0xb2c14f83ed01be 0x16b209bc41f0167 0x244147857d033a 0x107c1f682850102) (w 0x1d4a048c0c701be 0xf9c232855b0166 0x4840af80590cf6 0x2443bb8509034a)) (q (w 0x31c33687890856 0x11fc34e841f01be 0x239c04987810f22 0xe414280af0e2e) (w 0x55616480388167 0x1b5c0bb85570fc1 0x1e2441d8753088e 0x12bc0aa85b10f46)))) (q (q (q (w 0x1c5c47380930f02 0x2cc01c8285015e 0x1ddc20e80a882ab 0x1c5c473878102aa) (w 0xe40498285015e 0x9b40a7871682ab 0x239447b41738072 0x111c36b81810172)) (q (w 0xb2c0b985b10f46 0x1e04257883b0ea6 0xa1438b88e70126 0x154c3a940b98072) (w 0xe4136814f0596 0x21cc21a85ee829f 0x53c2d885b70f3e 0xd7c3ef8295094e))) (q (q (w 0x1e2405c8777083a 0x2cc0aa80bb0d76 0x1c5c04988e704da 0x2043c083ed015e) (w 0x2ce3c88039050a 0xdc447080a10b31 0x2cc3c481810aae 0x1b60ea806d0d76)) (q (w 0x1b438b88c30f11 0x2bc1a0406d8126 0x2cc0368039050a 0x70c12881f080db) (w 0x2be21084868143 0x1aca059c83b0ef1 0x1564132833705a6 0x12c40cb883b01da))))) (q (q (q (q (w 0x2e6032841d0072 0x156c132813f0cf9 0x12c40cb80b90d2a 0x2e625880b300da) (w 0x20ec34a83050d65 0x12c405c854f032e 0x194c3e780ea8173 0x20418b85cb0ba6)) (q (w 0xfb4290826d050a 0xb8429382cb053e 0x11ac12f882c81d7 0xa7c29380eb08da) (w 0x75423f80350596 0xcc403680390f0a 0x23b43bc874b0126 0x170415f40358172))) (q (q (w 0x106421580d10a06 0xda05cc2e10826 0x20cc06080c90452 0x171c3a28321057e) (w 0xd2432d86530bb2 0x8cc26886910b76 0xa14040847f0936 0xde170829f03aa)) (q (w 0x202c0af842b1299 0xb8401b81ad1036 0x12c401a82cb0a4e 0x24c14f826d0d2a) (w 0xcc403640378072 0x136201bc03701d7 0xecc20b413f877e 0x1acc0af842b12a2)))) (q (q (q (w 0xb2c293881b1016 0xa7c136849b035a 0xe407582e10962 0x196c2b7813a829f) (w 0x3cc20b842b0a06 0x7c4013819b068a 0x134427780b9092e 0xb842ab814f004f)) (q (w 0xdc292815301d6 0xe4049826d053e 0xc6c0cc80350962 0xa7c1368026806f) (w 0xfdc456402785c2 0x126c0d682cb1066 0x12c42928153004e 0xe4049829f04da))) (q (q (w 0x9c4618694804f 0xd418d8199006e 0x122434a402781d6 0x1e5a01bc0270d16) (w 0x16fc329829102b6 0x1d2a09dc51b05e2 0x4a2013c02711da 0x5ec17d89510766)) (q (w 0x54c01384890d66 0x9e2588035006e 0x1d9a01ac8ed0d29 0x119c0c9843d07be) (w 0x1b142ab817708c2 0x1b417082f10e96 0x154c01a83310072 0x9b415281d6806b))))))) (q (q (q (q (q (q (w 0x13641228144806f 0x5161ec8537077e 0x24c13680370cb6 0xd4142808108fe) (w 0x146c013870f0f0a 0x154c3a585270072 0x1d2c053833100da 0x162c0a240278aa6)) (q (w 0x149c01b864d0cb6 0x9b414280810a36 0x23b401340358596 0xd61708034804f) (w 0xde22e876508ad 0x16ea053c185050d 0xb8407541458b82 0x1804387414f8072))) (q (q (w 0x4dc3a541538ede 0x55623f87790f0a 0x156412482b3039d 0x56e2578039050a) (w 0x215c11780330709 0x161c2b784070242 0xb3c163860d0b8e 0x107c272840b1106)) (q (w 0x148406f80c707da 0xa8c13687790f0a 0x9c049835706d6 0x1b2019c47f0072) (w 0x51415f41738a82 0x55404941458a4e 0x55601c802706f6 0xce0aa803302b5)))) (q (q (q (w 0x1d2c20980b902e5 0x22d40ad852509a2 0x24c01c803306d6 0x15cc2334033895e) (w 0x155c1f2806d1182 0xe43a4841f0662 0x21a0aac033004e 0xe4151840d0aae)) (q (w 0x24c16584af004e 0x5560aa80eb0066 0xa140aa88c30681 0xcc0a080330072) (w 0x5bc2ac81ae8067 0x24c18c80388283 0x6ac0504155804e 0x2860fe81c304a2))) (q (q (w 0x55432883710ee9 0x5562ad818711c2 0x54c0aa82a90d45 0x19401980390546) (w 0x60a0a9c093004e 0x2024075415584c6 0x1b3c0aa867302c2 0x1acc2ed855904b2)) (q (w 0x12c424481970142 0x194211803902a6 0x16ea0a9c0270126 0x4fe1ec87cf027e) (w 0xb841d4815f08c1 0x20242b941558a36 0x1d1c211846102be 0xa8c20b80d102aa))))) (q (q (q (q (w 0x1f54103865282ab 0x81436286cb0596 0xa8c0aa842b0886 0x9c01c85570a4e) (w 0x5560a980330126 0x56e063857f0fc9 0x4fa075c15501d5 0x149c10385d30ca6)) (q (w 0x20423f806d0a36 0x9c01c82a3050a 0xb2c3c280330ede 0x3ac19880930e96) (w 0x99401540eb82a6 0x109c38684b10142 0x9c2ad86b10de2 0xae01980eb0eda))) (q (q (w 0x1864268853700d9 0x99c1f5814f09fe 0x141428584b10aae 0x19c421389230e1a) (w 0x1eb42c285ff0fca 0x108c20685b10b72 0x9c01c82a3018e 0x1d2416580330eda)) (q (w 0x1de407580930056 0x18f42cb402b81d6 0xb3c10b85308143 0x4841be840a81d7) (w 0x14542c386050bfe 0x31c1f685cb0b56 0x1484151826d0982 0x1084049803901be)))) (q (q (q (w 0xe1209fc0270056 0x103417582ef059e 0x17142dc81c9051a 0x2bc09080530c46) (w 0x1484151826d08fe 0x1084049803901be 0x149c09f80270056 0x1b40138093018e)) (q (w 0x31c1f6892280a7 0x24c029857f0f96 0x14e01580270842 0x1d1a036c2a30121) (w 0x14c3b98065026e 0x24c013803908fe 0x9e198802b0066 0xae20983c70c1d))) (q (q (w 0xaa019c29f0751 0x116c4a0402b8882 0x17ac267823903fa 0xea201cc3e5124e) (w 0xb84422405385c2 0x19409e409184da 0x149423c854c815f 0x11bc35f84750e0a)) (q (w 0x1c441ae86db002e 0x1c12090c26d004e 0x4f635f86db0282 0x212409e889907b9) (w 0x5c09087170a4e 0x1074013871106ba 0x14ac40b41218302 0x181413c879d0b56)))))) (q (q (q (q (q (w 0x344204840b0c76 0x2c24f846910c2 0x147409087030a4a 0x1c441ae837b07da) (w 0x24c2ab841d004e 0x1afa09ec6a30243 0x9c06880db0086 0x102c2a386048087)) (q (w 0xfb420e851d0086 0x87c013871106ba 0x29c3ba40438d0a 0xb0a09fc3d511c2) (w 0x48e01383010246 0x1c0a0a7c0270055 0x53c38741238246 0x53e032837b0ab2))) (q (q (w 0xdec06388610811 0x9c388870d01be 0x24c38680650842 0x4f438741238246) (w 0x19438681230d0a 0x14bc40b4123829e 0x128400b879d040e 0x23bc12a8218829f)) (q (w 0x1dd42c783df0e06 0x183c0a784390b7e 0x1c4436d88c90126 0x48c38b8559004e) (w 0x1941bd870f127e 0x1f8c139870282a7 0x1734118855d0b56 0x1a8c26586050fae)))) (q (q (q (w 0x76406d87b10a4e 0xd7421883ed0c06 0x1c1c48a81530e1a 0x1941bd86db0e26) (w 0x127c09187170a2e 0x1c4423485590a4a 0x1dd206dc70f004e 0x183c21c81238ca2)) (q (w 0x1a1409e870d1192 0x9c1bd855901b6 0x36e032870f127e 0x36c35f81410d45) (w 0x69c2b340db8db6 0x1040714153869e 0x1140448893014a 0x2960138710808b))) (q (q (w 0x1582071c185027d 0x49c13e413f887e 0xc8c194822b0422 0x1e541df8202824f) (w 0xa0a0aac5270a6e 0x7b40e84161833a 0x11e096829b008e 0x1fe42ad86b90d61)) (q (w 0x5be3bc831b0de2 0xa7c32384730bed 0xb2c29382e104da 0x60e0b886f282e7) (w 0x3960d980e50519 0xe72048c29f0121 0x1ac20c2c0cd0196 0x604358418f819a))))) (q (q (q (q (w 0x1e020c7c18f025e 0xc7c16c82e711fe 0x22a42ab82cb02ca 0x20f404987490d9a) (w 0x9400186f102de 0x140318671065e 0x1c3403b876d094a 0x9c3bd818f00ea)) (q (w 0x22a41a486e2800b 0x1dec00287370126 0xcbc386804f004e 0x63c03b876d00ea) (w 0x79400e86e4800b 0x16dc15c859b0c3a 0x128c0da82cb111a 0x1cdc1fd800a804b))) (q (q (w 0x1dec38688a9004a 0x24c4618005004e 0x14461832e800b 0x1c3419781e2800b) (w 0x9c3bd80931186 0x5bc39b855b0ff2 0x143a480b3093e 0x1bc416886b08017)) (q (w 0xba41768812804b 0x18ac072817f0996 0x1c34197801f0346 0x9b42aa86cd004a) (w 0x147c00587810126 0x5bc0598737093e 0x1d643be80050e92 0xd52002c0270ef6)))) (q (q (q (w 0x143bc400b8756 0x7e2a884e2800b 0x9605182e70959 0xdda031c0c70fc9) (w 0x9c1d182930272 0x3cc47285ce8167 0x60431c81290302 0x396387818101fa)) (q (w 0x27207ec0db0e09 0x155c06382cb1262 0x39434280170126 0x1c3c1f280db0e0a) (w 0x5c428640db8e2e 0x1c3c06d86bf0886 0x11042a8845c81b7 0x1c3c1f280db01cb))) (q (q (w 0x1c2c25080a481b7 0x155c46481228273 0x48e38780db0166 0x1c2c00b814f02b5) (w 0x48c0c086850126 0x1c3c2ab80e30cca 0x5e07e80a501b6 0x245434281810245)) (q (w 0x5e06d870f002e 0x1c2c34285570a45 0x5c386841d083e 0x82405f8056814b) (w 0x21cc3148683070e 0x147430286090f96 0x106a02bc35d08d2 0x10b41cc85930376)))))))) (q (q (q (q (q (q (q (w 0xfc438180430e2e 0x15c36c84050c22 0x4e4090835d0d0a 0x1c1c389870b10c2) (w 0x1c44234851d07da 0x29400b870d004e 0x5e351870f09ce 0x205a021c0270ea1)) (q (w 0xa543a240578942 0x10141ac83bd0bde 0x195407380e1103e 0x28c218890d0ca6) (w 0x28e20e83ed0596 0x5a01dc03b070d 0x8437c40a583f2 0x2fe2a787888043))) (q (q (w 0x20ea034c069002d 0x444013802108f2 0x1ad42a6878301b7 0x9c2a781110042) (w 0x5c44f838881c7 0x3a418280e784da 0x3a604986cf0d66 0x842e483071296)) (q (w 0x10742a78111004e 0x486461801681fb 0xb6418380cf01d2 0x44401380210126) (w 0xb5c30685c70a9e 0xfb407180fd0856 0x3a207ec159083a 0xcd406d86b30282)))) (q (q (q (w 0x444013802101fa 0x56420e80e30a9e 0x19c39c40e382f6 0x444013802100cf) (w 0xcd418086a681d3 0x38c07480db0a9a 0x9c010854f02f6 0x235c45240db8222)) (q (w 0x1a7c1e584310692 0xd7420e82ff08ce 0x1ad435786a70d76 0x38e41d849f004e) (w 0x1e7446182d50279 0xfb421882d70c0a 0x3a620e80270e76 0x1d0407481410d85))) (q (q (w 0x9c01080930e6a 0x38c44b80db0222 0x36c08880270042 0x840bd80671266) (w 0x19e2ac8111004e 0x1e3c4618107002d 0xc6c3c48791004e 0x36e03380db0126)) (q (w 0x196424184810239 0x18242b683170c52 0x10c417888a30c0a 0x148413683ed0b42) (w 0x50435940e386ba 0x1e0c07180e98d9e 0x44401380211186 0x36c293809300ce))))) (q (q (q (q (w 0x3a2057c31b015e 0x17d408880270042 0x9b4057889f01b6 0x165a071c09300ce) (w 0x2ec02781e70dd2 0x39c068895f025a 0x227c41d849f036a 0x3a600b809304da)) (q (w 0x444013802109c1 0x17ba07ec0e30ab6 0x90c19a82d90af6 0x39e07380e9074a) (w 0x44408686b50d6e 0x156c06d80ed004e 0x67c071883b093e 0x2bc44f826d002e))) (q (q (w 0x3a604983ed00ce 0x3f436886d301cd 0x444086819f01d2 0x5c07683ed004e) (w 0x9b4057889f0bea 0x156c03380db0126 0x564071883b093e 0x19c20e815880cf)) (q (w 0x2be0d180ce80cf 0x1a9c35a80cf85b2 0x5c0ca854d066a 0x84049849904d2) (w 0x153c0c48111004e 0x158c067801681b7 0x238c2ac8499066a 0x24c08880db0f1e)))) (q (q (q (w 0x27e0c4809f004e 0x1aca05fc55b017d 0x8401584790a9a 0x14940ac837b0222) (w 0x19c00280bf004e 0x68402e86e28057 0x1f7c473867b0e82 0x5c40a802b0f1e)) (q (w 0x24c0138499013e 0x5641bd8067000a 0x3243ff82128057 0xb5413f81ef0c2e) (w 0x27e1ef891880bb 0x1e0c05988c90086 0x24c013817b00ba 0x5c2ac802b06f6))) (q (q (w 0x56403380050932 0x232404f873e8057 0xac39c818d0166 0x126440a815906f6) (w 0x19c0028559004e 0x9c07984f88057 0x1760fa80168087 0x58c36683a70ef1)) (q (w 0x27e3d6815480cf 0x2fe36781630d29 0x1a52067c0ff0216 0x25a06dc67302ce) (w 0xa84446409782da 0x39e150817e81c7 0x18aa074c2b10aed 0xa8431940ed8542)))))) (q (q (q (q (q (w 0x3f6210814881e7 0x14a083c41d0811 0x3240a94053853e 0x18e2118062823b) (w 0x62091c5270515 0x149c3e740198946 0x4f615081b08273 0x116204ec2ad0139)) (q (w 0x11a428e80570a56 0x21cc3558017119a 0x1e3408386090c52 0x107430886050f3a) (w 0x41e1a484a107da 0x5a0a0c4b7002d 0x97400b414984b6 0x54e25d8016829f))) (q (q (w 0x5a0acc267002d 0x1f400b415b84a6 0x1fe03f801680fb 0x5a03ac075002d) (w 0x70400b407180e2 0x1e603c801682c7 0x5a0b2c1c5002d 0x7540e8401783ee)) (q (w 0x1e6c40087dc82df 0x484318417b88d2 0x14942ab863082ff 0x1b5401880b08313) (w 0x41c20e80a30c82 0x145c0d0834907da 0x6615582cb0032 0x34405d88470c61)))) (q (q (q (w 0x41c20e80150daa 0x9c309834907da 0xaac25a85ed093e 0x24c0d0802b0be2) (w 0xae200ac18902fe 0xf0413680e3023a 0xb2c1558015000a 0x62424f84690126)) (q (w 0x8430985f102fe 0x5608880270056 0x155c3df80870be5 0x19425a85f10c62) (w 0x1942f840218bda 0xd6c01082830596 0x185415780c70342 0x14bc1034015802a))) (q (q (w 0x5fa010c79d00ae 0xc60498015802a 0x1d3202bc0650e9d 0x28e01386970056) (w 0x2c60a7815b0419 0x79208ec2ab0151 0x17842cb80550076 0x156165808c8077)) (q (w 0x4c00780090061 0xe3406580308013 0x23ac07f812d0252 0x4f417080c2801f) (w 0xa64188816e8027 0x1ac01881910972 0x3fc095807700fe 0x30e05884fa811b))))) (q (q (q (q (w 0x3fc20c85e506ed 0x2bc0a040cb804e 0x9c3c182df0a4a 0x32a057c02b0e96) (w 0x1ce4065c0ff12ba 0x1b3c049854b015e 0x115436740af88aa 0xb7c0768092827b)) (q (w 0x1d2c07f873901db 0x9c3c184a30056 0x33603b80cd0256 0x1ce2076c4a301d9) (w 0xdb40c280ed011a 0xecc10a84191196 0x1e0c37a8451019a 0x4f4015874b004e))) (q (q (w 0x4ac3f382fa811b 0xb7c0af8032819b 0xecc39c88e50a3e 0x24c06680d101fe) (w 0x2bc09e808d00fe 0x9c3c1802b0e96 0x1a5447488ae8067 0x21343bc40338066)) (q (w 0xa342018920811b 0x6d428e87a30ffe 0x1de44748854815f 0x2bc2d840338066) (w 0x128c234826d01c6 0xce01986b2815f 0x6d406c811b0d19 0x37c0f940d98562)))) (q (q (q (w 0x1d2c211806481db 0x46c01586948237 0xc9c339411b8e96 0x1acc2d1817d05ce) (w 0x46c0198789025a 0x232c1b383d0827b 0x9b4049414f8dea 0x1e5429383ff0b96)) (q (w 0x9c3c185170cb6 0xcc3c4811b05c2 0x10942ee85ee82b7 0x56c08887850eba) (w 0x196c3ca863f077e 0x9c3c185170b8e 0x46c019878905c2 0x57c0b9809282b7))) (q (q (w 0x46c0198789025a 0x34415f809282e7 0xcc3c4815b02e6 0x1e0c25084690236) (w 0xb444d4173804e 0x1de436787f1004a 0x3fc07b80fb0cc6 0x9c01987890dea)) (q (w 0xb608d80930596 0xa6c0b282fb0d65 0x3ee39c802d0256 0x1284251876f02e6) (w 0x5ce24f80270f06 0x24c46780b90e71 0x1e241ab835d0ef2 0x9c3c1811b0066))))))) (q (q (q (q (q (q (w 0x5fe45c86ce8173 0x16ec16c82e70e72 0x1ed431486570c7e 0x9c3c185170172) (w 0xcc3c485270236 0x6b43fd88328173 0x1ce40a38243002e 0x24c42a87790196)) (q (w 0x1e0c28b811b0eba 0x5040198789004e 0x90c00b418582e6 0x10ac41c4189835a) (w 0x1de406584130e72 0x6141ab835d090a 0x1e0c23480b90126 0x1e24293811b004e))) (q (q (w 0x2e61bd81730066 0x51c0ad81890511 0x145c3ae82e104da 0x50408d80330f12) (w 0x1e0c23480930172 0x2e43b780fb004e 0x12c0b740b98282 0x4ac14d823b0dba)) (q (w 0x2e4013802d0532 0x3fc2ec813c805b 0x215416a87790c42 0x9c3c1802d0ede) (w 0x22c416a402d8172 0x4ac05d80fb8342 0x46c16580270f06 0x643bc413d8172)))) (q (q (q (w 0x1e143ae813d01fe 0x1e240b980270f06 0x4f6019811b0172 0xb409e84b50edd) (w 0x18cc049402d8126 0x46c05c802d0e72 0xcc3c480270f06 0x172c08780a4805b)) (q (w 0x2e615a826f0162 0xd5c3d5802f0725 0x5c05281ad091e 0x5641db8324821f) (w 0x10a40a5810f0486 0x9dc3c684a10ede 0x19543ce85ab0c4e 0x2e426a85370ca6))) (q (q (w 0xfdc1fa83f30d66 0x1d7423482cd0282 0x9c3c185170dea 0xb414f87390556) (w 0x1e24293811b0596 0x132c23e413d8066 0x2e431a84d504ee 0x18fc1fb83f507e6)) (q (w 0x191432587ad0c36 0x145c37a875d027a 0x1e240a0852708d2 0xb2c01387830066) (w 0x2e608d802d0556 0x1b3c13788350e61 0x1de41f684310c6a 0x18fc29c842b114e))))) (q (q (q (q (w 0x145c37a875d0f5a 0xcc3c4852708d2 0xa7c39c80270f06 0x174405c413d8236) (w 0x5fa05cc02d027a 0x1e2405c82d905ce 0x46c14f87390066 0x1a52016c093005a)) (q (w 0x1e24170802d10fa 0x24c136811b0066 0x2e6049811b0596 0x101c2df87eb00a9) (w 0x1a5405c81170232 0x1e24170851b005a 0x2e6049811b0066 0xfa430e88f9072d))) (q (q (w 0xb0414186730b6e 0x46c15681a10946 0xb434a8093018e 0x58c017800a822f) (w 0x1ed2005c017014a 0x17441ab87ff09aa 0xca41ca82b50996 0x90c27a80b11096)) (q (w 0x2c628b82cb0a4e 0xe4c14183570285 0x29400581ad0336 0x145c16580b1002e) (w 0x134c3f140b188d2 0x43c09c88bb0ebe 0x1fac3ff87ad0ba6 0x2940cd82830b62)))) (q (q (q (w 0x1d741f484f50ce6 0x1e2428b82ad0f0a 0xb434a80c70066 0x46c165811708d2) (w 0x11cc3ec410f8126 0x2c121884b0652 0x1494058810f072e 0xab437a875d022e)) (q (w 0xb2c01987890a4e 0x31c01387830236 0x12d401686950126 0x562005c0b90e72) (w 0x53c165840f022e 0x214c0138783096a 0x2fc06d86b3019e 0x2e439c800b02be))) (q (q (w 0x234049802d0236 0xb434a88af005a 0x24408989668017 0x1062016c26d05c2) (w 0xf60058041007a 0x9c07f8493119d 0xedc07c85448083 0x92c02087390402)) (q (w 0x1bc03a8673094a 0x9c02187830062 0x46c01987890ede 0x10601e800b009e) (w 0x1be3ae81470125 0x1fc03d86730496 0x1dc31881910f06 0x1e24020803d0016)))))) (q (q (q (q (q (w 0x5ba048c11b0066 0x12e4058c2990476 0x64404887390173 0x1fc03b86310766) (w 0x10601e800b0082 0x312048c1050171 0x18c205cc7bd02ae 0x246013803d0122)) (q (w 0x24c16581a10581 0x1dbc04880730ce6 0x2c02086950846 0x1bc39c40918236) (w 0x46c01387830122 0x362037c0330f12 0x1e0c36780bf07ee 0x46c005804f004e))) (q (q (w 0x10ac40540cf8d2a 0x40c049841704da 0x19cc0398631019e 0x6d4293806f0496) (w 0xac4048873905c2 0x2c08d80330f12 0x1e0c211876f007a 0x1be0208695004e)) (q (w 0x10ac14c82d90dd5 0xb439c8105120a 0x1e2401387830a2e 0xf403c86310066) (w 0xab4005807d01b6 0x1bc04980c70236 0x10434a84230ede 0xb608d80930596)))) (q (q (q (w 0xf6016841f0ef1 0x18c407880b10535 0x106013806b00ee 0xb43bc800b10aa) (w 0x1652035c03d0d2a 0x79c20084030a76 0x6d425182a50a7e 0x19cc03d885480df)) (q (w 0x9c3c1806f0496 0xf434a806b0e72 0x13c08d80330f12 0xce01687790016) (w 0x215201ec02d0119 0xb43bc800b00fe 0x4d2005c03d0066 0x18c4078829b035a))) (q (q (w 0x2c027806900ea 0x9c3c184a106ba 0x6b40a0805c8067 0x66c2fc87ff0f36) (w 0x4ac05d893d1246 0x2c08383ed01a2 0xce01980270f06 0x4a4096806905f5)) (q (w 0xbec03a812e807b 0x1b3c01e80f50dde 0x9b423a86b30b46 0xcc39c8093053e) (w 0x1dbc1ae802b0e96 0x172019c0270f06 0x1e22035c0a501de 0x3dc367890d11d2))))) (q (q (q (q (w 0xbc1f680d100d6 0x2c00187f10052 0x9c015874b07fa 0xe019815300fe) (w 0x9c0b2869b0f55 0x1eaa014c15300fe 0x1ac025815300fe 0x1fc013805d0052)) (q (w 0x87400b402982a6 0x1eac46383790096 0xa40a9807f004e 0xe1fe80330006) (w 0x243401280d108bd 0x1e2407987390852 0xfb416586b311d2 0x1e0c00580930556))) (q (q (w 0xc015874b004e 0x1e240a88092804b 0x1ce4339824b11d2 0x1e0c012804100f6) (w 0xc015874b004e 0x18b42ce8836804b 0x203c45f834d063a 0xaac1ae84a5036a)) (q (w 0xbe10484dc8053 0xec019c7ff10a2 0x30430b861f0f3a 0x47416a83490192) (w 0x2c3c282ab0342 0x1474015874b0222 0xc012876f094a 0x24c013878308d2)))) (q (q (q (w 0x6dc49c87868007 0x961ae84a50a3a 0xcf2020c2c71019 0x14ac4b08271054e) (w 0x1ffc30e81df0996 0xa0c1a785b10b6e 0x11a425181a10fea 0x142025c3ed0a3a)) (q (w 0x147406e83631102 0x1a403a801480a3 0x88411180a4802b 0x1a6001877880bb) (w 0x154400f844f0011 0x1ae04d8008803f 0x4cc29482730575 0x9342d785890b3e))) (q (q (w 0x1c006803080df 0x1a434a40078022 0x461ef8008801b 0x5b404481490159) (w 0xb6c14a864280d3 0xfe4141407385c6 0x1e7416586370342 0x11602280b680eb)) (q (w 0x2aa03bc2cb0d51 0x1ae0b6840f00d6 0x103c03583d70011 0x114c0ae406b82b2) (w 0x42c1eb809b018a 0x49a03cc00702da 0x15fc2c287eb0bae 0x2263f584f080f7))))))))) (q (q (q (q (q (q (q (w 0xf6c26684cf0185 0x2418783090f7a 0x10644ae88530532 0x1c0a080270216) (w 0x68445886e4811b 0x3e07f800e8123 0x6841da85130da9 0x93c059409b8946)) (q (w 0x53400880ab8aae 0x11ea056c13f0aae 0x222c2a140b18a3e 0x241405c88de8167) (w 0x25c04c816f0062 0x5b4004808b06a2 0xc600383e900f2 0xc2045c0b306e9))) (q (q (w 0x12d4013810b10a6 0x2fc43283968063 0xc425a83e90b0a 0xd1c3b786730b72) (w 0x3ec07482830e72 0x68425180e70122 0x9c3c1802d0596 0xc634a82ad0efe)) (q (w 0x5b4226804506fd 0x23c43f4045800e 0x1ac1f1807106a6 0x5b403c80450012) (w 0x42c046802702b2 0x1ae010857e808b 0x1dbc022867300c6 0xab40138783011a)))) (q (q (q (w 0x16c2022c5330d2a 0x1ce402a82e1013e 0x1e141fe814b008a 0x1e0c28b877f0eba) (w 0x8c2b54045804e 0x34c08487eb0e8a 0x175421985d301ae 0x48c173809d0262)) (q (w 0xb2c02286cf017e 0xab43bf875d005a 0x1e22011c0310d2a 0xc40a080230716) (w 0x20cc2e081548047 0xb63ae878505c2 0x6d401684550f11 0x5ac00787390a3e))) (q (q (w 0x9c3c183fd0296 0x174c3f58074805b 0xaac01382cb09e6 0x3e007817d0ce6) (w 0x147c0da81a31139 0xb4367800f0e72 0xf2007c0270f06 0x332016c16b01f2)) (q (w 0xc607f80cb00fe 0x6b40cd86a50275 0x128400a8017014a 0x1e0c234876f0086) (w 0x239200ac26d004e 0x3441d9805302be 0x90c00a807f019a 0x5041c58789028e))))) (q (q (q (q (w 0x147c01686cf0eba 0x9c3c180310e72 0xc8a007c023001e 0xb0433040159062) (w 0x141c00a40178cfe 0x68400b82e71086 0x10ac15582cb0a4e 0x2441fa80e8802f)) (q (w 0x1a7425181a1018e 0x57c00b878f0cf6 0x39422e876508ce 0x2ac00483df014e) (w 0xb2c013813f0aae 0x3c056800f0556 0x15c2007c00f0242 0x155c15484b5010e))) (q (q (w 0x19f435d82cb0556 0x48435984910f26 0x5200bc00f0d66 0x57c2d1851705ce) (w 0x117423386b50856 0x2416583df0a4e 0x9c09f85570156 0x124435d82ab0d66)) (q (w 0x5c35981210d66 0x504292400f801e 0x1a5200bc559002b 0x1d2c032801706b6) (w 0x1ac0924023801e 0xc6007874a805b 0x12201ec2cf02c1 0x5c032818706f6)))) (q (q (q (w 0x2ac00483df08ce 0x10e0118557027e 0x90c26480a103d1 0x1160d083ad09ee) (w 0xa744a084110929 0xc3411f82410472 0x13406384b5008a 0x4c25180590e5e)) (q (w 0x29c33480150106 0x1d4c345874d0d52 0x241ef845d0086 0x124409f85570156) (w 0x260078023004e 0x4e004802b0061 0x4c056802b0d51 0xc2a004c00f0012))) (q (q (w 0xd439d4007800e 0x1e7c21b88f4801f 0x2d427285b106c2 0x14d2009c2cb083e) (w 0x196401e804109aa 0x246c306856d0ade 0x31c1f685270862 0xc4c0c1801e8047)) (q (w 0x3ac037401f8aa2 0x8b43f587a7017a 0x1bdc0a285bf0bc6 0x9b406f85a505c2) (w 0xc629382cb055a 0xf616582ad040d 0x89c2bf80890741 0x10e06382ad024a)))))) (q (q (q (q (q (w 0xfba022c2cb00f5 0x47c135801b003a 0xb2c1568043008a 0xe642d483ed018e) (w 0xa84057401b883e 0x10e4118534803b 0x1d3a00fc449003d 0x1a4a022c6990056)) (q (w 0xac3a34005800a 0x59c018402b8d22 0xab4165865f00a6 0x37c083403181be) (w 0x13620f85fa8093 0x2042d884c30025 0x9b405a80df007e 0x14741f682cb050a))) (q (q (w 0x6d443580548027 0x5c3a4403f84da 0x23c427f40538012 0x19c41f58159037a) (w 0x1ac42bf865300c6 0x9c3bd8517007a 0x1de42ab82ad0282 0x19c202ac00900a6)) (q (w 0x1b342c2806302f2 0x1dec05a80b10b72 0x14c3bc82ad004e 0x15400487810846) (w 0x1c02e850080b3 0x19c406883eb02b2 0x15fc027805b023e 0x1cdc0338021005a)))) (q (q (q (w 0x108c02a878100b2 0x50406380270ef6 0x14c3bc8557055a 0x139c3b640078012) (w 0x1e0048779000e 0x243a4842700c9 0x109c0034021800e 0xf143c0402d8012)) (q (w 0xd1c043838f1056 0xf940d080910506 0x155c016876d096a 0xabc01082cb0ef2) (w 0x243bd80c7000e 0x5c3a54007804e 0x1d1c1f2876a8043 0x31c397886d0092))) (q (q (w 0x5c013874d000e 0x7ac317402d8042 0x12842fc85fd06ba 0x20fc303874708d2) (w 0x84016828509ce 0x9c00b87430e9a 0x1c20f80c707da 0xc4009401780c2)) (q (w 0x5c39c87830f0a 0x86013800705ca 0x130c3118013026d 0x9b405a85b10b72) (w 0x82009c0c707da 0x1e0a010c0150aae 0xd8412b402d804e 0xfb400d842d09a6))))) (q (q (q (q (w 0x5c016875d0f0a 0x146400a85570016 0x82c1c1401b800e 0x184437d8349022a) (w 0xf42f086050ca6 0x1c005835d07da 0x1d74013878302ce 0x542ab801b0f0a)) (q (w 0x40443f400b802e 0xfa403e881900d2 0x36c0ac800b0ede 0x6c0af86b3017e) (w 0x542ab80170222 0x152c2ab87890042 0x1b439d400b802a 0x2c01380070f16))) (q (q (w 0x1ffc1d785ee802b 0xd2c2be85650f3e 0x31c026812505ea 0xabc07e80d501ba) (w 0x129402f84210102 0x2c255873d06ba 0xf342f74017800e 0xb5c3048873116e)) (q (w 0x15942c681690d7a 0x8c02880d50696 0xfb406380fd009a 0x12ac1ae873d002e) (w 0xabc2108015094a 0x1c17280810016 0x139c3a54015804e 0x5600a80650e8e)))) (q (q (q (w 0x3a00bc35b0015 0x3cc39c400f804e 0x139c0e987348037 0x5400b800f0036) (w 0x1cba007c00b000e 0x1c013874d01da 0x56005801700ca 0x9c3b884e70f05)) (q (w 0x3b4003401b802e 0x6e39c801b0016 0x6c27380130e69 0xb940078017002a) (w 0x7fa007c007004e 0x1da009c00b055e 0x155c362804b0eca 0x1d2c1f28023018e))) (q (q (w 0x1d1c02b874d0e86 0xabc013801300ca 0x107c00385190016 0x5c43404015800e) (w 0x1ad43688675002f 0xfb42f380270f06 0x54165808b0a4e 0x6e0058007018e)) (q (w 0x10b426983610085 0xb2c02540218a32 0x6c00582af018e 0x19da00dc007002a) (w 0x1e1436986b7002e 0x19ac4278680802f 0x5c00d875d0d8e 0xfb400585e70116))))))) (q (q (q (q (q (q (w 0x1c29382cb018e 0x56003841f002a 0xd1c1c7882b0789 0x152c3a583e50136) (w 0x1d1c3a9874d096a 0x24063801300ca 0x5400582af004e 0x12a009c007083e)) (q (w 0x9c3c787910ed2 0x31c00a800b055e 0x5600980070596 0x1e0c3c2875d0095) (w 0x2c157802702ea 0x1c16580c7001e 0x212007c0150026 0xabc01386d10342))) (q (q (w 0xcec369804a802b 0x540d0809b010a 0x1c06382cb001e 0x107c009800b055e) (w 0xa40024007800e 0x1e3a005c009000e 0x111a007c027006a 0x9c36880e30f8a)) (q (w 0x4e0048007000a 0x1c00481210019 0x5340c98010802b 0x6dc01940118aae) (w 0x3240bd86170c3e 0x68416a84690182 0x147425280a90692 0x20c00280450146)))) (q (q (q (w 0x24003800d002a 0x9c0058696802f 0x11244b5400b800e 0xa400986b5001e) (w 0x542ab80270016 0x1400b82cb001a 0x8d2005c009000e 0x189c26b8247012a)) (q (w 0x1a3c2b4864900e6 0x9c415380250916 0x9d4020834b0a22 0x4343f5874504fa) (w 0xb2c006808307da 0xd7428e8699002e 0x1a5c2528009000a 0x4e00a8007004e))) (q (q (w 0x3840de868f0cb9 0x18443c3842b085e 0xfb42f0860505ae 0x12941ae851d06f6) (w 0x1e1c3d084c48037 0x9ea011c4a50a3a 0xee4288848d03b6 0x18a41c083870412)) (q (w 0x10bc16b860910e6 0x3241fc802309ba 0x6c3f580130182 0xfb433e801f0cfe) (w 0xb2c00680830aae 0x2c3448699002e 0x24002835d0a3a 0x1c0138697094a))))) (q (q (q (q (w 0x129400c869d002a 0x43401386970d32 0x540048007000a 0x13c0004013802e) (w 0xec0c08597025e 0x30406486b50c82 0x2a41a481a10176 0x4340138525093e)) (q (w 0xb2c00a80830aae 0x34009800b002e 0x42000c009000e 0x6042ab84610876) (w 0x1784312802e8017 0x30406486410076 0xd240d08469097e 0x14741ae84a50152))) (q (q (w 0x20c00b82cb0002 0x1c002800d002a 0x1c00640018012 0x1c34884e70012) (w 0xc00240118002 0xe0088009000e 0x1c01585230d51 0x442ab800100ca)) (q (w 0x1f6c3b840138006 0xc2ab8001004e 0x30406484dc802f 0x20c136803f0372) (w 0xfb401080030242 0x1c00285270026 0x22f436540198012 0x12c05d883d108e)))) (q (q (q (w 0x1ddc35780190e6a 0x41f6810d0ee6 0xc00881210106 0x1c00280130596) (w 0x155c3ed80170012 0x435740138006 0x4400180130016 0x600185570fb6)) (q (w 0x3420e84e70055 0x2400380050002 0xe6c1cf80368007 0x12d41f280390cfa) (w 0x213420e85570d22 0x240038005004e 0x7400740118002 0x400182cb002a))) (q (q (w 0x3e0048007000a 0x5dc07b86fd008d 0x62c3374013804e 0x149400986cb088a) (w 0xaac27385570e6a 0xc20e8011002a 0x1c0028001001a 0x1dda001c00f0012)) (q (w 0x1074006800309ce 0x40048007000a 0x2420e80048007 0x1a42000c0070002) (w 0x152c00380010fb6 0x2c35740058006 0xc0048007001a 0xc4748001000a)))))) (w 0x126 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h42 h46 h50 h62 h64 h92 h108 h120 h122 h124
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
  have u114 := (R u50 Z2541 50)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2569932 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1064 85),Z2175,Z3715⟩,⟨Z190,(R Z1313 u58 58),Z2598,Z3920⟩,⟨Z550,Z1586,(R u120 Z2911 120),(R Z4017 u90 90)⟩,⟨Z816,Z1839,Z3434,Z4132⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1106 85),Z2232,Z3783⟩,⟨Z378,Z1396,(R u50 Z2650 50),(R Z3942 u14 14)⟩,⟨Z589,(R Z1628 u64 64),(R u57 Z3015 57),(R Z4038 u90 90)⟩,⟨(R u50 Z898 50),(R u101 Z1892 101),Z3519,(R u50 Z898 50)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1170 85),Z2414,Z3866⟩,⟨(R u42 Z469 42),Z1500,(R u37 (R u21 Z2719 21) 37),(R Z3964 u90 90)⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1678 1) 37),Z3245,Z4064⟩,⟨Z967,(R u101 Z1985 101),Z3575,Z967⟩⟩,⟨⟨Z164,(R u120 Z1224 120),(R (R Z2484 u108 108) u110 110),Z3897⟩,⟨Z525,Z1560,(R u120 Z2839 120),Z3985⟩,⟨Z782,Z1782,Z3318,Z4089⟩,⟨Z1010,Z2052,Z3653,Z1010⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1069 85),Z2193,Z3721⟩,⟨Z287,Z1363,Z2616,Z3924⟩,⟨Z556,Z1591,(R u57 Z2923 57),Z4021⟩,⟨Z820,Z1843,Z3443,(R Z4140 u48 48)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1130 21),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3789⟩,⟨Z403,Z1402,(R u124 (R u120 Z2678 120) 124),(R Z3946 u14 14)⟩,⟨(R (R Z614 u92 92) u108 108),(R Z1632 u64 64),(R u62 (R u57 Z3112 57) 62),(R Z4044 u90 90)⟩,⟨Z921,(R u101 (R Z1904 u69 69) 101),Z3531,Z921⟩⟩,⟨⟨(R u65 Z129 65),Z1196,Z2418,Z3875⟩,⟨(R u42 Z479 42),Z1511,Z2753,Z3968⟩,⟨(R Z723 u110 110),(R u50 (R u42 Z1726 42) 50),(R Z3261 u125 125),Z4069⟩,⟨Z972,(R u101 Z1997 101),Z3582,Z972⟩⟩,⟨⟨Z175,(R u120 Z1228 120),(R u57 (R u50 Z2490 50) 57),Z3903⟩,⟨Z531,Z1565,(R u120 Z2891 120),Z3991⟩,⟨(R (R Z801 u14 14) u48 48),Z1797,Z3325,Z4101⟩,⟨Z1015,(R u120 Z2056 120),Z3660,Z1015⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1077 21),Z2214,Z3752⟩,⟨(R Z296 u69 69),Z1367,Z2626,Z3928⟩,⟨Z565,Z1597,(R u57 Z2927 57),Z4027⟩,⟨(R u21 (R u1 Z842 1) 21),Z1867,Z3505,Z4160⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1142 21),Z2401,Z3823⟩,⟨(R u1 Z408 1),Z1411,(R u124 Z2682 124),(R Z3951 u14 14)⟩,⟨Z618,(R Z1654 u92 92),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4051⟩,⟨Z943,(R u101 Z1941 101),Z3563,Z943⟩⟩,⟨⟨Z149,Z1213,Z2425,Z3881⟩,⟨Z512,Z1529,Z2806,Z3974⟩,⟨Z762,Z1751,(R u120 Z3298 120),Z4074⟩,⟨Z985,(R u120 Z2043 120),Z3614,Z985⟩⟩,⟨⟨Z179,(R u57 Z1245 57),(R u50 Z2553 50),Z3908⟩,⟨Z541,Z1572,(R u120 Z2903 120),Z3998⟩,⟨Z807,Z1808,Z3341,Z4107⟩,⟨(R Z1037 u92 92),(R u57 Z2080 57),Z3668,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1085 21),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3776⟩,⟨Z334,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z2641 u113 113) u123 123),Z3934⟩,⟨Z578,Z1603,(R u57 Z3011 57),(R Z4034 u90 90)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),Z3510,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1159 85),Z2409,Z3840⟩,⟨(R (R Z455 u89 89) u105 105),(R u21 Z1452 21),(R u120 Z2692 120),(R Z3956 u14 14)⟩,⟨Z648,Z1659,(R Z3234 u64 64),(R Z4056 u48 48)⟩,⟨Z956,(R u37 Z1961 37),Z3569,Z956⟩⟩,⟨⟨Z158,Z1219,Z2469,Z3885⟩,⟨Z518,Z1553,(R Z2829 u56 56),Z3981⟩,⟨Z772,Z1770,(R u124 (R u120 Z3308 120) 124),Z4083⟩,⟨Z991,Z2048,Z3619,Z991⟩⟩,⟨⟨Z183,Z1296,(R (R u50 Z2563 50) u58 58),Z3913⟩,⟨Z545,Z1582,(R u120 Z2907 120),Z4004⟩,⟨Z812,Z1817,Z3399,(R Z4124 u48 48)⟩,⟨(R Z1041 u92 92),(R u46 (R u42 Z2135 42) 46),Z3707,(R Z1041 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1065 85),Z2179,Z3716⟩,⟨Z247,(R Z1314 u58 58),Z2607,Z3921⟩,⟨Z551,Z1587,(R u57 Z2919 57),Z4018⟩,⟨Z817,Z1840,Z3436,(R Z4134 u48 48)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1109 85),(R u42 Z2238 42),Z3784⟩,⟨Z379,Z1397,(R u50 Z2651 50),(R Z3943 u14 14)⟩,⟨Z590,(R Z1629 u64 64),(R u124 (R u122 Z3089 122) 124),(R Z4040 u90 90)⟩,⟨(R u50 Z899 50),(R u101 Z1895 101),Z3521,(R u50 Z899 50)⟩⟩,⟨⟨(R u65 Z126 65),Z1182,Z2415,Z3868⟩,⟨Z473,Z1501,(R u37 (R u21 Z2720 21) 37),Z3965⟩,⟨(R Z719 u110 110),(R u101 (R u65 Z1692 65) 101),(R (R Z3258 u123 123) u125 125),Z4065⟩,⟨Z969,(R u101 Z1986 101),Z3577,Z969⟩⟩,⟨⟨Z172,Z1225,(R Z2485 u110 110),Z3899⟩,⟨Z528,Z1561,(R u120 Z2840 120),Z3986⟩,⟨Z783,Z1785,Z3319,Z4090⟩,⟨Z1011,(R u120 Z2053 120),Z3654,Z1011⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1073 85),Z2194,Z3722⟩,⟨Z288,Z1364,Z2618,Z3925⟩,⟨Z557,Z1592,(R u57 Z2924 57),Z4022⟩,⟨Z821,Z1844,Z3467,Z4148⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1131 21),Z2382,Z3791⟩,⟨Z404,Z1405,(R u120 Z2679 120),(R Z3947 u14 14)⟩,⟨(R (R Z615 u92 92) u108 108),Z1634,(R u62 (R u46 Z3166 46) 62),(R Z4045 u90 90)⟩,⟨(R (R Z934 u90 90) u114 114),(R u101 Z1932 101),Z3539,(R (R Z934 u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z130 65),Z1199,Z2420,Z3876⟩,⟨Z486,(R u62 Z1513 62),(R u62 (R u50 Z2771 50) 62),Z3969⟩,⟨Z724,(R u42 Z1727 42),(R u124 (R u120 Z3295 120) 124),(R Z4070 u48 48)⟩,⟨Z980,Z2011,Z3591,Z980⟩⟩,⟨⟨Z176,Z1229,(R u50 Z2542 50),Z3904⟩,⟨Z532,Z1566,(R u120 Z2892 120),Z3993⟩,⟨Z804,Z1799,Z3327,Z4102⟩,⟨Z1022,(R u120 Z2057 120),Z3661,Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1078 21),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3756⟩,⟨Z300,Z1384,Z2627,Z3930⟩,⟨Z569,Z1598,(R u57 Z2928 57),Z4028⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1868 u108 108),Z3506,Z4161⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1144 21),Z2402,Z3830⟩,⟨(R u65 Z434 65),(R Z1419 u60 60),Z2683,(R (R Z3952 u14 14) u48 48)⟩,⟨(R (R (R Z640 u5 5) u14 14) u45 45),(R Z1655 u92 92),Z3211,Z4052⟩,⟨Z944,(R Z1957 u110 110),Z3564,Z944⟩⟩,⟨⟨Z150,(R u120 Z1215 120),Z2426,Z3882⟩,⟨Z513,Z1540,Z2823,Z3975⟩,⟨Z763,(R (R Z1762 u106 106) u114 114),(R u120 Z3299 120),Z4078⟩,⟨Z988,(R u120 Z2045 120),Z3615,Z988⟩⟩,⟨⟨Z180,(R u57 Z1248 57),(R u50 Z2554 50),(R Z3909 u48 48)⟩,⟨Z542,Z1577,(R u120 Z2904 120),(R Z3999 u48 48)⟩,⟨Z808,Z1811,Z3353,Z4108⟩,⟨Z1038,(R u46 (R u42 Z2118 42) 46),Z3670,Z1038⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1102,(R (R Z2222 u105 105) u123 123),Z3778⟩,⟨Z335,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2642 u113 113) u123 123),Z3935⟩,⟨Z586,Z1606,(R u57 Z3012 57),(R Z4035 u90 90)⟩,⟨Z883,(R u101 Z1889 101),Z3512,Z883⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1166 85),Z2411,Z3841⟩,⟨Z459,Z1470,(R u124 Z2693 124),(R Z3960 u14 14)⟩,⟨(R Z665 u69 69),(R u37 (R u1 Z1666 1) 37),(R Z3235 u64 64),Z4058⟩,⟨Z957,(R u37 Z1969 37),Z3570,Z957⟩⟩,⟨⟨Z159,Z1220,Z2471,Z3886⟩,⟨Z519,Z1556,(R Z2830 u56 56),Z3982⟩,⟨Z773,Z1771,(R u124 Z3309 124),Z4084⟩,⟨Z992,(R u120 Z2049 120),Z3620,Z992⟩⟩,⟨⟨Z185,(R Z1310 u58 58),(R (R u50 Z2565 50) u58 58),Z3917⟩,⟨Z546,Z1583,(R u120 Z2908 120),Z4007⟩,⟨Z813,Z1818,Z3424,Z4126⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R u42 Z2141 42) u58 58),Z3708,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1066 85),Z2191,Z3718⟩,⟨(R (R (R Z269 u5 5) u14 14) u38 38),Z1341,Z2613,Z3922⟩,⟨Z554,Z1588,(R u57 Z2921 57),Z4019⟩,⟨Z818,Z1841,Z3437,(R Z4135 u48 48)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1112 85),(R (R Z2248 u48 48) u60 60),Z3786⟩,⟨Z400,Z1399,Z2657,(R (R Z3944 u14 14) u90 90)⟩,⟨Z591,(R Z1630 u64 64),(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124),(R (R Z4041 u48 48) u90 90)⟩,⟨(R u50 Z901 50),(R u101 Z1896 101),Z3522,(R u50 Z901 50)⟩⟩,⟨⟨(R u65 Z127 65),Z1187,Z2416,Z3873⟩,⟨(R u42 Z474 42),(R u62 Z1504 62),(R u101 (R u85 Z2736 85) 101),Z3966⟩,⟨(R Z720 u110 110),(R u101 (R u65 Z1698 65) 101),(R (R Z3259 u123 123) u125 125),Z4066⟩,⟨Z970,(R u101 Z1995 101),Z3578,Z970⟩⟩,⟨⟨Z173,(R u120 Z1226 120),(R Z2486 u108 108),Z3900⟩,⟨Z529,Z1562,(R u120 Z2841 120),Z3987⟩,⟨Z785,Z1788,Z3321,Z4092⟩,⟨Z1013,(R u120 Z2054 120),Z3656,Z1013⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 (R Z1075 u69 69) 85),Z2195,Z3724⟩,⟨Z291,Z1365,Z2619,Z3926⟩,⟨Z559,Z1595,(R u57 Z2925 57),Z4024⟩,⟨Z822,Z1863,Z3471,Z4149⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1133 21),Z2399,Z3792⟩,⟨Z405,Z1406,(R u120 Z2680 120),(R Z3948 u14 14)⟩,⟨(R (R Z616 u92 92) u108 108),Z1640,(R u62 Z3167 62),(R Z4049 u90 90)⟩,⟨Z936,(R u101 Z1934 101),Z3545,Z936⟩⟩,⟨⟨Z139,(R Z1205 u56 56),Z2421,Z3879⟩,⟨Z496,(R u62 Z1515 62),(R u120 Z2795 120),Z3971⟩,⟨Z747,(R u50 Z1728 50),(R u124 Z3296 124),Z4072⟩,⟨Z982,Z2018,Z3610,Z982⟩⟩,⟨⟨Z177,(R u57 Z1239 57),(R u50 Z2545 50),Z3905⟩,⟨Z533,Z1570,(R u120 Z2893 120),Z3994⟩,⟨Z805,Z1800,Z3328,Z4104⟩,⟨Z1025,(R u57 (R u42 Z2067 42) 57),Z3663,Z1025⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1080 21),(R (R Z2218 u105 105) u108 108),Z3763⟩,⟨Z320,(R (R Z1388 u89 89) u92 92),Z2630,(R Z3931 u48 48)⟩,⟨Z570,Z1599,(R (R u57 Z2929 57) u58 58),Z4029⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1869 u108 108),Z3508,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1154,(R (R Z2404 u45 45) u48 48),Z3833⟩,⟨(R u65 Z437 65),Z1447,(R u124 (R u120 Z2690 120) 124),(R Z3954 u14 14)⟩,⟨Z645,(R Z1657 u92 92),(R Z3232 u64 64),Z4053⟩,⟨Z945,(R u37 Z1959 37),Z3566,Z945⟩⟩,⟨⟨Z151,(R u120 Z1217 120),Z2427,Z3883⟩,⟨Z516,(R (R Z1548 u90 90) u126 126),Z2824,Z3976⟩,⟨Z768,(R (R Z1763 u106 106) u114 114),Z3300,Z4079⟩,⟨Z989,Z2046,Z3616,Z989⟩⟩,⟨⟨Z181,(R u57 Z1251 57),(R u50 Z2560 50),Z3911⟩,⟨Z543,Z1579,(R u120 Z2905 120),(R Z4000 u48 48)⟩,⟨Z809,Z1813,Z3372,Z4109⟩,⟨(R Z1039 u92 92),(R u46 (R u42 Z2128 42) 46),Z3689,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1103 85),(R u42 Z2225 42),Z3780⟩,⟨(R Z352 u69 69),(R (R Z1393 u89 89) u123 123),(R (R Z2644 u113 113) u123 123),Z3939⟩,⟨Z587,Z1608,(R u57 Z3013 57),(R Z4036 u90 90)⟩,⟨Z894,(R u101 Z1890 101),Z3515,Z894⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1167 85),Z2412,Z3854⟩,⟨Z462,(R u85 Z1481 85),(R u37 (R u21 Z2710 21) 37),Z3962⟩,⟨(R Z666 u69 69),(R u37 (R u1 Z1672 1) 37),(R Z3236 u64 64),Z4059⟩,⟨Z959,(R u37 Z1970 37),Z3572,Z959⟩⟩,⟨⟨Z160,(R u120 Z1221 120),(R (R Z2482 u108 108) u110 110),Z3895⟩,⟨Z521,Z1557,(R u120 Z2837 120),(R Z3983 u90 90)⟩,⟨Z775,Z1773,(R u120 Z3310 120),(R Z4085 u48 48)⟩,⟨Z997,Z2050,Z3645,Z997⟩⟩,⟨⟨Z186,(R Z1311 u58 58),(R (R u50 Z2566 50) u58 58),(R Z3918 u14 14)⟩,⟨Z547,Z1584,(R u120 Z2909 120),Z4008⟩,⟨Z814,Z1822,Z3432,Z4127⟩,⟨(R u85 Z1060 85),Z2170,Z3712,(R u85 Z1060 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1068 85),Z2192,Z3719⟩,⟨Z284,Z1362,Z2615,(R Z3923 u90 90)⟩,⟨Z555,Z1589,(R u57 Z2922 57),Z4020⟩,⟨Z819,Z1842,Z3439,(R Z4136 u48 48)⟩⟩,⟨⟨(R u65 Z64 65),Z1128,(R u101 Z2317 101),Z3787⟩,⟨Z401,Z1400,(R u50 Z2663 50),(R Z3945 u14 14)⟩,⟨(R Z613 u108 108),(R Z1631 u64 64),(R u62 (R u57 Z3106 57) 62),(R Z4043 u90 90)⟩,⟨(R u50 Z903 50),(R u101 Z1901 101),Z3524,(R u50 Z903 50)⟩⟩,⟨⟨(R u65 Z128 65),Z1193,Z2417,Z3874⟩,⟨(R u42 Z475 42),(R u62 Z1507 62),(R u101 (R u85 Z2742 85) 101),Z3967⟩,⟨(R Z721 u110 110),Z1712,(R (R Z3260 u123 123) u125 125),Z4067⟩,⟨Z971,(R u101 Z1996 101),Z3579,Z971⟩⟩,⟨⟨Z174,(R u120 Z1227 120),(R (R Z2487 u108 108) u110 110),(R Z3901 u90 90)⟩,⟨Z530,Z1563,Z2858,Z3988⟩,⟨Z794,Z1796,Z3322,Z4094⟩,⟨Z1014,Z2055,Z3658,Z1014⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1076,Z2196,Z3727⟩,⟨Z293,Z1366,Z2620,Z3927⟩,⟨Z564,Z1596,(R u57 Z2926 57),(R Z4025 u48 48)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1865 u108 108),Z3500,Z4153⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1140 21),Z2400,Z3820⟩,⟨Z406,Z1408,(R u124 Z2681 124),(R Z3949 u14 14)⟩,⟨(R (R Z617 u92 92) u108 108),Z1641,(R u62 (R u46 Z3178 46) 62),Z4050⟩,⟨Z941,(R u101 Z1937 101),Z3546,Z941⟩⟩,⟨⟨Z141,(R Z1206 u56 56),Z2424,Z3880⟩,⟨(R (R Z510 u90 90) u106 106),(R u62 Z1518 62),(R (R Z2804 u114 114) u126 126),(R Z3972 u48 48)⟩,⟨Z756,(R u50 (R u42 Z1732 42) 50),(R u124 Z3297 124),Z4073⟩,⟨Z983,(R (R (R Z2035 u38 38) u48 48) u56 56),Z3613,Z983⟩⟩,⟨⟨Z178,(R u57 Z1242 57),(R u50 Z2548 50),Z3906⟩,⟨Z539,Z1571,(R u120 Z2894 120),Z3997⟩,⟨Z806,Z1801,Z3339,(R Z4105 u48 48)⟩,⟨Z1034,(R u57 (R u42 Z2074 42) 57),Z3665,Z1034⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1083 21),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3775⟩,⟨Z331,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2639,Z3933⟩,⟨Z572,Z1600,(R u57 Z3010 57),Z4033⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1870 u108 108),Z3509,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1156 85),(R (R Z2406 u45 45) u48 48),Z3835⟩,⟨(R u65 Z443 65),(R u21 Z1449 21),(R u124 (R u120 Z2691 120) 124),(R Z3955 u14 14)⟩,⟨Z647,(R Z1658 u92 92),(R Z3233 u64 64),Z4055⟩,⟨Z946,(R u37 Z1960 37),Z3568,Z946⟩⟩,⟨⟨Z156,(R u120 Z1218 120),Z2434,Z3884⟩,⟨Z517,(R (R Z1551 u90 90) u126 126),Z2825,Z3980⟩,⟨Z770,Z1765,(R u124 (R u120 Z3307 120) 124),Z4080⟩,⟨Z990,(R u120 Z2047 120),Z3618,Z990⟩⟩,⟨⟨Z182,Z1290,(R (R u50 Z2562 50) u58 58),Z3912⟩,⟨Z544,Z1580,(R u120 Z2906 120),Z4003⟩,⟨Z810,Z1814,Z3394,Z4113⟩,⟨(R Z1040 u92 92),(R u46 (R u42 Z2130 42) 46),Z3694,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1104 85),(R u42 Z2227 42),Z3782⟩,⟨Z353,Z1395,Z2647,(R Z3940 u14 14)⟩,⟨Z588,Z1627,(R u57 Z3014 57),(R Z4037 u90 90)⟩,⟨Z897,(R u101 Z1891 101),Z3517,Z897⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1168 85),Z2413,Z3861⟩,⟨(R u42 Z463 42),(R u85 Z1487 85),(R u37 (R u21 Z2716 21) 37),Z3963⟩,⟨(R Z668 u69 69),(R u37 (R u1 Z1677 1) 37),Z3237,Z4060⟩,⟨Z962,(R u37 Z1972 37),Z3574,Z962⟩⟩,⟨⟨Z161,(R u120 Z1223 120),(R (R Z2483 u108 108) u110 110),(R Z3896 u14 14)⟩,⟨Z522,Z1559,(R u120 Z2838 120),(R Z3984 u90 90)⟩,⟨Z777,Z1774,Z3317,(R Z4086 u48 48)⟩,⟨Z1003,(R u120 Z2051 120),Z3652,Z1003⟩⟩,⟨⟨Z187,(R Z1312 u58 58),Z2594,Z3919⟩,⟨Z548,Z1585,(R u120 Z2910 120),Z4016⟩,⟨Z815,Z1833,Z3433,Z4128⟩,⟨(R u85 Z1061 85),Z2171,Z3713,(R u85 Z1061 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
