import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s1682972 : Store4 := (node (node (node (node (node (lf 286725) (lf 93091568025196665124454420) (lf 1153045214564942032) (lf 3408249)) (node (lf 14161240211) (lf 140200686117051) (lf 132507192058063) (lf 12215148598)) (node (lf 15100813471) (lf 1925325) (lf 2056315) (lf 14362001475)) (node (lf 1925293) (lf 103367511432038389123694614) (lf 3383707) (lf 1925293))) (node (node (lf 2483200005) (lf 135252682399910) (lf 108203214782563847118569510) (lf 3441023)) (node (lf 12147990677) (lf 1581121) (lf 132507192107185) (lf 16107462768)) (node (lf 319523) (lf 1062970472298815628) (lf 14020088509751603462204) (lf 15772336214)) (node (lf 15906218125) (lf 68725987057693) (lf 3391797) (lf 15906218125))) (node (node (lf 891803995215036551) (lf 33538661785629) (lf 1974505) (lf 92369446043676)) (node (lf 837756402579759250) (lf 9445602264933595480224) (lf 811059) (lf 139649252048936)) (node (lf 11611185285) (lf 12396644407632502292496) (lf 14093884494345342271550) (lf 16913358972)) (node (lf 62126769446959) (lf 69825498701903) (lf 3162443) (lf 62126769446959))) (node (node (lf 87420906365063) (lf 9298023808194401632412) (lf 16175177933) (lf 98966650126366)) (node (lf 999903581619609754) (lf 14430036103) (lf 1040503) (lf 123157516910646)) (node (lf 8486285992611741450374) (lf 1761491) (lf 141303419248833) (lf 8486285992611741450374)) (node (lf 8855234388183685070992) (lf 122610245099679) (lf 3408231) (lf 8855234388183685070992)))) (node (node (node (lf 1204357) (lf 99517749035156) (lf 1153045214430625952) (lf 3506553)) (node (lf 29139004465157) (lf 106115691307167) (lf 140203773452495) (lf 1335363)) (node (lf 10805813393) (lf 1794243) (lf 8523833435) (lf 15435874371)) (node (lf 1925307) (lf 135254360342726) (lf 3178773) (lf 1925307))) (node (node (lf 11074084997) (lf 8254906427) (lf 9076870068535266394278) (lf 92368640737296)) (node (lf 47832447049751) (lf 1441187619047702560) (lf 9445818464107209818288) (lf 17046986878)) (node (lf 1368227) (lf 6375989319) (lf 141304224522429) (lf 126458870415456)) (node (lf 4228243495) (lf 16980353243) (lf 3359031) (lf 4228243495))) (node (node (lf 11342520455) (lf 139101174472891) (lf 893035) (lf 10469531676)) (node (lf 981886983952621714) (lf 581699) (lf 2023635) (lf 13087703092)) (node (lf 56628003282983) (lf 132506252353743) (lf 9445881521099197104318) (lf 139654083887216)) (node (lf 62126769446953) (lf 69825364418591) (lf 3342667) (lf 62126769446953))) (node (node (lf 927837190414786694) (lf 35738356211759) (lf 16980484301) (lf 117658348077086)) (node (lf 35736342749213) (lf 8486466157489704943750) (lf 8523800679) (lf 138550679928886)) (node (lf 10920940892388331929636) (lf 14430134419) (lf 3162371) (lf 10920940892388331929636)) (node (lf 3557187603) (lf 140202699579551) (lf 3309933) (lf 3557187603)))) (node (node (node (lf 1335431) (lf 11437512784544503578662) (lf 15839592674) (lf 3375485)) (node (lf 10537312403) (lf 140200551866551) (lf 9372026984762365821102) (lf 15033172003)) (node (lf 123708011454621) (lf 6241787981) (lf 16980598971) (lf 16107044931)) (node (lf 11879686309) (lf 14967087323) (lf 3375401) (lf 11879686309))) (node (node (lf 738671712145571973) (lf 12550824091) (lf 7584161895) (lf 117657408552976)) (node (lf 10738630792) (lf 106115691421857) (lf 1007733) (lf 11274838056)) (node (lf 29140078370853) (lf 16040730831) (lf 1153060609606779068) (lf 138553498501216)) (node (lf 16040468655) (lf 139103322218701) (lf 3522871) (lf 16040468655))) (node (node (lf 1122437) (lf 106115557073053) (lf 1958123) (lf 126454307012636)) (node (lf 121506572181645) (lf 1728707) (lf 2056371) (lf 12080472116)) (node (lf 56628540203047) (lf 132506252353741) (lf 141304359002337) (lf 56628540203047)) (node (lf 106114751783057) (lf 123710025195679) (lf 3490135) (lf 106114751783057))) (node (node (lf 7674566190327676371080) (lf 69823350956063) (lf 1957999) (lf 131951999451166)) (node (lf 35736342732817) (lf 127557309087880) (lf 7986667575) (lf 117660629778496)) (node (lf 1044928033423917192) (lf 1720468) (lf 3293443) (lf 1044928033423917192)) (node (lf 12550856883) (lf 1843297) (lf 3441009) (lf 12550856883)))) (node (node (node (lf 873787397950718084) (lf 104465887019174) (lf 15839592612) (lf 3539325)) (node (lf 1286293) (lf 140200551768223) (lf 13577312605488510992464) (lf 1925155)) (node (lf 123708011454609) (lf 14832771277) (lf 14020088513050675347548) (lf 17046683715)) (node (lf 11611185293) (lf 14698569883) (lf 3244331) (lf 11611185293))) (node (node (lf 13355786375) (lf 35738221977645) (lf 16175145191) (lf 139647641436176)) (node (lf 10738630792) (lf 141300197630113) (lf 974899) (lf 126455112319016)) (node (lf 95119098552453) (lf 16040714383) (lf 14093884496544902529118) (lf 138553901154406)) (node (lf 1450033) (lf 9298167940976811278492) (lf 3408193) (lf 1450033))) (node (node (lf 11342585993) (lf 139100905971869) (lf 68727060930637) (lf 139648446742556)) (node (lf 1302559) (lf 14430101703) (lf 1024117) (lf 139650057355316)) (node (lf 127005875314855) (lf 16174948497) (lf 141304358772929) (lf 127005875314855)) (node (lf 132504104607917) (lf 140202833862863) (lf 3318163) (lf 132504104607917))) (node (node (lf 1204243) (lf 69823216672799) (lf 69826438291535) (lf 11275624488)) (node (lf 10805829789) (lf 12175328519692063703106) (lf 16577781975) (lf 15772155968)) (node (lf 10994736881380318609442) (lf 6376054855) (lf 3416479) (lf 10994736881380318609442)) (node (lf 11363464594523139899412) (lf 12986944728738600452128) (lf 3359091) (lf 11363464594523139899412))))) (node (node (node (node (lf 286727) (lf 11363716799950764670996) (lf 1013431976714698912) (lf 3424633)) (node (lf 945853788618653843) (lf 106115691372719) (lf 140203907735759) (lf 12885426211)) (node (lf 106113677910161) (lf 1695939) (lf 8523849851) (lf 14362894422)) (node (lf 1532079) (lf 1108007568553951430) (lf 3178761) (lf 1532079))) (node (node (lf 78582687194285503361908741) (lf 1107989974220161190) (lf 108203214782563297027211302) (lf 3506559)) (node (lf 12147925125) (lf 35738356162593) (lf 9445818464107210014928) (lf 16912449571)) (node (lf 417827) (lf 1695823) (lf 141304224768221) (lf 131955757547606)) (node (lf 3288719399) (lf 12839366271999406604316) (lf 3424565) (lf 3288719399))) (node (node (lf 1122313) (lf 68723570810925) (lf 1908905) (lf 98966515908636)) (node (lf 981871590655615122) (lf 1153027620231053472) (lf 111830139851395718072385586) (lf 100067638165556)) (node (lf 12148056197) (lf 15101206735) (lf 9445881521099734106334) (lf 17046683755)) (node (lf 26941055115281) (lf 69825498701855) (lf 3195211) (lf 26941055115281))) (node (node (lf 113809185431687) (lf 1564735) (lf 16175177901) (lf 105563719991326)) (node (lf 999903581619609742) (lf 15503777927) (lf 974951) (lf 126456051843126)) (node (lf 1384489) (lf 1794259) (lf 1157564759124345024) (lf 1384489)) (node (lf 1466419) (lf 140202699612319) (lf 3424615) (lf 1466419)))) (node (node (node (lf 1335429) (lf 846776247694688404) (lf 1859683) (lf 3539321)) (node (lf 1243008891726479364) (lf 140200686117039) (lf 140203773452463) (lf 1597603)) (node (lf 12953329821) (lf 1925339) (lf 8523833403) (lf 15436636262)) (node (lf 1053944579064430754) (lf 135254830145734) (lf 3178789) (lf 1053944579064430754))) (node (node (lf 10000375941) (lf 12819341499) (lf 9076843046387410583718) (lf 98965710602256)) (node (lf 47832446984199) (lf 1441187619047604256) (lf 9445818464106941382832) (lf 98967321215016)) (node (lf 1466531) (lf 7449862223) (lf 139104127525053) (lf 15033262176)) (node (lf 7449600047) (lf 15101305037) (lf 3408183) (lf 7449600047))) (node (node (lf 1122439) (lf 139100906021045) (lf 909419) (lf 13087506460)) (node (lf 1286173) (lf 680003) (lf 2023603) (lf 117659824472116)) (node (lf 30239321546759) (lf 123709085573265) (lf 9445881518900173848766) (lf 139654889193596)) (node (lf 62125695639569) (lf 105785658228184424664121374) (lf 3178833) (lf 62125695639569))) (node (node (lf 927837191354318991) (lf 35738356211743) (lf 16980484269) (lf 123155906297886)) (node (lf 35736342749201) (lf 15637995657) (lf 8523800663) (lf 139650191573046)) (node (lf 10920940888539839889416) (lf 14832787605) (lf 3187075) (lf 10920940888539839889416)) (node (lf 3691405331) (lf 140202699514015) (lf 3285391) (lf 3691405331)))) (node (node (node (lf 1597575) (lf 11437512784544503578646) (lf 129757943185572) (lf 3391869)) (node (lf 12147925139) (lf 105015642808479) (lf 9372022478413690945710) (lf 15033720928)) (node (lf 12953329809) (lf 7315529805) (lf 17114816731) (lf 16107724912)) (node (lf 12685025453) (lf 14832853147) (lf 3424553) (lf 12685025453))) (node (node (lf 1105927) (lf 1548349) (lf 62129454243881) (lf 123154966773776)) (node (lf 1310868) (lf 106115691323553) (lf 958563) (lf 13087604776)) (node (lf 29139809902597) (lf 14966972615) (lf 1139548160517701820) (lf 139653010145376)) (node (lf 12819226791) (lf 16980353229) (lf 3277119) (lf 12819226791))) (node (node (lf 11342520453) (lf 139101174472877) (lf 1925347) (lf 15771861020)) (node (lf 6936696433977169445004) (lf 1859779) (lf 1859795) (lf 15772057652)) (node (lf 100617059377319) (lf 123709085556881) (lf 141304359002305) (lf 100617059377319)) (node (lf 132504104607919) (lf 123710025162959) (lf 3539287) (lf 132504104607919))) (node (node (lf 7674638247921714299016) (lf 34638576148511) (lf 69826572574823) (lf 138549069316126)) (node (lf 53328528777233) (lf 15570878600) (lf 17114783975) (lf 123158187999296)) (node (lf 1044931881915957384) (lf 14765670548) (lf 3326211) (lf 1044931881915957384)) (node (lf 12282388627) (lf 6510338141) (lf 3457393) (lf 12282388627)))) (node (node (node (lf 1089541) (lf 1107989974220161190) (lf 108203214782563847118798918) (lf 3359103)) (node (lf 12147925125) (lf 7084410014100092207262) (lf 13577312605488510992432) (lf 1335403)) (node (lf 8265006124671624773776) (lf 15906513101) (lf 14020088513050675347516) (lf 17047249022)) (node (lf 15906218149) (lf 16846119067) (lf 3260715) (lf 15906218149))) (node (node (lf 11208351879) (lf 35738221977629) (lf 1908967) (lf 86871887822876)) (node (lf 17044376608787) (lf 869299194305052832) (lf 1007715) (lf 15771959336)) (node (lf 11611218085) (lf 1712209) (lf 14093884496544902529086) (lf 139653412798566)) (node (lf 35737416622121) (lf 1826911) (lf 3440961) (lf 35737416622121))) (node (node (lf 1384585) (lf 139100905906333) (lf 68727060930605) (lf 10603487262)) (node (lf 122608365609119) (lf 15503843527) (lf 958517) (lf 12214362166)) (node (lf 127004935774343) (lf 132506252353681) (lf 141304224686305) (lf 127004935774343)) (node (lf 132503030833297) (lf 123710025097375) (lf 3490145) (lf 132503030833297))) (node (node (lf 82814444134824463330082835) (lf 96111964126363120197550110) (lf 69826438291503) (lf 12080021539)) (node (lf 123705863954589) (lf 1695949) (lf 16577781943) (lf 131954281152576)) (node (lf 1433773) (lf 6376054807) (lf 3449251) (lf 1433773)) (node (lf 11363716799950764785700) (lf 141302345490653) (lf 3391859) (lf 11363716799950764785700))))) (node (node (node (node (lf 9518817198302440767492) (lf 103915996881045) (lf 1153045214564941984) (lf 3449251)) (node (lf 1220629) (lf 106115691372703) (lf 140203907735727) (lf 12886237248)) (node (lf 123705863954577) (lf 1794255) (lf 8389615707) (lf 15033172035)) (node (lf 1925295) (lf 122060220809414) (lf 3326217) (lf 1925295))) (node (node (lf 9463472261) (lf 1531963) (lf 131407277777063) (lf 3539327)) (node (lf 47830836371475) (lf 11806208975238779502624) (lf 9445818464107210014896) (lf 16912769148)) (node (lf 811043) (lf 5436465223) (lf 139105067180253) (lf 138552827412566)) (node (lf 4228259887) (lf 15101305051) (lf 3473717) (lf 4228259887))) (node (node (lf 1188959098322862084) (lf 68723570810909) (lf 16175145129) (lf 100066027552796)) (node (lf 981886983952629915) (lf 1153027620096835744) (lf 2056439) (lf 105565196386356)) (node (lf 6641602578041397330052) (lf 16174948559) (lf 9445881521099734106302) (lf 17047576702)) (node (lf 62125695672361) (lf 69825364451415) (lf 3244363) (lf 62125695672361))) (node (node (lf 113810124972175) (lf 35738356244535) (lf 139104396091597) (lf 10603749406)) (node (lf 999903581552459918) (lf 127008023109831) (lf 974935) (lf 15772074038)) (node (lf 26940786663461) (lf 1728659) (lf 1157564758318907584) (lf 26940786663461)) (node (lf 3691421747) (lf 140202699579599) (lf 3457383) (lf 3691421747)))) (node (node (node (lf 1597573) (lf 1499191) (lf 1892579) (lf 3187075)) (node (lf 12147925139) (lf 140200686117023) (lf 140203773255855) (lf 14362001443)) (node (lf 15100813469) (lf 1053962173398220994) (lf 17114833147) (lf 1925187)) (node (lf 3288703013) (lf 794711) (lf 3227941) (lf 3288703013))) (node (node (lf 11074117765) (lf 12685107355) (lf 9076870067985174806694) (lf 105562780467216)) (node (lf 10805747849) (lf 1441187618913386528) (lf 9445818463007429755056) (lf 100066832859176)) (node (lf 1859747) (lf 14027448519) (lf 1153060609606910172) (lf 15772418144)) (node (lf 11879702695) (lf 16980386013) (lf 3424567) (lf 11879702695))) (node (node (lf 9731907717) (lf 106115557138589) (lf 1007723) (lf 117658213859356)) (node (lf 51129505521685) (lf 811075) (lf 2056419) (lf 123157382692916)) (node (lf 56628540153895) (lf 132505178595473) (lf 9408965512754617893054) (lf 56628540153895)) (node (lf 62126769446929) (lf 123710025195735) (lf 3211601) (lf 62126769446929))) (node (node (lf 114910844690577) (lf 69823350956087) (lf 15906480301) (lf 126454441230366)) (node (lf 53328528793617) (lf 15570960582) (lf 8523800631) (lf 12885450816)) (node (lf 10920940892388331929608) (lf 1802450) (lf 3227907) (lf 10920940892388331929608)) (node (lf 12282405043) (lf 9371954918371161129118) (lf 3342703) (lf 12282405043)))) (node (node (node (lf 1335443) (lf 11437512780695877238806) (lf 15571108004) (lf 3416479)) (node (lf 10537312389) (lf 140200551833775) (lf 1974385) (lf 15435874339)) (node (lf 15100813457) (lf 5436448781) (lf 17114816699) (lf 16912449603)) (node (lf 11879686285) (lf 16846151899) (lf 3457321) (lf 11879686285))) (node (node (lf 2617434119) (lf 68723570860085) (lf 7047274537) (lf 15771762704)) (node (lf 1212552) (lf 141300197744801) (lf 958515) (lf 117659019165736)) (node (lf 10773096719422698307588) (lf 13893165199) (lf 1153060608667254972) (lf 15772467302)) (node (lf 16040452263) (lf 16980353181) (lf 3350935) (lf 16040452263))) (node (node (lf 11342585993) (lf 139101174472861) (lf 2056427) (lf 131951865233436)) (node (lf 8117414157133615939732) (lf 1630279) (lf 1728691) (lf 131953475846196)) (node (lf 127005338443943) (lf 16175079633) (lf 141304358904033) (lf 127005338443943)) (node (lf 132503030849681) (lf 140202833862871) (lf 3178845) (lf 132503030849681))) (node (node (lf 7674638256168252850316) (lf 69823216705591) (lf 62129856897071) (lf 139648580960286)) (node (lf 53330676293661) (lf 127557309087880) (lf 17114783959) (lf 126456722931776)) (node (lf 1044931881915941000) (lf 1802388) (lf 3350935) (lf 1044931881915941000)) (node (lf 6863008549520194945170) (lf 6510338129) (lf 3482023) (lf 6863008549520194945170)))) (node (node (node (lf 1409359877) (lf 135252682399922) (lf 108203214782563847118798886) (lf 3383707)) (node (lf 1220741) (lf 9371810785588751548590) (lf 13577312605488242360368) (lf 1925283)) (node (lf 1335331) (lf 15906611405) (lf 14020088513050675216444) (lf 123159664394326)) (node (lf 12684992653) (lf 9224371956933029675162) (lf 3309867) (lf 12684992653))) (node (node (lf 13355835527) (lf 68723839311925) (lf 16175145191) (lf 10469269532)) (node (lf 87421711769747) (lf 1153027620231151792) (lf 1007667) (lf 131952670539816)) (node (lf 12148088997) (lf 62128917192781) (lf 14093884496544902398014) (lf 16107044971)) (node (lf 26941189333009) (lf 69825498701915) (lf 3522881) (lf 26941189333009))) (node (node (lf 918828891648401540) (lf 7084401006900703232156) (lf 13429788191944845393964) (lf 10940039198)) (node (lf 855771900802187406) (lf 13893165191) (lf 8389566517) (lf 13087719478)) (node (lf 127005875298439) (lf 8855446076609906966672) (lf 141304224686273) (lf 127005875298439)) (node (lf 132504104607913) (lf 140202833862815) (lf 3514795) (lf 132504104607913))) (node (node (lf 10403094675) (lf 106115691405495) (lf 110621361578709332567638062) (lf 12080930868)) (node (lf 10805829777) (lf 1679555) (lf 16577650871) (lf 138551351017536)) (node (lf 1417379) (lf 52232641470535) (lf 3514795) (lf 1417379)) (node (lf 11363716799950764785684) (lf 141302345490593) (lf 3252619) (lf 11363716799950764785684))))) (node (node (node (node (lf 1106053) (lf 103366241173652) (lf 1153045214564843680) (lf 3473785)) (node (lf 29139004465171) (lf 140200686117047) (lf 132507191861423) (lf 1597475)) (node (lf 123708011454623) (lf 1925327) (lf 8389615675) (lf 15033983072)) (node (lf 1532067) (lf 135254830145746) (lf 3490067) (lf 1532067))) (node (node (lf 10000343173) (lf 4228341811) (lf 9076870068535266394310) (lf 9663963152)) (node (lf 47832446984211) (lf 1441187619047702576) (lf 8892402629997261095088) (lf 17046683683)) (node (lf 1351843) (lf 7449747535) (lf 141304224653533) (lf 139652339056726)) (node (lf 7449485359) (lf 139103322218715) (lf 3522869) (lf 7449485359))) (node (node (lf 9731907719) (lf 68723570745373) (lf 1925227) (lf 105563585773596)) (node (lf 981886983818403986) (lf 1597507) (lf 2023651) (lf 12080144436)) (node (lf 1368103) (lf 14027448465) (lf 9445881521099733975230) (lf 138554572243056)) (node (lf 35737416572945) (lf 69825364418639) (lf 3293515) (lf 35737416572945))) (node (node (lf 113810124955783) (lf 69823350956091) (lf 139104396091565) (lf 13087522846)) (node (lf 1318945) (lf 127008023044231) (lf 974903) (lf 131953610063926)) (node (lf 26940786663433) (lf 14698602707) (lf 1157563658807279808) (lf 26940786663433)) (node (lf 3959857203) (lf 122609976598687) (lf 3539303) (lf 3959857203)))) (node (node (node (lf 1204359) (lf 11437260579116744491030) (lf 15906709669) (lf 3219847)) (node (lf 1220755) (lf 105015911309471) (lf 8855513644349823500462) (lf 14362632278)) (node (lf 123705863938193) (lf 5436448837) (lf 16980599003) (lf 1925315)) (node (lf 7315234853) (lf 6376104027) (lf 3309861) (lf 7315234853))) (node (node (lf 11074183301) (lf 12819325083) (lf 1908841) (lf 9664225296)) (node (lf 10738630792) (lf 106115691421873) (lf 974965) (lf 105564391079976)) (node (lf 1351717) (lf 14966989007) (lf 1153060609606910140) (lf 131956428636256)) (node (lf 12819243183) (lf 15101304989) (lf 3506487) (lf 12819243183))) (node (node (lf 11342520453) (lf 139101174472885) (lf 1941739) (lf 123155772080156)) (node (lf 103914654638229) (lf 1630403) (lf 2056403) (lf 126455917625396)) (node (lf 56627600613383) (lf 15101206733) (lf 141304359002353) (lf 56627600613383)) (node (lf 106114751783081) (lf 140202833862875) (lf 3424599) (lf 106114751783081))) (node (node (lf 6493974569610265067656) (lf 69823350956079) (lf 9298240007368015970476) (lf 15771877406)) (node (lf 53330676293663) (lf 13960265864) (lf 7986798647) (lf 13087801408)) (node (lf 10920940892388331913224) (lf 14765670548) (lf 3252619) (lf 10920940892388331913224)) (node (lf 12148170899) (lf 9371950412022486253726) (lf 3375473) (lf 12148170899)))) (node (node (node (lf 1597587) (lf 11437512784544503480342) (lf 15839543460) (lf 3441021)) (node (lf 12147990677) (lf 140200551833759) (lf 62129856946225) (lf 15436374118)) (node (lf 15101075617) (lf 7315628109) (lf 2072701) (lf 16913031292)) (node (lf 12684992677) (lf 14967070875) (lf 3522857) (lf 12684992677))) (node (node (lf 11208302727) (lf 68723570860061) (lf 7584161833) (lf 131951059927056)) (node (lf 1310856) (lf 141300197728433) (lf 1007735) (lf 123156577386536)) (node (lf 10773132750418740527108) (lf 16040845519) (lf 2089087) (lf 131956831289446)) (node (lf 16040452239) (lf 139103053652125) (lf 3375425) (lf 16040452239))) (node (node (lf 1187977) (lf 139100905971885) (lf 1941613) (lf 138548935098396)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 1126035161941164210) (lf 138550545711156)) (node (lf 100616656707719) (lf 15101206673) (lf 141304358904001) (lf 100616656707719)) (node (lf 106114751766697) (lf 123710025162911) (lf 3211615) (lf 106114751766697))) (node (node (lf 7674638256168252850312) (lf 69823216672815) (lf 69826572574767) (lf 11274616867)) (node (lf 53330676293649) (lf 15570960520) (lf 17114783927) (lf 12885778496)) (node (lf 385059) (lf 1761367) (lf 3391749) (lf 385059)) (node (lf 1482805) (lf 6510321697) (lf 3539313) (lf 1482805)))) (node (node (node (lf 2483101701) (lf 135252212596902) (lf 108203214755541699262988326) (lf 3408255)) (node (lf 1482901) (lf 9371810785588751483038) (lf 13577312604388730732592) (lf 16107044899)) (node (lf 303139) (lf 14832738445) (lf 14020088513050138345532) (lf 126458199326806)) (node (lf 15906349229) (lf 1810525) (lf 3375413) (lf 15906349229))) (node (node (lf 13356032135) (lf 68723839311901) (lf 15638257833) (lf 10940022812)) (node (lf 120407194837147) (lf 1153027620231151776) (lf 811091) (lf 138549740404776)) (node (lf 11342749829) (lf 62128917192721) (lf 14093884496544365527102) (lf 16108052592)) (node (lf 62125695688745) (lf 53332690034719) (lf 3547567) (lf 62125695688745))) (node (node (lf 918828892453707908) (lf 9298023808194401697964) (lf 16980517101) (lf 92369580261406)) (node (lf 999887088878043278) (lf 15503909063) (lf 2023543) (lf 117659958689846)) (node (lf 6715398561535624495238) (lf 5839151123) (lf 141304224555201) (lf 6715398561535624495238)) (node (lf 8855301943827497320616) (lf 140202699612375) (lf 3359079) (lf 8855301943827497320616))) (node (node (lf 12013707411) (lf 106115691405471) (lf 140203907735783) (lf 12214255651)) (node (lf 12953329823) (lf 1794253) (lf 206716105818216) (lf 139650862661696)) (node (lf 1532077) (lf 52232641372183) (lf 3547567) (lf 1532077)) (node (lf 11363716796102272647188) (lf 123709890896033) (lf 3375481) (lf 11363716796102272647188))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d36074826b0551 0x1d3e378838d0de5 0x1d4636f838d0dc1 0x86610c84cb0441) (w 0x14f2110c1ed0439 0x13b413c87538a06 0xa04145818a8eab 0x1d5e2ac84088503)) (q (w 0xe0a126c24d040d 0x16a23acc4f507ca 0x185430945a98c3a 0x1d76239853a8eb7) (w 0xc3402f806300e5 0x1324267854280c7 0x1d7e22f852c80e7 0x12f410947618a1e))) (q (q (w 0x15f431085af0a7a 0x15ee2e785d10af6 0x15f61ed83d10619 0x16be05481e50425) (w 0xe1a2e7c50d0a59 0x187430d476389ea 0xe14264838a8ecb 0xe2e1e982d9070b)) (q (w 0x62a3b3c101016d 0x2da13fc27f0512 0x18742ff428981fe 0x27c1b747698c36) (w 0x1db630a85b88ed7 0x2dc08b80ff0cd5 0x1dc628685308edf 0x16062c085f90985)))) (q (q (q (w 0x168a2fcc5590809 0xfa43b145a38c0a 0x10c424e477386c2 0x1dbe3b786f28eeb) (w 0x1dbc08b81010cc5 0xb84020476f816e 0x8442d4859e8eef 0x13dc14b821c8ef3)) (q (w 0x1df622186ae8ef7 0x176a3bfc4430821 0x1db42d045db8bba 0x1e0e0fc82a50f03) (w 0xe1a3c2c2df0711 0x1434297478787ae 0x1e2e17083848f13 0x16da3c6c26d0a79))) (q (q (w 0x15443b8478f8c3a 0xa2407c86468ee3 0x42c31d4791816e 0x18ee05b87910cc6) (w 0x80a331c5a90b6d 0xa9425a85bb0b46 0x27c32142a58f06 0x75e0eb818a8f07)) (q (w 0x7fa3c8c3550811 0x12d40fc479383ca 0x18742f741f98406 0x1e5622f85348407) (w 0x1b523cbc09f0db1 0x17642e34799813e 0x1e6e0bc82f90b3a 0x18023bcc7790f25))))) (q (q (q (q (w 0x1de23cec5a10c2a 0x8723bcc1e509ce 0x55c10c479f89ee 0x1e8e07c80b08f43) (w 0xdba3c1c0990f05 0x3e432f47a5876a 0x1ea60c8818a8f4f 0x62a3d5c6150b41)) (q (w 0x1e3c30d42918522 0xab23d6c2ab0f1f 0x45c36247af8f02 0x42c37947b18d9a) (w 0x4a40b847b3821a 0x181430147b5824e 0x1ee627f85bb0f6f 0xf343c547bb8556))) (q (q (w 0x4041d684048f7b 0x177e30e85de8f7f 0x187626484d5043d 0xa92287c50f0739) (w 0x16740bc42a58476 0x1f061cf84088b3b 0x1f0e08083dd080d 0x1dd4101c2030c35)) (q (w 0x6230dc4730a82 0x87a333c65d0cce 0x4a4095868109fa 0x11140ee81728f8b) (w 0x1f1e0178414888b 0x185a2d1c5a30c2d 0x168c28e47c98c0a 0x1f2e02b80b08b47)))) (q (q (q (w 0x9ac3a68663041d 0x1f3e13682108f9b 0x1db6154876d0c25 0x174a3e8c0850169) (w 0x174e2d883810afe 0x9141d085a303f5 0xecc1b645a389ba 0x1f5628685428fa7)) (q (w 0x16b631086050b59 0x15b23ebc53d0422 0x1f6600285990bfa 0x104420a819b08dd) (w 0x1f7612b818a8fb7 0x1f722c9c6050b25 0x184c28e424b8496 0x7b410447dd8af2))) (q (q (w 0x1f3e27687ce8fbf 0x8423f0c4690821 0x1f9627687e383ca 0x38c06f822f0539) (w 0x15ce2ba85728fcf 0x81c14781970315 0x15d60f682210412 0x14622e8c5dd0ba1)) (q (w 0x9b43f247e98a06 0x1f5e13687d68fcb 0x14723f5c5030a39 0x1e0415447ed8c22) (w 0x16be27885ae8fdf 0x146a28ac5150315 0x15b40024497892e 0x15fc2cb456d8ade)))))) (q (q (q (q (q (w 0x165e2bf85b08adf 0x169a0aac1550315 0x1f640bc457f8afe 0x16662cc81788b4f) (w 0x16c610882630a99 0x17ca2e2c5c505f1 0x65c10345f38bea 0x104e23584128fb3)) (q (w 0x123f8c4bd0a79 0xab22b4c56b0ad2 0x17d42ca456b8b72 0x6e411982ba8b2b) (w 0x1fce14385448577 0x85a28ac4550a29 0x15123fac4f104d6 0x12e410747f78a1a))) (q (q (w 0x79410a420f842e 0x1fe614b854c842f 0x184c0fe84bd0a39 0x20a2bcc5790b42) (w 0xd940f98091017a 0x2f627687d68123 0x146a2d0c361070d 0x2e2309c45b0486)) (q (w 0x71c15647d780b6 0x1ff60a182088ff7 0x1ffe1e482710a79 0x12ae255831b0949) (w 0x12a2400c4730a71 0x80c24e480386aa 0x122c0c542038a72 0x13f41b483888917)))) (q (q (q (w 0x12a421284ac900b 0x201e01f821e884b 0x582404c6050be1 0x187410e880b8366) (w 0xdc05b480d89aa 0x874403880a901f 0x1d52405c389043e 0xd3c20447558792)) (q (w 0x101a1d8c3b11023 0x140c10148138776 0x1b4c2be86608407 0x17d42f2457d8d92) (w 0x17d61eb84068bcb 0x101a405c7c51015 0x2ca40ac34907a6 0x180a013c0b7004e))) (q (q (w 0x205e28e87c98f92 0x206627b82870435 0x14ba40dc457082d 0x6bc3d4481d88be) (w 0x1ea601c842a835f 0x10aa40fc09f06e1 0xd8440f482189e6 0x15ce2b980049047)) (q (w 0xa7a412c3d50709 0xa5414848278456 0xa5621782f68523 0x7b411081b3043d) (w 0x209e11088270367 0x180a3ecc7d90411 0xf543b146039012 0x188c2e883809013))))) (q (q (q (q (w 0x188e239849a8ba3 0x18de0e481c70c6d 0x8622dec5bf0b79 0x15d441341ad835a) (w 0x6ce0f682070366 0xbd228ac5150a89 0x178a2bac355087a 0x8343e245bf8c0a)) (q (w 0x94c124818a8bc7 0x18140d887f68c0b 0xa0c0d682c28363 0x18b40e586fa835b) (w 0x15d617185748f8b 0x151a3ffc5030ffd 0xeb41ba482784c6 0x1eb2415c09f1053))) (q (q (w 0x1f6a3d6c7ff04e2 0x1cdc20683750756 0x20b62178437086a 0x1ba23bdc1ed0ef5) (w 0x105a339c6730152 0x152a417c52d099a 0x1d4a2a4c549098a 0x4ac0fa454b8792)) (q (w 0x124e228849283eb 0x123a174c2cf05d1 0x4a40af448f88a2 0x586094816082bf) (w 0x11ba248c4510921 0x49c0a2446f889e 0x6be09381ae828b 0x1172126c0970499)))) (q (q (q (w 0x112c23e445d8892 0x4d608f813488fb 0x1e4a09bc11f026d 0x13a43ae479389b6) (w 0x14f6270853c9063 0x1de23c6c4ed0f19 0x2a43fa477989b6 0x1ffe27587fe8feb)) (q (w 0x15ea2a5c4eb0a95 0x1324406457b89da 0x186e271861a901b 0x1eb20d8c2b70361) (w 0x83440542b789d6 0x18e00980628f5b 0x8a002c5710009 0x161c03d40238aee))) (q (q (w 0x5e62cd817880f7 0xbe22b8c5c105f1 0x171c17c45778b86 0xbe62e482f88b0f) (w 0x8a261c5fb0985 0x185426140238c2a 0x1ee2ee807a8987 0x15da2b8c60d0ae1)) (q (w 0x17f42c645778c1e 0x5e62f581788b1b 0x161a002c5d90009 0x16d42c245878bb2) (w 0x166e38780188b0b 0x62181c3030031 0x1a1c00c42d185a2 0xb1e16380188b6b))))))) (q (q (q (q (q (q (w 0x62167c2cf0031 0xbf400c42d385a6 0xc26184801885fb 0x622e0c6b30031) (w 0x1c5c00c45c38dde 0x172638d80188b8f 0x622ecc7130031 0x1b7400c45dd8e06)) (q (w 0x17ee38580188bd7 0x622fec7070031 0x192c00c460d8d92 0x5e00b830c8033) (w 0xc32307c68b0619 0x4c186400d801a 0xc3634e860e8027 0x16d22cdc69d0b35))) (q (q (w 0x1a2416345b5823a 0xb4e09682d2858f 0x170a2e0c6790b81 0x1a942e345c38d0a) (w 0x172635485c88b8f 0x17722ecc6a10bb1 0x1a042f545dd8d1e 0x17ee34b85fa8bd7)) (q (w 0x18322fec6930bf9 0x18fc00c460d8cfa 0x6c615781b08033 0x18a157c4fd0f59) (w 0x206c2904063800e 0xdd41b8839f09a6 0x18563dc82ac8c1f 0x15d231fc2710f75)))) (q (q (q (w 0x8f432b45758096 0x79c2d3464b8476 0x7f409981e983d2 0x110417b465783f2) (w 0x2a4109468186aa 0x16c340468584d6 0x56427d842a8d0f 0x18942cb82128d17)) (q (w 0x2a40f282790eaa 0xd4425146b389ca 0xf6400946c988c2 0x67c29846dd879e) (w 0x1c0e13c85ae8ddf 0x79427f879d03f9 0x1c2e148879e8e0f 0x1702387c23b0c29))) (q (q (w 0x1b3a389c08f013a 0x1eea38bc6d508e6 0x1ee43a6471b839a 0x8f411f86428f5b) (w 0x18740ab82d08f73 0x202e301849e8f77 0x18140d8828b0585 0xa2e3d781fa8363)) (q (w 0x169a0d8c1b1057d 0x151a2d3c149029e 0x112c24d47af8a1a 0x47c0b4481b8892) (w 0x17a422e48338242 0x13d43d7445d8b0e 0x17a6097820a8b0f 0x20d613c83c30a81))))) (q (q (q (q (w 0x24e04980a3058d 0x1d62051c2dd05dd 0x5c2e1475985b2 0x85241bc00d0026) (w 0x4c2e4414b8296 0xdba41cc745001a 0x113428c483b810a 0x8dc283851c907b)) (q (w 0x6940d3853a846f 0x69e2a98788834b 0x20fe27c82df0705 0x1eba420c1ed040d) (w 0x153c2c34843852e 0x211e260841e908b 0x5aa41ec4491079 0x14e2424c121023e))) (q (q (w 0x1522226c44d0896 0x115c296484b88fe 0x213e010816a909b 0xe12428c3610f09) (w 0x1be441b48538776 0x17962f28606906f 0x177242ac017059d 0x1c8400b800d0026)) (q (w 0x2166170838890af 0x12dc29f485b89fa 0xa0428a453f8a82 0x14562ab81d903a6) (w 0x20fa160c1030581 0x1db43f5454186c2 0x20fe288852e8edb 0xef61e083bd0b89)))) (q (q (q (w 0x17163a280171071 0x74e0ec81d30315 0xe220ecc3bd0a71 0xb8442a43bd85ce) (w 0x4c2ec483985b2 0x84a42ac73f002e 0xb4242ec5b70b52 0x140c29c485f86d2)) (q (w 0x1be0c8806e90c3 0xc9619383250835 0x146a193c1530435 0x9402f4863847a) (w 0x101a012c07500ee 0x219e1ed88658686 0x17a434c4c30c3d 0x654015831f01a2))) (q (q (w 0x2e2015c07100ee 0x1fda068c0510136 0x156c296419589ee 0x872435c45f063f) (w 0x181415f486d853e 0x6c20d6c285035a 0x31a0d8c28709ee 0xdc3d4486f845a)) (q (w 0xaf425081a68f53 0x12863fb84850c0a 0x1d4c28187dd0c3d 0xe22438c3a1048a) (w 0x12c16848738c3a 0x14fe239853e90eb 0xe22263c4c70829 0x13a4400487786c2)))))) (q (q (q (q (q (w 0x21e61b0836c9003 0x84243dc355080d 0x199243ec1210246 0xe0205fc649017e) (w 0xb1a1c0c3c90af6 0xe641b6457b80fa 0x125c29d487f8726 0x1ffc1e485d0892f)) (q (w 0x13c416582c90152 0x15ee04e857a8ba3 0x220607580f1017d 0x82a441c38d0e01) (w 0xb6c21348858286 0x2212244c4f30912 0x8c616380c70462 0x2216279847f0a85))) (q (q (w 0x79411e85810fd9 0x1b1a3f6c2cd0596 0xd841b84887903e 0xe34380857b1113) (w 0x404061488b8e0a 0xb241c0488d821a 0xdba1c0c0a90596 0x223403e888f8102)) (q (w 0x1f42bd80b280fb 0x152203ec87f1116 0x5c117848307b2 0xb1a062c0c3018a) (w 0xd24448c017001a 0x3121a4c70d0632 0x15543e183ab075e 0x5ec02f40c58e1a)))) (q (q (q (w 0x5c03287e700ea 0x21bc11840098012 0x1d4c0dc83bb0012 0x18bc2de8765054e) (w 0x1b1c30c86110cca 0x147407380e901e2 0x140c11f876d0fda 0xebc38a864909b2)) (q (w 0xe7c38683ad0756 0x31438c826d09ce 0x21fc445807d0692 0x2e2004c6db0dda) (w 0x134c20b80c58052 0x31c0bf837108de 0x8c643f82c7111a 0x8c4040c08106e1))) (q (q (w 0x1f41d683ab075e 0x262bd80091116 0x30a03ec0ff0165 0x9c118c10b01fe) (w 0x242bd8081058e 0x180427f400990fe 0xd2628184c30103 0x1442bdc19b0289)) (q (w 0x103434084150822 0x10dc21a87110e12 0x2d2308c6b1085e 0x13e43c2476d80b6) (w 0x1fb61f585488f0b 0x14ba437c3b50a65 0x21fe235850d04a6 0x14342c084ed0e31))))) (q (q (q (q (w 0x222e16682cb0a02 0xcce1c383330711 0x1f2a449c1170165 0x154057489581fa) (w 0x217415440fd81fa 0x225e281878c90bb 0x2a42d784f10ba5 0xf54332870104d6)) (q (w 0xeec16582c907ba 0x140c43488969133 0xeec44c871909da 0x13740f282cd0596) (w 0x209e280882690d3 0x226e19d839f0805 0x100244ec3ab06e9 0x38a44fc33b0776))) (q (q (w 0x81a450c00f111a 0x207c1ba84d50a52 0xf9c00948a3813e 0x229e1b087d2914b) (w 0xe6e288839b018d 0xd843d2c0990f49 0xe5c45280c29153 0x3c17088a7070a)) (q (w 0x7f2452c3610f4a 0x8c405b48ab848a 0xb840258385072e 0x7944434231801e) (w 0x140c44b861f0986 0xeec27a84d90e32 0x22941c283890e2a 0xb34165870d05c2)))) (q (q (q (w 0x8c4376836109ce 0x8c644186db0012 0x31c12e83990ed5 0x14c4296822d033e) (w 0x221e15083ad0736 0x1c1426d882b0d8d 0xb8c17948a58462 0x10bc2188709115b)) (q (w 0x27c363823b0e0e 0x229402580b1010a 0x9b41c086650202 0x15442ad87190e22) (w 0x139c004800f110e 0x8c438286490db6 0xe5c08384048703 0x14c411680c70182))) (q (q (w 0xeb41c086ed0abe 0x3c1cd82310e0a 0x56c41040c18012 0x2c21c0c2e3081a) (w 0x2408680990096 0x30611887050182 0x22a41cb83d70185 0x45c202439b801e)) (q (w 0xe6c3c548218abe 0x1c1400480c10e02 0xd542b140c18462 0x199408084050806) (w 0x1c5415085370ba2 0x2fa1cdc393072e 0xaac156826b047e 0x1c443178881039a)))))))) (q (q (q (q (q (q (q (w 0x1014201855506ae 0x1a1205fc393072e 0x1994324874d0cc6 0xdc2155c101021a) (w 0x1eac2e8c1fd010a 0x8f415580bf0b72 0x1c643b586c703ca 0x1c5426c84e70736)) (q (w 0x1ef438083930732 0x1b1c04f80b0817f 0xbca1ccc04b10d2 0x8bc21788a1007a) (w 0x30c06387b90e0e 0x21404f80990d8e 0xe6402584d909ce 0x12c058800f111a))) (q (q (w 0x2fc0078715111a 0x2411887050182 0x7940fe40bf8db6 0x12c08b80b68183) (w 0xe661a782ee8187 0x1c1405f80c30dd9 0xdd2004c0090462 0x1ef400940bf813e)) (q (w 0x4c44840c38716 0xe6e22f883e8463 0x13fa118c70d0461 0x144168462f8bfe) (w 0xe4049837106ca 0xd54344868105da 0x14434040938882 0xb841cc80c28cc7)))) (q (q (q (w 0xd0c05140c38096 0x2fc1d283ab0462 0x68423743998096 0xb440a18031082e) (w 0xeb440f84d306ca 0x1e2e05f83ab013e 0x1e2a2f2c5e509fd 0x24e04983990d12)) (q (w 0x2343c5c36506e1 0x24c02882c70f7b 0xf6c20140938732 0x20fe13682a68733) (w 0x21a61e785130739 0x220619783310a91 0x1d6c0fd812f0c1d 0x21430586010afe))) (q (q (w 0x136c0f2870709fe 0x1c541d78649048a 0xbb2443c4e7075a 0x10c4384888d85b6) (w 0xe941188887085e 0x1a1c35848878756 0xbb416d8709086a 0x10bc1d583a50462)) (q (w 0xb3416583489123 0x19943d686ec8693 0xf6420387c3022e 0x22441a487190aaa) (w 0x192412288870e22 0xebc1d587150462 0x79427383ad074a 0xd0c118434989b6))))) (q (q (q (q (w 0xd261a48319074a 0x184416c805b05e9 0xaac3d68701085e 0x192437686650476) (w 0x139c08681170202 0x100c36384db03ca 0xaae36383490686 0xbd605485d30e05)) (q (w 0xf4c33287190e02 0xaac1dd83db07b2 0x1b1c27382cb0592 0xb2c16482f48557) (w 0x12c3b342f589ce 0xdd404e808f058e 0x1b6c04986c70692 0x156408b88108ba7))) (q (q (w 0x22641e786ed0462 0x174c33282f50e32 0x24c15586c70692 0x14ca17ac3bb0db6) (w 0x1c1c2ff82331116 0x136c0f284e709fe 0xbd443c87008ba7 0x1b6c04986c70692)) (q (w 0xdb4267852c85eb 0xd8c28746118636 0x264324450f8462 0x2142cf81fd048a) (w 0xe74280836f0b02 0x136c16682cb06c6 0x12c14a87068597 0xb443248245069e)))) (q (q (q (w 0xd94042809d0132 0xb2c118836d06ea 0xd2415582f50d12 0x24c36381e509b6) (w 0xb2e00486db09ce 0x134c2e9842f0821 0x11a41ba836d010a 0xb2c38a850f0692)) (q (w 0xd2400482ab05ea 0x2636d80930d8e 0x84a049c0fb0805 0xdb2155c1e504da) (w 0xbd61d282cb86c6 0x1e121a4c23d03f5 0x1104176439d86d2 0xaa2287c2d9068a))) (q (q (w 0x2224380458181ea 0x12c19782ee8ba7 0x23c1818665870a 0xc0a381c2d9013a) (w 0x1c0c2e947c38096 0xecc118838d0e02 0x2438286890752 0x1c1c21782f28ba7)) (q (w 0x1924122804b05c2 0x23c04c86c7058e 0x139c042809f013a 0x174c38a84d90db6) (w 0x24382838d0e02 0xe34380836106e2 0xdc22e9c0090e0a 0x174c43c46db813a)))))) (q (q (q (q (q (w 0x2600487051106 0x8c440287c305e5 0x2438686891072 0x1e1402d82ae8ba7) (w 0x7cc04780828e07 0xe1c42d8397058e 0x2427e85d306ce 0x4ec38583ec8107)) (q (w 0x87405b82af01b6 0xbfc17d870d0d12 0xda400484fd070e 0xb7c20c82c703e6) (w 0xbcc1a7831b05c2 0x20e041800905ee 0xb1c0f983690e05 0x20e00480830096))) (q (q (w 0x14406dc09d0169 0x13f42d040838106 0xd9e2698410855f 0x134c20a857b0821) (w 0x1c141a182f6872f 0x20c441457b871a 0x8ec15445d38e0a 0x2743dd83968e07)) (q (w 0xdb41ba80bf06ca 0xc0a385c0090d12 0x144056804b0f16 0xe941d582f70462) (w 0xffe344870b07fe 0x12c059808f0605 0xffc344857b00a2 0x20e2e980830e02)))) (q (q (q (w 0x2da2bdc08f0f15 0x27444e470b8096 0x1c2c17a82c70462 0x174c1ff80830af6) (w 0x216c04e82c68107 0x241b0857b06e2 0x72411d82a68463 0xa1c04c86ed0c92)) (q (w 0x86438c837104c6 0x106c0a384730c3a 0x17fc2de85df083e 0xb2426d84ff0c16) (w 0x2032163c009059a 0x27c40f80b50096 0x2434482c70d8e 0x139421787090d62))) (q (q (w 0x10ec22182310e02 0x20e04184410e22 0x1e52118c263054d 0x153c29642c78ab6) (w 0xdb2166c50d08be 0x15442e743ff875a 0x56410f45d3875a 0x192604f82088c3b)) (q (w 0x13f401b803910e5 0x4f404682088d63 0x1c0602d80b68ddb 0x512384c3d50a85) (w 0x13dc3fc41998332 0x1c5609e87de8e23 0xe141c382e710bd 0x73c0eb471989f2))))) (q (q (q (q (w 0x75e27d821a839f 0x1e6a10dc4f910a1 0x191a3c5c27504ee 0x12bc10947c384b2) (w 0x8bc06344af896a 0xd0c1a78012845f 0x65614881948fbf 0x1fe639f800d10a9)) (q (w 0x37a0f4c1e903f9 0xeac1b6422f845e 0x2ac0a58134900b 0x16742cc80050b1a) (w 0x16760c785208b1b 0x6de0db8339091d 0x1eac121859d03f5 0x48c1a442438eb6))) (q (q (w 0x8f43f78339823e 0xce21a4c67b09ba 0xa0c193433989ba 0x167602585b4864f) (w 0x27c2bd87fd016a 0x11cc20e47ef83da 0x165430384fe8ffb 0x23404d85b4901b)) (q (w 0x129e1aa84a690a3 0x16d242ac5030d4d 0x45403b485f8af6 0x5c00685b490e7) (w 0x72441948838dba 0x21443b64887886e 0x18be2d4862e9117 0x224605487670cb5)))) (q (q (q (w 0x12408088510165 0x19fc05488910cb6 0xf743df48518fde 0x4c00b85b48f7f) (w 0x208c3464891801a 0x20ac44cc691071a 0x17b42c28044913b 0x5ac419847d038e)) (q (w 0x10d420e841f05ae 0x47c00180010242 0x182c2b78177024a 0x1a32000c5ff0bbe) (w 0x1f3a001c38d0436 0x16d20bbc1230242 0xb54412447d86d2 0x177c3e7841f0d4e))) (q (q (w 0x49409181210b52 0x16b62d6853a8b0b 0x1a641f083e71121 0x49409087fc8bdb) (w 0x18f411f87cc8ffb 0x1f5c080810d0cb6 0x1a8c091812110a2 0x27c3f7867f113a)) (q (w 0x217a3e6c38d0d22 0x20b434a85750cc6 0x139c34c84ff086a 0x19fc44e86a309b2) (w 0xe34348809f0fde 0x1a522bac7cd0cee 0x41ee85551096 0x1a9c131865b0d3e))))))) (q (q (q (q (q (q (w 0x5dc43e87f5110e 0x15d430585970ade 0x139c09087cd0cee 0xe3434887ef0cfe) (w 0x1a9c28180bc8003 0x48c09083bb07aa 0x1fbc33f889d0d46 0x17fa05ec0010d1a)) (q (w 0x136427384ff0b0a 0x1fbc33f889d0d46 0x222a0bbc0010d1a 0x434686990186) (w 0x22640bb84350cee 0xc34840c38d2a 0x1a322bac0c302ef 0x15d405e8001070a))) (q (q (w 0x434680c305be 0x10c406816a8003 0x167205ec11f0242 0x27c08b80b901a2) (w 0x1a341c686910f7a 0x600086831046 0x26410082450c79 0x137408f8123010a)) (q (w 0x19ea061c0010cf6 0x2ca068c0010672 0x21406886830216 0x7ec122863d03fe) (w 0x1374091811f0403 0xce63d580010cf6 0x62c027813902e9 0x55c0a981cf0b6a)))) (q (q (q (w 0x1e7c10c81f303e2 0x4e61438699023a 0x1a420bac43709fd 0x5143318575871a) (w 0x103420a841108c6 0x433b84350d2a 0xe343488687085e 0x433d84dd09fe)) (q (w 0xbda2c2c3390c02 0x16c3ed84110636 0x10c433b8695081a 0x1a6427f8175085e) (w 0x433d84dd0a2e 0x1a7c19c86010b3b 0x44c16145858b0a 0xe3441486908f3f))) (q (q (w 0x1fbe3d580808f9b 0x1a9c1c687bf0d21 0x19ec2c286a30fca 0x854054865b0002) (w 0x22423dfc1230242 0x101430883db07a2 0x1fd634c83ad0812 0x1efc34180ff0aea)) (q (w 0x48410a80a90cb6 0x1efe2c286a30246 0x1614351855f0ae9 0x1a9c2a88574904b) (w 0x1efc41286830fca 0x19ec2c286a30242 0x1f3435147bf8002 0x1eac3c980850b0a))))) (q (q (q (q (w 0x19ec08f87bf0b56 0xcbc20447bf8002 0x14c426783fe8f9b 0xfba3f2c3ad0466) (w 0x10240d8832f0596 0x47408b8821035a 0xaa20d6c3ad0d32 0x1a6444141b184e2)) (q (w 0x1ebc19b8469079e 0x173c0cf8291032a 0x1a6408e84f70ee2 0x4043fa4291875a) (w 0x10241ab862687df 0x196c0d880e701d6 0x1a0c14886a707de 0x7ec3d585b9035a))) (q (q (w 0xe3434883ad0fca 0x1a8c1bb811f0246 0x433d84db0b0a 0x16d20d6c7bf0cfe) (w 0x1c2c148c09d011e 0x203444343ef8fae 0x433d84db086e 0x8ec0e6828a8f7f)) (q (w 0x43408a863d0c4e 0x1efc33b83ef01ce 0x157c2ad86830d3e 0x1614351811f0246) (w 0x6b4000867b09b6 0xd220d6c4e50aea 0x44c162428b8002 0xfbe02780b88693)))) (q (q (q (w 0xbca2bac6991121 0x1ea4179458580a2 0xb7c2c2839d0b6a 0x6b434684f9081a) (w 0xb8402582f2873b 0x1ff23d4c1ad0d1a 0x433d84db0bca 0x17923dfc43109c6)) (q (w 0x1796000867b09b6 0xb542c2847d0711 0x49409085e5083e 0x13d43d4843109c6) (w 0xe7434a87bf0d4e 0x11f634f81ad0d1a 0x129425683310925 0xa0c13e818b08ce))) (q (q (w 0x1812249c699023a 0x124c15e821902a6 0x1a6408e81dd0272 0x7fc02187d08273) (w 0x182c2b7857f1092 0x19dc21a815389fe 0x48c34a84e30272 0x433d84db023e)) (q (w 0x214444413988fa 0x4e61ce8138857b 0x196c07f80bd0161 0x1fbc0ff40bd84f2) (w 0x1796042876c8927 0x9e435384f50941 0x98c16180ff0cb6 0x4840ee85e50ef2)))))) (q (q (q (q (q (w 0x19ec08f8699023a 0x11f40d6868d0002 0x124a0eec1390cfe 0x19ec26d811f0246) (w 0x69a249c4e70002 0xf7c302857508ca 0x1fdc2c384850906 0x6b43468699023a)) (q (w 0x19ec26d80bc8907 0x2f621a84e70002 0x2f435384f50905 0x2140d6868d04c6) (w 0x1f8a05ec4350926 0x19dc21a80bd0c5e 0x139c1ce869503ba 0x136c09081390cfe))) (q (q (w 0x2f623e80010cf6 0x8ec09cc8a90c79 0x1a3408f812303f6 0x433d84db035a) (w 0x18f411d858083bb 0x433d83610f4a 0x17d2241c1ad0d1a 0x3a4313865b06b6)) (q (w 0x8ec15480e701e2 0x6b434680010cf6 0x16e424186910272 0x6b434681dd0f56) (w 0x4e623e80bd0d06 0x15d423283b30a59 0x1a3428683e507be 0x3d42b541dd835a)))) (q (q (q (w 0x12b431e87ab0372 0x8cc18c83b703f6 0x47c091852f0a5a 0x1194000867b09b6) (w 0xedc268821c876f 0xf5c2f684fd0d22 0x9c4136865b0cfe 0x6b434681dd0d4e)) (q (w 0x1a0c09c826308fa 0xabc33f41dd817a 0x77442286a704da 0x2f4341813904c6) (w 0x2f623e81ad0d1a 0xf942ba41398876 0x1e242a1831d07be 0x107411984710a62))) (q (q (w 0x17fc2bf85df03f6 0x47c09181210c16 0x433d84db024a 0x13d427180bd085e) (w 0x13fc28681ad0d1a 0x10bc000867b09b6 0x1efc35384e3017a 0x4e634f81390d2a)) (q (w 0x1a8c09c84410179 0x11c40dc84a4817b 0x10bc22b8539055a 0x13fc28d83f307ee) (w 0x136c27085030fd6 0x1d94000867b047a 0x1eac30085b90b3e 0x2f4068857f0c32))))) (q (q (q (q (w 0x77604c83708273 0x6b434683b786c2 0x11c40dc84aa87e7 0x107c21182ad085e) (w 0x15d416a80ef09c6 0xe2432d869507be 0xd8400185a10eb2 0x4e435384f50ee6)) (q (w 0x6b434681250242 0x177c000867b047a 0x3443d585b90b3e 0x209c28e40ef817a) (w 0x1004073839f0516 0x1a3427a83d510f6 0x19ec11e84db035a 0x3442bf86190002))) (q (q (w 0x3bc3488355017a 0x1fac1cf887881df 0x6b434680ef0d4e 0x433d823d09b6) (w 0x2f4068857f0c32 0x18f408880b281df 0x433d80bd048a 0x168c1f9863c8223)) (q (w 0x433d811f0246 0x179c2bf82008273 0x4841c482d50846 0x1a34092811f0246) (w 0x433d84db035a 0x10bc28a84aa8403 0x8042ba841f08e2 0x1d8c1c483df05aa)))) (q (q (q (w 0x47409084f50eb2 0x3bc34181250d32 0x17840d6868d06c2 0xce4001869509c6) (w 0x2f409c8855017a 0xeac1d28574824b 0xf341a885748273 0x1a3440a84050812)) (q (w 0x1a3440a8139035a 0x45c0928691035a 0x3bc34181250d22 0x49618e846e81df) (w 0x1a54271843109fd 0x136c19c86010006 0x3bc34f80010cf6 0x167434f4003817a))) (q (q (w 0x1a9a077c0bd01de 0x6b434684e11012 0x30c08886828273 0x182c2bf80d103f6) (w 0x47c091813901de 0x2f4000867b09b6 0x1a341b080030d22 0x3443514003835a)) (q (w 0x222434640bd8d06 0xad410c40c3835a 0x16d401c8157016e 0x30c04e808f0712) (w 0x6b434684fd06c2 0x16c14440d18006 0x4843bc82790cb6 0x19ec068867f023e))))))))) (q (q (q (q (q (q (q (q (w 0x1a32068c5e50002 0x1db414881ad10b6 0x167c2d487cf0cfe 0x47c26d85e503fe) (w 0x34434181210246 0x18f2077c0010cf6 0x25413180e70e06 0xda43dd821d004e)) (q (w 0x13f43b680ef09aa 0x16a42dc87cf0cfe 0x17940ff859f0f56 0x48c09080d10d06) (w 0x6b4346811f023a 0x256000867b09b6 0x2f2068c04f01b5 0x2f600185510ab2))) (q (q (w 0xe2406182e10521 0xd8404a86a709ea 0x1a5204ac1ad0d1a 0x19dc2178435073a) (w 0xff405840c3812a 0x10c0d6868d070e 0x7fc042856f1092 0xc27f860b0afe)) (q (w 0x48c26d80950cee 0x30c08f80010cf6 0x1a0c2b0869e81b7 0x19fc34a87cf0f7e) (w 0x1a9c06d84fd09f2 0x182c2cb857f017a 0x48c09080c309fe 0xc26d81ad0d1a)))) (q (q (q (w 0x1a341b080010cf6 0x165444340db835a 0x2f434f86830b4a 0x138435385550ab2) (w 0x25433b800301b6 0x54c271869502ee 0x48c26d80950cee 0x30c08f80010cf6)) (q (w 0xe2a9887e8003 0x21da04ac3190c21 0xea43b040bd89fa 0x36e27688348187) (w 0x1c1a077c4f10d09 0x112422e411189ce 0x47e26d870e823b 0x18fa090c4e70f59))) (q (q (w 0x7bc376412389c2 0x44626d81108273 0xdca0a9c4dd10e1 0xed40bbc531099e) (w 0x12b2050c0a104b2 0x210a0d6c46703b6 0x55c0b841db89ee 0x175c1e541ef8092)) (q (w 0x3e406341ff8aee 0x852100c0e301ca 0x2ca053c0a703d6 0x45c05c41eb811a) (w 0x139427386de84b3 0x82426a83708517 0x122a09ec09f027a 0x826279842d08a2))))) (q (q (q (q (w 0xe12148c7cd0809 0xe41c24339807e 0xda63b484fe8073 0xe7628483c50a71) (w 0x41e283c70f35 0xf362de82a68797 0xdca1f9c55103b5 0x432b43f789a6)) (q (w 0x108e00085a6883f 0x15ca22ec0010ad1 0x42b644658002 0x16000800488cf) (w 0x5e223ec0010b31 0x43cd41798002 0x1216000878a8907 0x16320f4c00103d1))) (q (q (w 0x12e43f840018002 0x1240ab81728917 0x124e22e858282af 0x1609a80050b1d) (w 0x4260848055016d 0x5c00680130bf9 0x16b43f141358e5a 0x5460a8847b04ee)) (q (w 0x1cea23dc4d10a59 0x552250c4e109c6 0xe43bb41558252 0x132410e40398672) (w 0x17541d1433989aa 0x8400243a38ae2 0x972002c1fb03fa 0x10aa252c17b0306)))) (q (q (q (w 0x56e27c815b05ce 0xdd2255c4fb0c39 0x115429744b9813a 0x10ec20844d1889e) (w 0x1456229844f0a13 0x10a22a5c54b0cdd 0x135440f45698872 0x15b604f80b28ad7)) (q (w 0x1c2a2b9c049016d 0x23c05945758566 0x15d42cd82b30b03 0x16062c0859a8aeb) (w 0x15d615980270ae9 0x1d722c1c14d0fc5 0x1edc27f45878a06 0x114c22784108b1b))) (q (q (w 0x166608b856c8b1f 0x1d04369824f0a5d 0x113c22a84d909b6 0x140c40b84fe8b3b) (w 0x1686220858e8b3f 0x5a42d1c12f082d 0x1cfc2198453089e 0x86437245a58d76)) (q (w 0x16940a386bb029a 0x16962d085750372 0x13fc26d856d0da5 0x16942ca860709c6) (w 0x1aec2d0873f0866 0xcec40942b98572 0x105a2d2c49d0a72 0x5a22d3c453089e)))))) (q (q (q (q (q (w 0x13dc372814d101a 0x10cc22884550a8a 0x119c0ec45ad89c6 0x53c04384bd067a) (w 0x5a40fc81fb093a 0x15bc2bf87650be6 0x13fc30585ff0c0e 0x5141d6801b026a)) (q (w 0x14b411986530da6 0x6042688255049e 0xc2c183830108aa 0x10cc386844f088e) (w 0x4bc2ce84e30d76 0xfd424e401b88e6 0x181c3b285f30a72 0x11cc27184330bfe))) (q (q (w 0x17cc2d241d98a06 0x13fc2ff86070eca 0x140c39f859d0232 0x76427f433d8e82) (w 0x6c3a0833d026a 0x4bc2d6874508e6 0x6e4271859d0b4e 0x15d418583070602)) (q (w 0x10cc0c2818103c2 0xae435d85a10e7e 0x76622d84828037 0x115422783ad0a59) (w 0xae6047859a83c3 0x96219ec14d02d9 0x163a1fac051013a 0x6e00d84338886)))) (q (q (q (w 0x11541b084fd09ad 0x163a2bac1ed08a6 0x13cc2a2459d885e 0x1d0443786528b43) (w 0x23404d859a8b4b 0x3c01e82008137 0x25c04680c68403 0x6c28a8734811b)) (q (w 0x145608a80b68037 0x1f9a2d6c08f0169 0x122c10845b5807a 0x182c2ff85970eca) (w 0x1d14279854c8423 0x114422a826304da 0x175e1b083fe8bab 0x16922f0c09d0571))) (q (q (w 0x1154119823b047a 0x16417b45a5889e 0x1d141f4854c8bcf 0x11541ea854c87d3) (w 0xdfc10745ed88a2 0x9b41f4866e841f 0x114422a826304d6 0xfa627a874486ff)) (q (w 0x7ae02481eb0b35 0xdfe1bf826d07d1 0x114422a84f50e11 0x17d63c082a687d3) (w 0x13a40a688470f9d 0x17fc2ef860b0b2e 0x19bc138853c8c23 0x13f415787870776))))) (q (q (q (q (w 0x124c022453d86c2 0x58c22081de808b 0x163c00d81850302 0x6c22186ba8037) (w 0x8fc329401b8b1e 0x163e1ee854c8927 0xf74372826b0cdd 0x98c2a2854909ee)) (q (w 0x1b4a30ec45108aa 0x83a313c4db0aea 0x182c30882110b2e 0x83e0a6826d09d2) (w 0xf542f682af0535 0x1dcc27a8189030a 0x17b601f83888537 0x81a317c5030a35))) (q (q (w 0x4bc0fc4207813e 0x18fe0b2841c8c7b 0x1c6232bc0990165 0xa9a32dc101004e) (w 0x19de27485870f1e 0x114422a84f70fe5 0x19fe01781448cf7 0x100a0f3c1e703f5)) (q (w 0xa5c2c7468386ae 0x163e27b845108aa 0x19ea342c5031001 0xda43a9467b8ab2) (w 0x1262346c4d909c2 0x1d6c22c85190622 0xc4630385f30c02 0x146631a80f10551)))) (q (q (q (w 0x782348c82b0e81 0x25c06346958ab6 0xec01b80df015e 0x6240c28161001e) (w 0x4042b6403b8616 0x17fc3b287ff0cde 0x138434884d909fe 0x7ac01d40978df2)) (q (w 0xf5c32d8767004e 0x88410f829f0202 0x7b404b872109fa 0x14dc0c481850d3a) (w 0x2bc02480688077 0x234183818501fa 0xa7418587e701c2 0x1c62046c1850312))) (q (q (w 0x1a439a80b1009a 0xb542da86110136 0x1f9c04683850d76 0xc1c0c2869d0202) (w 0x1b9444b83bb0a6e 0x17fc3b286f90076 0x1a4427084d909fe 0x1cd2026c0970e42)) (q (w 0x9b427085870a82 0x1a637c88970776 0x13e4173815f0ad1 0x11440b186110e6a) (w 0xe1416a8453030a 0x1cfc37c88970776 0x1b9404b872100d2 0x13fc2ff87650076))))))) (q (q (q (q (q (q (w 0xee34884e109b2 0x1aec05b802703d5 0x124c0d8403b8076 0x19bc01d80e7021a) (w 0x182c2de86f9009a 0x138434884d909fe 0x98c142854a8077 0xee2cc803a809b)) (q (w 0x5b409981310845 0x1a6386844702de 0x1d02046c0270b01 0x1c2c04640978d2a) (w 0x18d40e68122811b 0x39c08081150cde 0x23401d86d309b6 0x1cb437c80970e7e))) (q (q (w 0x17602e80d6811b 0x1a40a381d70e69 0xa9c131826702da 0x13fc305856f0b7a) (w 0x18d2034c4e109b6 0x10c03481c7112a 0x1e40f9808f0162 0x19bc080823d0b36)) (q (w 0x13fc2ff87650ffe 0x138401d86d309b6 0x4c420f40698d76 0x136c386844703f2) (w 0x194c023805c80f3 0x1e404280cd0162 0x60415682a704de 0x11e019839f0602)))) (q (q (q (w 0xcc02381a500f1 0x9c0598069010a 0x1fac281857f0d76 0x8f43ff866f0202) (w 0x18043ad85ff0eca 0x138427f860b0b7a 0x145c12f86d309b6 0x23401d81810312)) (q (w 0xae2023c72d0df2 0x2dc01380b30092 0x1ffc3378101008e 0x136c27f85ff0eca) (w 0x23436986f909c2 0x1c82023c72d0076 0x17fc3b280470a7a 0x1b4c26d84ff0a06))) (q (q (w 0x1be4270872d0076 0x3341d14047811a 0x14ec154832b071e 0x1b9413688970222) (w 0x146c3f58317008e 0x1d940468503047a 0x18042ff85bd0eb6 0x111c37c84ff0c16)) (q (w 0x1b4c26d84e10e1a 0x782023c72d0076 0x203c15c405d8abe 0x1a610c80270166) (w 0x17fc3b28117009a 0x136c02e874109fe 0x136270803b0da6 0x9c05986b10571))))) (q (q (q (q (w 0x45c0268721016e 0x2141cf8374809b 0x1d6c281851d0222 0x138426d84ff0c02) (w 0xec369805d0e82 0xdd2026c04d0dca 0x2361d780798132 0x1d0402682450ca6)) (q (w 0x11c01d86d300ba 0xd6c212403b8e5a 0x71c39f86350aaa 0xdc0b681610392) (w 0x6c22781850086 0x166a023c6bb028e 0x136024804f0272 0x87a02ec55103c1))) (q (q (w 0x15bc27b80b5008e 0x139426c84ff0c16 0x1be402e8741013e 0x25e04f871503da) (w 0x1cd410482eb0851 0x15c31a81c7067a 0x62434e84510302 0x1cd204dc04308a6)) (q (w 0x17a40b540af867a 0x1cd41d7814d04c2 0x132426584f306de 0x60402180470136) (w 0x182c2b7809f0312 0x1743a084d909fe 0x25c37284e50df2 0x8fc3a640478d76)))) (q (q (q (w 0x404086866f0ca6 0x27c02380b08137 0x16f404b86e50136 0x139426c84ff0c16) (w 0x1d1437c805d0e82 0x2e2023c72d0076 0x1b9404d8047009a 0x27c30585bd012e)) (q (w 0x1743a084d909fe 0x139401d87450e5a 0x11e39685990df2 0x98c14685af0cdd) (w 0x15541ad84a8809b 0x7240e3873f0c6a 0x25e00d844f08a2 0x26406a888f0191))) (q (q (w 0x3a42a6865307f6 0xab4131861d01ce 0x114422a8097054e 0x8f4337830b0312) (w 0x136c27f860b0b7a 0x3ac15440cd89ca 0x1a408482630c6a 0x1a206ac23d021a)) (q (w 0x98c30e854d07fa 0x35432980e90552 0x182c2de80cd0d76 0x1d0412f823d09fe) (w 0x13dc2c7866f00ba 0x62422884550302 0x1b4c37c84db09ca 0x10c2ea80ae80d3)))))) (q (q (q (q (q (w 0x1aec04b80b9054e 0x1b9408880850df2 0x226c24f40438da6 0x25e0c78243031a) (w 0x136c0fd870d000a 0x18043f18213006a 0x26c30385f30b2e 0x13fc305857f0b7a)) (q (w 0x2be11e84db03ca 0x2bc13282690001 0x18043868447012e 0x16f404d86070be6) (w 0x4442bf81fb0042 0x3bc33783dd047a 0x1d0427f860b0b2e 0x79427284db00ba))) (q (q (w 0xd6c30e85188043 0x8439f85550952 0x58c0468653010e 0x3bc33783dd0086) (w 0x16f42cb856f0136 0x8f427f81110c16 0x1b940f2805d0e82 0x113c22886f900d2)) (q (w 0xec3a2872d0036 0x11c36984db09ca 0x53405482148043 0x16841ee87350cde) (w 0x114422a804d0a92 0x1b940f2855909ca 0x200c39f40438cf6 0x10c2d485ff02ea)))) (q (q (q (w 0x139400d844f08a2 0x962021c55909b6 0x1eac0fe808500b6 0xb0c119804d0b56) (w 0x79402186bb058a 0x45c33d85590dca 0x11c36984db0042 0xec3a2872d0036)) (q (w 0xfa42ac829a8043 0xec3a280210e42 0x129c39f40218e5a 0x6c2278451086e) (w 0x6e010842f0e5a 0x6c010c4330d75 0x200425d841c8037 0x6ac20e403b88e6))) (q (q (w 0xe3400d40438352 0x11c2ba8720808f 0x8740f185d0809b 0x138c27f860b0afe) (w 0x98c10d83610e6a 0x11c39084fd0c4e 0x1f2a026c04d0da6 0x3d431a86530132)) (q (w 0xa9c15481c701ce 0x138c27f860b0b7a 0x6c35d821b0e6a 0x1be402387210c4e) (w 0x2742cd405d809a 0xd8405a85ad10b6 0x1c8402e806980b6 0x208c390405d808e))))) (q (q (q (q (w 0x5940fd4097808e 0x165c2bf82a70fc6 0x79427f860b0b7a 0x139c04b86d309b6) (w 0x1b94023872106fe 0x8601086f900ba 0xe242f682df02c1 0x61427e83390432)) (q (w 0x44202ec0470e42 0x1b9404b86d3057a 0x11c390826300ba 0x442057c13d0137) (w 0x134066c6e50bca 0x13605786d30136 0x1cd427c82df0859 0x165c3f18583028e))) (q (q (w 0x114427384ff0c16 0x136c023872108a6 0xac415a84d08137 0x122c0fe80850166) (w 0x182c2ff857f0eca 0x138434684ff0e82 0x1b9402e82870e8a 0x136c02680210136)) (q (w 0x8604b86d30d76 0x11c39080690199 0x8601080970da6 0x1be42d280970da5) (w 0x5142d340218042 0x25c1b88181013a 0x136023872106c2 0xe41c484f507d9)))) (q (q (q (w 0x1784089806b05c2 0x16c3b687010512 0xfc41858307030a 0x195a01cc3610036) (w 0xe4390405d8216 0x86010804d008e 0xa7410085e106e1 0xd841858189030a)) (q (w 0x11c39083bb055e 0x843a283c30cde 0x222439040398036 0xf406f404d808e) (w 0x23c2f080c700d3 0xe407f804d0132 0x1d8c3a283c30cde 0xc2c0c48361070a))) (q (q (w 0xeec02387210036 0xfca00dc59d0042 0x93c3e1402187ba 0x11e24c873c8073) (w 0x13621e835505d9 0xd02035c04b0b8d 0x72440d40978396 0xb5c0a484828137)) (q (w 0xa0c094818a815f 0x6c10e821f04fa 0x7600e884e818f 0x7e2066c1bd08f9) (w 0x33206ac1310472 0x110420c40cd8386 0x1140b540df88be 0x119c23e80cd0346)))))))) (q (q (q (q (q (q (q (w 0x8d40f340458106 0x25e04b8498819b 0x20c211804502d1 0x3be2958416808b) (w 0x1e54119863d105d 0x157437940fd88be 0xb40cc41098ab6 0x1cca09cc4170247)) (q (w 0x1544379413d8abe 0x4f437f415f8aa6 0x9040fc413d82be 0xa1c2a3415f8262) (w 0x534210416189ee 0x2ec052807a82d7 0x296266841080f7 0x51205dc4390821))) (q (q (w 0x72424f416f88d6 0x2ee20680ba8303 0x62a0c2c01b0501 0x6c03141898036) (w 0x62e00d827e80c7 0x6ba0ccc01b0fb5 0x6c30241a38036 0x6c600d824a835f)) (q (w 0x320d9c01b0365 0x6c009400d8036 0x5e00d80168027 0x74a0dec01b0db9) (w 0x6c41c41c38036 0x65600d819483a7 0x1f7a0e7c01b039d 0x6c0aa41d78036)))) (q (q (q (w 0x4de0c781368037 0x1b820aac00d0c19 0x20642f5418f9082 0x120c13981fe83c3) (w 0xd0c2e241e3890a 0x4c2fd41e7869e 0xbb20f5c00d002e 0x155c39741ff887e)) (q (w 0x4c0aa42018ab2 0x4a40f04209802e 0x54095800b0022 0x3400b85c083c3) (w 0x19c11780e28427 0x87625e81fa842b 0x7ec002818d054d 0x87610e851c800b))) (q (q (w 0x1522071c1b701c5 0x1e9c32041b78532 0xa4c14781888443 0x8d622182f2845f) (w 0x3400b80130031 0x90e0cb85348483 0x92e1f183eb0269 0x12aa11ac05b0469)) (q (w 0x4c10941f383e6 0xa0c13e81888427 0x97e23b853a84b3 0x6ca130c22f0431) (w 0x31e0f687d9018e 0x7620d9c0490b91 0x95436241d988b2 0x12342a641ed8c86))))) (q (q (q (q (w 0xbdc19682e884cb 0xde4400427385e6 0x16f42bf800484ff 0xa061a88408800b) (w 0x612141c4430701 0xcdc3d740038006 0x7e20c2c50d0a8a 0x57c20f42858466)) (q (w 0xa3e1c88208851b 0x1052149c1970289 0x5ca0b7c41102de 0x207214dc7b5039e) (w 0x1d2214ec45f014a 0x1ed214fc6c1086e 0x10dc35542af80b6 0x10dc39b42b18daa))) (q (q (w 0x6c14d42b98d72 0x1d9401d401b80b6 0x110414e42bd8bbe 0x123c3fb429d8e5e) (w 0x76e12581da858b 0x107a052c0a50a59 0x614162424b84de 0x8ae115825c858b)) (q (w 0x90e23582430825 0x38e14b80e30e21 0x2c214bc5f503f1 0xf3216bc0510f8e) (w 0x122c0fe42df84c6 0x16dc2dc87650f56 0x11ac2d14301854e 0x8be131822f052e)))) (q (q (q (w 0x29a14bc4eb0739 0x138443040a789e2 0xc2e26c87e8860f 0x1a0a04dc4370135) (w 0x13b41554317822a 0x30626d80c08557 0x188a0bac4d902e9 0x13a42c3432b8862)) (q (w 0xcf627785828673 0x184a0b5c4ef02d5 0xd7c03d435b89ba 0xd7e26e886280f7) (w 0x76a00dc43f0035 0x13b40a840218042 0x76e276821082a3 0x762108c00f0429))) (q (q (w 0x13a415e41d98892 0xee274803a842b 0x2057c2c9015d 0xc14108400189e2) (w 0xaf608088668423 0x9961f5829904c9 0xf3c0de801702a9 0x10d4394415587b2)) (q (w 0x10d435e42998d6e 0x10dc39742c98862 0xd0c1cc436f8d6e 0xdfe17182ce86f3) (w 0xe0636a84310d9d 0x20a21c7c3cf0ff1 0x10ec20a816f005e 0xbc1ba4399881a)))))) (q (q (q (q (q (w 0x143437785ce873b 0x4ac094821e879b 0x156c2a7873287af 0x97e137825e87c7) (w 0x9be206843b0829 0x10521f4c469082d 0x1a2a09fc40d027e 0x88a1f6c2d3059e)) (q (w 0xd5c17b43f383e2 0x7e40c682ac87f7 0xd941b6418d8472 0x79409880008473) (w 0x822000c20d0012 0x134c3f040098766 0x261d48008841b 0x22a1fec22d04b9))) (q (q (w 0x22e041845d0b12 0x102422b833b0301 0x92c18044138a5a 0x734314424b81aa) (w 0x18dc35e43018392 0x39c08a811f0602 0x23c04e85fc8843 0x6411d80c08847)) (q (w 0x2ac0a544258bd6 0xc3416883fe8157 0x4c0a5c00d002e 0xa4406183510853) (w 0x30e2ad83ad0812 0x28a1a8c43b05e5 0xd9c1b844338096 0xb2a1b3c45f0882)))) (q (q (q (w 0x23c2ec42cb8752 0x10f61578678886f 0x2ea223c05b0889 0x45c061444f88be) (w 0x114e267836c88a3 0x29622f84410149 0x4d424383450951 0x70c05283a90766)) (q (w 0x117c3498249035e 0x3f2052c495053a 0xdca07ec373010a 0x22120e1c4170cfe) (w 0xd343194249879e 0xa760dc81c70952 0x11561d483b30269 0x173c23482cb0269))) (q (q (w 0x108a22ec73308aa 0x220426483710866 0x1a4c001845d030a 0x1d5a001c6f30e66) (w 0x6f40a54423822e 0x11a41d68821079e 0x1e941fe41bd8ba6 0x1dc41b188690ed6)) (q (w 0xb2c3fc43fd875a 0xeb408b8409012a 0x10ce08b8290812b 0x1dac115445d875a) (w 0x434198888100e6 0x1ce1ec82910802 0xb12233c30d05a1 0xf34067822b094a))))) (q (q (q (q (w 0x92067c3ad0ee2 0x920bdc17b03aa 0x372012c075033a 0x1d612e822b045a) (w 0x376417820506e5 0x3f2052c38d0149 0xa6427f860b0afe 0xe3427284db089e)) (q (w 0x1b3207ec75f099e 0x1d7c26780fd01ba 0x12b206ec38d08be 0x6e414e83310882) (w 0x1394327811f01fb 0x940c98074833b 0x18cc335834d00ca 0x67407380f101d2))) (q (q (w 0x117c366844f0532 0x1d632786f30d6e 0x128a0cec09f06cd 0x1d20eac42f068a) (w 0xed41d98455033a 0x1d61c680a501ba 0x136c27280fd0c29 0xa6424081d481bb)) (q (w 0x62422081ac81fb 0x19ac1a6806502f6 0x39c07880e90c66 0x1a4c22f823b01ba) (w 0x88c37040dd8c9e 0x1b320bdc26304da 0x115407e80dd033a 0xe6c3ca83b50766)))) (q (q (q (w 0x1adc05286f300ea 0x22a03ac45f071a 0x794055814d014e 0x534088801d09ca) (w 0xe601c81ec803b 0x9ea045c19303bd 0x29629f88010452 0x2132053c1d10f3d)) (q (w 0x15ac10340ab8a02 0x3f6229853081bb 0x6da0c4c14d0429 0x16ca0c9c1b1091a) (w 0x2a4257417982f2 0x654131866b0dc2 0x1324246818504ca 0x6c405f881f08aa))) (q (q (w 0x136c2d486cd04ae 0x139415686150b6e 0x61628682330d26 0xa9c0fd82690001) (w 0x182c2de85970afe 0x89427f80870112 0x97426d81e50222 0x8cc39584e50d9a)) (q (w 0x1b8405f80cb0542 0x614074866b0042 0xc35b872f0392 0x11a41e6807506de) (w 0x61c687330b9e 0x654394801d0dc1 0x126c13184710b42 0x165c2b785f3054e))))))) (q (q (q (q (q (w 0x13fc30586070b7a 0x193c05086cd09b6 0x173c1e684570002 0x8cc1b7869309ca) (w 0x1ccc00181c90a1a 0xe3435b80750e5e 0x182c16f88808003 0x136c04584ff004a)) (q (w 0x8cc1b786cd094a 0x1adc39781c90542 0x19ac03283eb0326 0x193c07880e90c66) (w 0x41da83b308aa 0xc0e4818501ce 0x1adc34984e50e66 0x1d41c6872f06de))) (q (q (w 0x2004055832a8003 0x181c2f985ff0eca 0x133426781c2803b 0x8619584570a5a) (w 0x9625c814504dd 0xf2429f8263014d 0x62c08182c28117 0x72c319808b0cd6)) (q (w 0x1ca4010808b8372 0x1d9430385f3004a 0x136c27284ff0bfe 0x1a4c0d7824f0d9a) (w 0xdbc397800104a6 0x29e1c686b700ea 0x21c044814f08c9 0x474098815f02d2)))) (q (q (q (w 0xa5c24e831305f2 0x15fc2b784730656 0x17cc2ff87650c16 0x139426d84ff0c0e) (w 0x2ae20685088113 0x2ac394808b0111 0x29c22a852b0646 0x136c27f85ff0eca)) (q (w 0x93c0d7864f0d9a 0x139428b825504a6 0x1adc349872b0e0a 0x1d41c6872f06de) (w 0xf1c044408b8002 0x136c27f8517003a 0x10ec12140a789ca 0x29c394840d004a))) (q (q (w 0x72439587050d9a 0x404586f30d6e 0xe3403a836f0e5e 0x8439440a7817e) (w 0x13fc30385f3004a 0x28412d86cd09b6 0xdbc27280a70c9e 0x22c37981c90002)) (q (w 0xe3435b80750e5e 0x2240558728814f 0x1cac38285170d9a 0x1cbc37981c906de) (w 0xc8c327852b0d6e 0x22c05383b508aa 0x2ae03a838d0002 0x40e15680e70ad9))))) (q (q (q (q (w 0x1ca40a3817b1061 0x1044097843b02d2 0x132426a84d301de 0x164c27f84b1103e) (w 0x16dc2dd87650f6e 0x29c29580ab0206 0x404586f30392 0xdbc35b84e50466)) (q (w 0x603a838d0e5e 0x11c413187ed0cd5 0x47c24d82a701d2 0x17cc00181c90476) (w 0x13fc30586070b7a 0xdbc35b84e509b6 0x1e2422b80750e5e 0x14c41da864f08aa))) (q (q (w 0xe3400087330a1a 0x12c16e82f28007 0x82c20781430bfa 0x15ec04f881f09aa) (w 0x11543c480030d9a 0x4399850d0a62 0xb043354003871a 0x72c1e482630c66)) (q (w 0x84400853b0372 0x1404012872908e6 0x139429a853108d6 0x1d41c6872f0d6e) (w 0x5ba010c0030002 0x103421d82db0b0a 0x72c1a486328117 0x22c39480890372)))) (q (q (q (w 0x17cc01084550646 0x13fc2ff86070eca 0x139428b81f709b6 0xdbc35b872b0e0a) (w 0x403a838d0e5e 0x27c0bb40a78006 0x29c06e86cc8157 0x29e1c686f30002)) (q (w 0x181c3b285f30041 0x1b3426d84ff0bfe 0x29c32783b50142 0xe341b784e50de6) (w 0x27c063402180ea 0x940458454814f 0x115c235832b0e52 0x1cbc01081c90006))) (q (q (w 0x181c2f981f70d6e 0xdbc27284db09fe 0x1ca2012c075071a 0x1154191808b0112) (w 0x145c0fb80250a6a 0x41b7872b0e0a 0x1cbc01081c90006 0x22e1c686b700ea)) (q (w 0xcec394843b1119 0x31e0e481810656 0x12c4257837b0f19 0x165c3b287b709fe) (w 0x31c2fb85ef0be2 0x31e22b84e504da 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9445872499603002425431),(1,9445872499601592795223),(2,589388334651804284785403324724320158236678),(4,1139532215585505332),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,1040437629278322857),(14,7647102322349469094565871585312816),(16,9445872499601592475712),(17,126033025614159698469126149),(18,77380587575313832478433333),(19,1310853),(21,66800826099900788803485832),(28,1139514613868953628),(29,945894393560867997995703713830),(33,108203214755541699262930991),(34,402911936814960922834865905627892243546116),(35,111230030337156604477898832),(38,132506655137990),(46,1581213),(49,4422080338314117699579800034803847),(52,8191250673024489439367),(53,1134987379641188476),(55,52292129844532700460974216),(57,633902377437140872257898782892),(58,9445872508951200071767),(60,1802397),(61,129660504112334830194294803),(62,12953313428),(64,228706338373736),(65,67),(68,11602052046341595040710499919860777057182560886813),(69,77380587516736245560942621),(70,1843357),(72,100615985537171),(73,8302034753246813479069),(74,77380587588825183667363952),(75,500951473975629049350865408353381369913385),(77,1657386792460492841),(80,140754468380829),(81,114363101937799),(82,63477086919454620095694958189995212830),(83,1144049557564727458),(85,1153060607593250997),(87,17614360255194815450199064448174727207),(93,16175169767),(94,14430027959),(95,1802421),(96,1387141674270367764),(97,139104395993248),(98,90720447922309),(99,322624906423704899889586458063912625954857),(102,11363757363134139375652),(103,348491518001465399547181123781220260651157),(104,1384581),(106,11363487112520941248532),(109,14093884489946423025695),(110,1540277),(111,16980517028),(113,631424986754742959874925396127),(126,140754468700348),(132,1157564208629153856),(136,468407350286786580),(143,35667148894162008299274269),(144,35062685984358542472372253),(145,98967322140813),(146,1135039063399309484),(154,1008926177124515936),(155,1315111018065862660),(156,1062973768954347661),(158,1157564200911634496),(159,127558852354181),(162,810742502202318980),(165,9335065931073785004166),(168,4686022490505305563183),(169,314474553264218049226603929629),(170,9408852910117267865652),(171,1044935730676441223),(173,8560329705974398263431),(175,11363433064927097757716),(176,9445881521098123124919),(181,108202919607636518030991401),(183,9335097460667477983364),(186,1693422187287814185),(188,1436706559140151340),(196,1022576860013929463193736241193),(198,96725429056282854917668884),(199,8264988121267559989302),(204,1135039063063806156),(206,16980517045),(209,105015844151461),(210,14093884496544902029359),(211,1148557009039663292),(217,9371707178055021658238),(222,1148557008301572289),(231,869296994543542434),(233,8043748802220791185540),(235,123709689569415),(236,309519165997544756919495245870),(237,13909417040410885677094),(238,1720477),(240,140200685887542),(241,144295676237479092629783422816950273032236),(243,1144038015041675390),(244,419247152002633912475140212974032112369668),(245,1035947774888738918),(247,1044935730206638215),(249,127005875314835),(250,837769598330101906),(252,1387141674136010772),(255,127007553274025),(256,1157565304919687264),(257,2576175540341064627155384631164976),(260,981897982156111924),(262,139103791898829),(263,933445176853336177676560818217),(264,8191286701821508419719),(265,981897982156013608),(266,124826276857169123925016614),(267,11437512780696078565398),(268,12752183462),(269,1892567),(270,940927521757207821935511511076),(272,756693250768879644),(279,344403309889264018217554187199826322915348),(280,1441256888481579056),(282,1622185),(283,14020088509750529450013),(284,1802387),(288,981897982155915292),(292,77380661420846272550281435),(293,28135322773848620298959948205921661382290317672454),(294,106115020243101),(300,869299743725289634),(303,115457101795695841719623727),(304,824253300950188191),(311,1892516),(313,1044961571749560454),(319,115457101795693092269645895),(320,9445818456959310471328),(321,140203236073607),(322,1387212592636002324),(324,12953313416),(325,14362787959),(326,419247152002633912475140212972383449022470),(327,8228243265655498244148),(328,1153045214430617760),(329,851279296895164548),(330,13959757929),(331,1720444884026613847),(332,1035951070872674400),(333,8560158547195238596744),(335,1144046258022760553),(338,160950945412874526877777371156),(341,11437553318590417379350),(343,15570641059),(344,1080962877890568244),(347,38388006850631808615448607),(348,1080990365681262694),(349,869299192425062449),(350,140752589545631),(355,1139543211977179324),(356,131952670482535),(357,2072795),(358,140204713058524),(359,896305396087570564),(360,950348591616016516),(361,124804368744580),(363,127558516736133),(372,1035945575865442438),(378,1843419),(382,923326993851793540),(384,756683909819277361),(385,932334193106534532),(387,1720444885033402462),(388,986377388634980484),(389,1711437685778645084),(390,119860593524899),(392,933444573054567718107344601165),(395,123709958094993),(399,9335178533710866424028),(402,108203214755541699263078479),(403,9076667379610442653865),(405,13577375657532561612848),(409,135254360342735),(412,14093884498193834369086),(414,11437445230550093045801),(424,15503769736),(429,14020088513050473570349),(431,14020088513050138124341),(435,16980517012),(436,210564396515432),(439,1080987067146379360),(444,1013430876330262687),(447,1040440926202380420),(448,1080990366486569012),(450,14899929286),(453,15101255887),(455,77077876451020516003250288),(459,1044951124107657348),(460,1139537714418712744),(462,14765301893),(465,262472305979671133941301526556),(472,1153060607928934560),(475,1761437),(478,1108012516356276359),(485,2576128491667288936085707345477676),(486,1153061709319733421),(491,16510279843),(497,1157564208629399648),(500,139103389196452),(502,574474000446768720772995268740),(503,92919471177861),(505,1107989974488637606),(506,15101075589),(507,15235514516),(509,127558449504392),(510,9408979012007352598700),(511,16980386002),(521,500938184535555203279730292714988961800233),(527,419247152002633912475140212974033521770502),(528,4868335428674904129759139724697629),(529,1148541614803255489),(530,6247432815252508386790799877513236),(532,1139534415414280396),(537,1153045214430617793),(539,1080945833178857584),(542,15570591784),(546,1085473624411127944),(547,132504104542374),(550,1720444884563615838),(552,139104395993281),(553,2056412),(554,1139533865859792992),(558,1153060607928950977),(563,65894242622850078675615876),(567,1135039063399170220),(573,1153060608667254963),(577,262470492037476332793191841836),(580,1148545463832297679),(581,1720444882952634419),(583,1080995317645164718),(584,1144046262788145326),(587,520014597561169297226174272228399463759921),(592,17047535735),(594,864795044384989340),(597,127005875388585),(604,1802373),(609,126035018231867610875183154),(611,16577790116),(644,15839584482),(647,16174997711),(650,15100682376),(671,14093884491596093440062),(676,1153061708313116862),(694,1482912),(695,3547433),(696,14352044320389790793794),(697,11342708871),(699,14499618272979467206722),(700,126035128903311657187844116),(701,147),(702,8302039248048467902494),(703,3547445),(710,231455117443176),(714,3481897),(715,3547447),(719,38388006990271438369030204),(721,15839543333),(724,3383607),(728,51512757470158798613227110356648083494),(734,3547457),(735,3449191),(736,756685010740740136),(737,864771401797632064),(738,1144034165945630846),(739,1134987379439861884),(740,1143994578694602878),(745,140204713017569),(747,16980386007),(748,1080944183911415920),(749,3514721),(750,963850593599782998),(751,3383655),(753,14429905059),(755,127557308850321),(757,819735405523927094),(758,1108003719927357575),(761,3481969),(764,9408852909568585900192),(765,1035908187637710950),(766,1008886589873487968),(769,3088753),(774,810728206269186100),(775,14020264167730398003260),(778,35667591791666760671166496),(781,38387564200847578690469936),(791,14020097521899197530172),(795,1080943079768596521),(797,74771085901852),(799,7261394825205866787612267022458917),(804,12148162724),(805,1134992872366907445),(817,16175079557),(818,118211393142919),(819,711649014467035166),(825,9297978755151536250903),(827,314474553079777614144354091056),(831,810742502202318997),(832,16175079560),(834,14093884498193834369118),(835,16175079593),(838,572025879132880958),(857,4686035992508094652447),(868,9445818464106941522125),(877,1720453),(896,1384608),(901,1310855),(905,92368977051688),(907,8855473082259450224692),(909,292188912289551139880153907217),(934,11806208974138932191261),(935,123159665180736),(936,123159665098806),(937,14093884498194169839678),(938,14093884498192089145375),(939,9408852908468268966048),(941,3416445),(946,3383679),(951,74773233664030),(952,1148557008301686972),(954,13577312605488175251504),(957,140200014946463),(958,128105990062120),(959,15839543465),(961,9999646748),(962,15503909074),(968,1153054010859290784),(969,1387138925356941332),(971,139647976980532),(972,131951395471412),(974,3088693),(976,104465886945415),(977,87421711712392),(981,3416373),(984,810736450055700532),(985,88521222914112),(987,3449209),(988,810733703222796349),(989,7785350250756844961924),(990,1482899),(992,1153045213624926301),(994,8855301925678172479529),(996,3121529),(999,11437553318590417354790),(1001,16980263117),(1002,9445881522749001547998),(1003,11342708884),(1006,15385147574505182036028),(1008,139103792021709),(1013,14020097521899197399100),(1020,1080983771162443888),(1021,11806208974137992675345),(1023,14093884498192089227295),(1024,14093884496544566927454),(1026,15101214925),(1027,1107994922022486151),(1029,13909353997715502661680),(1031,11208491143),(1032,1153045214430601376),(1033,1153045213624926303),(1039,1720501),(1041,1761461),(1045,16980385973),(1051,981897982156210240),(1053,14765670421),(1054,1711436585663029340),(1055,11806488200064943972400),(1065,14430027871),(1067,981902380337037398),(1068,135254360342663),(1069,118211594346631),(1070,292173496603584993957834391574),(1072,14093884498194169970782),(1074,1153045214564835488),(1077,1139548160853287132),(1078,628947895979266973795419013278),(1081,8301971678658546483336),(1082,950348591616041092),(1084,1802455),(1092,1761428),(1097,15101075604),(1098,10671521937),(1103,1153045214429700177),(1105,17249050805),(1107,16980304077),(1108,16980304029),(1109,93091900318791571029073940),(1110,127558852083847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1682972,get4 s1682972 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1682972 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c077c09f031d 0x14bc267881e818f 0x1b340558455018e 0xc000836f0116) (w 0x1adc03a872f0042 0x943664003871a 0x193c1da80a10a6a 0x6000838d0006)) (q (w 0x1cf2001c44d0e85 0x6a405240218136 0x963b282150a7e 0x1d605f84b902dd) (w 0x22e32c83b500f1 0x47c0c681bb083d 0x21401984db0476 0x2fc1ba85d90daa))) (q (q (w 0x1cf42bd80830972 0x1060ae80408137 0x10da050c129088d 0x110c17b40a5813a) (w 0x112c02340ab80b6 0x110c17840478892 0x12fc1be841a818f 0x47622184148207)) (q (w 0x16c2bd837f05e5 0x9bc0938147827e 0x4c10687d282bb 0xb2c179832d05d2) (w 0xb420bbc05b0156 0x214142417b801a 0x60626683f70a66 0x1b3208dc2610235)))) (q (q (q (w 0x83c27f819d09b6 0xa64370810907c6 0x139439480010d6e 0x114c18f4185871a) (w 0x6160c283ad08be 0x8ec0fc808506cd 0x4bc0c083b50c9e 0x117c22080df0822)) (q (w 0x136c27f860b0afe 0x408484e50d9a 0x414c88a3071a 0x144443640df871a) (w 0xb3423d84a5098a 0x42622f82c710d6 0x114406187b30202 0x6141c6855b075a))) (q (q (w 0x60606f882b01be 0x30c080810d0211 0x614150855b075a 0x37c415818101be) (w 0x37e22e81bc8187 0x52428581c502f1 0x854400801d004a 0x20da012c5ff0eca)) (q (w 0xf34234807307fa 0x4261d685d30ee2 0x106a086c09d072d 0x11cc2ef876504fe) (w 0x84a0bcc4b30962 0x45c21983b10596 0x14fa0c0c3ad0abe 0x1d9411186c104c6))))) (q (q (q (q (w 0xfc35683bb0aa2 0x44420184090bfe 0x8ec21084ff05de 0x75c32084db0096) (w 0x132426a82d1010a 0x15ec16580790d56 0x1abc05f836d06ea 0xb2427284b90302)) (q (w 0xeb406186bd0cf2 0x20020c0c38d0d6e 0x12741e383250976 0x17fc3b285df0112) (w 0x136c27f86070be6 0x18a044c47309ca 0x11a423584990676 0xa34119853308ae))) (q (q (w 0x6e40e581bf0c66 0x1c1428b84730112 0x15fc019864f0e56 0x13fc30385f30c16) (w 0x10a031c4e509b6 0xa9c14680438982 0x4f40e4823b03fa 0x16f42bf85df00c6)) (q (w 0x136c27f860b0bfe 0x133c32780330096 0x1e42fe86cd010a 0x12e405f837506da) (w 0xe34395870509ca 0x1da031c2cb0af6 0x44c1a382ef066a 0x6e40e5863300ae)))) (q (q (q (w 0x4f406e86cd0112 0x1cac38285170de6 0xac05c40dd871a 0x18cc0328057068e) (w 0x39c07480f10cd6 0x16c2015c6cd023e 0x13fc1978331096a 0xb742d4860705de)) (q (w 0x17f42c885950096 0x105c097814302d2 0x207c0a684c909a6 0x7242b2802b01de) (w 0x148c32780dd0542 0xed422a85270a52 0xb24272857b00c6 0x30c39780010302))) (q (q (w 0x227c24e402b871a 0x11cc30385f3003a 0x157c22e8094803b 0x37c08440638df6) (w 0x1bfc21985c4812b 0x130431f801c81bb 0x15fc2ef81f903fa 0x136c27f860b0bfe)) (q (w 0x5e42f740df88e6 0x139400e832b09fe 0xc541878022803b 0x1ec1928483008a) (w 0x59c25e84bb0a16 0x2004012814f02ca 0xeec00181890076 0xa5c24c833b0802)))))) (q (q (q (q (q (w 0x15bc2ef87650be6 0x18042ff86090c0e 0x11cc04184e50c16 0xe00e81bf038a) (w 0x106c16a80ad05dd 0xeec40086210b7e 0x126419d84010812 0x12c425981790bde)) (q (w 0x37c01c800309fe 0x11a404a80dd08e6 0x3f4296823308ae 0x133c16582c909ca) (w 0xeb41ba808506da 0x21cc316400380c6 0xbbc0dc81cb007a 0x191c02581d70112))) (q (q (w 0x2fc03c85c30d8a 0x157c09e86f70972 0x145c04180630006 0xd9416582c9071a) (w 0x1952001c3ad06da 0x1fe403c82910842 0x180c20940238f32 0x7dc26d80cf09fe)) (q (w 0x822012c2a1075a 0xdd401280bf00e6 0x67c15084c90596 0x133c296846901fa) (w 0x1022012c3ad06da 0x79c3cb808b0842 0x8c0e4801d004a 0xb2c1ba82c909ca)))) (q (q (q (w 0x115c06181810006 0xdb4267852d08d2 0x122a00ec02b075a 0x26c0fe824b0546) (w 0x16f42bf87650776 0x108430585ff0806 0x13fc01981d70476 0x1e426d85d90caa)) (q (w 0x1cf43cc87490972 0xdd4042836d06ca 0x10c20f40238106 0x8ec01982a703fa) (w 0x20c25c808b0b92 0x65c33f402581aa 0xcac22b84170a66 0x177c2f98021004a))) (q (q (w 0x17fc30385bd0afe 0x7dc26d84ff0c16 0x860e480850592 0x11a41f482930a65) (w 0x75c17782dd0026 0x12e405f860d0096 0xd9426984cf0596 0x84012c3ad06da)) (q (w 0xdd416484e50046 0xd9426984cf0596 0x154400183ad06da 0x30c0c0802b003a) (w 0x11a421981ea8007 0x133c165855f0a5a 0xc39483ad06da 0x8bc111401d871a))))) (q (q (q (q (w 0x44401f866d0dc6 0x47c11d82ef01d2 0xb44328804b03ae 0x1a5c25c802500f2) (w 0x134c26a84c90596 0xdd4042836d06ca 0x7437a81c9075a 0x1ca415c86b90e6e)) (q (w 0xe3427280c30006 0x7604781b28007 0x5da010c027016e 0xe00183770886) (w 0xe3a011c0550a29 0x149c000402787b2 0x10441cc800180ea 0xc21d815d081a))) (q (q (w 0x104401280008057 0xc21d815d081a 0x13fa000c02b03ee 0x11841dc40038f92) (w 0xdd426983630822 0x724356402586e2 0xdd4086836c8057 0xee34087308073)) (q (w 0xdb2021c50306bd 0x135a022c363074e 0x58202ac12b025a 0xf4c4324063879e) (w 0xeb4148814a80e7 0x1142af870b0762 0x17cc3ba4075822e 0x2260e5807b8c0e)))) (q (q (q (w 0x1cc02283b10851 0x1482022c55f022e 0x1b5a045c51f0962 0x25630a87b90c96) (w 0x76204dc0570c55 0xfb2056c5070a0a 0x5640b881ef009e 0x168c0fc404f83e6)) (q (w 0xdd41b6808509a6 0x147428d839f08ae 0x1b404c811a8187 0x1c2c05a813b0566) (w 0xfc3d081ef02ae 0x51c05582f304e6 0x822067c05b0886 0x1b2a06ac3e507be))) (q (q (w 0x11cc2fd40dd8002 0x5f4050801b0d42 0x61c008800b002a 0x49c09586488037) (w 0x14341b080548143 0x13841b4853a81bf 0x82a077c4d90a06 0x8f411f867d0f06)) (q (w 0x3f6093812b0466 0x42634b812704dd 0x30e0fe84bd0185 0x54042809f0c1a) (w 0x1d6c30780110016 0x3f430586010afe 0x138c093842f09fe 0x435284d90212))))))) (q (q (q (q (q (q (w 0x4400580150b86 0x4b4093841481fb 0x13d406f40fd81fa 0x49c217841481bf) (w 0x20ec212410d825a 0xd7c35288a90a4a 0x4400580150a02 0x1208dc45706c2)) (q (w 0x64212823b010e 0x7942bf84db0d12 0x54008800b0bd6 0x22a402186a4800b) (w 0x9b401a814d000a 0x13d435482ab0f9e 0xd8422b811b00aa 0x1d6c305857f0b2e))) (q (q (w 0x138c08684ff0c02 0x2c2f581e509b6 0x8c2002c0150022 0x72427e82230476) (w 0x26435080050032 0x222422085c1082e 0x182c2de811d082a 0x4ac26d810d09fe)) (q (w 0x138c0968129024e 0x542e185dd0212 0x19f2002c0110016 0x17741b08005103e) (w 0x3f4008800b002a 0xf841f3830c800b 0xe141758414806b 0x91435283e9006a)))) (q (q (q (w 0x2dc00c808503fa 0x2c00a805d0166 0x3fc09681270022 0x110420a4035800a) (w 0xd2021c12d024e 0x22ac00c403583ca 0x2c00a80850132 0xcf42e040558022)) (q (w 0x21e21a843c80bb 0x36a02ac0551111 0x76c0a686790036 0x1d9400282790786) (w 0xd432e40db8bfe 0x13fc305857f01b6 0x1a4c08680df0d52 0x5400085dd008a))) (q (q (w 0x13bc00280110016 0x15fc02a403589b6 0x13bc08684ff0c16 0xd435284db03ca) (w 0x1562178086808b 0x182c00d859700b9 0x5402a84ff01de 0x13bc00280110016)) (q (w 0xd0c186401b89b6 0x101420383a50756 0x21e1d5881080bb 0x1741ec83cf061a) (w 0x15843c840df8ab2 0x1a1418685d90756 0x541dd83d107b6 0x1408b80110016))))) (q (q (q (q (w 0xc4414b81e281fb 0x1a84239868506b6 0x1d9407e805d0ac2 0x13fc30085ff0eb6) (w 0x140c00d865d02a2 0x45c06f86a90d66 0x1a3c1c6869300aa 0x136c01a86a5008a)) (q (w 0x13bc002869b0d12 0xd61e4868c8037 0x5400883d70bd5 0x49420b405d8016) (w 0x174264804306da 0x4096812702fa 0x2c2f585e30d1e 0x6c021c011002a))) (q (q (w 0x19e422182ae8037 0x286050867c80bb 0x4ac00d86490cf9 0x1c0433c401b824e) (w 0x3fc25d841d029a 0x177c3b2865d0a72 0x136c27f85ff01b6 0x11e427480050086)) (q (w 0x154050801b0782 0x1141c6868e81b7 0x36c2e481e10142 0x140058011002a) (w 0x136c27184fe808b 0xca425d853881b7 0x138c0a6816b083a 0x177c3b2805d08f2)))) (q (q (q (w 0x28402180db0bfe 0x172200dc0550036 0x1a4c08b801b01be 0x540058005008a) (w 0x9bc34b400b8022 0x20fa005c1270016 0x1364281826d092e 0x5627c85fa8023)) (q (w 0x1724218847301dd 0xe0c27c84f50bf6 0x171c00582d1059e 0x10c42c6401b8bae) (w 0x1d4c2fd862109b2 0x1832021c4df09f2 0x10c1c440459046 0x6c1dd83d50b92))) (q (q (w 0xb4416785d70b8e 0xb3c1c4401b8016 0x176005805585a2 0x11cc07788a90b8d) (w 0x13d42fd85c90862 0x3d4120805d09f2 0xc0c184801b026a 0x172200dc00b05fa)) (q (w 0x13f427a85eb04da 0x6e00d805d0143 0x208c00c823b0c19 0x13d402e40db9152) (w 0x79411e885c81bf 0x16f406d82a881fb 0x17ec2e3853f0c4a 0xeec02e84f90086)))))) (q (q (q (q (q (w 0x6e06f85c90036 0x6c00582cf0709 0x6c05083888037 0x6e00582d1059e) (w 0x10e27f84db0089 0x17fc0c487010b81 0x10c433380ff0086 0x13e42f585fb04f2)) (q (w 0xb3c1c484df09fa 0xc0c00d883705a2 0xeec00582fd0612 0x6e00582cf070a) (w 0x1242022c3ff0b8d 0x17ec2158427036a 0xb4c24a842f0862 0x540058303059e))) (q (q (w 0x14fa00ac5370862 0x10c2ff876510a6 0x2c16784f90bf6 0x17400a84e10036) (w 0x172427a8054802b 0x30a00ac00b002a 0x21404c8019048a 0x15fc3ad84dd06e2)) (q (w 0x13940ba860b0c02 0xc0c00a885705a2 0x114005830905fa 0x4d200cc00b05a2) (w 0x5442b8019071a 0x2c17e83030612 0x17041678234802b 0x183200ac00b002a)))) (q (q (q (w 0x2c1688015103e 0xf6c0808210802b 0x6e08b85f88033 0xbc2021c0eb056d) (w 0x66c18d81450052 0x1fea014c1990822 0x1d6c10e404581ee 0xd4c2e240558f56)) (q (w 0x274062405d8696 0x2dc00e80b28143 0x13fa00ec1010142 0x128417980a1885e) (w 0x17243c2804b05c2 0x222401783610af6 0x30c26d87968187 0x216c37540c39112))) (q (q (w 0x1e5c2bd87930b92 0xbc0428361025e 0x30c305857f1112 0x109c19b8382805f) (w 0xeac14040c389f2 0x8601080b2818b 0x1d22064c3930191 0x18e415681cd0d0e)) (q (w 0x7e43cb40238046 0x2d406dc12f010a 0x16c01185b90f56 0x1d2c11f838d0e66) (w 0x8e01787270002 0x1d2414f81c90c29 0x12c2e440df8d82 0x3de2bd86630d02))))) (q (q (q (q (w 0xe3439940df81be 0x136411f80df0203 0x8c27280010e96 0x402011c02f0e4e) (w 0x1e439380df875e 0x8c32c8109805e 0x644016805e8047 0x174032807700e2)) (q (w 0xb61d583a50b8a 0x48c0a2806100dd 0x2c4047809f0b92 0x1ccc02b802d073a) (w 0x3a407a86390cea 0x39c084865901e2 0x74399402d8046 0x196407480f50cea))) (q (q (w 0x7406f8079003b 0xbc3938023005a 0x1bfc08b8020803b 0xbc3938101003a) (w 0xbc08087268043 0x45c2b686d88047 0xb600e86ff0046 0x13940ba80f70e91)) (q (w 0x36c3ce80010e96 0x224c04c8659048a 0x843608023005a 0x43a5801d0dfe) (w 0xab200ec02f0e4e 0x100a010c23f01e2 0xc141dc4023875e 0xb64006402d85f6)))) (q (q (q (w 0xc64104402f83a6 0x82202bc391065e 0x10a02ec3530696 0x72c3154043838e) (w 0xcec1d2849d00ba 0x1a141dd8407080a 0x17fc3b286d50e2e 0x10d427f86070be6)) (q (w 0x1b5c26c86cf09d2 0xc1a02ec37701ba 0xddc06e86d71026 0x17fc3b284a308e2) (w 0x1b5c26c84e909fe 0x1aac21a837701ba 0x115c3e0830a80bf 0x45c02e835500be))) (q (q (w 0x10d427f86010eb6 0x136436784e90d56 0x1761bb80dd0dae 0x3bc36b405f8d0e) (w 0x1982030c37701ba 0x80c1dd83c901c2 0xafc0dc81cf045a 0x19619d867d0586)) (q (w 0x187c3ad87c10a39 0x8cc20383bb060e 0x18413182bf00ca 0x17c36a87170702) (w 0x136428186cf09d2 0x1741bb80dd0dae 0x1ec405b405d822e 0xfc4150805f80b6)))))))) (q (q (q (q (q (q (q (w 0x130c11380ae80c3 0x1044205841b083a 0xcaa032c45708b6 0x140c2748065012e) (w 0x40c2bb85cd09b2 0x17cc14b8685078e 0x181c18885df0eca 0x5d407786010bfe)) (q (w 0x1c5c1c080610d56 0x136402e85610daa 0xddc06e86d70a06 0x1b3c27486d10d8e) (w 0xf64104405d87e2 0xfca030c3910756 0xa3a032c4fd04fa 0x10641c3833308c2))) (q (q (w 0xe404e8145098e 0x1b32037c36106e2 0x1f72038c38d011a 0x8430a85b9096e) (w 0x136432187b901e2 0x25e402820880ef 0x1fc1c3839509ad 0x103427c836106e2)) (q (w 0x2be02b838480ff 0x36e2bd809d0611 0x135c248818303e9 0xe5406a842d017a) (w 0xd842f6838705ce 0x183205ec2ff09f2 0xd8403f80bd0db6 0xef4306407f881a)))) (q (q (q (w 0xc7428440bd89f2 0xd8403f820906da 0x10ec061407f881a 0x10341b0807f05ca) (w 0xd84047837080ff 0x10340ad813f0c1a 0x1ba061c07f0872 0x30c21c80bb08c6)) (q (w 0x2bc06e406f80fe 0x82203fc009065a 0x2be18c83a50686 0x2ee217840d0331) (w 0xfc418c83b70771 0x13643dc81208187 0xb8406d837081ab 0x1fc06183610cfa))) (q (q (w 0x15c1c686cb070a 0x15c05786cc80af 0xd8c03fc36d00af 0x30e02b8878815f) (w 0x36e26c84e10b3d 0x37443c850f0011 0x5402582ee8013 0x15ec02b809d005e)) (q (w 0x21e444488a70752 0x2436a80dd0cfa 0xbe02888748013 0x37e15087b1101d) (w 0xe3436580c3018d 0x31e02480df007e 0x101206fc38d0d95 0x2162070c40700ae))))) (q (q (q (q (w 0x1ec406f84f506c2 0x1b0a06fc5730542 0x6e4032861b04f2 0xcfc22181730536) (w 0x1c1b080bd0d9e 0xf0c1c686cb001e 0x37c36c80ff0cc2 0xa843d881130c56)) (q (w 0x1e02480c70ae6 0x12400384450da9 0x30c1774007818e 0x1832007c2e10096) (w 0x35432140498af6 0x2f62ac80e080cb 0x274047800f0c19 0x1b5a007c36106e2))) (q (q (w 0xeac10440c38012 0x35626c862e818f 0x31a06fc10f0805 0xb8c02040c7874a) (w 0xaec06a40418096 0x4e419040f58656 0x5600a85d881ef 0x1f12080c3b30a65)) (q (w 0xc0435e41038c6e 0xb4314804d0042 0xb6c35f8375112a 0x274181404d8196) (w 0x1441814109811e 0x88432080b10122 0xbb2048c1090cbe 0x16ec1a187b70142)))) (q (q (q (w 0x244065804d005a 0x197c16d810906ea 0x435f84d909ca 0x84a026c21b0d6a) (w 0x1ada048c3a50756 0x1c4c1ba8091071a 0x13403380408123 0x12c1a840418cbe)) (q (w 0x1ad4020809105c6 0x10615080050436 0x8640b981f10345 0x10fc027805b0956) (w 0x13e3bd80a6809b 0x1a0416b80f90049 0x6640a2809d00a2 0xe4208831d0336))) (q (q (w 0x58c206843b04de 0x1427d804f0a2e 0x56402640258542 0x3640128041009b) (w 0xae2002c2a1000a 0x110c0ae40258592 0x13e28980628083 0x152020c04102ed)) (q (w 0x1384008405589ba 0x155428982488023 0x19e006801480c7 0xc2c06a82470745) (w 0x35412f81d88123 0x139428183c7078a 0x17fc3b286010eb6 0x29e000871e8143)))))) (q (q (q (q (q (w 0x17fc05087650d09 0x136433b84ff04ce 0x1ae028806a8143 0x9ba058c38d0e61) (w 0x1aa014c40d0052 0x1ae04f80b50f7a 0x146028804b0091 0xe3406ac00f0d95)) (q (w 0x3140aa80e081f3 0x14434040c58aaa 0x1b143d880bc80a3 0x6ac15340bd8d9a) (w 0xd042de85f3093a 0x5d403b860b0c0e 0x70405585cb0d56 0x141422c80ad0ae2))) (q (q (w 0x1b1c368851d0116 0x3c36584e509b2 0x31c191800300ef 0x32c26c839f00ae) (w 0x1b5400786cb09ca 0x15e36680e10aaa 0xd5c31581cd0129 0x1394070840101ce)) (q (w 0x860e680208117 0x16f401083170c55 0x139426c84ff0c16 0x11d40a4841c812b) (w 0x133c1ec8096815b 0x156402785450a92 0xbda027c28709ee 0x2ac355405380a6)))) (q (q (q (w 0x10bc04d83fa812f 0x9c4021868d0c56 0x1433040438792 0x2436b86d90086) (w 0x23c385860c800b 0x1b143d883f50166 0x1b3400786cb000a 0x10e1cf80da800b)) (q (w 0x132002c0f90009 0x14355804d8cfa 0x15543648208800b 0x662031c47f00c6) (w 0x37401c8411063a 0x32e07c86cc8137 0x10ec244809b00c6 0x1bc206804d000a))) (q (q (w 0x13607d80e0800b 0x1343dc80430115 0x37436b84d90d96 0xda44004043801e) (w 0x1b3c27180430776 0x1b5436b850309b2 0x3c06e85630702 0xd2021c2a10a6e)) (q (w 0x1b34021866104e2 0x1b5c365838101f2 0x25a01ac00f01ba 0x138c1aa84ff086a) (w 0x1b5c26c80050d9e 0xdb2021c00f01ba 0x13643dc87eb073e 0x18e00780dd0dae))))) (q (q (q (q (w 0x3ec01188050af9 0x1ffc330835500c6 0x18042ff875b0eca 0x37436b86cb0086) (w 0x1b340028035001e 0x84315402381f2 0x15c30c81150b7a 0xf6432187b900ee)) (q (w 0xe7c06383af0646 0x1b541c0807f06da 0xfc401186d9000a 0x3c06e86d70196) (w 0x1eea011c0cb00a2 0xd9433e86ab01a2 0xf7407140358046 0x1b6407380e90cc2))) (q (q (w 0x190c3dc80a10c2a 0x138c36381c900e2 0x136436584cf0d9e 0x8c1b080dd0dae) (w 0xd400283810daa 0x19f40178680806b 0x32c011803506ca 0x1b1408b80c48047)) (q (w 0xd607c86cd0046 0xd436c844100b9 0x1b3401186c5000a 0x1d5a01ac0d501f2) (w 0xf6410480c7069e 0x17a021c55901c2 0x17202fc0f90046 0x123c02786d90886)))) (q (q (q (w 0xd401186c5064e 0x135400786cb000a 0x3e436680c706da 0x10c07a86d8809f) (w 0x115c236811704b2 0x181c07b875b0be6 0x138c33e84ff0c02 0x1d436b84d90d9e)) (q (w 0xe0436a80230d8a 0xd3c2698005006a 0x31c1b683630412 0x13a02ec0f90d9a) (w 0x31c1b6805d0992 0x1a12027c0f90d9a 0x10c20186d90776 0x1d436b80050d9e))) (q (q (w 0xd436a80230d8a 0x1b340278343060a 0x7c09b405d81f2 0x6940d4816d02d2) (w 0x8dc2b884830b16 0xc2c321831108b6 0x140c38b82970672 0x17436c839f075e)) (q (w 0x1d6c3b281170086 0x182c30085ff0ade 0xc8c02f86ab09fe 0x3c365804f060a) (w 0x136401a86d50702 0x3e436680750dae 0x1b3c27186c70da2 0x1601186c5000a))))))) (q (q (q (q (q (q (w 0x32a00fc43b0051 0xd0c065402380a2 0xa405782088053 0x37a014c0cb069e) (w 0x1843ab4035875e 0x32c2ac811901c2 0x1b0c04680648087 0x37436b80cb000a)) (q (w 0x10bc2f382b0809f 0x8c1ee8661009e 0x32c01480430d8a 0xac402c83fa809f) (w 0x14601180cb085e 0x254330810500ad 0x190c3dc805100ca 0x10c362804f006a))) (q (q (w 0x1b2c1f880050d86 0x1b5406e86d70196 0x1c6a01ac0290046 0x10e273826b01d6) (w 0x10c33083dd0125 0x16f40108643075e 0x1b0c27384ff0c16 0x1b5c26c80cb000a)) (q (w 0xa401186d501ba 0x1832010c0350c56 0xa0c02983ab0472 0x10bc15883810176) (w 0xa406580dd0046 0x1b140148422806b 0xa606580350042 0xa406383d90179)))) (q (q (q (w 0x32c1f880350042 0x7a010c00f0db2 0x8c065834f03fe 0x7a014c0c30a2e) (w 0x30c0118517000e 0xd6047807c800f 0x183404e83ef003d 0x41c28b8007006a)) (q (w 0x17fc3b287550cc2 0x1b0c26c84e709fe 0x840618023000a 0x1b1400786cb0196) (w 0xa601480ba800f 0x30c28b8023000e 0x30c28b8028800f 0x116c04840298046))) (q (q (w 0x1b2c1e58297078e 0xfc436386d1001e 0x9d428183110196 0x18043ad80ef04ee) (w 0x13fc2ff876510c2 0x1c5c36a84d90702 0x1b0c27380210046 0x30c0038035800a)) (q (w 0x1c5c1c080ee800f 0x1c13680c30046 0x10e01080050d86 0x1d543dc804d0cc1) (w 0x1d6c3b286cb0022 0x17fc00783bb0b7a 0x13fc346860b0c02 0x9b42b180430052))))) (q (q (q (q (w 0x145c26c80070542 0x1436184e70186 0x1b5401085370196 0x12e402440058046) (w 0x32c16d82e3018e 0xd436b4005800a 0x302002c0050012 0x21943fc4007848a)) (q (w 0x12c1444009804e 0x1952007c889014a 0x9e41e18153076e 0xe34391800f0ce2) (w 0x2222007c74709ce 0xe24008c2e1014a 0x8e1b084f50043 0x1c8a010c3610041))) (q (q (w 0x3c3a48023071a 0xbbc19787f8801f 0x12c17083850596 0x1c8c4538889014a) (w 0xa007c00f0002 0x1cdc3eb851d0592 0x6416d8109073e 0x45c046800b06f2)) (q (w 0x44402582948007 0xeac1ba8085014a 0xbd400187f9069e 0x19c40468655048a) (w 0x139c3a485030d66 0xe000874709b6 0x9c00483a50035 0x1c8c0018201010e)))) (q (q (q (w 0xe39781170022 0x22008c6b30e8d 0x263978201010e 0x1c8c33883ad0021) (w 0x4603982bd0522 0x1edc27f801f0049 0x29428e87d70c2e 0xebc32a8211048a)) (q (w 0x7dc1bc83db073e 0x663a3811709b6 0x19c4359838b0e45 0x157c3a385030032) (w 0x4608b84e70022 0xbbc1ba804b0149 0x443fc834f0756 0xc17a80090e92))) (q (q (w 0xe007872f022e 0xc08b87990165 0x241c6872e8013 0x1e6444440098e46) (w 0x82001c0030012 0x1b9c1c6872309fa 0x2ca001c72f0006 0xbba004c70b014a)) (q (w 0x22007c03f006e 0x1c7a001c003022e 0x1c72004c4e509c6 0x32406940118002) (w 0x6e1da864c8033 0xd3c1a181d702f5 0x8e00684668043 0x5e00b801300cd)))))) (q (q (q (q (q (w 0x5a011c0130045 0x3f2013c3a90766 0x1a4174402984d6 0xde16c8664806b) (w 0x12021c4dd0af1 0x27c0024049849a 0x13e0fb8144809b 0x12028c81f0009)) (q (w 0x7dc1cb4053817e 0x1660fb816e80af 0x48a02ec1f70525 0x7dc07b405f83ee) (w 0x16035800480c3 0xe200fc1f7003d 0x2a4014403983ee 0x27402e84168053))) (q (q (w 0x1761b6837509a6 0x91427f80430c01 0xe00186fa80c7 0x5fc128801901ad) (w 0x8ec00d87248033 0xbc05a401b847a 0x1a3c026857b06e2 0x264003864c80cb)) (q (w 0x6840184007810a 0x1bc2018c141082e 0x42405a401b8036 0x15ec01782ef05ba) (w 0x13405a40678016 0x1362bd800b005e 0x2c017836b0169 0x201c17440698af6)))) (q (q (q (w 0x185401586e680d7 0x2dc07384db0222 0x214325806b0516 0x1ba425e851a8057) (w 0x1ae26d811103fa 0x1be32282450dd1 0x18ec0a680a9042d 0x1c12286510c82)) (q (w 0x1e2bf85970012 0x3fc0a68673042d 0x1c9437e86bf0e72 0x87c035806f000e) (w 0x182c2bf8597010a 0x2427f86010eb6 0x135426480b709b6 0x115c234802b06c2))) (q (q (w 0x1a41ba806100f2 0x8c174800f009a 0x10bc220843b00ce 0x132405582f705de) (w 0xd841b184d309aa 0x1e2bd800b005e 0x2e2007c3190771 0xad400c402b8216)) (q (w 0xcb400640198ace 0x11cc2a1801c801b 0x1bd42b381030eea 0x8f401580030efa) (w 0x180430380550be6 0x2421784db09fe 0x2c4392402b825e 0x11bc20b802b009b))))) (q (q (q (q (w 0xbc26784c90062 0x3c1b5839f0676 0xd1c198800b0042 0x7c2698199065e) (w 0xc640118345065a 0xd84003857b06c6 0x120c09780cc8057 0x116423a83bf082e)) (q (w 0x12741fc845708b6 0x19a40e580ed093e 0x20c1c686b50e3e 0x18242ed860b0afe) (w 0x1d6c41e86070be6 0x136c00484ff0c02 0x1af411e80448063 0x182c2de80310006))) (q (q (w 0xe26d800909fe 0xe001838d0c61 0x13c2a180190a99 0x11cc20b801d00be) (w 0x17cc24f849d08ae 0x18cc0e581750c0e 0xc35b87290e5e 0x2401587a3009a)) (q (w 0xcbc0cc801f085e 0xd141988347065a 0xc6400780230646 0x133c264839f06d6) (w 0xcec017836109a6 0xd8c00580070042 0x130405640038af6 0x177c0af81fd083e)))) (q (q (q (w 0x91430585ff0afe 0x1cbc327872b02ea 0x6626d86b70e52 0x4cc26080ad03d1) (w 0x7e0fc81fd0262 0x7c122838d0c99 0x17fc2ef860b0afe 0x10a015c4db09fe)) (q (w 0x1952018c2450742 0xc432886410056 0x180430385f3008e 0x136c19d801909fe) (w 0x10ec019804d0012 0xb44042842f0882 0x12e41ba803900f2 0x841b080830006))) (q (q (w 0x15ec1b1800b000e 0xc6c19680228007 0x134c221877f05e6 0x15ec005802f06c6) (w 0x1f84006402b800e 0x3626982f300ae 0x9c18d805d0201 0xe61b184cf0046)) (q (w 0x72021c05d0a65 0x1bc424e855308e6 0x72c303811f0be6 0x193431884ff01e6) (w 0x4400486b50e46 0xd8426d8001014e 0x10c1da84d3082e 0x22427f4011899e))))))))) (q (q (q (q (q (w 0x1ad4391863108e6 0x136c00080a70012 0x105c00887d5003a 0x461b084d30992) (w 0x18c427f81cb1015 0x400486b50e46 0x4422b801d89b6 0xe41988347065e)) (q (w 0x3421784410876 0xcec01783610006 0xd8c00580070042 0x1ea001c02b0af6) (w 0x1ccc08184ff08e6 0xe3435b87290e5e 0x1400784d90092 0x24032833b0002))) (q (q (w 0x3c0248566800b 0x142a180650002 0xcbc179842f0876 0xd141988347065a) (w 0xc02983190046 0xbc00380210056 0x133c26a836306c2 0xe2bd800b0992)) (q (w 0x12740d384730e4d 0x7c0e582330036 0x1ad4391863108ae 0xb400080a7003a) (w 0xcec18c804706ba 0x17fc2ef860b0afe 0x2427f86070be6 0xc4392400189b6)))) (q (q (q (w 0x1cc2002c71d0c9a 0x9c002838d0032 0x417782dd000f 0x2427f86010066) (w 0x28c00b400189b6 0xdb417a83ab03ae 0x1b6c2bd80150096 0xd1c051400d8006)) (q (w 0x427f8601000e 0xcc04280830012 0x22b2000c4db0096 0xe4400740078876) (w 0xdc1c282ef004e 0x2007c04b05c2 0x5ca000c00f004a 0xfc1ae80b700da))) (q (q (w 0x2ac179802d0632 0x14400084430082 0x3c025800706e2 0x1b6c2bd8015001a) (w 0x600181dd06da 0xbdc176804b059d 0x193415286f0801b 0x193c152876e801f)) (q (w 0x6e4097800f071a 0x98c073817302e2 0x21406c80e5006a 0x1b840788028801f) (w 0x193c31986f30cd6 0x1d32008c71d0076 0x1400d86690b72 0xe343a787510c9a))))) (q (q (q (w 0x33c223800f0022 0xdc404281dd00a2 0xe4c1c8835906aa 0xd1418c80130752) (w 0x2c2bd86db001a 0xf401f800306da 0x110417982e10012 0x3e02580070002)) (q (w 0x1c7c00284350101 0x2426d838d0d6a 0xec031864e800b 0x2400780050532) (w 0x1c17983a905c2 0x2140ee804b0026 0xdb418c839f06e2 0x1104006834506aa))) (q (q (w 0x4005857b0db6 0x16001805109b6 0xbcc1dc805b00b1 0x14167830905a6) (w 0x1104006831906aa 0x7741b686db0002 0x2c2bd800300a2 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h60 h64 h75 h76 h92 h100 h106 h114
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u98 := (R u114 (R u106 (R u100 Z1752 100) 106) 114)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1682972 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1313,(R Z2482 u108 108),Z3859⟩,⟨(R u65 Z450 65),Z1583,Z2838,Z3986⟩,⟨(R u76 Z810 76),(R u101 Z1892 101),Z3105,Z4083⟩,⟨(R u85 Z1064 85),Z2196,Z3341,(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1392 u75 75) u92 92),Z2619,Z3883⟩,⟨(R u106 Z504 106),Z1606,Z2889,Z4010⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1957 u98 98),(R Z3184 u64 64),Z4128⟩,⟨(R u85 Z1112 85),Z2345,Z3564,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z139 u75 75),Z1517,(R u114 (R u100 Z2685 100) 114),Z3943⟩,⟨(R Z665 u69 69),Z1656,(R u57 Z2927 57),Z4033⟩,⟨(R u114 Z928 114),(R Z2033 u36 36),(R Z3236 u64 64),Z4159⟩,⟨Z1191,Z2390,Z3661,Z1191⟩⟩,⟨⟨Z331,Z1550,(R u114 Z2791 114),Z3964⟩,⟨(R Z773 u75 75),(R u100 Z1800 100),(R u60 (R u57 Z3000 57) 60),Z4056⟩,⟨Z985,(R u121 (R u106 Z2093 106) 121),Z3310,Z985⟩,⟨Z1231,Z2421,Z3786,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1338 u92 92) u122 122),(R Z2487 u108 108),Z3863⟩,⟨Z476,Z1587,Z2849,Z3991⟩,⟨(R u76 Z814 76),(R u101 Z1898 101),(R u57 Z3117 57),Z4089⟩,⟨(R u85 Z1073 85),(R (R Z2220 u75 75) u108 108),Z3412,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1462 21),Z2642,Z3900⟩,⟨Z531,(R (R Z1629 u28 28) u64 64),Z2909,Z4016⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1969 37),Z3200,Z4134⟩,⟨(R u21 Z1140 21),(R u106 Z2361 106),Z3572,(R u21 Z1140 21)⟩⟩,⟨⟨(R u76 Z175 76),Z1530,(R u37 (R u21 Z2710 21) 37),Z3947⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1672 1) 37),(R u121 Z2937 121),Z4037⟩,⟨Z943,Z2045,Z3261,Z4164⟩,⟨Z1200,Z2401,Z3670,Z1200⟩⟩,⟨⟨(R Z349 u69 69),Z1558,(R u114 Z2796 114),Z3971⟩,⟨Z780,Z1817,(R u57 Z3010 57),Z4063⟩,⟨(R Z1011 u28 28),(R u121 Z2106 121),Z3317,(R Z1011 u28 28)⟩,⟨(R u57 Z1245 57),Z2427,Z3816,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1363 u28 28),(R (R u114 (R Z2588 u98 98) 114) u122 122),Z3873⟩,⟨(R u106 Z492 106),Z1592,Z2856,Z3999⟩,⟨Z819,(R u37 Z1907 37),(R u121 Z3138 121),Z4095⟩,⟨(R u85 Z1103 85),(R u101 Z2304 101),Z3508,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z87 u98 98),(R u85 Z1490 85),(R u60 Z2652 60),Z3908⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),Z1635,(R u57 Z2915 57),Z4020⟩,⟨Z894,(R u101 Z1987 101),(R Z3207 u122 122),Z4139⟩,⟨(R u85 Z1159 85),Z2369,Z3579,(R u85 Z1159 85)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1540,(R u101 (R u85 Z2742 85) 101),Z3954⟩,⟨Z715,(R u101 (R u65 Z1703 65) 101),(R u121 Z2941 121),Z4044⟩,⟨Z954,Z2051,Z3293,Z954⟩,⟨Z1216,Z2412,Z3722,Z1216⟩⟩,⟨⟨Z401,Z1563,Z2806,Z3977⟩,⟨Z791,(R u100 (R Z1867 u98 98) 100),(R u57 Z3015 57),Z4069⟩,⟨(R Z1039 u92 92),(R (R (R u106 (R Z2167 u98 98) 106) u108 108) u122 122),Z3325,(R Z1039 u92 92)⟩,⟨(R u121 Z1274 121),Z2435,Z3828,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1388 u75 75) u92 92),(R (R u114 (R Z2593 u98 98) 114) u122 122),Z3879⟩,⟨(R u106 (R u76 Z498 76) 106),Z1599,(R Z2880 u64 64),Z4006⟩,⟨Z823,(R u101 Z1933 101),(R Z3179 u64 64),Z4101⟩,⟨(R u85 Z1108 85),(R u101 Z2320 101),Z3521,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1511,(R u114 Z2674 114),Z3917⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z1652,(R u57 Z2922 57),Z4027⟩,⟨Z921,(R u101 Z2000 101),(R Z3232 u64 64),Z4152⟩,⟨Z1182,Z2379,Z3615,Z1182⟩⟩,⟨⟨(R u100 Z186 100),Z1545,Z2767,Z3960⟩,⟨Z724,(R u100 Z1796 100),(R u60 (R u57 Z2947 57) 60),Z4049⟩,⟨Z971,(R u100 Z2056 100),Z3300,Z971⟩,⟨Z1223,Z2416,Z3756,Z1223⟩⟩,⟨⟨Z406,Z1572,Z2823,Z3982⟩,⟨(R u76 Z804 76),(R u37 (R Z1888 u5 5) 37),(R u121 Z3039 121),Z4074⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u44 Z2175 44),Z3331,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1309 u28 28),(R Z2459 u64 64),Z3833,(R Z1309 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z1314 u28 28),(R Z2483 u108 108),Z3860⟩,⟨(R Z455 u75 75),Z1584,Z2840,Z3987⟩,⟨Z811,(R u101 Z1894 101),(R u57 Z3106 57),Z4084⟩,⟨(R u85 Z1066 85),(R Z2217 u108 108),Z3351,(R u85 Z1066 85)⟩⟩,⟨⟨Z61,(R Z1393 u75 75),Z2620,Z3885⟩,⟨(R u106 Z505 106),Z1614,Z2906,Z4013⟩,⟨(R u21 (R u1 Z847 1) 21),Z1958,Z3187,Z4129⟩,⟨(R u21 Z1130 21),(R Z2351 u42 42),Z3566,(R u21 Z1130 21)⟩⟩,⟨⟨Z141,Z1518,(R u114 (R u100 Z2689 100) 114),Z3944⟩,⟨(R Z666 u69 69),(R Z1657 u92 92),(R u57 Z2929 57),Z4034⟩,⟨(R u114 Z929 114),(R u100 Z2042 100),Z3258,Z4160⟩,⟨Z1194,Z2392,Z3663,Z1194⟩⟩,⟨⟨Z333,Z1553,(R u114 Z2792 114),Z3966⟩,⟨(R Z775 u75 75),(R u100 Z1801 100),(R u60 (R u57 Z3001 57) 60),Z4058⟩,⟨Z989,(R u121 (R u106 Z2096 106) 121),(R Z3312 u124 124),Z989⟩,⟨Z1235,Z2424,Z3787,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1339 u122 122),Z2488,Z3864⟩,⟨(R (R Z481 u12 12) u42 42),Z1588,Z2850,Z3992⟩,⟨(R u76 Z815 76),(R u101 Z1901 101),(R u57 Z3118 57),Z4090⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2221 u75 75) u108 108),Z3488,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1475 85),Z2644,Z3901⟩,⟨Z532,(R (R Z1631 u28 28) u64 64),Z2910,Z4017⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1972 37),Z3204,Z4135⟩,⟨(R u21 Z1144 21),(R u106 Z2366 106),Z3574,(R u21 Z1144 21)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1533,(R u37 (R u21 Z2716 21) 37),Z3948⟩,⟨Z671,(R u37 (R u1 Z1677 1) 37),(R u121 Z2938 121),Z4040⟩,⟨Z944,Z2046,Z3262,Z4167⟩,⟨Z1201,Z2406,Z3689,Z1201⟩⟩,⟨⟨(R Z350 u69 69),Z1559,(R u114 Z2797 114),Z3972⟩,⟨Z785,(R u100 Z1854 100),(R u57 Z3011 57),Z4064⟩,⟨(R Z1013 u28 28),(R u106 Z2150 106),Z3318,(R Z1013 u28 28)⟩,⟨(R u57 Z1251 57),Z2428,Z3823,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1364 u28 28),(R (R u114 Z2589 114) u122 122),Z3874⟩,⟨(R u106 Z495 106),Z1596,Z2858,Z4000⟩,⟨(R u76 Z820 76),(R u37 Z1908 37),(R u121 Z3143 121),Z4096⟩,⟨(R u85 Z1104 85),(R u101 Z2311 101),Z3510,(R u85 Z1104 85)⟩⟩,⟨⟨Z88,Z1500,Z2654,Z3909⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),Z1640,(R u57 Z2916 57),Z4021⟩,⟨Z897,(R u101 Z1995 101),(R Z3209 u122 122),Z4140⟩,⟨(R u85 Z1166 85),(R u106 Z2372 106),Z3610,(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1541,(R u101 (R u85 Z2745 85) 101),Z3956⟩,⟨Z718,(R u101 (R u65 Z1704 65) 101),(R u121 Z2942 121),Z4045⟩,⟨Z967,Z2052,Z3294,Z967⟩,⟨Z1217,Z2413,Z3724,Z1217⟩⟩,⟨⟨Z402,Z1565,Z2811,Z3979⟩,⟨Z792,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R u121 Z3036 121),Z4070⟩,⟨(R Z1040 u92 92),(R (R u106 (R Z2168 u98 98) 106) u122 122),Z3327,(R Z1040 u92 92)⟩,⟨(R u121 Z1277 121),(R u44 Z2436 44),Z3829,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨Z35,(R Z1389 u92 92),Z2615,Z3880⟩,⟨(R u76 Z499 76),Z1600,(R Z2881 u64 64),Z4007⟩,⟨Z827,(R u101 Z1934 101),(R Z3180 u64 64),Z4102⟩,⟨(R u85 Z1109 85),(R u101 Z2322 101),Z3522,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1512,(R u114 (R u100 Z2676 100) 114),Z3940⟩,⟨Z619,(R Z1653 u92 92),(R u57 Z2923 57),Z4029⟩,⟨(R u114 Z922 114),Z2011,(R Z3233 u64 64),Z4153⟩,⟨Z1187,Z2382,Z3616,Z1187⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1546,Z2768,Z3961⟩,⟨Z760,(R u100 Z1797 100),(R u60 (R u57 Z2950 57) 60),Z4051⟩,⟨Z972,Z2057,Z3304,Z972⟩,⟨Z1224,Z2417,Z3762,Z1224⟩⟩,⟨⟨Z429,Z1574,Z2824,Z3983⟩,⟨Z807,(R u101 Z1889 101),(R u121 Z3040 121),Z4075⟩,⟨(R u85 Z1060 85),(R u44 Z2177 44),Z3333,(R u85 Z1060 85)⟩,⟨(R Z1310 u28 28),Z2464,Z3835,(R Z1310 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1331,(R Z2484 u108 108),Z3861⟩,⟨Z459,Z1585,Z2841,Z3988⟩,⟨Z812,(R u101 Z1895 101),(R u57 Z3111 57),Z4085⟩,⟨(R u85 Z1068 85),(R (R Z2218 u75 75) u108 108),Z3359,(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z62 65),Z1447,Z2627,Z3886⟩,⟨Z525,(R Z1627 u28 28),Z2907,Z4014⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1959 37),Z3192,Z4131⟩,⟨(R u21 Z1131 21),(R u106 Z2356 106),Z3568,(R u21 Z1131 21)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1519,(R u100 Z2692 100),Z3945⟩,⟨(R Z668 u69 69),(R Z1658 u92 92),(R u121 Z2935 121),Z4035⟩,⟨Z930,(R u100 Z2043 100),Z3259,Z4161⟩,⟨Z1195,Z2394,Z3665,Z1195⟩⟩,⟨⟨Z335,Z1554,Z2793,Z3967⟩,⟨(R Z776 u75 75),Z1808,(R u60 (R u57 Z3002 57) 60),Z4060⟩,⟨Z990,(R u121 (R u106 Z2100 106) 121),(R Z3315 u124 124),Z990⟩,⟨(R u57 Z1239 57),Z2425,Z3789,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1341,(R u121 (R u114 Z2516 114) 121),Z3866⟩,⟨(R u76 Z488 76),Z1589,Z2852,Z3997⟩,⟨(R u76 Z816 76),(R u101 (R Z1904 u69 69) 101),(R u121 Z3132 121),Z4092⟩,⟨(R u21 Z1077 21),(R u60 (R u44 Z2229 44) 60),Z3491,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1481 85),Z2646,Z3903⟩,⟨(R u76 Z602 76),(R (R Z1632 u28 28) u64 64),Z2911,Z4018⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1985 101),(R Z3205 u122 122),Z4136⟩,⟨(R u85 Z1156 85),(R u106 Z2367 106),Z3575,(R u85 Z1156 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1538,(R u37 (R u21 Z2720 21) 37),Z3951⟩,⟨Z684,(R u37 (R u1 Z1678 1) 37),(R u121 Z2939 121),Z4041⟩,⟨Z945,Z2047,Z3263,Z945⟩,⟨Z1202,Z2409,Z3690,Z1202⟩⟩,⟨⟨Z399,Z1560,(R u114 Z2798 114),Z3974⟩,⟨Z786,(R (R u100 (R Z1865 u98 98) 100) u108 108),(R u57 Z3012 57),Z4065⟩,⟨(R Z1014 u28 28),(R (R (R u106 (R Z2164 u98 98) 106) u108 108) u122 122),Z3321,(R Z1014 u28 28)⟩,⟨(R u121 Z1265 121),Z2432,Z3825,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1365 u28 28),(R (R u114 (R Z2591 u98 98) 114) u122 122),Z3875⟩,⟨(R u76 Z496 76),Z1597,Z2859,Z4003⟩,⟨(R u76 Z821 76),(R u37 Z1909 37),(R u121 Z3144 121),Z4099⟩,⟨(R u85 Z1105 85),(R u101 Z2316 101),Z3512,(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1507,(R u60 Z2656 60),Z3913⟩,⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),Z1642,(R u57 Z2918 57),Z4024⟩,⟨(R Z906 u50 50),(R u101 Z1997 101),(R Z3210 u122 122),Z4149⟩,⟨(R u85 Z1168 85),(R u106 Z2374 106),Z3613,(R u85 Z1168 85)⟩⟩,⟨⟨(R u76 Z184 76),Z1542,(R u101 (R u85 Z2746 85) 101),Z3957⟩,⟨Z720,Z1765,(R u121 Z2944 121),Z4046⟩,⟨Z969,(R u100 Z2054 100),Z3298,Z969⟩,⟨Z1218,Z2414,Z3742,Z1218⟩⟩,⟨⟨Z403,Z1566,Z2813,Z3980⟩,⟨Z793,(R (R u100 Z1869 100) u108 108),(R u121 Z3037 121),Z4072⟩,⟨(R Z1041 u92 92),(R (R (R u106 (R Z2169 u98 98) 106) u108 108) u122 122),Z3328,(R Z1041 u92 92)⟩,⟨Z1282,(R u44 Z2440 44),Z3830,Z1282⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1390 u75 75) u92 92),Z2616,Z3881⟩,⟨(R u106 (R u76 Z500 76) 106),Z1601,(R Z2884 u64 64),Z4008⟩,⟨Z830,(R u101 Z1939 101),(R Z3181 u64 64),Z4124⟩,⟨(R u85 Z1110 85),Z2325,Z3524,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1513,(R u100 Z2679 100),Z3941⟩,⟨Z645,(R Z1654 u92 92),(R u57 Z2925 57),Z4030⟩,⟨(R u114 Z924 114),Z2025,(R Z3234 u64 64),Z4154⟩,⟨Z1188,Z2385,Z3619,Z1188⟩⟩,⟨⟨(R Z296 u69 69),Z1547,(R Z2778 u50 50),Z3962⟩,⟨(R Z771 u75 75),(R u100 Z1798 100),(R u57 Z2953 57),Z4052⟩,⟨Z982,Z2061,Z3305,Z982⟩,⟨Z1226,Z2418,Z3763,Z1226⟩⟩,⟨⟨(R u65 Z437 65),Z1580,Z2830,Z3984⟩,⟨(R u76 Z808 76),(R u101 Z1890 101),(R u121 Z3041 121),Z4077⟩,⟨(R u85 Z1061 85),Z2181,Z3337,(R u85 Z1061 85)⟩,⟨(R Z1311 u28 28),Z2471,Z3854,(R Z1311 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1337 u92 92) u122 122),(R Z2486 u108 108),Z3862⟩,⟨Z465,Z1586,Z2842,Z3990⟩,⟨Z813,(R u101 Z1896 101),(R u57 Z3112 57),Z4086⟩,⟨(R u85 Z1069 85),(R (R Z2219 u75 75) u108 108),Z3408,(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1458 21),Z2641,Z3898⟩,⟨Z528,(R (R Z1628 u28 28) u64 64),Z2908,Z4015⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1961 37),Z3198,Z4132⟩,⟨(R u21 Z1133 21),Z2358,Z3570,(R u21 Z1133 21)⟩⟩,⟨⟨(R u76 Z172 76),Z1520,Z2700,Z3946⟩,⟨(R Z669 u69 69),Z1659,(R u121 Z2936 121),Z4036⟩,⟨Z936,(R u100 Z2044 100),Z3260,Z4163⟩,⟨Z1199,Z2399,Z3668,Z1199⟩⟩,⟨⟨Z344,Z1557,Z2794,Z3968⟩,⟨Z777,Z1811,(R u60 (R u57 Z3003 57) 60),Z4061⟩,⟨Z995,(R u121 Z2102 121),(R Z3316 u124 124),Z995⟩,⟨(R u57 Z1242 57),Z2426,Z3792,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1362 u28 28),(R u114 Z2580 114),Z3868⟩,⟨(R u106 (R u76 Z489 76) 106),Z1591,Z2855,Z3998⟩,⟨Z818,(R u37 Z1906 37),(R u121 Z3137 121),Z4094⟩,⟨(R u21 Z1083 21),(R u37 Z2278 37),Z3495,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1487 85),Z2647,Z3904⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),Z1634,(R u57 Z2914 57),Z4019⟩,⟨Z883,(R u101 Z1986 101),(R Z3206 u122 122),Z4137⟩,⟨(R u85 Z1157 85),(R u106 Z2368 106),Z3578,(R u85 Z1157 85)⟩⟩,⟨⟨(R u76 Z181 76),Z1539,(R u101 (R u85 Z2736 85) 101),Z3952⟩,⟨Z709,(R u101 (R u65 Z1698 65) 101),(R u121 Z2940 121),Z4043⟩,⟨Z946,(R u100 Z2048 100),Z3292,Z946⟩,⟨Z1213,Z2411,Z3719,Z1213⟩⟩,⟨⟨Z400,Z1562,Z2803,Z3976⟩,⟨Z787,(R (R u100 (R Z1866 u98 98) 100) u108 108),(R u57 Z3014 57),Z4066⟩,⟨(R Z1015 u28 28),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3322,(R Z1015 u28 28)⟩,⟨(R u121 Z1271 121),Z2434,Z3826,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1366 u28 28),(R (R u114 (R Z2592 u98 98) 114) u122 122),Z3876⟩,⟨(R u76 Z497 76),Z1598,Z2863,Z4004⟩,⟨(R u76 Z822 76),(R u37 Z1913 37),Z3158,Z4100⟩,⟨(R u85 Z1107 85),(R u101 Z2317 101),Z3515,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1510,(R u60 Z2665 60),Z3914⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),Z1647,(R u57 Z2919 57),Z4025⟩,⟨(R Z908 u50 50),(R u101 Z1998 101),Z3211,Z4150⟩,⟨(R u85 Z1171 85),Z2375,Z3614,(R u85 Z1171 85)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1544,Z2753,Z3959⟩,⟨Z723,Z1782,(R (R u121 Z2945 121) u122 122),Z4048⟩,⟨Z970,(R u100 Z2055 100),Z3299,Z970⟩,⟨Z1219,Z2415,Z3752,Z1219⟩⟩,⟨⟨Z404,Z1571,Z2815,Z3981⟩,⟨Z797,(R (R u100 (R Z1870 u98 98) 100) u108 108),(R u121 Z3038 121),Z4073⟩,⟨(R u21 Z1049 21),Z2170,Z3330,(R u21 Z1049 21)⟩,⟨Z1288,(R u44 Z2448 44),Z3832,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1391 u75 75) u92 92),Z2618,Z3882⟩,⟨(R u106 (R u76 Z501 76) 106),Z1603,(R Z2885 u64 64),Z4009⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1940 101),(R Z3182 u64 64),Z4126⟩,⟨(R u85 Z1111 85),Z2329,Z3563,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1516,(R u100 Z2683 100),Z3942⟩,⟨Z648,(R Z1655 u92 92),(R u57 Z2926 57),Z4032⟩,⟨(R u114 Z925 114),Z2031,(R Z3235 u64 64),Z4155⟩,⟨Z1189,Z2386,Z3620,Z1189⟩⟩,⟨⟨(R Z298 u69 69),Z1548,(R u114 Z2790 114),Z3963⟩,⟨(R Z772 u75 75),(R u100 Z1799 100),Z2999,Z4055⟩,⟨Z983,(R u57 Z2080 57),Z3306,Z983⟩,⟨Z1230,Z2420,Z3784,Z1230⟩⟩,⟨⟨(R u65 Z440 65),Z1582,Z2837,Z3985⟩,⟨(R u76 Z809 76),(R u101 Z1891 101),(R (R u60 (R Z3074 u28 28) 60) u64 64),Z4078⟩,⟨(R u85 Z1062 85),Z2188,Z3339,(R u85 Z1062 85)⟩,⟨(R Z1312 u28 28),Z2476,Z3858,(R Z1312 u28 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
