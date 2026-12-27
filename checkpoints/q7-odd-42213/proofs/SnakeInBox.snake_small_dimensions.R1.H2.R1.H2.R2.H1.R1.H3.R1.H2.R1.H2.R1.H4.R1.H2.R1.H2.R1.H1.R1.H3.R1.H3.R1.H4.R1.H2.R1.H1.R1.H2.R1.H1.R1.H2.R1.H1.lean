import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2742937 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 35737416605737) (lf 8265145767599913156766) (lf 3539303)) (node (lf 7674638256168252850312) (lf 8254906427) (lf 132506789388457) (lf 13087522846)) (node (lf 981871590655615122) (lf 40136939708425) (lf 137454121795762) (lf 1925184)) (node (lf 810742502202318980) (lf 12617996332616565440534) (lf 3490073) (lf 810742502202318980))) (node (node (lf 13221798021) (lf 3557187603) (lf 130307766132901) (lf 3416479)) (node (lf 29139004497941) (lf 139100906021045) (lf 1941613) (lf 15033172003)) (node (lf 87421577519247) (lf 1679437) (lf 8255135803) (lf 16107724912)) (node (lf 100616656707719) (lf 1843353) (lf 3260715) (lf 100616656707719))) (node (node (lf 22541666164743) (lf 846777897163571364) (lf 131407143297191) (lf 98966247473176)) (node (lf 47830433718291) (lf 1597507) (lf 132507192058063) (lf 131952670539816)) (node (lf 53328528777241) (lf 16040730831) (lf 2048238) (lf 14362173526)) (node (lf 8560118009301034107016) (lf 15101305051) (lf 3375425) (lf 8560118009301034107016))) (node (node (lf 112710479126669) (lf 101167352135830) (lf 62129454227529) (lf 98966515908636)) (node (lf 100615985488007) (lf 15369609413) (lf 1085497268139327664) (lf 109963377180726)) (node (lf 811043) (lf 123709085556881) (lf 3227907) (lf 136354743648356)) (node (lf 15906349229) (lf 1826911) (lf 3359063) (lf 15906349229)))) (node (node (node (lf 1204359) (lf 91882494582086001678942224) (lf 1859683) (lf 3342703)) (node (lf 10134659219) (lf 16845856923) (lf 136904835670185) (lf 126454441230366)) (node (lf 1286173) (lf 12101424440460528091144) (lf 8389566565) (lf 13422362691)) (node (lf 30239724216359) (lf 103367511432038389123694614) (lf 3490079) (lf 30239724216359))) (node (node (lf 4764803079) (lf 12148170899) (lf 1044961022799544484) (lf 85771570872336)) (node (lf 10537312403) (lf 139100905971869) (lf 132507057823917) (lf 16107044899)) (node (lf 999887088878010510) (lf 15906513101) (lf 2056411) (lf 16913031292)) (node (lf 1035923583082487942) (lf 16711950537) (lf 3309873) (lf 1035923583082487942))) (node (node (lf 40133852274697) (lf 846777897163456660) (lf 1071984270166769830) (lf 13087473688)) (node (lf 47830433718279) (lf 811075) (lf 132507191861423) (lf 12080119860)) (node (lf 53330676293657) (lf 8781650092566125265038) (lf 8389599345) (lf 138552827412566)) (node (lf 1925293) (lf 14832853149) (lf 3293509) (lf 1925293))) (node (node (lf 9961593105863934074886) (lf 101717107974313) (lf 57731139051561) (lf 13087506460)) (node (lf 1253401) (lf 1630279) (lf 974931) (lf 126456051843126)) (node (lf 29139809902597) (lf 1728595) (lf 3326211) (lf 136354877866086)) (node (lf 7449485359) (lf 52232909938719) (lf 3539287) (lf 7449485359)))) (node (node (node (lf 1409359877) (lf 132503030849681) (lf 1876069) (lf 3252619)) (node (lf 14161207443) (lf 68723570860085) (lf 893035) (lf 138549069316126)) (node (lf 6936696433977169445004) (lf 12175328519692063703106) (lf 8121147479) (lf 15033172035)) (node (lf 56627600613383) (lf 1761481) (lf 3309863) (lf 56627600613383))) (node (node (lf 11208302727) (lf 1482805) (lf 61029808365607) (lf 13087408144)) (node (lf 12147957909) (lf 1135011022429847708) (lf 139104127590605) (lf 11274813480)) (node (lf 35736342749213) (lf 15906480269) (lf 139105067180253) (lf 126457259802696)) (node (lf 10920940888539839889416) (lf 6376087635) (lf 3506485) (lf 10920940888539839889416))) (node (node (lf 92918464454789) (lf 11437260579116744491030) (lf 66527500755045) (lf 125354526933016)) (node (lf 47832447049751) (lf 1859779) (lf 8855513644349823500462) (lf 123157382692916)) (node (lf 88521357598865) (lf 62128917192777) (lf 8389533761) (lf 15772418144)) (node (lf 3288703013) (lf 139103322218701) (lf 3490121) (lf 3288703013))) (node (node (lf 113811198713999) (lf 136901614297241) (lf 66527500509225) (lf 125354795368476)) (node (lf 1261025489527668744) (lf 56630687883271) (lf 679987) (lf 548928)) (node (lf 55528894275589) (lf 1761491) (lf 3547567) (lf 16644923512)) (node (lf 11879702695) (lf 15101321423) (lf 3391845) (lf 11879702695)))) (node (node (node (lf 11074084997) (lf 1080961229026328744) (lf 107598678076773038304034852) (lf 3506553)) (node (lf 1220629) (lf 68723839311901) (lf 1941739) (lf 524323)) (node (lf 1302559) (lf 1695939) (lf 7986667575) (lf 15435874371)) (node (lf 88859811084653856798556166) (lf 16711868617) (lf 3506473) (lf 88859811084653856798556166))) (node (node (lf 13355901063) (lf 11363716796102272647188) (lf 108203214782563847118798886) (lf 85772107743256)) (node (lf 12147925125) (lf 11732417495893935505438) (lf 9298226494919463764140) (lf 117659019165736)) (node (lf 35736342749201) (lf 7449747535) (lf 139104999932092) (lf 138551887888456)) (node (lf 128105521160357) (lf 14967070875) (lf 3473719) (lf 128105521160357))) (node (node (lf 1155085) (lf 11437512784544503480342) (lf 62129454243913) (lf 136349643374616)) (node (lf 100615582834823) (lf 11953832472922519257092) (lf 1085498367919587536) (lf 138550545711156)) (node (lf 725166411895472272) (lf 132506252353743) (lf 8120967233) (lf 126459138850916)) (node (lf 15906250925) (lf 14832738461) (lf 3244363) (lf 15906250925))) (node (node (lf 114910844559501) (lf 833265998702641304) (lf 132506789404841) (lf 138548935098396)) (node (lf 102815008792731) (lf 7896134315035445444742) (lf 2056371) (lf 15033172032)) (node (lf 125906229469349) (lf 1810629) (lf 3277077) (lf 138555109113976)) (node (lf 16040452239) (lf 14967070879) (lf 3359079) (lf 16040452239))))) (node (node (node (node (lf 1106053) (lf 62125695672361) (lf 1843297) (lf 3211631)) (node (lf 7674638256168252833928) (lf 12685107379) (lf 136904835899561) (lf 109961766567966)) (node (lf 981886983952629915) (lf 57729259986953) (lf 8389599349) (lf 16107044928)) (node (lf 1026915284316102788) (lf 12618104422856248672278) (lf 3522841) (lf 1026915284316102788))) (node (node (lf 7231862348606289805445) (lf 3691405331) (lf 130307497435301) (lf 3383707)) (node (lf 29138736029701) (lf 139100906021021) (lf 68726792429645) (lf 15301640227)) (node (lf 122606218076311) (lf 5436448837) (lf 2072827) (lf 16643981379)) (node (lf 127005875314855) (lf 2040009) (lf 3309867) (lf 127005875314855))) (node (node (lf 40133852209159) (lf 846777897163571348) (lf 1071984270166999238) (lf 100065759117336)) (node (lf 30238650343447) (lf 565315) (lf 132507192058031) (lf 136350717116456)) (node (lf 53330676293661) (lf 14966972615) (lf 2048222) (lf 15772336214)) (node (lf 10994736881380318609442) (lf 139103322218715) (lf 3547567) (lf 10994736881380318609442))) (node (node (lf 112711552868493) (lf 828762948696850582) (lf 62129454227497) (lf 100066027552796)) (node (lf 118209782210711) (lf 13758931077) (lf 974965) (lf 117659958689846)) (node (lf 1351717) (lf 132505178579089) (lf 3252619) (lf 138553766936676)) (node (lf 1433647) (lf 53332690034775) (lf 3408215) (lf 1433647)))) (node (node (node (lf 1597575) (lf 91882494649641645491191824) (lf 6913040483) (lf 3482023)) (node (lf 10403094675) (lf 1126003273486450842) (lf 8855486620552901755048) (lf 10604077086)) (node (lf 33537051025429) (lf 12101532526851584983048) (lf 8389566517) (lf 13423370312)) (node (lf 56628003282983) (lf 14430036119) (lf 3522847) (lf 56628003282983))) (node (node (lf 2617434119) (lf 12550856883) (lf 1062975421309026468) (lf 86871082516496)) (node (lf 12147925139) (lf 139100905906333) (lf 139104396091597) (lf 16643981347)) (node (lf 999886538786652302) (lf 15906480325) (lf 2056379) (lf 117661166649416)) (node (lf 1384489) (lf 16711950489) (lf 3375413) (lf 1384489))) (node (node (lf 40134926082057) (lf 1499191) (lf 1071983720075411622) (lf 109961363914776)) (node (lf 47832447000599) (lf 1614019) (lf 16040911055) (lf 12080144436)) (node (lf 53330676293649) (lf 1712209) (lf 8389599329) (lf 125359358771296)) (node (lf 1532079) (lf 15101305037) (lf 3342661) (lf 1532079))) (node (node (lf 87420906365063) (lf 101717107974297) (lf 66528037642313) (lf 109961632350236)) (node (lf 1261025489527685140) (lf 47834058006599) (lf 974899) (lf 131953610063926)) (node (lf 55528894308389) (lf 6107619411) (lf 3350935) (lf 138553901154406)) (node (lf 4228243495) (lf 52232641437727) (lf 3318163) (lf 4228243495)))) (node (node (node (lf 4630585349) (lf 132503030833321) (lf 107598678076773038304280644) (lf 3375481)) (node (lf 12013756563) (lf 35738221977645) (lf 909419) (lf 11274616867)) (node (lf 8117288054694580748428) (lf 1695949) (lf 8121147447) (lf 15033983072)) (node (lf 56628540203047) (lf 2040023) (lf 3375401) (lf 56628540203047))) (node (node (lf 10134610055) (lf 11363464594523139899412) (lf 65428391780391) (lf 123154966773776)) (node (lf 99516339626117) (lf 35738356244535) (lf 139104127590573) (lf 11274838056)) (node (lf 18144022437905) (lf 8707854109071898083468) (lf 139104127525053) (lf 13422649416)) (node (lf 10920940892388331929608) (lf 14967087323) (lf 3522869) (lf 10920940892388331929608))) (node (node (lf 110510650499205) (lf 11437512784544503578662) (lf 57731273498697) (lf 126454038577176)) (node (lf 47832446984199) (lf 1613893) (lf 1974385) (lf 125356405981236)) (node (lf 123705863954577) (lf 53331750363153) (lf 8389402689) (lf 131956428636256)) (node (lf 4094042157) (lf 123709890863261) (lf 3539273) (lf 4094042157))) (node (node (lf 927837190414786694) (lf 136901614280873) (lf 132506789404901) (lf 126454307012636)) (node (lf 1269787) (lf 127008023109831) (lf 111830139851395718072385586) (lf 1597504)) (node (lf 88255274378863047984037892) (lf 1794259) (lf 3383707) (lf 16912449643)) (node (lf 16040468655) (lf 123710025097375) (lf 3457381) (lf 16040468655)))) (node (node (node (lf 11074117765) (lf 1466419) (lf 130307766132963) (lf 3539321)) (node (lf 15944596496403) (lf 68723570810925) (lf 1958123) (lf 1597475)) (node (lf 86441664369572614550798358) (lf 1925327) (lf 2039929) (lf 15436636262)) (node (lf 88859811120685952352403462) (lf 16711868569) (lf 3522857) (lf 88859811120685952352403462))) (node (node (lf 13356032135) (lf 11363716799950764670996) (lf 108203214755541699262988326) (lf 86871619387416)) (node (lf 6641530511650192507012) (lf 4362592305) (lf 1957999) (lf 123156577386536)) (node (lf 53330676293663) (lf 7449731143) (lf 1139548160517701820) (lf 123159664394326)) (node (lf 8560081976655523119240) (lf 16846119067) (lf 3506487) (lf 8560081976655523119240))) (node (node (lf 86321394720901) (lf 101717107957911) (lf 66527500755017) (lf 138548666662936)) (node (lf 118209782161559) (lf 11953940561512599404548) (lf 1085498367919587504) (lf 12214337590)) (node (lf 303139) (lf 123709085573265) (lf 7584096321) (lf 15301697636)) (node (lf 12684992677) (lf 16980353181) (lf 3293515) (lf 12684992677))) (node (node (lf 6493974569610265067656) (lf 1116994424494424216) (lf 136904835915977) (lf 100066161770526)) (node (lf 120407194837147) (lf 8486430125394151096454) (lf 1859795) (lf 15301640256)) (node (lf 99517413499013) (lf 120960373522580) (lf 3375385) (lf 99517413499013)) (node (lf 1450033) (lf 14967038159) (lf 3408231) (lf 1450033))))) (node (node (node (node (lf 1204357) (lf 35737416572945) (lf 15101321437) (lf 3244399)) (node (lf 1543675923) (lf 12685107355) (lf 136905372803273) (lf 117658348077086)) (node (lf 981886983818403986) (lf 57729796874249) (lf 8121131109) (lf 16643981376)) (node (lf 1026919682631049348) (lf 12618104419007622332438) (lf 3391773) (lf 1026919682631049348))) (node (node (lf 1105927) (lf 12282405043) (lf 1062977070778040516) (lf 3244417)) (node (lf 10182836931262867980292) (lf 103915996946589) (lf 139104396091621) (lf 15435874339)) (node (lf 999887088878043286) (lf 7315497029) (lf 16980599003) (lf 16644595832)) (node (lf 127005875364007) (lf 1646745) (lf 3178801) (lf 127005875364007))) (node (node (lf 22541666164741) (lf 828761849185206420) (lf 1071984270166999206) (lf 10201071640)) (node (lf 47830836387863) (lf 581699) (lf 16175194319) (lf 138549740404776)) (node (lf 35736342700049) (lf 16040845519) (lf 1949918) (lf 131955757547606)) (node (lf 1433773) (lf 123709890977949) (lf 3178821) (lf 1433773))) (node (node (lf 112710479093893) (lf 101167352037526) (lf 66527500738633) (lf 10469507100)) (node (lf 118209782145159) (lf 15369543813) (lf 958547) (lf 123157516910646)) (node (lf 29140078370853) (lf 132506252353737) (lf 3260675) (lf 15435915366)) (node (lf 3288719399) (lf 53332690001999) (lf 3473751) (lf 3288719399)))) (node (node (node (lf 1597587) (lf 97318524493969) (lf 15504023779) (lf 3391859)) (node (lf 12013707411) (lf 1548349) (lf 9150634525732254580904) (lf 131951999451166)) (node (lf 85837127663781805736230924) (lf 12101532530700077023240) (lf 7852564533) (lf 14362001475)) (node (lf 30239321546759) (lf 999917328870719638) (lf 3309861) (lf 30239321546759))) (node (node (lf 4764917767) (lf 12282388627) (lf 1062977070777794724) (lf 9664200720)) (node (lf 99516339658901) (lf 851282596235411612) (lf 139104396091565) (lf 16912449571)) (node (lf 1318945) (lf 13758931085) (lf 16846119099) (lf 123158724870216)) (node (lf 22542605918217) (lf 1117015867253129368) (lf 3391797) (lf 22542605918217))) (node (node (lf 92918464454791) (lf 34638307680295) (lf 1908841) (lf 117657945423896)) (node (lf 47832446984211) (lf 1630403) (lf 16040911023) (lf 13087703092)) (node (lf 88521357631633) (lf 53331750412361) (lf 8389599297) (lf 126458870415456)) (node (lf 128655344124076) (lf 16980386013) (lf 3375433) (lf 128655344124076))) (node (node (lf 96217938927759) (lf 136901614297269) (lf 66528037642281) (lf 117658213859356)) (node (lf 1261021641035644936) (lf 56630687899719) (lf 811091) (lf 136351656640566)) (node (lf 55528088969221) (lf 5839151123) (lf 3482023) (lf 16108052592)) (node (lf 7449468967) (lf 15101321435) (lf 3514795) (lf 7449468967)))) (node (node (node (lf 2483200005) (lf 132503030833297) (lf 107598678076773038304280612) (lf 3408249)) (node (lf 14161240211) (lf 35738221977629) (lf 876643) (lf 12080021539)) (node (lf 8117414157133615939732) (lf 1679555) (lf 7986798679) (lf 15301640259)) (node (lf 56628540137479) (lf 1761433) (lf 3408169) (lf 56628540137479))) (node (node (lf 11208351879) (lf 11363716799950764785700) (lf 61029808136231) (lf 136349106503696)) (node (lf 10537312389) (lf 35738356211759) (lf 8855504637150434525356) (lf 13087604776)) (node (lf 35736342749209) (lf 5436465223) (lf 139105000063196) (lf 131954818023496)) (node (lf 10920940892388331913224) (lf 16846135515) (lf 3359031) (lf 10920940892388331913224))) (node (node (lf 92919001391241) (lf 11437512784544503578646) (lf 57731273498665) (lf 15771828248)) (node (lf 100615582834835) (lf 55530505183301) (lf 7584210993) (lf 131953475846196)) (node (lf 123705863938193) (lf 62127843385361) (lf 8121098337) (lf 136354475212896)) (node (lf 7315267629) (lf 139103322218653) (lf 3162443) (lf 7315267629))) (node (node (lf 927837191354310790) (lf 136901614280857) (lf 136904835916005) (lf 131951865233436)) (node (lf 32437673631771) (lf 127008023044231) (lf 2056419) (lf 13422362688)) (node (lf 125905692598437) (lf 1728659) (lf 3211535) (lf 136355548954736)) (node (lf 11745419407) (lf 15101321375) (lf 3506533) (lf 11745419407)))) (node (node (node (lf 13221601413) (lf 3691421747) (lf 130307497681093) (lf 3187075)) (node (lf 29138736029715) (lf 68723570810909) (lf 1925347) (lf 13422362659)) (node (lf 86441664369572614550765582) (lf 1794243) (lf 1693419988264583272) (lf 1925187)) (node (lf 100617059377319) (lf 1843401) (lf 3162411) (lf 100617059377319))) (node (node (lf 7305658333200028598407) (lf 103916265447589) (lf 108203214782563297027211302) (lf 10200834072)) (node (lf 1237015) (lf 4362477601) (lf 13503521126143666798638) (lf 125355600674856)) (node (lf 18143888220177) (lf 14027448519) (lf 139104060407996) (lf 125358687682646)) (node (lf 8560118005452542083208) (lf 9224371956933029675162) (lf 3522871) (lf 8560118005452542083208))) (node (node (lf 112709673787525) (lf 101717107859607) (lf 57731273269289) (lf 86871887822876)) (node (lf 100615985488019) (lf 13758963909) (lf 1085498367919390896) (lf 12214362166)) (node (lf 319523) (lf 132505178595473) (lf 1729450434685173856) (lf 15772450916)) (node (lf 11611185293) (lf 139103053652125) (lf 3342667) (lf 11611185293))) (node (node (lf 7674566190327676371080) (lf 1531963) (lf 136904835915945) (lf 10603724830)) (node (lf 102815008776339) (lf 8486466154191170060422) (lf 1859763) (lf 15435874368)) (node (lf 125906229502117) (lf 1761367) (lf 3408153) (lf 125906229502117)) (node (lf 35737416622121) (lf 14967038111) (lf 3457383) (lf 35737416622121))))) (node (node (node (node (lf 1597573) (lf 62126769446953) (lf 1013431976714698912) (lf 3285391)) (node (lf 1812111379) (lf 12550824091) (lf 136905372803241) (lf 123155906297886)) (node (lf 981886983952621714) (lf 12101532530700077023300) (lf 8121131061) (lf 16912449600)) (node (lf 1368103) (lf 12618104422856248573974) (lf 3359007) (lf 1368103))) (node (node (lf 2617319431) (lf 12550840499) (lf 1062977070778040484) (lf 83572547584016)) (node (lf 99516339626131) (lf 139100905971885) (lf 132507057823949) (lf 1925155)) (node (lf 999887088878043278) (lf 14027432133) (lf 16980598971) (lf 16912449603)) (node (lf 127005875298439) (lf 2039961) (lf 3211569) (lf 127005875298439))) (node (node (lf 40133852209157) (lf 846776247694688404) (lf 1044962122311188646) (lf 10201096216)) (node (lf 30238247673863) (lf 680003) (lf 16175194287) (lf 100067638165556)) (node (lf 53328528744465) (lf 16040714383) (lf 16779165918) (lf 136353804124246)) (node (lf 1532077) (lf 16980353243) (lf 3227973) (lf 1532077))) (node (node (lf 112711552966797) (lf 100617260679318) (lf 66527500738601) (lf 10469531676)) (node (lf 7895918115861830975622) (lf 8412634141899923931268) (lf 958515) (lf 125356540198966)) (node (lf 55528357437477) (lf 132506252353681) (lf 3293443) (lf 131956831289446)) (node (lf 4228259887) (lf 53332690001951) (lf 3490135) (lf 4228259887)))) (node (node (node (lf 106662426886276) (lf 132503030849705) (lf 1053968771944571074) (lf 3539315)) (node (lf 10403111059) (lf 35738222026805) (lf 9150666052579047833768) (lf 136350046027806)) (node (lf 121508719730843) (lf 14027399365) (lf 8121147495) (lf 14362894422)) (node (lf 56628540153895) (lf 1843415) (lf 3227943) (lf 56628540153895))) (node (node (lf 10134560903) (lf 837769598330101906) (lf 1892455) (lf 9664225296)) (node (lf 10537345173) (lf 1135011022429913260) (lf 132507057627309) (lf 100066832859176)) (node (lf 18144022470681) (lf 15906611405) (lf 2072701) (lf 125357748158536)) (node (lf 10920940892388331929636) (lf 1794139) (lf 3473717) (lf 10920940892388331929636))) (node (node (lf 84122371432581) (lf 34638307581975) (lf 62129454243941) (lf 123155503644696)) (node (lf 47830836371463) (lf 1728707) (lf 16040714415) (lf 117659824472116)) (node (lf 123705863954589) (lf 53331750395977) (lf 8389533793) (lf 15033262176)) (node (lf 1417261) (lf 15101304989) (lf 3457353) (lf 1417261))) (node (node (lf 113810124972175) (lf 136901614297257) (lf 62129453998121) (lf 123155772080156)) (node (lf 1261025489527685128) (lf 47833655336967) (lf 811059) (lf 138550679928886)) (node (lf 55528894341157) (lf 6107586579) (lf 3514795) (lf 16643981419)) (node (lf 7449600047) (lf 15101321431) (lf 3375461) (lf 7449600047)))) (node (node (node (lf 4630683653) (lf 132503030800529) (lf 107598678058756990325784612) (lf 3473785)) (node (lf 7748434236364146507923) (lf 68723839311925) (lf 1007723) (lf 12214255651)) (node (lf 8117414157133615890572) (lf 1794253) (lf 7986798647) (lf 15302418532)) (node (lf 88858040197222780681601030) (lf 16711950551) (lf 3457321) (lf 88858040197222780681601030))) (node (node (lf 11208417415) (lf 11363716799950764785684) (lf 108203214782563847118798918) (lf 138548129792016)) (node (lf 12147990677) (lf 35738356211743) (lf 9298240007368015970476) (lf 109962437656616)) (node (lf 53328528793625) (lf 6376005711) (lf 139105000063164) (lf 136352864600136)) (node (lf 101716705222821) (lf 14832853147) (lf 3408183) (lf 101716705222821))) (node (node (lf 7379454317793297612932) (lf 11437512780695877238806) (lf 66528037642343) (lf 131951596797976)) (node (lf 100615985504407) (lf 55530236715013) (lf 132507192107241) (lf 136351522422836)) (node (lf 123705863905425) (lf 101553901350691461298487312) (lf 8121098305) (lf 138553498501216)) (node (lf 11879686285) (lf 16980353229) (lf 3195211) (lf 11879686285))) (node (node (lf 1187857) (lf 136901614182553) (lf 136905372803303) (lf 136349911810076)) (node (lf 87421711769747) (lf 8486466157489772093634) (lf 2056403) (lf 14362001472)) (node (lf 99517145063557) (lf 14698569875) (lf 3244303) (lf 138554572243056)) (node (lf 16040452263) (lf 14967070935) (lf 3539301) (lf 16040452263)))) (node (node (node (lf 11074183301) (lf 3959857203) (lf 130307766132933) (lf 3219847)) (node (lf 15944596496389) (lf 103916399665309) (lf 2056427) (lf 14362001443)) (node (lf 122606352326807) (lf 1053962173398220994) (lf 16712007864) (lf 16107044931)) (node (lf 127005338443943) (lf 2040033) (lf 3244331) (lf 127005338443943))) (node (node (lf 1122313) (lf 103915996881045) (lf 128108608413863) (lf 92369177608216)) (node (lf 30238247673875) (lf 11806208975238779502624) (lf 16175194343) (lf 126455112319016)) (node (lf 35736342732825) (lf 14966989007) (lf 16779165918) (lf 126458199326806)) (node (lf 8560118009301034123400) (lf 68725718605853) (lf 3277119) (lf 8560118009301034123400))) (node (node (lf 95118293082253) (lf 101167352135846) (lf 66528037642341) (lf 10469269532)) (node (lf 118209782145171) (lf 15369576645) (lf 1085498367650955440) (lf 13087719478)) (node (lf 417827) (lf 132506252353741) (lf 3195139) (lf 131956697071716)) (node (lf 15906218149) (lf 9298167940976811278492) (lf 3178833) (lf 15906218149))) (node (node (lf 7674638256168252850316) (lf 4228358203) (lf 136905372803301) (lf 10603749406)) (node (lf 837756402579759250) (lf 1646665) (lf 1728691) (lf 876608)) (node (lf 125906229436549) (lf 12618104422856248672326) (lf 3473689) (lf 125906229436549)) (node (lf 62125695688745) (lf 14966972575) (lf 3506535) (lf 62125695688745))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9223bdc2ed06fd 0x1df6059817b054a 0x9223bfc22504c1 0x4423c0c0b302ee) (w 0x17c23c1c1db03ba 0x13a41c045f18c42 0x15cc2f08381870e 0x13a607783878af6)) (q (w 0xf9c1c0478587ce 0x178631185e08f0f 0x95a3c4c3810b9a 0x17f42dd843b09de) (w 0x17942f3856d0ade 0xbb422e818f0702 0x188c2da456d8a32 0x9543c5c57b0adf))) (q (q (w 0x41a3c6c21d01d6 0x1e3e0898117050a 0x1e4627584f10705 0x1e4e068821d04a9) (w 0x4423cac5230a69 0xe123cbc0f7014e 0x28411b479981a2 0x1e6e27884e5052a)) (q (w 0x10da3c3c0c50f0d 0xe8c37a479d8816 0x1cda3d0c7050f3f 0x192a3d1c3a7074a) (w 0x1e8e3d186590746 0x14e22c2c6210b09 0x12943ca47a58a46 0x15d430f85d68f4f)))) (q (q (q (w 0xe9439645758622 0x182c2f243a58742 0x15bc2d547a98bfa 0x1eb625f85408f57) (w 0x148c29b47af8a46 0x198605886608f63 0x94a3d9c4ab0f29 0x139c11947b58b6a)) (q (w 0x129429e42338476 0x7060bc81c08477 0xc442d185eb0bb5 0x8a412145db8386) (w 0x2ac00747b78156 0x16b431086148f73 0x1ef60d082648f77 0x14e23dfc4ef082d))) (q (q (w 0x2bc33047c18552 0x198631085ac815f 0x16c2392c725001d 0x148c3e047c38bda) (w 0x9cc28f47c587b6 0x1f26250853c8f8f 0x17bc3e5c6230bf1 0x168e2d181c28f9b)) (q (w 0x13623e7c3d50f81 0x155c32b47d18656 0x1a06340800e8fa7 0x190a3dcc0b90f71) (w 0x1b1a3eac64104da 0x1b1e3ea827104ea 0x1f562d686210b29 0x81c2318235035e))))) (q (q (q (q (w 0x14b428047d782d6 0x1f6609d863a8a5b 0x15823edc5230a7d 0x1f76000859f0c22) (w 0xa8615082a70399 0x9123efc21d0469 0xd0c2a247e1844a 0xb341d1839305f2)) (q (w 0x94a220c4410076 0xaac0e647e3843a 0x5ac20b47e58546 0x15a62b585688fcf) (w 0x140204bc229012d 0x17b42f3456b8456 0x6ba3f4c5bb0bcf 0x7323f5c46302d6))) (q (q (w 0x1b1c3bf47ed8456 0xc7a363c6430c82 0x137c26d833d095e 0x76426c433d859a) (w 0x1fa41c041d989be 0x1e4e28c87928fdf 0x12e626c81d90971 0x95a3f8c52b0399)) (q (w 0x8741c087e98fd2 0x3143c247f38196 0x18bc0a686668f0b 0x17462f685d08feb) (w 0x22c1c5710b05 0x1ed22b0c5630ac2 0x11a418545638ae6 0x1fde07c81248f6b)))) (q (q (q (w 0x9023dac04b0f69 0x15c42cd47f9844a 0x16f62b885bc8b37 0xc320cfc19f0399) (w 0x1fee025835108de 0x70a2b8c5710b65 0x9b43f045b38fba 0x167e2cf81c28fbb)) (q (w 0x1d7a3fec04b0615 0x176418847ff88d2 0xa9414f81cc8bb3 0xfe407d83bc853f) (w 0x18842be48018a52 0x200e07885ad8b5a 0x90a3f5c2070fd5 0x76c1214805803e))) (q (q (w 0x173e30585ce900f 0x9b43fc48098afe 0x2036136877e9017 0x1992407c4b3084d) (w 0x3ba408c1490282 0x182c2cb478b8f16 0xe12409c57f0b2f 0x32c10e87e98fd2)) (q (w 0x2f41c048158a32 0x1fc624f87f0902f 0x3aa3c2c1370f09 0x148c2a048198132) (w 0x96427582509037 0x9660f082ac84a3 0xc2240ec0a10ce9 0x14643f9481f85a6)))))) (q (q (q (q (q (w 0x208617284288fe7 0x147a411c4f10709 0x13941c2482584da 0x20a605180f0904f) (w 0x20ae0b584690361 0x15ce2b985b504ad 0x16d62c087c3046d 0x202407747c389c6)) (q (w 0x20b606286829013 0x20aa10ac21500fd 0x8b4280482f8096 0x188c2c9422d86ea) (w 0x1fa628c87e89063 0xa1e14482870a01 0xaba419c1f500f5 0x14ac2a342af850a))) (q (q (w 0x1ce0fa8072906b 0x1d4a41bc5510df1 0xe7c3ab4839873e 0x1eae3d582369077) (w 0x105241ec5510ea5 0x210611c883f89de 0x210e26f832909b5 0x6ca422c1f500e9)) (q (w 0x10da423c46f0096 0x202424c38509da 0xe7439b484b80da 0x213e23b851e909b) (w 0xe002800301cd 0x202a428c05f022d 0x150a402c225100a 0xe3c3a3485387de)))) (q (q (q (w 0xfd42a14855873e 0x21661cf86ec90af 0x11123dcc2cd0f71 0xedc082485b881a) (w 0x17d62f685f490bb 0x17e22fec60b0bf9 0x3640d445f99062 0x20c612f826103e2)) (q (w 0x90a2f9c60b0be5 0x69412f460b8162 0x3e607c828a90bf 0x14da430c3cd0a79) (w 0xbb439a4863894a 0x13d42a048658e8a 0x15a400048678896 0x11b4233875e8ad3))) (q (q (w 0x21a60d3826288db 0xac2435c06d0251 0x5fc122486d8396 0x15040fb825e90df) (w 0x102c21c48718a46 0x201e403824490e7 0xbb443ac40b0875 0x1bc1a448778a2a)) (q (w 0x89443882a090f3 0x21f61cf865890f7 0x97a2fac5f50b01 0x1034221487f806e) (w 0x162e2e1858a9103 0x14742a684710e71 0x150c26387f08b87 0x155c3bb48838a8a))))) (q (q (q (q (w 0x35c13048858a9a 0x13d421540d7844a 0x22263f88542910f 0x222e00d81dd0305) (w 0x1ca422c0351089 0x126c2684073806a 0xbde16682f689a3 0x103a17dc2cd05f5)) (q (w 0xb3417c440f85a2 0xb9e16582e685f3 0x12d217ec2cd05f9 0x126425b44b58932) (w 0x35e13580d68933 0x66a0cbc15d032d 0x5740cc419b82ba 0xb6e16182da8333))) (q (q (w 0xb6225bc4930979 0x56c0b942d98586 0x12f607087bc82e7 0x21da3dec26d1009) (w 0x14543bd480588a6 0x7260e4833c8ef7 0x219ec5670001 0x1594000455f8abe)) (q (w 0x15962ce81c28003 0xc420e1c5a10385 0x175c18845678baa 0xc462ee83108b3b) (w 0x13ca2d0c60d09e5 0x188c2c344f38c1e 0x168631085a08b0f 0x16222c0c5ed0b01)))) (q (q (q (w 0x18742b245898bda 0x159e30e85668acb 0x16722afc61f0abd 0x18442c7459d8c3e) (w 0x171e30885c68b1f 0x70a000c6070001 0x17ac2e441c38c0e 0xcf62f5833c8b93)) (q (w 0x3a18cc319001d 0xb2c00742cf859e 0x175634d800e8597 0x3a160c2c1001d) (w 0xb4400742cd859a 0xc5618a800e85a3 0x3a18ec31d001d 0x1c5c00745d78d6a))) (q (q (w 0x17ae385800e8bbb 0x3a2f6c6f3001d 0x1c8400746078e52 0x183e387800e8c1b) (w 0x3a308c6df001d 0x1924007461d8e36 0x1886389800e8c3f 0x3a311c6cd001d)) (q (w 0x19a400746318c62 0x36006831e801f 0xc7a003c007063d 0x14343eb400b8016) (w 0x19260b58840863f 0x8d220cc16b0831 0x60a334c16b0f7e 0x1a6e12288070032))))))) (q (q (q (q (q (q (w 0x143433085f10cd1 0x2c00687248cd3 0x95235ac771000e 0x1362366c2b701a2) (w 0x2a26cc4a706be 0x14e236fc3ed07e2 0x1c2e25a86f383c2 0x14ac40382b10485)) (q (w 0x1eec11b42b189f2 0x1c4e29185428e1f 0xe041b682ef0ac1 0x5dc12247178706) (w 0x117c235872e8e37 0x1c2e38585348e43 0x1ca628185050ec5 0x1b4e28285070da5))) (q (q (w 0x1eee3b184650e71 0xadc10e87ab0f25 0x1f5e1ed853c8f57 0x902420c2d306f5) (w 0x222c08b4241803e 0x6442d948778492 0x2fc2b0488d8316 0x223e04f80f0817f)) (q (w 0x3e2448c18f10e5 0xf8429f40f9844e 0x56c0d748938976 0xfdc35a489582ba) (w 0x206c3898345112f 0x226e27882549133 0x15e244ec5270a71 0x53433240018002)))) (q (q (q (w 0x63c21d45798c5a 0x2ac05c82c0913f 0x228e19785389143 0x226629187b11132) (w 0x17b2452c09b0679 0x229e003800b001a 0x1554454c55b0e09 0x58420a86a29157)) (q (w 0x31c05f48ad82b6 0x22be02580ee817f 0x16fa2c5c58b0235 0x70e13f82b90386) (w 0xdec196801d05cd 0x1ec200ec0b7022e 0x15942d242b9895a 0x159c2ef420b8416))) (q (q (w 0xb642b485ca865b 0xb1416187b48acb 0x125624a84148b4b 0x16fe0ae815b0361) (w 0x10ea000c0010149 0x794439402d805a 0x17cc30b40a583d2 0x143c205851d082a)) (q (w 0xac01641e98a0a 0xb62c1861a8057 0x137a2efc51d01de 0x12c0d84617897e) (w 0x22c63d786e88f6b 0x14e2459c4c71035 0x151245ac24709f2 0xdc41bd48b7897e))))) (q (q (q (q (w 0x21d628788749173 0x125245dc04b0619 0xd3418644918922 0x22f601082ca892b) (w 0x177245fc1a504cd 0x1776003800d0016 0x181a460c4bf0a8d 0x165c0d948c38172)) (q (w 0x231e40981b4918b 0x12fc22448c981e2 0x152c3d287069197 0x229e38088a6919b) (w 0x1f6c1fd83f70f66 0x152c38382a1098e 0x15643818701119a 0x152c38347b39156))) (q (q (w 0x131445348cd8ab2 0x13143ed48cf8fb6 0xf1c45388d187f6 0x1564466870307ae) (w 0xae23d9c7b31156 0x156437b42b9854e 0x131c15047b38f66 0x7f410085a291a7)) (q (w 0x1c005860e83fb 0x220a46ac743001a 0x154c38248d78572 0x234c44c48d98f66) (w 0x1dc63bc87711036 0x166c13381870361 0x234e26385409133 0x1dd43a388d90ee1)))) (q (q (q (w 0x22423b8c8ab0f66 0xb5c18547b38a2e 0x23661eb86b49157 0x94246dc18f0361) (w 0xcec21d478b8f16 0x145c20584551122 0x7dc0e6433b831e 0x13d429384470886)) (q (w 0x224629e8539095a 0x1dc246ec5270a6d 0x17d407848df8726 0x1fe43de81828beb) (w 0x12b429b47f984da 0x22f2470c1cd0542 0x1c17348bd8016 0x239627a844491c7))) (q (q (w 0x239e23b84bf0a7e 0x23a629f84f50885 0x11dc47384bf0882 0x23ae2de860091cf) (w 0x1e2a2b1c5630b25 0x154c39c48ed8186 0x23b615b88ec91df 0x3ba3ffc46f0ffd)) (q (w 0x1cd20d9c1b31026 0x1512409c6f50ab6 0x222c08848f1899a 0x2c30648f3848e) (w 0x103a47ac76d001a 0x904121440f893a 0x156c2a987768483 0x23de2a78702893b)))))) (q (q (q (q (q (w 0x1ec224ec49d0e0e 0x156c37548a39146 0x15d403448f98db6 0xd4c1a6834f075e) (w 0xba41a1830d0802 0x12fc1f08449023a 0x161c2e7873f11ce 0x61c0c78189031a)) (q (w 0x3bc3c5857b0afe 0x100c34280c3056e 0x12c0a487410e1a 0x63626284b88313) (w 0x1d221a1c061022d 0x15d646f83af8aa6 0x161e25583d70f29 0x1c4c1ff83f911aa))) (q (q (w 0x209437181890aea 0x1cf439584690dee 0x1d120c4c8df0ee2 0x1bdc0c485758ab6) (w 0x1b403f418991be 0xebc37b42118422 0x21ec3fc43af91be 0x135c2a047f984da)) (q (w 0x148c46982a10f62 0x237c0c48743075e 0x62646f86f70aea 0xebe05b829f0485) (w 0x1fe429b81df1015 0x15d6136852310f6 0x1d0e44584ff048d 0x6260c483a30ee1)))) (q (q (q (w 0x142416a84a30825 0x30c15b825485ab 0x1dc619582e68947 0x4723fcc4b7086d) (w 0x94a08ec0c3056e 0x94e28b82b50326 0x2fc445c19504ad 0x2fe2d1859f067a)) (q (w 0x237e19c8335086d 0x1c22473c603096d 0x23ee16282c3060e 0x94606182b704a1) (w 0x111205fc517017d 0x1502220c4430882 0x129429a48fd83ee 0x1af422f86c091ff))) (q (q (w 0x240e20684269203 0x147a482c5530d89 0x1034212490788fe 0x7c403d490988ea) (w 0x21fc406490b80da 0x21ec29c487f844a 0xdc0d4490d8a46 0x11d42068440921f)) (q (w 0x244e23a851e9223 0x1c5c06080c90ad1 0x10da188c5d90622 0x10ea48ac3810f52) (w 0xe4c36149178f52 0x17843e588489233 0x246e0f985449093 0xc3248ec1f10351))))) (q (q (q (q (w 0x2cc437491f8b9a 0x102c22784149243 0x47c0918112889f 0x48e0658384823f) (w 0xd9c18480490c5d 0x248e16182c50696 0x19fa492c40d0a01 0x284366866701f6)) (q (w 0x150a493c519043a 0x3aa494c3b90776 0x12c359492b8292 0x1c42496c27301de) (w 0x227c359492f873e 0x1c7c23b84870e32 0xb14226830706a2 0x17f42e782c90586))) (q (q (w 0x24ce1d386469263 0x1c4249ac4c70a89 0x184c28e49378742 0x48c38649398bc2) (w 0x16ac2f0893b871e 0x199a49ec0a1046e 0x8742838237052a 0x228416086cb016a)) (q (w 0x14fa450c0990116 0xa140f081cd098e 0xeec38e85390a6a 0x1c7a1dcc3b70772) (w 0x101a1dcc3b90aae 0xd94384493f86ce 0x25062a6872286cb 0x1e6616382c50f31)))) (q (q (q (w 0x1c54365817f048d 0x23824a1c5050a0e 0x2386291871d126a 0x251614282a90209) (w 0x17a24a3c5590de1 0x1564388458b8b16 0x1e3a4a5c6f11293 0x162c1c4406580ca)) (q (w 0x1c9a1c4c2c7058a 0xe844a5458b9282 0x25361f885449283 0x404006894f898a) (w 0x254e1e6872692a3 0x25461ea83d112a1 0x255600680070581 0x1ec24a9c50312a5))) (q (q (w 0x3dc3334957894a 0xb24162889e92b3 0x256e49c8122913f 0x15124aec3f50a89) (w 0x14ea4afc4c507fe 0x11944ad496187b6 0xe741c787090e1a 0x256e28982c7058a)) (q (w 0x1bc2429c52310a5 0x248c1b249638a9a 0x248e4b1872686cb 0x1c444b1c5230f9d) (w 0x1e924b2c6f10ab2 0x25460818951050a 0x254407e83f511c1 0x155c2ac871f0e22)))))))) (q (q (q (q (q (q (q (w 0x1bc449489650e3a 0x256433f40fd9246 0x16ec2f3893a91c3 0xb1407b867f0946) (w 0x24f249dc21d058e 0xb1449d8667052a 0x1564388821d058e 0x144c07e86cb0a0e)) (q (w 0x1bc436e89410c8e 0x1c54282895a81fb 0x15c4450837b05ca 0xe3c38681230bd2) (w 0x24ee28982c7058a 0x1c5429a84a50e3d 0x24f61e6895b0aae 0x141c4a189450d95))) (q (q (w 0x17a42b888a1127a 0x13fc1b8870d0246 0xb141e6893b09ee 0x24a41608513058e) (w 0x1bc436e89410c8e 0x1bc44a480fd1246 0x228c1ff800681fb 0x71c0e582851112)) (q (w 0x148c38e81050202 0x215c2ad87108203 0x1f9408388d30e3e 0x4041ed8539050a) (w 0x406160871d0a46 0xb0606883e70711 0xe2616482c30fcd 0x13fe2ad88b30e3d)))) (q (q (q (w 0x40637889290201 0x1c323f3c5710bed 0xcbc29b48a18726 0x14ec195837a9247) (w 0x9d4121453b9246 0x19fc1ff85429247 0x50c470493b856e 0x146416048e18276)) (q (w 0x24b41d187088583 0x1b2c12189230c8e 0x160c2de8255043a 0x248c06589329247) (w 0x24ca491c5190bd2 0x1c4447089230246 0x24ec28c82c7058a 0x254049853b001a))) (q (q (w 0x1c341cf871d0116 0x22e29186f10726 0x28427f82a10d95 0x32c38e85831256) (w 0xe7c38881230bd2 0x146416382c50cce 0xe7c16087108127 0x3dc33f82b7026a)) (q (w 0x3cc1c9870d0126 0x22c1d386470de2 0x1c8c49486dd0202 0x154c378408b81fa) (w 0x25639387110127 0x252049c0930e4d 0x117444f408b8116 0x52437840958a2e))))) (q (q (q (q (w 0x1c7c13b890681e7 0x114c22c86b30e2a 0x12ec21b4101812a 0xa2614485428583) (w 0x3f4391839f0115 0x46c2c485ba8117 0x30e06184a3056e 0x1bc207ec4a5084d)) (q (w 0x3cc49644ff8ab6 0x12fc27f871e81e7 0x150427a84408a77 0x1c44498853b113f) (w 0x17941d1839f0e12 0xb141d386470246 0xe4c3868519058e 0x8f4213453b8dba))) (q (q (w 0x248e02480ee91c3 0x24a609681530c5e 0x146416382c50245 0x2040eb8882925b) (w 0x1c7c035815100fa 0xf8433f86470c5e 0xd2c1a98351007e 0xc2c3bd8799125a)) (q (w 0x17fc2e885e7060e 0xb1c162845d012a 0x24ca0a8c5190586 0x85c26f41d7925a) (w 0xd4425d862f0e3e 0xc1c21b834b06a6 0x1e6616482c3058a 0x191c0a480cb01dd)))) (q (q (q (w 0x61c0df82770de2 0x13426f84bb087a 0xc141a9862f042e 0x160c16482c50696) (w 0x1e6422c871f0bd2 0x17942e785fd1262 0x24a0dfc51903ae 0x191a049c4e1094a)) (q (w 0x85c31780490202 0x702182c4590e3e 0x24ac49386cb01e6 0xd8c1ae800b0de2) (w 0x191c06580490c5e 0xfc18280930202 0x1c5438f81bf0612 0x24c43cc845308b2))) (q (q (w 0x16f42c185cf0bfa 0x1acc0eb85e90bca 0xb141d1870902a2 0x146404582c30e3a) (w 0x1c6436e83930e1a 0x8da049c92f0a76 0x412079c21d0a16 0x1c8a080c5270776)) (q (w 0x4120a8c093128e 0x40429c82850772 0x1c8c0458009079a 0x1bc40a887110126) (w 0x4060a889368117 0x1f3c36585071279 0x40432386f10a46 0x1b7404987230116)))))) (q (q (q (q (q (w 0x1c7a045c1510e22 0xd2c1b288fb08d6 0x22c2c541018e12 0x87411b408b8126) (w 0x5461e784068127 0x101a045c08b0de1 0x128c33f892907ea 0x16f406584e712a6)) (q (w 0xb1c09185e90b06 0x24f20dfc513058a 0x6fc2a687270a46 0x48c2f285cf0202) (w 0xb1c162838f0e1a 0xe7436e87090a26 0xe8432341018de2 0x2c4aa41018202))) (q (q (w 0x70625288dc837f 0xef20dfc71d037d 0x15120ebc3ed0a52 0x1262182c33f0682) (w 0xe7c391430983c2 0x14341c441018202 0x40427f871086cb 0xd8c03080828713)) (q (w 0xffc1fc81bf0773 0x85c0dd87831106 0x124333862f0fea 0x264050867f007e) (w 0x52449584a301de 0x87440a81870de2 0xb1c16287c70d96 0x32c1c4871f0116)))) (q (q (q (w 0x24c42f485830b7a 0x191c28c892d0bca 0x1c441d18709074e 0x2442045c6dd0202) (w 0x1c6438a81bf897e 0x22c35980950b4a 0x24b42f285cf0bfa 0x191c1c4871f0dba)) (q (w 0x22841d18709074e 0x256262881a8117 0xd06270834109b5 0x12321c4c4c909b5) (w 0x131426f43bd8356 0x1c8c080894a887b 0x7b425b408b8116 0x12361e687948203))) (q (q (w 0x206a24cc1a304c5 0x163c0cd44db8976 0x1c142a887788337 0xd640c644ff8eea) (w 0x1e4412b418d8626 0xf4c03081128a77 0x76c01081808b17 0x14d427a8427084a)) (q (w 0x19922c7c4a50476 0x7b40cb45a58552 0x9120cbc4370876 0x1796112826d016e) (w 0x21ec29b84211015 0x1f62317c8250a46 0x3430f46478292 0x195632a80070016))))) (q (q (q (q (w 0x25e1ba80ab012d 0x199e22d846b0ecd 0x95233fc5070a39 0x15bc06585190f22) (w 0x207436a46b38bc2 0x1b2e3b682a10fca 0x1b763b6800711e9 0x1c260fc834709a1)) (q (w 0xb6075802d0a39 0xbb440287a90701 0x1c661d1869c8e2b 0x1ef412180890ba9) (w 0x21fc12f819d0542 0x9b411286a7101a 0x1a7438a86a48e3b 0x1db60ae848908fa))) (q (q (w 0x18ba3c1c3930d3d 0x1a9c2ba826d0d4e 0x154c350462f8e3a 0x18bc356871d873e) (w 0x12c17687848c5f 0x18be31786988f33 0x1ea635085530d31 0x10ea3dec3a70c79)) (q (w 0x5840ae851505da 0x56c0ae87b48f9f 0x1c6e05c871a8f6b 0x1a623ecc1a104bd) (w 0x207635587f58ab2 0x22b226bc4d71035 0x1ab2450c5f10942 0x89438d48dd8a9a)))) (q (q (q (w 0xf841c1471b84d2 0x216e0d2885a91eb 0x18bc35585570d31 0x153445986ac91f7) (w 0x18bc35588fb0d52 0x55c04048fb8d32 0x1294351415786ce 0x249e28185050d5a)) (q (w 0x1a9c15088dd0d31 0x237647d862f0d56 0x1b7c00680070ba9 0xf441e183f10bab) (w 0x1a8435687a50e26 0x1aac35385590a9a 0xf0e34c88dd0c5e 0x1a940bc84a51205))) (q (q (w 0x1134232845b0d46 0x18be21c86a487a3 0xf4623583d10d51 0x214c12b80cb0d3d) (w 0x2376289815f02ba 0x1a741e884710d25 0x249c3ca43d1873a 0xf4428e85570d52)) (q (w 0x23742b78613079a 0x1a5c1d0863d0a26 0x1aaa1e8c6990786 0x95a1e8c3d1073e) (w 0xf8438945138196 0x1db628f876d11bb 0x1a8c47dc4830a3d 0xf0c34b80cb0eda))))))) (q (q (q (q (q (q (w 0x1db63de878304e6 0x1c62493c17d101d 0x16ec2c080ef0096 0x1e0c28c80cb04ae) (w 0x9d431e86990292 0x1a5c0af815d0a3e 0x1a4c1e886a10786 0x135421c42758eda)) (q (w 0x11ec24286a50d52 0x6c444a804b0d3a 0x95c2dc85970bfa 0x56c0af815d0196) (w 0x11343b6869302c2 0xf0c34b851904ea 0x136c21c447b8f7a 0x164c35287cb0a2e))) (q (q (w 0x12c0c485bf08ea 0xe641cd869d0c7a 0xf0c34b816102ba 0x1db434983d10d42) (w 0x11ec34f8275089a 0xe66272838284eb 0x1aac1e887f50d41 0x1334317427584ea)) (q (w 0xe6e0b0815d0976 0x144a1e1c4870a3d 0x1ea21e8c15f02ba 0x10e613a86ad073e) (w 0x1ab421c854d0d55 0x4f4078427584ea 0x9d613a8698827b 0x1aa216fc2df06f5)))) (q (q (q (w 0x11bc35186a5037e 0x1c7435541bf88ba 0x110221cc6990a9a 0xa343e4447b897e) (w 0x144e1ed865e89ab 0x16fe14682950a72 0xc0c1f0839b0a7d 0x8d427288150706)) (q (w 0x148c29c828d0fca 0x3bc050865f07b6 0x17f42c085e71256 0x16dc2dc85bb0cc2) (w 0x57c0ae83d10196 0x9d434a815b0d4e 0xc0e0a484390d5a 0x1aa435282ed0ff5))) (q (q (w 0x14e43f288b3099a 0x28432f83db0a82 0x1a9c2c085d101e2 0x148c02582750d2a) (w 0x6fa1cdc4390d5a 0xe6c2cc87b51056 0x12c13a869502ba 0xe6e1bc8908837f)) (q (w 0x1a5c13781bf0d25 0xe8c0a4869d0606 0x1a8428f83a70c7a 0xdea0dfc699073e) (w 0xf6c4b0830389ee 0xa3425082d30cbe 0x22b420b80990142 0x15c42f88239046a))))) (q (q (q (q (w 0x143440286010bf6 0x11f434e86a30d4a 0x57c0ae84890906 0x9d434a816102b6) (w 0x6fc22684390d5a 0xa34289853c87a3 0x8e411a84a10142 0x11d4351850d082a)) (q (w 0x17c43e587cf0d4a 0x1ed42ca85930cc2 0xf4434983a30d3a 0x1a540b0815b02be) (w 0x113421c86ad04ea 0x5861d3863d037e 0x6fe13a85bf0d29 0x17521e8c1611039))) (q (q (w 0x1aa2244c3ed0d4e 0x12ac35188ad08be 0x1c4c1a284890962 0x141c3ca84a11036) (w 0x17cc1e682750d2a 0x1e9414682350b5e 0x1ab40ad815f079a 0x58435585070872)) (q (w 0x1a820b0c2750d2a 0x1ec20b0c16107a2 0xa3435685951142 0x1a4c18f85510fd6) (w 0x113423a847d0d46 0x9d434a815f02ba 0x213c354869909c6 0x145435285110d56)))) (q (q (q (w 0x1444355851f02c2 0x154434c431f82c2 0xea42ad86a087a3 0x16bc2cb88470d3a) (w 0x56c0af815d046a 0x18f427182750d2a 0x9bc349820704e2 0x1a6428c8697063e)) (q (w 0x6fc0b085110d56 0x1a641e886ad0a46 0x11dc25f889e82b7 0x1a940ad86a902bb) (w 0x58428886ab0a2a 0x57e23b847a82b7 0x58640e815b0f05 0x56e0ad838f0d3d))) (q (q (w 0x56e0ad81610d41 0x21d20b0c26d10fd 0x5542c541bf88a2 0x9d628c86cc84e3) (w 0xac218fc50d0831 0x11440f442b18a46 0x47609a811c83d3 0x48a1d4c5231145)) (q (w 0xc6c0c641238a32 0xc6e136890c831b 0x30a1e8c5151091 0x143432440c3826a) (w 0x10e628c853a8833 0x163a22fc4550f65 0x143420b447b88fe 0x2292244c40b02d6)))))) (q (q (q (q (q (w 0x22f2271c15b013e 0xc3c26f84c9001a 0x12d417381b9036e 0x734010832b0306) (w 0x14940ef837b0486 0x127c27b84f90a4e 0xaa43e088b50a7a 0x19fa0dbc3db016e)) (q (w 0x16ca0dcc5070e1e 0x79c13f80850056 0x95c0d78239046a 0x16f42cd85710fc6) (w 0x56c0c78517043a 0x6bc0e9823483cf 0x8742cd857103ce 0x158c0d741e7831e))) (q (q (w 0x145c22a80a503de 0xcf2052c45f031e 0x95c00b802b010a 0x17c42b78239082e) (w 0x14342ca85930cc2 0x102c125808b043a 0x63c22a816b0a2e 0x4411c401782b6)) (q (w 0x22c10e857103ce 0xc9416c402b8496 0x105c20a80130602 0x5c0d8802b0bee) (w 0x10ec28685a30b92 0x102c28b818f08aa 0x124c0b5821d014a 0x13ca00bc15b08be)))) (q (q (q (w 0xb62042c52106de 0x29619285d90b8e 0x5c05280850ac9 0x1054180832503aa) (w 0x143401585f7082e 0x124c19d824b0116 0x6c401481af08be 0x145c0c784550876)) (q (w 0x8e200bc15b0816 0x9bc28f402b82e2 0x2961f088d6810b 0xf6c154823b036d) (w 0x79e1c986f6836f 0x2f4065880d0db5 0x1be440880a509d2 0x79c17681b7073e))) (q (q (w 0x1bd402584770dfa 0x191424386b1090a 0xf1c45341ef874e 0x1304150889107ae) (w 0x10e40c384490986 0xba42bd856f0bc2 0x15b427480ef0dfa 0x6dc40887010096)) (q (w 0x32c1cf86f9014a 0x209436d83930dee 0x146c35887a103de 0xe9c0f787c70c8a) (w 0xdb40608384814b 0x2120dbc51505da 0x14543b441ef890e 0xbb421b427f8a22))))) (q (q (q (q (w 0x177216cc40b0553 0x148c28043018eba 0x12b4153853c861f 0x14541768384854f) (w 0xcee05e8714864b 0x1cd2173c2e706f5 0xdbe390875f08ca 0x10e624f849b0a81)) (q (w 0x11de1af83d3080d 0x126e06283e90705 0x3ba24fc4fb06f5 0x2232260c0c5026a) (w 0x56c2af44c382b6 0x13ee0ad856889e7 0xcf2289c15b0ac1 0x56c2d1433d82b6))) (q (q (w 0x14ee0ad859e8a43 0x176a2afc15b0e2d 0x56c0fe456182b6 0x82e0ad820a83fb) (w 0x70a000c15b0001 0x56c05f41c382b6 0x56e0ad8310817f 0xc4632c83950e8d)) (q (w 0xc441c983a70c99 0xcf42c881988623 0x1cf40b586b88333 0x5cc19e858c8ac7) (w 0x1c005862082e7 0x19522b2c751001a 0xfc432a4569878e 0x16360b582388b17)))) (q (q (q (w 0x5ca2c7c26b0efd 0x5611a8237002a 0x5ce0e281cb0559 0x16661f283e30bb1) (w 0x994130819d0fd9 0x1c1a2d1c26f0b3f 0xdea2d9c5570a92 0x32c12a45bf8172)) (q (w 0x11122e4c21d0a32 0x5ac0da45d588e6 0x97c48782608bb7 0x17ee2aa85648bbb) (w 0x8740da87d50469 0x205a317c50d02d6 0x112e225826705d2 0x18f612b84f10245))) (q (q (w 0x48a324c2e50855 0x89412f465f9136 0x87c11084c28d27 0x1a5e01d82fa8d2b) (w 0x164234cc5e10649 0x8d20cbc197067a 0x8da2c8c16b0a1a 0x87c11a469d851a)) (q (w 0x59c10081b4843f 0x806196835682cf 0xcb606080c909f5 0x18f21abc2690efd) (w 0x9e0658029004e 0xf9c068879104e9 0x34e06985128053 0xb231ec3f50e25))))))))) (q (q (q (q (q (q (q (q (w 0x1a7e2888135018a 0xcb427d82f10709 0xd40fa81a88d43 0x1a8e0a782670252) (w 0x2212352c2670cc5 0x1a9e3a9867512c6 0x1a8a0d6c1ad10e5 0x155c35346a387ea)) (q (w 0x1d4c31e868c8d4f 0x24fa354c557110a 0x12fc4ae46ab87ea 0x1be431e867c8d5b) (w 0x18e44b1865a8d9b 0x1a1a320c6410c9e 0x98a380c6e501ae 0x66c29d470f84d6))) (q (q (w 0x1bac06b868c8337 0x11cc25f88808e2f 0x80c0ff853a8e33 0x80e148821e83ff) (w 0xafa10fc5330855 0xd40d4410b8216 0x103425f85d48a67 0x1c06380864e8bab)) (q (w 0x1f6a38ec4f50849 0x1d461508721899a 0x1bf23aec4730849 0x1d4621c87a50ea2) (w 0x1d723b6c4b30301 0x10e40e6475d881a 0x1e0e21c87e4839b 0x12e214fc439053d)))) (q (q (q (w 0x10e415044b98872 0x1e8621c887a8543 0x2a003c439000d 0x10e4006400b8872) (w 0x1b7e21c86de801b 0xeba3d4c43911c5 0x10e42ba43af8872 0xc6e21c831a8aeb)) (q (w 0x67a2d1c4390b45 0x10e42cf419f8872 0x167e38086d08873 0x1972311c0070c45) (w 0x1482380c66301ae 0x3430847b3856a 0x343034611800e 0x34005861c8f6b))) (q (q (w 0x2c311461d800e 0x342eb4623801a 0x234c44445d7800e 0x1f0649a82a08f7b) (w 0x8a3e4c40b0829 0x12fc25c402380b6 0x1c00587b48f9f 0xa3c14985208f6b)) (q (w 0x1f8e26382a08a43 0x10b2314c1450c51 0x15123f2c481094a 0x1f043d247eb8976) (w 0x1fb609c86268f83 0x1e92387c1a10e1d 0x84c0e647f58f06 0x4bc01647fb841e))))) (q (q (q (q (w 0xd142004815818a 0x229a40bc7131036 0x3a40ec3f907fe 0x3e003800d0016) (w 0x18e405380b30c3d 0x1c3e112870e908f 0x21261fc83ff0ac9 0x175a439c3f90ac9)) (q (w 0x2c30845d78016 0x126611284988c23 0x188243ac4a10829 0x101a43dc0dd01c2) (w 0x1fdc0e6487f86b2 0x1c76252871c8fef 0x49a440c8ff0902 0x11f428f488d8e12))) (q (q (w 0x203e0ba880e9123 0x3e60e687f101f1 0x101a44ac9170245 0xfd438585350652) (w 0xfe435a43298a46 0x12ce25981cc9137 0x92244fc4cd0881 0x151a056c0ad053e)) (q (w 0x173c1864249899e 0x228e26587da9143 0x22961f683f10d69 0x3b244dc3ff1135) (w 0x16b407548ad807e 0x3740708606916b 0x70e0f581c2917b 0x3aa0f5c3ed0d69)))) (q (q (q (w 0x120c04248d7826a 0x145428c86e891c7 0x70e14d81c28dd3 0x1dd2484c06f0101) (w 0xacc3d9490d8ab6 0x243e266881a8f67 0xe221eac3d50fe9 0x1fd615187830ff6)) (q (w 0x1fd40e087fb0681 0x235a0e0c481094a 0xffc3084341818a 0x1e0c29c47f587f2) (w 0xeac47d874a91af 0x244c3a5427784ee 0xd1438943ab8e9a 0x7fa1a2c5230a82))) (q (q (w 0x231c07641ff8a26 0x8cc26a8418918f 0xaa628a82a88833 0x10a226ac3b30d69) (w 0x24023b6c4250eda 0xecc40b446d88da 0x133422243b38e26 0x244e062868e9203)) (q (w 0x34003800b0bd5 0x24a62d68232922f 0x67e0e6819f1201 0x1e0a480c4ad0399) (w 0x11543e4492d9166 0x131426a85428f93 0x1ec429c84ab1036 0x226c38944d58a46)))))) (q (q (q (q (q (w 0x24c609f866e9137 0x1e0a481c4731205 0x206a499c81b099a 0x149c25944d189a2) (w 0x212642487128967 0xf7625883dd0a69 0x24de1fc83ff122d 0x187249dc04101dd)) (q (w 0x24cc29c493d87f2 0x250e0aa80809283 0x1e0c29c84b30a79 0x13461a284d08967) (w 0x8d242dc4cd10b5 0xd140f5416582ca 0x148c29a84b10a86 0x1266134849883d7))) (q (q (w 0x1a9a244c4550911 0x54c35546a78ab2 0x1aa62ac86a88d57 0x126a049c5070125) (w 0x1434015449b86d6 0xb6628a82d88057 0x212207cc29f01f1 0x145448a48498c7a)) (q (w 0x9e28c8026922b 0x1a8200bc16b002d 0x114c16c46a18a2a 0x9b443885dc85b3) (w 0x1fd43de4871844a 0x14f429389008feb 0x3c229ec7830a72 0x99a480c1450092)))) (q (q (q (w 0x21ac3fb494589f2 0x21ae475843a8fef 0x13543f1c7e31035 0x251e1fa87c091d7) (w 0x15ea4a4c13f01d5 0x3ec09245738ae6 0x252e0b48238824b 0x25460a181490c71)) (q (w 0x146444a84ef0fd1 0xea449b48958196 0x1a0c45987bd0542 0x92249bc2b90a46) (w 0x11d4412424987fe 0x132c220495390e2 0x1342220c40d08ea 0x42c08d495582e6))) (q (q (w 0x16ec2b785890b82 0xfb4389410b8262 0x1fec0e4819e92b3 0xa8444e81cc92b7) (w 0x25860068680913b 0xb422c5c3ed0b15 0x258e005800d000e 0x25962ab85590ea5)) (q (w 0x115e39a84570e61 0x10624b3c39f0e59 0x10660b586610be2 0x88406088b50471) (w 0x8e61c380ea8443 0x175a1c3c5231281 0x1be245ac3c707ae 0xe7c3724941873e))))) (q (q (q (q (w 0x148c379879492d3 0x25ae03781288de7 0x11f404243f387e6 0x11f61e388d8810b) (w 0x3a450c8a10afd 0xf6c46cc3c707ae 0xf5648783d492db 0x5c401582d70f7d)) (q (w 0x5c61ed83868057 0x1594272869d0751 0xd141f083f90706 0x16321c3c6870e26) (w 0x9d41c3458d8a1a 0x15ec330856f0bc2 0x87406585190afa 0x1a761d1872c870f))) (q (q (w 0x235a2b0c3210ac1 0x55449f47bf87b6 0x2c00682ca91af 0xdea4b7c2e505c2) (w 0x1c3d4800d059e 0xbbc27447a98016 0xc8c18549718086 0x24ee064893a92e7)) (q (w 0x1ffc39a84630e5d 0x1ffe0a2892288c7 0x19ba16ec2dd06f5 0xffc3ed497582e2) (w 0xc4c18b84008fb7 0x244426687be8803 0x33c2af49118a46 0x8ac12c40cf8a26)))) (q (q (q (w 0x251413385390a6a 0x20fe41f859084b3 0x264420497782d6 0x8ca334c4190cd2) (w 0x156c37a47d58faa 0x25e62ad86d49083 0x25ee32b855b0c89 0xf42486c5591219)) (q (w 0x5bc05f497d8fd6 0x161c40e8542817f 0xd1445a416f8a46 0x17841cc8236916b) (w 0x3ac2be857b0cc2 0x87406581410142 0x1e4427282368733 0x15ec33085e10706))) (q (q (w 0xc3a4bfc0eb0afa 0x1bcc20782ad0506 0x205c1e383730f4e 0x1ebc118837d125a) (w 0x260e38184031303 0x14e41e38095114d 0x1c0c2c385231306 0x15642aa870302de)) (q (w 0x3443f782749307 0x260426a47ef843a 0x161c44d44d58806 0x260c382890d09aa) (w 0x131c1e3889c89ab 0x1c0c15c881b102e 0x1354201837d0d92 0x229a44dc5550ab2))))))) (q (q (q (q (q (q (w 0x20743e083c712be 0x226c36487030b0e 0x226e26a85590aaa 0xa62b785e10051) (w 0x1cda475c8eb0dad 0x23aa4c0c6350092 0x1dd226ac89b09aa 0x135626a889b1152)) (q (w 0xab444dc2830a01 0xdcc3d386f3081e 0x148c3d78817078e 0xf6c459853c9153) (w 0x100c1be88a90a7b 0x23ac1d9853891d7 0xece291840306fa 0x131c29c87bf1151))) (q (q (w 0x148c40b881b078e 0x88c04380c29153 0xa0c054822e810f 0x11d4280837b12aa) (w 0x9e428f841b083e 0x30e29185390f2a 0x5cc115892509a1 0x2192111c523055a)) (q (w 0xfc3c282ed1082 0xc7412d803d0837 0xb9420e822d061e 0x14544bf809906f6) (w 0x14e4146837306fa 0x25ec09b80c50a46 0x13541e38795074e 0x1d9c2ad86fc807b)))) (q (q (q (w 0xbdc01e851e84b7 0x2641bd82df083e 0xdf4062813712fe 0x148c29c828d06e6) (w 0xf1c3ca83a712f6 0xf612d851509aa 0xb7e33e855b0d19 0x1efc38481f70079)) (q (w 0xb7c06182231266 0xd141b983e11036 0x1c2c1d385390de6 0xf1c29187130802) (w 0x13541be8403102e 0x106c0dd403d8766 0x25fc04c837b0846 0x1ba412d81f703e6))) (q (q (w 0xf8440d837d09a2 0x14e414687950e26 0x238c09b80c50a46 0x30e26a84830746) (w 0x244449282830559 0xe9c4bd803d0186 0xdcc379870b0a72 0x1c4c40b8401078e)) (q (w 0xb7c291840306fa 0x135201ec3b309aa 0x156c33240c3874e 0x1f0a16fc6cb0142) (w 0xbde4bf80eb09d6 0x229a187c28d05be 0x1b22200c6dd0ab6 0xecc01e841b92f2))))) (q (q (q (q (w 0x734167889a807b 0x103c00680070016 0x1c4c3d7895f07f2 0x1bcc29c88b30a46) (w 0xece2c385230f4e 0x1f2c15483a30bd5 0x102c22a85910b56 0x11fc3b6441d8976)) (q (w 0x140410d841d0602 0xb3c16582d1052a 0x2c46c861d0bae 0x206c0b7800d000e) (w 0x161c29187af12be 0x5be1d983c707b6 0x1f6a20ec81d119d 0xe6432a441f898a))) (q (q (w 0x5bc0f783a70c22 0xf6c46c841d052a 0xf840af861d0a2a 0x1c00582d10e26) (w 0xecc1e3841f001a 0xf1c20f86230b0e 0xf426a85870766 0xdec046822e82bf)) (q (w 0x156c360408d8a02 0x1d7c2ad86fa82df 0xc3e408830e8733 0x1cd20b7c16f0d61) (w 0x12c02281af03fe 0x12441b280f1030e 0x165c2f9858104b2 0x16bc2d8846311f2)))) (q (q (q (w 0xe8c05e80cb0192 0xc3c13e82210466 0x5cc156881105be 0x148c29c828d0de6) (w 0xe640b5850d07c2 0x1c4c1fc84010962 0x135401e8795068a 0x47c13340c982be)) (q (w 0x117c04c821b11f2 0x15c43e58233046a 0x7dc3e485f70bde 0x3240b887bf04b6) (w 0x30c286897b02d6 0x148c29c828d0942 0xe64198881b0976 0x1c4c1fc84010962))) (q (q (w 0xf40b78795068a 0x32c18740c382be 0x5cc268808511f2 0x32638983e10836) (w 0xa0404e80a3017d 0x172411b8235092e 0x178c2de85710b42 0x32c1b483830bd2)) (q (w 0x22c47c808d043a 0x102c28a841b0a1a 0x47c05a8314817f 0x9bc21c84bd045a) (w 0x96c20781e3017e 0x3240b882a30f7e 0xe6406183a712f6 0x100419584b10662)))))) (q (q (q (q (q (w 0x1c4c1a283e107f2 0x1bcc3ca8539051a 0x135401e841b0a46 0xd14200403d82be) (w 0xf405fc3c707ae 0x28417b403d82be 0x9840c3833a8187 0xe8c39740c984be)) (q (w 0x19ec3cc86e082bf 0x6be45080f082e7 0x7fe40285f91055 0x28410dc92901e1) (w 0x20241864259852a 0x2204292896e84fb 0x13b4435428191fe 0x15b2151c7e904ae))) (q (q (w 0xe9c31f42df91ba 0xecc20f8568861f 0x194a198c5870c76 0xc3c068856d0f5e) (w 0xcc41f383a30c96 0x254c2ba430f874e 0xe9c18786430663 0xcee26d8914861f)) (q (w 0x102c22982ed0196 0xf843de43658d7a 0xd9445a87a68837 0xae429182df0836) (w 0x7f21b2c30f0196 0x138c085811b01ea 0x16ec020892b0b12 0xa4128878b0af6)))) (q (q (q (w 0x63c49b83e7056e 0xd9435b87330cd6 0x2943e288110746 0x92c187808b0196) (w 0x3d63d786be8083 0x1ebc1a2893d0d11 0x3bc2bd80290e26 0x20442c380f50096)) (q (w 0xa606580a50f8a 0x8f4052c3790859 0x1e9c252847f10c6 0x1ebc39840f58a46) (w 0x241a014c3a30052 0x10401440f581ea 0x1fd40b94029861e 0x148c21788710d5e))) (q (q (w 0x15d445840418572 0xe8c07a80290082 0x2312014c30f0b0e 0x3bc3c5857f0576) (w 0x225427882a28083 0x1354014803c81eb 0xb7c1d188128053 0x25ec0b784d50196)) (q (w 0x1002085c4d5074e 0x227208dc3c707ae 0x46c379816f921e 0xf4085825b068a) (w 0x42c19888f88217 0xa6014803d09aa 0xa401e82730785 0xf8419d410b89aa))))) (q (q (q (q (w 0x23e4065811b8a86 0x96c1cc840b0636 0x114c17680bf0a46 0x204c448825b0732) (w 0x25ec01482730746 0xf408584d5074e 0x1354014827311f6 0x2542b24029807a)) (q (w 0xb4c18f403d878e 0x25627b84a106f6 0x13dc27788750a69 0x17c41e686690b22) (w 0x25429c40bf82d6 0x26405f828d10c2 0x2562f883cd0832 0x25205fc0bd1289))) (q (q (w 0x25630d86150ae2 0x1472085c7e70465 0x22a204ac467012a 0xdf40b9c5871092) (w 0xab212dc02903fb 0xa8e0eb8285125a 0x2302156c373079a 0x12b415642b987da)) (q (w 0xc0404a85d6855b 0x144425582ad129e 0x25612d848d0da6 0x253c31183730545) (w 0xf3404a85870de6 0x256435a409584b6 0x2542c3894f0547 0x12c260409584b6)))) (q (q (q (w 0xf3404a87a4855b 0x96c1e687a704b6 0x1f8c01e87a4812b 0x96e01480950b0e) (w 0xa9c15dc8b31139 0x96c04a830f879a 0x5b416b8416812b 0xaec0b9416d88d2)) (q (w 0x161c01e837d0de6 0xf5c2b2403d8052 0x96e1408173878e 0x203c3fd83890399) (w 0x120425284f50a4e 0xc7e1f685448577 0x75c14289350399 0x1954198c37307da))) (q (q (w 0xe842c387a50de6 0xcc43d2433b879a 0x2ea198c3cd0de6 0x1c3d4800d125a) (w 0xf342c387a50662 0x2ee1ce833b01d2 0x3fc00280ab05cd 0x187a07fc37303ae)) (q (w 0x119404c86810d3e 0x2c00680b10a0a 0xc0448b80070f52 0x161c4a380ff114e) (w 0xa9c44e81cb0f8a 0x66412b40b1879a 0xb4c20984ef0816 0x27c04d802706f6)))))))) (q (q (q (q (q (q (q (w 0x32c01680ef0132 0x17c430d85830b7a 0x147430985e10c2a 0x2c2013c5050a22) (w 0x2c64a780bb073a 0x245205dc5870545 0x2c405d40ff85da 0x2c601e894f007a)) (q (w 0x2ee47f82bb0501 0x25401e83cd0162 0x2561a28172807b 0xf4058c9650df1) (w 0x3d20ccc0290eaa 0x6b407740f58196 0x206c062812f0976 0x1b044bb875e8503))) (q (q (w 0x1ac44bb86fa8547 0x15c42f882a30aae 0x141c28e861b0c2a 0x12ec0d642a388da) (w 0x7a4354881b0982 0x184c3e5861b0b06 0x6b628885050a3a 0x1d9c0f4c4cd0a81)) (q (w 0x22741d08657035a 0x1b5436087030ebe 0xa8c291846d0de6 0x12841e687a5051a) (w 0xf42888199091a 0x113c14086cc835b 0x18542f8861b0b06 0x141428e86130f96)))) (q (q (q (w 0x7a437e42818a22 0x16941d086450502 0x1ac437d86c9113a 0x144415181ad0aae) (w 0x123425086f30a46 0x11b41e687a5051a 0x6b6014803d0332 0x7a636e8557114d)) (q (w 0xa060c782ed01e9 0xa8e258895903d1 0x66401e848d035a 0x6641f88712835b) (w 0x199c22b41ad835a 0xaee1ce836e854f 0x1c4a173c7d30c89 0x2641bd836911ea))) (q (q (w 0x32c28880930603 0x184c2f0861b0ae2 0x1b242ab86d48127 0x1444369851d0126) (w 0x1c2c19587a5051a 0xb9c2468523079a 0x24e01e81990742 0x21941f087210ecd)) (q (w 0x17840918383073a 0x1474013861306d2 0x1d7c33a8505027e 0x14441e6837d0e06) (w 0x22c065848d0942 0x1d42013c1e30496 0x1bd41c1832507c2 0xcac1bd839d06d2))))) (q (q (q (q (w 0x123429183cd0e16 0x4b4194867c8247 0x48c04c802d102a 0x141428e86130bc2) (w 0x14441e686fb0cca 0x9c150402d8f8a 0x24c3e2802d0aae 0xf343d281ab0196)) (q (w 0x6640d683a105ce 0xc0434f4027807a 0xcac38186a9018a 0x123429183cd0e16) (w 0x1b4c28e86130bc2 0x6641d082e70a22 0x6e4364402d807a 0x1e441b4837b0132))) (q (q (w 0x150c06283e10706 0x24e29185110d9a 0x178404985570059 0xa4369851d0c26) (w 0xcac3d2828d0a22 0x123429183cd0e16 0xf40cc83a105ce 0x24e13487a0805b)) (q (w 0x24c36d85570dd5 0x1e940d68027005a 0x9e0cc83cd007a 0xb6065897d0c25) (w 0xf424682a3004d 0xfb42a140278332 0x9c1f885428127 0x7a2013c1990a46)))) (q (q (q (w 0xa9a091c3f107da 0x67a0dcc8a3073a 0xe74153840d050a 0x6e40f4837303ae) (w 0x113415d84b10246 0x12343d286f3004e 0x6641e6803d035a 0xa340618676804f)) (q (w 0x314291854307c2 0x1964382868f026a 0x3fc39b41238dae 0x3fe3b4840b073a) (w 0xf8440d84bb07aa 0x1a3c06285230a86 0x48c3d2419f8c7a 0x48e1e683a10c7a))) (q (q (w 0x48c15084cd01fd 0xe8432c80c5033e 0x1a3c25d854307c2 0x9c3b0863d1036) (w 0x6641e687a50a46 0x3fc1e681ea81ff 0x1c4a07fc0270332 0x2132091c4b1114a)) (q (w 0x48c3ba876108c2 0x9c0cc848d01fe 0x15ec2604027807a 0x12c1f0803d8d66) (w 0xadc1d3864f0e26 0x148c38583b30d0e 0x9a07fc6f90d76 0x63c3a64123874e)))))) (q (q (q (q (q (w 0xa407f80268333 0x179c1f080ce81ff 0x16ec389809d0146 0xadc3c9850d0f56) (w 0x14e434386d1051a 0x148c1d987c70c4a 0x1c4428d852f0aba 0x134c01486f90a32)) (q (w 0x1d2c067c027090e 0x9c07f83a70c9e 0x1c2a07fc0290e5a 0xc6c0fe419f8a46) (w 0x9c0cf80ff0dca 0x67e2c380ff8052 0x1d34317816f0da1 0x193c02580cb05be))) (q (q (w 0xa34379874b074e 0x1d4c35d82070752 0x19842f8883e82df 0x14340b581b50b2a) (w 0xc6c32786d10096 0x81c0b786e5074e 0x12843a9874b0d76 0x5be1d4828d0f2a)) (q (w 0x148c20582ed0235 0x2841c380ea8237 0x1b440d6c0cb027e 0x22444ba82730373) (w 0x1be4065811b0e9a 0x1d3405e811a83d3 0x7a437280850b46 0x1bcc0b783a70c9e)))) (q (q (q (w 0x9c37c80ff033e 0x216014874b0e5a 0xa409181b90c9d 0x4fc0b5825881ff) (w 0xa404a80848237 0x11ec27a88e0810b 0x129447f89070476 0x58c12c412388fe)) (q (w 0xde409f804b085a 0x129436883a70c9e 0x19bc35d86f908fe 0x1d320b7c12307b6) (w 0x32c020818f0736 0x193c372813f0096 0x19bc0b783a7104a 0x1cb435d812307b6))) (q (q (w 0x21437c847f094a 0x1b420b7c029004e 0x67e33781ad0f8e 0xe9c37281c10c9e) (w 0x1be40b781ef04b6 0x214014802708fe 0x6e601486f882df 0x32c13c82df0755)) (q (w 0x7a632786bb0496 0x13a40b882ed0e99 0xdcc06281350446 0x1c4c40b868707c2) (w 0x14d437984b11092 0x254291837d0a72 0x193c02581e90dca 0x25635d8411074e))))) (q (q (q (q (w 0x249c0b984cd1139 0x11d42068441088a 0x10416f81870e9a 0x1b9409f804b0196) (w 0xe9c4a9866f0c9e 0x1cb435d80950f8a 0x5bc0dc80850052 0x21cc3894041804e)) (q (w 0x1a204ac5230492 0x4742af80490aee 0x179c17580a30982 0x25c417b85810b12) (w 0x128c1f085bb0fde 0x2543438713026a 0x12cc29c81e3051a 0x6b433783db07ba))) (q (q (w 0x1b4428c80cb043a 0x9dc3e386e50c9e 0x148c020848311c6 0x1cb404284110372) (w 0xe8c0148711004e 0xf6c3374041804e 0x1be432780ff019e 0x213c1d382730dca)) (q (w 0x1d4c3a686bb03de 0xa4230845308d2 0x48a034c041004e 0x1d343a984a50736) (w 0x21635d845d08de 0x227a04ac1c104b5 0x1d4c22c874d081a 0x11341ed84b3012a)))) (q (q (q (w 0x193c37c819f010a 0x21447186e5074e 0x9c01480690e96 0xa434e8041089a) (w 0xe9c3224029804e 0x9c1cf80288083 0xa62788324804f 0x197a034c5190501)) (q (w 0x11242b785e105d2 0x1e2c07781870af6 0x1a2042c0cb0a32 0xf841c0406988ba) (w 0x32c309802d0bc2 0xb14163837e805b 0x34168821e812b 0xf1c005800712de))) (q (q (w 0x1bc09340cf87ae 0x476267854481ff 0x7600e8743022d 0x223a0b7c0450659) (w 0x1144144171808a 0x67e38b86d482e7 0x1d92066c0cd01a5 0x239a069c49305b2)) (q (w 0xb64402859d03da 0x4c16d40d381a6 0xb2009c30d060e 0x27427d402d85da) (w 0xbb43fe41ad8146 0xb6c19685ca8373 0x5c609f817101de 0x99a0e0c3731001))))))) (q (q (q (q (q (q (w 0x33444541e381c2 0xacc3d9853b067a 0x7a602388aa819b 0x65e17681b7032d) (w 0x7ae062812f01dd 0x110c222803b05f1 0x78e0d381e283fb 0x87e0d182690d25)) (q (w 0x65a111c17f0c91 0x21ba0cbc5e10f96 0x135c25a423b8172 0x1ec41d4842103be) (w 0x77e41287a11016 0x5ac3ce87cd0921 0x926249850d08aa 0x237c19b84ed06fd))) (q (q (w 0x9de01386f684b7 0x18aa140c5570e89 0x18b2151c145026a 0x4ce151867d0266) (w 0x6d2153c03b04cd 0x5ac025882b03ca 0x7061e481c0836b 0x110a0f2c38b05f9)) (q (w 0x3aa15dc4cb05e6 0x3d2008c0ef0022 0xb1628c819505e2 0xee38c803b0ba9) (w 0xe020b2c29b02c9 0xb1e2f083d11126 0xb5419283b101a5 0xcdc2f885e10f96)))) (q (q (q (w 0x3bc13e857d0af6 0x114c205842f09d2 0x22407342d185da 0xb9e05e82d085bf) (w 0x19842f0879b0649 0x2844a4857d0af6 0xc0601386ce85e3 0x13dc26282fb0719)) (q (w 0x1fda17dc5430a8a 0xe7c2b2430781c6 0xc641f785fa8637 0xe4c392831d062a) (w 0x152438986068653 0xca61c987250652 0x152435a854f0635 0xca446a80270c0e))) (q (q (w 0xc5618e83150632 0x110a18dc05f0221 0x13d4294852b12b6 0xc7646084bf08f2) (w 0xa1e04b8375050d 0x13fa195c0270ef1 0x364387432d804e 0xcee04e84f28663)) (q (w 0xd9636e80070629 0x11c0218515032d 0x96609f8258832f 0xdbe23f84a70849) (w 0x10c0ca857301dd 0x8ae11581cc832b 0x1a1bfc04b11b5 0x4421c3c3d90792))))) (q (q (q (q (w 0x41a1c4c089011e 0xabc08b4107876e 0xc8c16d42af8226 0xe2e15b879285b7) (w 0x19618b83d300c9 0xc0203ac1f900e9 0x2ba0fcc6d90726 0x129c3ae40af8212)) (q (w 0xd1c03a439992de 0x11c021851280eb 0x1c6401d82f88087 0x11e44685468077) (w 0x1b4217cc14d060d 0x51c49143078aa6 0xe6e2948542868f 0x177a172c2e51171))) (q (q (w 0x129c19943ab8096 0x28c19d43b192de 0x96e19a825a8677 0xcd632680a10cd9) (w 0x2212069c42f01a5 0x17419943b3804e 0xddc296405d85c6 0xdd43f8850086ef)) (q (w 0x71c0e5840d044a 0x7840558246876f 0x6940e6817d084e 0xf361db8225081a) (w 0xf34112808904cd 0x109c0f08246879b 0x216c0e641e182fa 0x10341db83cd03c2)))) (q (q (q (w 0xe413341e1844a 0x10a441082ca876f 0x69c166817f0597 0x78420684450886) (w 0xc5618a860c879b 0x111a165c2cb02fe 0x103416581a7076e 0xf3425f81e1044a)) (q (w 0xb2e1b0894283c3 0x1d1c1dbc5570ded 0x11d41d98774879b 0x1d1438181e108e6) (w 0xcb21d9c1e108e6 0x78423984750aae 0x78423a83cd0766 0x9dc2d943cd8766))) (q (q (w 0x11d41d983cd0e0a 0xcbc00343b383c2 0xed61728223076a 0xed416680df04cd) (w 0xbcc1b887b90a02 0x103421f83b305ea 0x40a166c1e1044a 0xb841bd83d907fa)) (q (w 0x32081c3bb06e2 0xe341dd810307f6 0xb3406f8097050e 0x103411283710a02) (w 0x40e194860c812f 0x91c298832f0611 0x5fe172817f0446 0x69e07281a704cd)))))) (q (q (q (q (q (w 0x25a0bfc0b902fd 0x69c0bf81030156 0x89420683710a02 0x1d1a04bc1e108e6) (w 0x5540a84103865a 0x69e09a865c82ff 0x1c0a111c0d910d1 0x40c143c5b3110a)) (q (w 0x9c1408276859b 0x11cc04b8103059a 0x1d1204bc1e108ea 0x13fa0f0c747076e) (w 0x25bc2124277850e 0x4f6050813c8503 0xa1e381831d0d61 0x143c0df81010f39))) (q (q (w 0xf041e586b48203 0x79601c81e4837f 0x24a166c15307e5 0x142c0b240938a52) (w 0x196002806482cb 0x5a0dcc45d0371 0x145412d4017843a 0xb9622e837e84b7)) (q (w 0xaa110c09d0441 0x145407a402b8a1a 0x7605b801c81eb 0x65a063c0c70329) (w 0xb0c0b841958096 0x33628a80cc82e3 0x65e39c845b0ed5 0x12e215cc5290571)))) (q (q (q (w 0x7c422242f38fa2 0x21b217ac4f50fe2 0x12bc1994309838a 0x74420a431d80ce) (w 0xcbe013873e8653 0xc2a1b8c0270cf1 0x18da185c30d05b6 0x12c01e437f8092)) (q (w 0x11a42ed403d856e 0x163405180168767 0x17f42cb85b70cc2 0x33200bc2570b72) (w 0x3ec02340cd84a6 0xfe42a140478a52 0xe843ab40fb8a52 0x1c1c1d387790ab2))) (q (q (w 0x98e112826284a7 0x5be075816f01e1 0x167402189730619 0xed625b86030c0a) (w 0x5b60ad84ed02d9 0x9521dbc2eb0929 0x14642b785e11046 0xd561aa827c84ab)) (q (w 0xc1a1e6c2d30371 0x7e636481f9073e 0x852183c4711175 0x25142a3421580be) (w 0x7343f8856a87ab 0x1b44429830087bb 0x1b5c2a685590db2 0x61c1ea41f983f2))))) (q (q (q (q (w 0xc0621b843b0976 0xe0203fc06100fd 0x7e436443d5818a 0xfce1d3874683f3) (w 0x1d22200c3f110fd 0x78437b854d0b0e 0x256446a44138a36 0x156439d8413129e)) (q (w 0x78437b854d0e92 0x2ac46141e18a36 0x105e1d187388827 0x229a1fdc3fb112d) (w 0xac40fc441b8732 0x5e0c780168563 0x1caa20ec09d0985 0x1ce401384218726))) (q (q (w 0x10a628d87a28847 0x196a21cc3a312cd 0xe8c210443f804e 0x87428b80168843) (w 0x9c2a58776802f 0x110e38d81f88883 0x1116288850f0e7d 0x996018802f04c9)) (q (w 0x1cea223c2530cb5 0x9c0f34449804e 0xe4c3a2444f8e0e 0xdde1bb800c88af) (w 0x1be2092c3f90249 0x1d4a22fc83b107a 0x1186013839f093a 0x115a231c0270939)))) (q (q (q (w 0x118c37b445788c2 0xe4c230c4570ab6 0x119e401858c88c7 0x4420c4c18903f1) (w 0x20dc22b446d820e 0x1cea22bc463073e 0x1d5c013846f8726 0x5741cf846308ae)) (q (w 0x115e41281f882bb 0xf161e983c5000d 0x8da1e9c29f022d 0x16c42e482570386) (w 0x87406585190b76 0xf6432a41c38a16 0x11d6265894c88c7 0x49a23dc3db0cd9))) (q (q (w 0xa7c18d412780da 0x29c07b812701f2 0x44402f80f8814f 0x1c167431b824e) (w 0x340058364891b 0xbac3c483b686cb 0x1f1c0fc449187ca 0x125e05b81f8892b)) (q (w 0xddc246c00b0919 0x108e1d1842286ef 0xd92233c04b08cd 0x3ca259c3c707ae) (w 0x127a25ac0eb0b5a 0x9cc0fc44b98132 0x12f609f862884e7 0xeb2120c24103f1)))))))))) (q (q (q (w 0xffc4b542dd85ba 0x13562a686b089a3 0x1b14013838f0d71 0x13561cf86c309aa) (w 0x135435d85590d61 0x241401386b91232 0x135626a86bb0d62 0x7e226bc80d03f1)) (q (w 0x2dc1e942298452 0xf4e2558860816f 0x7e2152c2a503f1 0x8c4117417b82f6) (w 0x91612281f8845f 0x7e226dc77d03f1 0x90c0fc44eb8efe 0x9b613681f88487))) (q (w 0x7e2123c24703f1 0x1e040fc44ef8f2e 0x2ce05981f889e7 0x7e2055c0ab03f1) (w 0x5dc0fc40b98172 0x9a613481f882ef 0x135c26b03f1 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949194611137382822494212),(1,963857191877664901),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,981897982155915292),(8,1261025489527685125),(9,812186592599971416576866459718),(10,419247151880939454853230208444748456411142),(11,31133566345106709893292054),(14,564567156213756615689453699229),(17,59243416400319521383055493),(19,2072663),(20,12618036865012607639574),(21,881506399096678753204311326725),(22,113945095885364726577160217),(29,8892371100950370828488),(30,232759024215745508842280312857),(32,16710631448),(33,14647043593583743614985),(35,72544035679071181414326429),(46,8707854109071897665669),(50,68009641239055924328562821),(52,3800421132487614603289),(57,113260906021007),(58,131402243891334),(63,62871706577752443885592718),(66,4827787959666002072814074915397640),(67,292182261426435133267654123539),(69,1491011),(70,619038332069011620116506788020),(73,1843419),(74,1540295950055694403),(75,127008962437301),(82,1062977070777999524),(83,67102061430629964144861329),(85,10000425012),(86,6789217066326187810969),(87,86321931657268),(88,131956428709984),(89,86321663090740),(91,8117382639633007091852),(92,10000310324),(93,1139543212245614761),(95,138000991567895),(97,232759023736076107085114449942),(99,292184981804677181808480296967),(100,455617249380772126981486207049),(102,3456759802611396243640586916833859183545827332),(103,9335083947121561804964),(105,59485224696296771090072243376925253698),(107,100617461948569),(121,11363757332347545362452),(122,31435871731111196889497625),(124,815247201609703581),(125,1794207),(126,9335137996365948010660),(127,8191286701821508403345),(128,7424248316578778289887558092046406),(129,136355549724792),(131,995397782834733202),(133,1607818055877165076),(141,30527775260712291088408584),(142,14899863727),(143,67405731727066671241920652),(145,9335174030110769250472),(146,986376289995956374),(147,8191142586633432547473),(153,86871082541081),(158,10330415388002196004872),(168,1013431975908999325),(171,72846082459332233862955144),(173,3813588059840100953665745196412329075820142596),(174,2040039),(175,136904499298376),(176,136901480063111),(178,11363757328498919055401),(179,89464348029149190027550728),(182,17879282284589851341294027466993043548824199905592443368972313),(183,1012719580152844817852717539348),(184,46525008308856959690847926311339630600),(185,10330415394599735599109),(187,92919806599220),(189,95118829854772),(191,1013431975908974737),(196,8412152194057900466201),(198,9298244508218461790415),(202,68623504908040331697814292930874253321),(203,9298194951023394496617),(204,8486511133003174191143),(205,262474118076966323544475885574),(207,8855126267699847921694),(211,5829873724570430832665),(214,15089733919008555704326),(215,257515709381291294091886362632),(217,257506036793998641153001570312),(218,732891939054826197901163962393),(219,12618036865012607426579),(220,99135717629532080812924953),(223,1117016417478754424),(224,14698143901),(225,71116233338163040485664876147972972564),(228,72846562326915467196104877),(230,12483674284),(235,1013430877135978650),(236,1085498367650955437),(239,1139547607271923893),(240,14362288214),(241,1040432131183206535),(242,126457260597399),(243,16710811712),(244,99135754586070623149301765),(245,10330568511489306730504),(247,136905372393641),(252,1474612),(254,71939646596776410226475208),(255,255046176679795866753950859272),(256,2271892347914856037619194541916176),(257,11363757363134139375652),(261,277330607695589446404865884176),(264,72845455265533977341075596),(266,72845455256526777952116878),(269,18135842811238431282331656),(271,127005875413161),(272,35062058741003645136085011),(273,8523224525002509590663),(276,12013690932),(277,100617327853740),(278,137454121574547),(279,837769598262722613),(281,1387141674136010772),(284,28412966809682178847457300),(285,1031425481885761669),(288,846777896961876020),(289,846777896961998900),(290,828760198978109492),(291,846774597487591476),(292,35667259745789626152296489),(296,11437274089914821238809),(297,16912687228),(298,15237402456538739040278),(300,2398315440155648008200),(301,108211478896886720404004943),(305,828762948898177174),(306,101167351799943),(308,101717107875892),(309,101717107744820),(310,136901614297140),(312,8301958157414907936913),(313,136901614182452),(314,11437373174605322534943),(315,16913465584),(318,257515709381291294091886379016),(319,136354877857879),(320,8707908163813708087502),(323,1040453567229984808),(324,14899699867),(335,103915996954781),(336,139100905971886),(337,711647910324084761),(338,103915459944500),(339,896316943107276935),(340,108202919607636519910301769),(342,84628017435291377369079833),(343,623988277361513036796581281932),(344,1130504672009945140),(348,132506655138011),(349,1044962122311327951),(352,108207678930658481849253958),(354,3837386685925652897799),(355,124830814715678308998627350),(357,68009641311112967805321352),(358,1013423726283374737),(359,116008275722372),(360,170159794741748499914795756004939950899208),(362,107599010100150317097787465),(364,13208364209366677250121),(365,1459221260285812740),(366,614085967448978313798688637076),(367,7895918115861831000198),(370,89464311009554755215458329),(371,205551321079565893028059268230097196490760),(376,255041944922882352690147565590),(377,76171219038349435975893189),(378,9261337509272361509036),(379,232759023736076107084845989908),(380,67103315912816914783772817),(381,72846267133972642369028230),(382,1035945575462789254),(384,7261652338798631522688506327220294),(385,138003474841748),(386,1712335),(387,99136381680793537099407385),(388,138551150108828),(389,812186592599971412728172576772),(391,139104395993269),(392,8053768216),(394,131951194325124),(396,113809252466820),(397,4503160452175239148923871818842257),(398,72845898136035275568423069),(399,15973753051),(402,12618036865013211799574),(404,881448370804924729788666880045),(405,136347764326487),(406,136355548954711),(407,139103657705574),(408,824258248953766023),(410,7895909108658213396501),(413,14499438108649850052614),(414,1823994134176776196),(416,10330568530181138620436),(417,66498484090639526938181777),(418,2072783),(419,10330613570575056158737),(426,2292169798806289013269453636509704),(427,100617462030486),(434,131956026753228),(439,9187564042126802657476),(440,85770229178396),(443,68312352539015470499979442),(447,9297807599670575439881),(448,1540282755446259734),(451,121509860581509),(452,6936696433976968110220),(453,11437373174605322559519),(460,8892371100950639263949),(461,1818843),(466,10268442696),(468,16980222140),(469,2454463750953809491419386186244118),(471,828761849185288349),(472,596756318056275521535634677900),(473,89464237222577361335427080),(474,29962032558117612831505744547553486302732116762642),(475,99135754568063921825587208),(476,72845344589573134576918664),(478,9150634525732254580777),(481,136905372401833),(482,1013431426018943109),(486,99139185689483229163495449),(488,124825649627337670324174870),(489,1139543211977056444),(490,12617996332615759814681),(494,1017928976788996268),(505,117658012811350),(509,1117015317564457080),(512,1085491220020060320),(519,15436906723),(521,1135006621899997308),(523,138555176222792),(524,1032518465439133596883513319444),(525,8892371100950639263808),(526,144296838723706290205792430200727596605444),(527,139104395845791),(528,16710811720),(529,16711123016),(532,16710696984),(540,16710893640),(542,1085495067505451184),(543,83571205922840),(544,1080930438539386967),(545,100616656429108),(546,126458199482487),(547,16912449560),(548,139103255052384),(549,6937173413731375961323562964074583),(551,16711123008),(555,136904768413748),(559,1135044011402985568),(560,136905305538657),(561,8154442778558623580184),(563,250085952787434856848778534932),(566,4482878044082744748514611005898892),(567,136904230830166),(570,15503990991),(571,8892344075503711551645),(573,1139532216121606172),(574,1139547059999326328),(580,13134545706772720951337),(582,981900731069595794),(584,31435650370187261385031688),(586,136904768299060),(587,10537312308),(588,1040432131384615062),(589,12618104421206980812825),(590,16913399905),(591,124809335308436),(593,93696104744499372198453273),(601,139104328851662),(602,309503145738019844644566908948),(603,1648379043718479918),(604,124809335308309),(606,702640711069343769),(608,10330568530181138620424),(609,2150190453584585897409895756611588),(616,932333094467453073),(618,1376296),(619,136901479809076),(620,8892402627798036652237),(621,828757449729155124),(625,14942159953224739758086),(628,28412966809682178847457288),(629,101167351906356),(631,56825417196149820548546612),(633,6936804526965497307188),(637,1842008532686258180),(649,1787965337157812228),(656,14905446628856040955950),(665,1035923583082487951),(669,1783483730447679532),(670,16980517021),(688,507587455961990950708201242668),(689,8412679160296561352741),(690,1008926177124515936),(691,14352044320389790793794),(693,1126024165750956215),(695,3383607),(696,3547445),(700,725166955476254736),(704,3514649),(705,3547417),(706,3416349),(707,16980517069),(709,1013432525396312088),(711,100617461899414),(712,11363649245956354228265),(715,3481897),(716,119687567288493311217205314),(717,3547433),(719,8264573720276410548248),(729,16912425073),(730,10367592619970448998420),(734,3547447),(735,990907379897245829),(737,931007079248484318279851581481),(739,3252549),(740,11437373172956055117849),(743,3481929),(744,3514697),(748,14610298737421724516418),(750,8486331036855090659496),(751,299617157098853675141968347144),(752,3383639),(754,1121496924677243037),(755,3514711),(758,80273342496832),(760,3416421),(761,3481957),(762,1607802660835196936),(766,3481959),(771,1134987379439861884),(773,846777897163571353),(775,963850593599782998),(779,1085495069048963248),(783,684627416702812184),(784,1008886589873487968),(792,657604719426961424),(798,16980385951),(800,5608368697541545656344),(803,711652310518341665),(810,981897982155882520),(816,3416373),(831,1693419988264484917),(832,711649014467035166),(842,2150190453584401461496005454520324),(843,1035941177416278183),(844,15237474523479968129046),(845,68915560935102388437680265),(847,299616552193145467007030992916),(848,8296352310013454361379438493581316),(849,569520426900938313425690534038),(850,6567788573550717616156),(851,1080963424491937820),(852,131949516038174),(853,1085491220019667089),(854,132506655137951),(858,1117012568181407864),(867,9187163178317713408024),(879,123710025072775),(884,126456051982423),(889,16980345005),(896,6678424000340991131676),(905,2072798),(906,31133566520765789206003734),(908,132506655170758),(910,9335183037310225391812),(914,1116972980930379896),(916,138553766912117),(952,1067478469435760772),(957,12618036868861838114889),(961,139100905914525),(962,3579060201952221798408),(963,12618009843414641926169),(966,292172589650934328110566522900),(967,544759509646406076895413289100),(968,1540282755446104086),(970,16980476124),(972,31133418915280303409061913),(973,11363568183911840456729),(975,16710697024),(976,1139514621923090613),(977,8053653528),(978,16980345020),(979,139104396026076),(982,16779190503),(983,16980517095),(985,14905446628856175190060),(986,1135026966690889852),(987,103366442524819),(989,9298185943824139755625),(992,1139543211775852725),(997,3383655),(999,76171219011327288455856332),(1002,1337602078234935316),(1003,139104060145821),(1004,828762948696875143),(1006,1121496924677243028),(1007,11363716799950899028004),(1008,828762948898160788),(1010,9335137994714465509540),(1013,1818735),(1014,5608458752490387791896),(1015,28412966809700322802835487),(1016,16845750444),(1017,28412966809694825110355993),(1020,60819442201985711515046592591381970990),(1023,10330505479785952755729),(1026,13208332683068834390054),(1027,828761849185280148),(1036,1261089811427696662),(1037,2072814),(1038,122609238007872),(1039,12101951365465422479368),(1043,12618104435500632293398),(1045,89464237222577360865640456),(1046,7379409246058533036055),(1047,89464237222577360865640473),(1048,69520023853916902883917977),(1049,53199193175658590463164552),(1050,15973728443),(1052,136905304703072),(1053,138555176222816),(1057,1085498367650930864),(1058,113260906135695),(1059,6678405983748827086872),(1060,139101912424544),(1061,62870636662092569238446216),(1064,66497856833787026402869393),(1066,15100477526),(1067,16779059359),(1068,123707272921142),(1070,995397782700515474),(1071,1040432681274720431),(1073,1139548160853319868),(1075,130857387475110),(1082,107603142224867673034735652),(1083,4624934140076169162931527503552660),(1084,71939277558301698171330705),(1085,8264965591174996852832),(1086,123705259655192),(1089,16175055020),(1091,1130533264211607716),(1092,14899593388),(1100,1072111388945103174709446737928),(1106,1117016417612955768),(1107,119860593524800),(1110,1261083213888143380),(1111,10330505466592283009046),(1115,16175128798),(1118,9297983259302731743356),(1119,1040432131183337622),(1120,137455128600798),(1123,257506036793989630105254789128),(1124,257506036793989633953746812936),(1125,1085495069048881318),(1126,16912425057),(1128,139104395911375),(1129,16779190447),(1130,981902380337037398),(1131,8892344075504718160017),(1138,1130534363924848806),(1140,1071984270166966470),(1142,19647073881740212246355976),(1143,1135017063770292289),(1144,15503966383),(1145,4624854909797813294788254985568404),(1147,131949784735808),(1150,16778649767),(1151,1139548160853319900),(1152,10330505479785952739345),(1153,1085497268072390820),(1155,136905372770488),(1156,62871780364728738858016904),(1157,52896666541324006669254792),(1158,136355548766273),(1161,9150296695277598482455),(1162,272378244514564324466885181462),(1165,14899617967),(1166,1035925232349929606),(1167,15200585535083281694728),(1168,8449437547608159789189),(1174,139104395698333),(1175,16710893635),(1176,8264843959344669401113),(1178,16175055023),(1180,1544801200561356904),(1181,10330568516987066195975),(1183,8892344075504718184593),(1184,16710893632),(1186,138000991568022),(1189,93091567993669817861308421),(1191,16175079631),(1192,702645111263600673),(1195,139104396026044),(1198,15973752991),(1199,16174932127),(1200,65894058146376852752597022),(1201,124809201172684),(1204,136901412257846),(1206,139103053660188),(1207,125908712800453),(1216,9150485859658302169097)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742937,get4 s2742937 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742937 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7e2112c22503f1 0x5e40fc4227844e 0x5f60be81f882f3 0x9e213dc23104f5) (w 0x8c40c042798462 0x61611881848303 0x7e211ec23d03f1 0xa7c0fc423f847e)) (q (w 0x13fe3ee81f8853f 0x7e206bc0d703f1 0xa840fc4505900e 0x141e3d081f88543) (w 0x7e2287c69b03f1 0x5840fc43af875e 0x146643b81f882c3 0x7e2292c8f303f1))) (q (q (w 0x1f840fc45279242 0x14b62f281f88a57 0x7e2298c5bf03f1 0x1a9c0fc45498b1e) (w 0xd5e1ab81f88abb 0x7e22afc7c103f1 0x12640fc4569908e 0x3e607c81f88933)) (q (w 0x7e22b6c70103f1 0xc3c0fc40ad815a 0x236118808c861f 0x7e210fc21f03f1) (w 0x77c0fc401d803a 0x15ce30581f883bf 0x7e2118c231055d 0x1edc0fc42af8662)))) (q (q (q (w 0x25e04b81f88663 0x7e211dc23b03f1 0x104c0fc426384c6 0x29e05381f88827) (w 0x7e218dc31b03f1 0x12409e40b7816e 0x11fc38e8862827b 0x15d6025842083f3)) (q (w 0x129c27083270859 0x1626051894a8aef 0x1636005800712c1 0x163e14f885101f1) (w 0xa7a1a0c3410e09 0x1de218dc31b024e 0x1686013859d8aa6 0xca223bc14f08ed))) (q (q (w 0xfdc29f41d583aa 0xf9c38a43298a52 0x129c13b40d181a2 0x106c381453f8962) (w 0x1c14232846b0df6 0xf04453441b82ba 0x11b408b44658796 0x168e2da80ea88db)) (q (w 0x1d222d2c2ff0841 0x11ee14b829508f6 0xfca2d6c5530e75 0x9c0f045b583c2) (w 0x16fe01387468b77 0x11ec37b45bb8b76 0x175e2a686f88bab 0xf7c4b184a50501))))) (q (q (q (q (w 0x1c1a1efc3db078e 0x152c0f08559004e 0xdcc246454b8722 0x175c3ab448d86ea) (w 0x152c1c885d78892 0x32c25a454b873a 0xa9e01c82a6896b 0xe743aa85a10e09)) (q (w 0xe441d1854b0e8e 0xa7405084b48bb7 0x24ec0d645e38282 0x9b40ef416f82de) (w 0x98413d8496835b 0xf6427b84f905ba 0x5ee0bd824683bf 0x45a13dc3d90685))) (q (q (w 0x1cda16ec05b0166 0xe7c2df4343873e 0x17ae25883648bcb 0x8e22ddc39f0b75) (w 0xdb419245f98196 0x92c04580cd049e 0x93e112825e819b 0x176410085c70025)) (q (w 0x109c27a85368027 0x19b2100c4a508fe 0x12c39e811b125a 0x11fc0c484850e56) (w 0x1cec28d83f30c9a 0x19b41ed87a5073e 0x1214395804b0236 0x1cf41cf873b0312)))) (q (q (q (w 0x146c1f9864d08fe 0x3c420e882a86db 0x10542fb85830b36 0x1d0402587d70942) (w 0x146c1f9864d0e1a 0x57439f84550816 0x524210816b0a1a 0xfcc326839f0e76)) (q (w 0xa4c147828d0a36 0x1062147c2950cda 0x28c0b9857d0baa 0x255c39e8455051e) (w 0x5240ae873f051a 0xfcc326839f0e76 0x11410d428f8a36 0x15d410d40458146))) (q (q (w 0x19341cf873b0292 0xa3e147851b07e6 0xa4e0d589570ac6 0xfcc14983db0669) (w 0xcd2149c7a50a36 0xa4c28d83f3125a 0x294091428f851e 0x58c2b180a5894a)) (q (w 0xa3e1b681ab051e 0xfcc32680a50311 0x6ac1cf873b0a36 0xf7a052c36d051e) (w 0x94434283d7083e 0x1cac17285930ade 0x63c05281630bb6 0x62422b81230dc6)))))) (q (q (q (q (q (w 0x1cfc0d5836d051e 0x146c1f9864d02ba 0x1252052c39f0e76 0x94626a8123890e) (w 0x17543d2428f814a 0x21d2149c28f051a 0xc0c2d785350be6 0x7c010823508a6)) (q (w 0x614205850d0e56 0x57439f873d0b4a 0x13540f786e3043a 0xa4c3d281db014a) (w 0x135405d8163051e 0x107c342401f814a 0x6162d5856f0946 0xf1c19a88d50466))) (q (q (w 0xa4c00f83db07ae 0x145c0b1828f043a 0x7bc371815d0e7e 0xfcc32680a509aa) (w 0x145c0c2401f8a36 0x7bc371815d0e7e 0xfcc32680a509aa 0xde43f241858a36)) (q (w 0x14340c2823683b7 0x1b8c10e847b066a 0xf6c28d83f303de 0x1cf41e383d711aa) (w 0x29426a801f03b6 0x29426a8487092a 0x76e1e184d4803f 0x132426f833f0e25)))) (q (q (q (w 0x83c046828f891a 0x121c0ae840f0396 0x1dc4255812303de 0x14d405284d50746) (w 0xdcc1bb408d803e 0xa0c11b8501030a 0xfcc3c181cd066a 0x7bc371821d0a36)) (q (w 0x1cf4286815d081e 0x14e405284d50246 0x7c29a84ad0956 0x8bc1478500830b) (w 0x72c107808d000a 0x103c29a84ab030a 0x48c0f7848702ba 0x148c05284d5003e))) (q (q (w 0x1414687a4800b 0x29426a801f0176 0x179439d40058dee 0x146c00287450ab6) (w 0x4742c740058dee 0x2361ca85b4803f 0xa2a052c17909a9 0x13e412140bb844e)) (q (w 0x94c013808c823b 0x5ac3ea83b2811b 0x5e60de84d48247 0x61622c846b0ed1) (w 0x89412f819d053d 0x13c03d41bd84d2 0x3540fa868100b6 0x6f4418825f01b2))))) (q (q (q (q (w 0x35c112829f09d6 0x9ac112857304d6 0x92c2b680d70c56 0x16c00c890a845f) (w 0x13fc282861f01f2 0x135c12f856901ba 0x90e112826d02c2 0x7c4129c50f00f5)) (q (w 0x16c07c806d033a 0x15a430f84db0a4e 0x98412f80e101ba 0x1ac0d441f1844a) (w 0xff417c8129038a 0x77c47e80b68507 0x18414181df87b2 0x99c09284d10caa))) (q (q (w 0x14c1d6428b844a 0xa3e036805b00f6 0x47e1ff8387023d 0xb8c029823d0045) (w 0xe1c32a83ad022e 0x6403e402380b6 0x7c0878305048e 0x47c18d81210046)) (q (w 0x15a430f805b0382 0xa2c07180e101ba 0x254412181f104d2 0x52c11786470c4e) (w 0x89420181430276 0x153432c4019825a 0x18f4223839f003f 0x1fa011c0190c9e)))) (q (q (q (w 0x1b1c00f405386c2 0xe6c005401f8496 0xb2c04086df06b6 0x7cc1dd854680ff) (w 0x2dc089878f0dbe 0xf3c004807906c2 0x14a40054079892e 0x8640f983490a8e)) (q (w 0x17c03086df11ae 0xf3c03f807900fa 0xcc01c802f00f3 0x189c00f8639005f) (w 0x18ec09886410272 0x4b400c864f0046 0x17c1c4846c8067 0x195203fc1c7054a))) (q (q (w 0x7cc1ad8361063e 0x86205bc07b00fa 0x1ec03e80b706ce 0xfc4267834880f7) (w 0xa7c32a81e506b6 0xf3c08a81d7073a 0x16c30f808f0122 0x15a03dc07b00c2)) (q (w 0xa02bc64f073a 0x193c03d8057071e 0x1c432a405780fe 0x151c03dc5290fe2) (w 0x196001806507de 0x9c403d858b0a8d 0x1d4032861f011e 0xcc2b4807f00ae))))))) (q (q (q (q (q (q (w 0x1904327812d003e 0x189c09886390032 0x7e011863b0272 0x73430f808f0175) (w 0x67403f84f3023a 0x15a412784eb037a 0x9a43ec82690c72 0x4c409c8627003e)) (q (w 0x4b411280230c76 0x85c4228156803f 0x15418a86210632 0x13ac12f80d50886) (w 0x9ac06b8019044a 0x1a02011c01f055e 0x1522019c6310272 0x35c221803301aa))) (q (q (w 0x8e00f8023055e 0x4c4019c3a10d0d 0x15600f80d70032 0x7a019c0d70065) (w 0x20cc2ee40578742 0x16c027883104be 0x15c33786330c42 0x9ac11280d901aa)) (q (w 0x8c02a80330272 0x15240968019003e 0x1b42994019803e 0x1a941fa812906ae) (w 0x89412584bd0cba 0x6409f8135025a 0xfc4029858c803f 0x7d40fb854507da)))) (q (q (q (w 0x89435181a9123a 0x1a8c151812d04ce 0x6409a8225003e 0xc401a80788047) (w 0xa8c0118267054e 0x6409682250d46 0x77a00fc357003e 0xd5c141856500c2)) (q (w 0x99c09284d709a2 0x7c33786330d0e 0x514074812d044a 0x6409f81350292) (w 0x149c0368252803f 0x89412e891d0352 0x21ec02d80b301c2 0x9b448d828e8047))) (q (q (w 0x5ea018c22504be 0xc4019c0f9053e 0x2cc1128023023e 0x8e071887b00b6) (w 0x8c13481bd09e5 0x19bc319868710f6 0xc541e786aa8047 0x3ec00340318c62)) (q (w 0xd61fa894f08ee 0xf1420383270a61 0x133c019404f800e 0x215c4ae84f7009e) (w 0xd402380b307ea 0xc4112812d07ea 0x7c01180e101ba 0x5140a48135027e))))) (q (q (q (q (w 0xc6096801901d2 0x133c1a4839d03c9 0xa7c1f8835b00e2 0x9c408a81d70b1a) (w 0x1a0416f808f0122 0x93a017c02f0006 0xbc13483af033a 0xa8c1c78225079e)) (q (w 0x4fc00f80230062 0x3a40a28149026a 0x2222017c12d0032 0x41407f403187ea) (w 0x71c1e583c1001e 0x72c42e8126801f 0xcc00780308067 0x154433a400f87ea))) (q (q (w 0x37433c800f0d56 0xbc25e865d0c7a 0x4d409f801f0046 0x6407481450292) (w 0x22dc13b400f825a 0x57400cc63d07ea 0x1aa4347401f801e 0x7c007815d026a)) (q (w 0x8c2ae86588047 0x8e084800f02ba 0x4440e684050511 0xa7c26d801b0a32) (w 0x2bc42f8315015a 0x894011826b0446 0x8e0078097025a 0x217c14f811d0a81)))) (q (q (q (w 0xbe112826b015e 0x39c01b803910cd 0x3c01184bf005e 0x217c1d74023803e) (w 0x8940118269005f 0x1fb431d4023801e 0xfc400682710266 0xa7c266854507da)) (q (w 0x354047821f0a4a 0x4b411280230112 0x8e00f800f012e 0xc609f81310c75) (w 0xce01881a70c71 0x8e00f80230742 0xf1408384cb1069 0xd602d82dd0222))) (q (q (w 0xd601a88f1053d 0x4e430f85690c4e 0xfbc007812d026a 0xcc01880e501be) (w 0xc600f802301b6 0x1a0415180b30069 0x39401980310c76 0x8c06d83ef01be)) (q (w 0x7e007812d003e 0x191c34381350c9d 0xc606d80e30047 0x1d54224854d0ead) (w 0x7c018815d0292 0x15642cf4031801e 0x8c08c80310cb2 0x7c007815d0496)))))) (q (q (q (q (q (w 0xc4135802e8063 0x1972017c00f044a 0x19ba018c1430276 0x35c018859f0262) (w 0xbc00f824b01d2 0x2544498864e8063 0x7c0178031006b 0xcc00c8034803f)) (q (w 0xa7a00cc00f02ba 0xf3c1ce801d117e 0x7c24c8097044a 0x7600c812d001e) (w 0x189c26884630b1d 0x42432785690296 0xbe011812d024a 0x13bc31080b304f5))) (q (q (w 0x18cc268805f0aca 0xa7c01781450292 0x78c45f812501f2 0x89400c801d0046) (w 0x1524007801f025a 0x524319400f803e 0x52c32740198c4e 0x4d432c401d828a)) (q (w 0x4fc32c401f8d1e 0x155c347402f8cee 0x156c3434031872e 0x9c34240318062) (w 0x1a1a018c6910062 0x9c0c48685072e 0x9b40f7890709aa 0x15641c786868073)))) (q (q (q (w 0xe434780270d0a 0xc634880310d1a 0x181a01cc5590e49 0xe4c01c4047804e) (w 0x183c2f6838f0c42 0x9c0024039808e 0x6600e8018808f 0xe6200ec50b0405)) (q (w 0x11a40da404f8626 0x15605a811e80a7 0x40202bc517018d 0x5342c7405b88a2) (w 0x19624384d480bf 0x1352036c21309a9 0x120426a40718906 0x1e623c84d480eb))) (q (q (w 0x135203dc26f09a9 0x83c26a407d842e 0x22610684d480ff 0x1352028c05109a9) (w 0x5dc26a404d809a 0x24613484d4811f 0x1352056c19d09a9 0x5d426a40af8346)) (q (w 0x2de0d084d48167 0x135205dc27309a9 0x6ac0d440c78376 0x35e0d5818281ab) (w 0x123a06cc1ab0301 0x6ac24540db8356 0x37e0d5827881bb 0xe2070c4930769))))) (q (q (q (q (w 0x9ac2b940e78a9a 0x39c2f640f9844a 0x17b2073c39f0e4a 0x39c31080390aa6) (w 0xdac35086088073 0xbb43e580d300b6 0x240a02dc5e1036e 0x1fc0e640d38952)) (q (w 0xa5c079407f80da 0x129c170842c81cf 0x1ce42a686f481e7 0xe741c7872b004e) (w 0x65c2a686fc81ff 0xe3c18b804f065e 0x40607f845b073a 0x9c3bb854d0835))) (q (q (w 0x11ac08087450ece 0xc5c18980ff08b6 0x12c413b40ff871e 0xc5c027840d084a) (w 0x4061cf82e1089a 0x240431a807d09c1 0xa5c11985b10b02 0x2641af86590e0a)) (q (w 0x127c083c5350ef2 0x58c052828109ea 0x11743ba80f3094e 0x1cdc0808769030a) (w 0xc5c189844d01fe 0xe741d083cb05c2 0x12e446440ff873e 0x1dd406d82070502)))) (q (q (q (w 0x12c17083170626 0x96c00941018e6e 0xa64086830d077e 0x16142f087cb0b9e) (w 0x15f42bd857f0ef2 0x26411f80f107a6 0x1c8c3b784030642 0x43e269804b05da)) (q (w 0xc341df83370025 0x17842e7810d0ef6 0x15f42bd857f0b0a 0x99a086c2ed01e2) (w 0x3bc0d880bd030e 0xc2c2e985830b36 0x27c04d84fb0b96 0x1de40128299021a))) (q (q (w 0x14d41b48375059e 0x134c087830306f6 0x58c06c82250202 0x3fc20884030642) (w 0x1c1417687230ede 0x196403486ed0096 0x1da41ce87370742 0xf2c170838f0e8e)) (q (w 0xce40094025873e 0x173c1b582a9061a 0x15ec2bf810d0f96 0x2643bc80f10532) (w 0x102424f853509a6 0x10b4215888701b6 0x18c0178677004a 0x174199805900c2)))))))) (q (q (q (q (q (q (q (w 0x3fc20884030642 0x1da417687230ede 0xf2c170838f0e8e 0xe7439b804b0e0a) (w 0x1dc1cf83a10cb2 0x4e1cf853f06c2 0x13a2012c4d30205 0x1661f083f51226)) (q (w 0x7740ac888710ad 0x164203888300ce 0x1dd41af84a70666 0x4c31a8145004a) (w 0xbb41d086590096 0xb841c787470ed2 0x1c141ce87370796 0x41c0524013873e))) (q (q (w 0x10b427a849f02c6 0xc4c25380750502 0xf2c17083a1062e 0x4c1cf839d0e6e) (w 0x4e1cf838f0206 0x4c027838f0205 0x362009c39f062e 0x10ac19981dd0036)) (q (w 0x192a012c35f094e 0x10d4180404f905a 0x20ea02ec4330862 0x32c00b4067808e) (w 0x1de25784dc802f 0x14aa04dc163018d 0x934066409f814a 0xe9c2eb8754818f)))) (q (q (q (w 0x36e0558038819b 0xa8207fc3f70ac9 0x40629183a911a6 0x23442c380ff0e25) (w 0x1be42a687570892 0xfdc38940b18162 0x7844688587114e 0x3fe0588559004e)) (q (w 0x2332083c0e90759 0x1e5207fc0b101fe 0x1c4c25983f70bd6 0x3fc381410d868a) (w 0x2c605885590aaa 0x782010c02101b1 0x3fe0588027071e 0x1d4254806d09c1))) (q (q (w 0x4461c780b0821f 0xb6a08ac3a10161 0x6e40b781730b96 0x101c087812d060e) (w 0x45e20882ed0162 0xd2c1b3837f0619 0xc8c0b88370823b 0x12c18381b9079e)) (q (w 0x220c08e810f022e 0x186c30c85830ba2 0x146c13b80b10cfe 0x7841768727088a) (w 0x3fc2a6876b0222 0x1aac31b411d8822 0x160c13a87ff0d22 0x13941c285e90b7a))))) (q (q (q (q (w 0x32c016851d09ce 0x111428d82770162 0x1dac08881e105da 0x209a08fc0ff0a9a) (w 0x3142bd85df0bc2 0x257c4b741218982 0x49607d8857110e 0x3fc28d82770162)) (q (w 0x43c1b38636824f 0x1a44090804b0092 0x5f42548127001e 0x146c13b80b11106) (w 0x4440f082ed088a 0x47407f854d0ed6 0xf2c4a787b4823b 0x9dc058811f0782))) (q (q (w 0x47e07f854d0a36 0x184c3e587eb05b1 0x47439487630a3a 0x1dac088844503c2) (w 0x153407f811f0dde 0x24404f8728823b 0x264309867f0a3a 0x48411c85e10096)) (q (w 0x1a4409a80c507aa 0x1bbc08e83e107ea 0x65c21f82ed023e 0x2c42a6876b0e72) (w 0x78408a844501fe 0x124316411d8222 0x45c1a58367061a 0x18642c185d11106)))) (q (q (q (w 0x9dc058867f0c36 0x1bc422280ff0a36 0x78417681150c8a 0x1bd437e845b0222) (w 0xb428e4117823a 0xeaa016c45b0db6 0x2c4203810f025a 0x47e07f851b04ee)) (q (w 0x14a402482c7123d 0xd7c1b388a70c5a 0x31408f834b06b2 0x45c0be81270cfa) (w 0x12a422d82ed0162 0x191438385031106 0x111408a86f50dfa 0x9dc08e811103c2))) (q (q (w 0x119208bc0ff0a36 0x4740588117129e 0x45e07f851b04ee 0x7a4186825b00b5) (w 0x1f2c0ca85d105aa 0x184c30c85f10bc2 0x102c22d82ed0c2a 0x16cc08b86fb0a3a)) (q (w 0xb4125845b0de2 0x1bf432287070a06 0x111408a811d0dea 0xb607f811103c2) (w 0xfd433e893907a9 0x140c22d802d07c2 0x1c1c37e864505da 0x2c408a811d0dea)))))) (q (q (q (q (q (w 0x44422281e101fe 0x9dc45b802d8a96 0x196a02dc0ff0a36 0x127c04c83a10d3e) (w 0x78425f81fd05e6 0x1eec39483f50d22 0xd7c1e583ef0076 0x153402d83f10f6a)) (q (w 0x9dc058802d0572 0x196a088c0ff0a36 0x186c2c182ad0742 0x1ca408880790b86) (w 0x784348803b0a22 0x16c1f783f507e2 0x9dc058802d0e72 0xe742a680ff0a36))) (q (q (w 0x11cc26c405b8162 0x45e356867c8223 0x144408ec5df018a 0x4b432281e10096) (w 0xd7c20383a1071e 0x9dc15c8465114e 0x11c438385030a36 0x3fc2d9802d050e)) (q (w 0x47e02d86f50162 0x4b4322804b0239 0x144423884010742 0x185c0ec82f4823b) (w 0x7ac08b4121897e 0x199408a86450096 0x186c2c1811d079e 0xe3c0f085110a3a)))) (q (q (q (w 0x2c41438471023e 0xb42d9851b04ee 0x1bd407f87070a06 0x4842a0411780b6) (w 0x229c1af84bf00f2 0xae402d811707e2 0x146c13b80b1005a 0xbac0b6411d81fe)) (q (w 0x31424d83d50706 0x17c42f081150c8a 0x47428e86150c26 0x229c28886fb0642) (w 0x78401d867d0836 0xf841f783f507e2 0xb415c86f5022e 0x1bc428d82770162))) (q (q (w 0x16c38385030dfe 0xb6058839d01fe 0x16e3b580690ddd 0x24e23a809306c9) (w 0x3400580070071 0x1da005c359000f 0xb84012400d86be 0x56a012c4f50796)) (q (w 0x1dec278836b0b12 0x2dc072826280ef 0x3c32140b18122 0x3ec00340e58292) (w 0x1bc00340ff929e 0x1c1ac843c80df 0x45603a80a50aee 0x193a08bc3f7000d))))) (q (q (q (q (w 0xd7c003411d819a 0x230427a81210576 0x1a08fc2b907de 0x49e46881010652) (w 0x220c474807f0391 0x1e425f83f5106a 0x40408b407f8572 0xa82080c71311a2)) (q (w 0x45e4ab8127098e 0x12fc15c8111000d 0x12c1db80768223 0x134028831480ef) (w 0x4c61e380068253 0x14408980f70071 0xee41ec8061009a 0xdc1c6405180fa))) (q (q (w 0x2408240378d2e 0x1e408f40098256 0x41605788ca81ef 0x5341dc806f0101) (w 0x1bc1ae800680df 0x1be0a6807d0772 0x161c1fd4081807e 0xe4c48681138e26)) (q (w 0x1c428f411f8b3a 0x5ac08584888257 0x13dc01b89448217 0x38c4af854305f6) (w 0x84212403782ba 0x129447f84f501fa 0xff401b402188fe 0xd6c1b08006806f)))) (q (q (q (w 0x100423b800681c7 0x12c2fa40fd829e 0xf2400341338912 0xa6c29d413987b2) (w 0x47c382413b8522 0x47e1c9838f0eaa 0x15fc34a8597105d 0x3c423382d703a6)) (q (w 0x5ac099821b1192 0x154c32741338096 0x50e2a9876a827f 0x47c0a5c32b0e8d) (w 0x53e08f8102829b 0x30e0a482950185 0x168c2bd84f10d31 0x31414b850b0682))) (q (q (w 0x16fa0abc11f0e8e 0x6fc3554159823e 0x5b620183ac82b7 0x5be1a98147035d) (w 0x66a0adc2cd02b5 0x20ac02982ef02ca 0x165c00e83810f22 0x15ec2bf86610bc2)) (q (w 0x760b5804b0afa 0x284097829d05ed 0x5642ce4053818a 0x154c0a5412f8e0a) (w 0x56608f87050eaa 0x12ec08782d90ec1 0x1da407f854506be 0x15ec3e5807f1106))))))) (q (q (q (q (q (q (w 0xf840ac8737029e 0x3fa0b2c11f0e8e 0x1f4041888300c6 0x18d401f815306ce) (w 0x53c0b2813d01e2 0x2841f081590e6e 0x1c1432c802f0cee 0x1e405788e480c7)) (q (w 0x55c3b484bf1182 0x12d437680630d1e 0x1d1c33b802f0142 0x196408f8737029e) (w 0xf84382814d052e 0xf3c0e080fc80c7 0x3f60ac814f0107 0x8da09ec06307c2))) (q (q (w 0x15ec33085e10052 0x207a014c0ed0afa 0x12a4059842d0696 0xb443b08075021e) (w 0x2ce269872305da 0x12fc15c81c91195 0x2cc3b48079015e 0xe2c376888300da)) (q (w 0x15ec2bf856f0b9e 0x196406287370982 0x53408f87470e0a 0x5fa036c159029e) (w 0x7c036898106ce 0x53c031813d0d1e 0xf8438281590cb2 0x1b61e6888680c7)))) (q (q (q (w 0x215c2e784a90ed2 0x58c2bf88830d5a 0x46c12c80f10ec2 0x1d1c33b802f0142) (w 0x12c1f08705023e 0x53c32c873700c6 0x2ce1f080fd02b2 0x1d840b180d30ed1)) (q (w 0x12c08d825905e2 0x1cdc0318883018a 0x196434783e1029e 0x47c3a387050166) (w 0x9429486b481a7 0xecc3b0894f0a86 0xf3c46b8635040a 0x15fc2cb80d30cee))) (q (q (w 0x12c059868f055a 0x53c3a383e100c6 0x56432c811f0e6e 0x1ab43b440258e0a) (w 0x17843cd877b00c7 0x1a3c2be857b0cc2 0xbc050805301e2 0x1cdc0a787470cee)) (q (w 0x5340ac8659023e 0x3f2059c0250e0a 0x2ce059815907ea 0xe2c03c81050dd9) (w 0xba4176856f0ed2 0x31426084e90af6 0x1d1c059868f003e 0x196408f8737029e))))) (q (q (q (q (w 0x1d82069c0250e0a 0xbb43b4801d0e32 0xab401e84e905d2 0x2cc347801f018a) (w 0x53c3a3876f01a6 0x196408f87370e0a 0x56a00ec025029a 0x14c17b868f017a)) (q (w 0x1d1c33b802f0142 0x1c140a68297023e 0x196400e8981004a 0x542012c159029e) (w 0x940aa83b9114a 0x2604025836700fa 0x1cdc0ac801d007e 0x1d541ce814f0cb2))) (q (q (w 0xf8445b401d825e 0x103c2b581cc804b 0x123426387a70de6 0x1ebc1a2881b08fa) (w 0x72029c5870a46 0x7609787550742 0x11a041c3f50105 0x1c1a059c01d023e)) (q (w 0x34e2f180cb05e2 0x117a07ec0b30939 0x3f607e801d0166 0x72022c1690089) (w 0x3f607e8105873e 0x1d22097c3f30c99 0x11c3b54005800a 0x4f600e811f02ba)))) (q (q (q (w 0x1c1a06ec0dd0a3d 0x47c37b414d8166 0x53c1cf85ac829f 0x53e00e811f000a) (w 0x1c4b7849f06dd 0x1bba0a8c0fb12be 0x55600e811f008e 0x1e3203dc07b0a3d)) (q (w 0x20431641578196 0x70c2c0834701da 0x32c37f81190382 0xf9c09b85f88103) (w 0x1a040c0810cfa 0x3b62cc832112be 0xfc024806f0c59 0x13a428980ec8233))) (q (q (w 0x87417680fd00ae 0x274051814f0196 0x13141ae887881db 0x13440e800705fa) (w 0x51c316806f00a2 0x740ae811f025a 0x46407681c101fa 0x26437f82ff0382)) (q (w 0x14bc06986650102 0x740ae86fd05da 0x26a026c0fd029e 0x18b409d87df00fa) (w 0x10c0c381930ae2 0x1fcc2f4803f0092 0x19f41f387870f0a 0x1994040809d009a)))))) (q (q (q (q (q (w 0x1bfc36d82ed01a6 0x1ec04586f90dfa 0x3f4032814f02ba 0x534285852f003a) (w 0x741cf801d0f3e 0x14a42b080068087 0x150c26281cf0ee6 0xf942a288830e26)) (q (w 0xacc15a83e107c6 0x3f40a481570472 0x740ae86e90116 0x47c033814f0196) (w 0x10c0a7813d05da 0x1bc31b404d803a 0x31a033c03f0092 0x9544448257039e))) (q (q (w 0x15ec49a856f0bc2 0x19c27480ef07c2 0x1dcc17680cb0382 0x1a441f387ee80cf) (w 0x20ec33c814900ce 0x3f402680a30166 0x4f417882ed043a 0x32c00e815d0dd2)) (q (w 0x72026c043029e 0x1ba026c04d0846 0x642c081c1115a 0x12d42d880350046) (w 0xa5c06580e901ce 0x19e2a98042806b 0x5440281930411 0x16ac2fe82bf0ffe)))) (q (q (q (w 0x9542dc85c10af6 0xbb406587b30b92 0x18ca00ac21d00ae 0x13a401f804900de) (w 0x1be0e0888307c2 0x170411a81d1057d 0xadc2db856f0cc2 0x73c03786870946)) (q (w 0xcec19e85a7002a 0x32c10e84d300ae 0x19bc3a7809d0146 0x137a00ac2ed0142) (w 0x14400384c506ba 0x8c00c81c100fa 0x1d343378015025a 0xd404c80a100ce))) (q (q (w 0x22c07e806501d2 0x740ae814f0dd2 0x5602182970a16 0x541d185530e59) (w 0x560268043003a 0x54372855302aa 0x19403d81050086 0x16a00ac01d01fa)) (q (w 0x1a44b44019808e 0x10e1cf874c806b 0x13600e815d0df9 0x15c42e885e700ed) (w 0x14622e86010bfe 0x15e003896f06dd 0x53c02680690db5 0x154c09e4065802a))))) (q (q (q (q (w 0x154c02d406780ca 0x46c331853d00df 0x19c03489070dce 0x53c00e815d01fa) (w 0x5403280df0096 0x574021406581d2 0x19401a8043803a 0xd600a814f003a)) (q (w 0xd40ae83a30e61 0x241c0af4065803a 0x1b84242851e80cf 0x37c0a78067002e) (w 0x5400e80fd006a 0x8200bc06501d2 0x741ed87d70556 0x1d2a010c0fd094a))) (q (q (w 0x24bc00e4035873e 0x159c1b586a080cb 0x6dc18585c50b96 0xd3c1a685e10b9e) (w 0x3c40d7857b0afe 0x2840a08133008a 0x19e176845d0096 0x1de383853d0cc9)) (q (w 0x53c00a804d00ce 0x7e4383407b81fa 0x173c0dc82d30df6 0x7409980f10afe) (w 0x1174025814f01fa 0x50403b4081802a 0x20405080768137 0x3f403d828d0136)))) (q (q (q (w 0xec40034077809a 0x99c18e822a80f7 0x7fc085818705a6 0x184108807b0df6) (w 0x15e4003813906c6 0x18b433280fb12be 0x5bc01480bd0cfa 0x1174025801701fa)) (q (w 0x53c00a879905da 0x257c09c815080f7 0x20633e86650df6 0x12dc2a080bf0921) (w 0x166402882d90976 0x3ec4af80070642 0xcec28986030cfa 0x7fc0c3818b0322))) (q (q (w 0x264051809d0102 0x12c269806700f6 0x145400e80fd002e 0x54026879908ba) (w 0x14603b850b029e 0x3cc1b1821501b1 0x11fc01c800700d6 0x2a407d895f0af2)) (q (w 0x199437d862d016a 0x3f400e80810cfa 0xac261406b802a 0x165406086610be2) (w 0x62c10583b3118e 0x5bc035816b03fe 0x117402580fd09a6 0x54026879905da))))))))) (q (q (q (q (q (q (q (w 0x130c0ff402b829e 0x264051809d0102 0xa74148829b0056 0x3f4025807700a2) (w 0x540268799003a 0x1bc44a086ff029e 0xae00e879f003a 0x3ec00385870285)) (q (w 0x57407e802b12be 0x840a1404d803a 0x3141f380c30ce6 0x53c3ac804d0d12) (w 0x740ae802b002a 0x19cc29e8142809b 0x740ae804d0236 0xac00a804b01fa))) (q (q (w 0x14614a8066809b 0x8043d3841f019d 0x1dcc0b1868b0eb6 0x3f42a9825900a2) (w 0x1343cc804b0056 0x14600e814f002a 0x19e43d3841f12d9 0xd2c18e40678cba)) (q (w 0x26405a81af01b2 0x4e4003815101e6 0x1a4407d895f12de 0x12c23f80670042) (w 0x8600e80fd002a 0x843b1853d0ce1 0x1e640a4805101fa 0x13422e82ed0aa6)))) (q (q (q (w 0x860a780150056 0x15c40b386950b21 0xedc3fc40518b36 0x148402885d30c02) (w 0x28c27d833d0c12 0x4cc110818b0322 0x5ac20581ff0492 0x3f426980210a1a)) (q (w 0x145401581490096 0x134176801508ba 0xf8402e4021829e 0x25421b843b017a) (w 0x160c2f087cb115e 0xb240dc85d30b9a 0x117417680210586 0x53c0a4804d0a2a))) (q (q (w 0x860158017002a 0xe7c34340438086 0xcc27480c5009b 0x161c389884907c2) (w 0x1802019c0e90a7a 0x245421b80bd1132 0x15040b183e10976 0x13f420480f30a86)) (q (w 0x257c02b800709ea 0x11fc1cf868701f6 0xbb422e80350a2a 0x5400b804b0086) (w 0x7401080fd029e 0x13b40f6843a806b 0xf442e7832501c2 0xfa404e85e10f96))))) (q (q (q (q (w 0xa42bd857f07d6 0x31409a82ad09d2 0x20ec2858297006a 0x12c01584d30066) (w 0xbb400a845d0a2a 0x3f4010814f0086 0xb042a04029803a 0x2f402889450c02)) (q (w 0x102c22e82d1008a 0x61c28a82ed0492 0xce14b804b03fe 0x14418e85d30799) (w 0x117404c80a30462 0xbb4124804b03fe 0xaf409140358a2a 0xd8c0308139006a))) (q (q (w 0x5141cf86330cde 0x20ec14b8033025a 0x3ec4af80070b0e 0xa408d801709a6) (w 0xac02580210086 0x7407e814f002a 0xce026801c802f 0xb441f087131075)) (q (w 0xcc062813509d2 0x134c00e8029002e 0x84025802b01fa 0x53c02182ed002a) (w 0x23ba00ac02100ca 0x3ec4af80070b0e 0x3f400e83a30056 0x14f44774017802a)))) (q (q (q (w 0x13c1f380c30cd6 0x3a41d180170d06 0x3f4015814f002a 0x5421c4017803a) (w 0x196a00ac017003a 0x5432240178aa6 0x5a010c01d074e 0x841d380150166)) (q (w 0xe7c08e4017803a 0x7408f8015002e 0x5e056825e802b 0x4c2005c35f0015) (w 0x11d401d401d87ae 0xa6044884a8043 0x230200ac02d0029 0x4441ac83f10242))) (q (q (w 0x98411d88bc8057 0x36a019c015044a 0x244058809f0476 0x1de201ac015044a) (w 0x45a01dc02d0726 0xee01d810d002a 0x10e01d802d0295 0x27c12f80b70825)) (q (w 0x11600a80bb044a 0x9f40c3803f02f1 0xd4422c82ed01ea 0x5244838777082e) (w 0x29441d815d0ed6 0x5406580710176 0x1402286ef0e0e 0x10c046865b0076)))))) (q (q (q (q (q (w 0x13620b8042808b 0x1e6413680330d21 0xec002804d00b6 0x1dac41d808d0cb6) (w 0x54022804302ba 0x5405d812a800b 0x10c02380048067 0xe4c02340058076)) (q (w 0x10e01686588077 0x332022c02d0e09 0x141d0837d0aa6 0x11e01683110e0a) (w 0x29c02f81290051 0x54c1fa8497079e 0x11c0214029802a 0x8a405582448087))) (q (q (w 0xa60718028808f 0x1c14026c5530009 0xe3c027c02d0eaa 0x11a028c02d0e8e) (w 0x3fc3474047802a 0x20641234057856e 0x75c1138285025a 0x7340df848d127e)) (q (w 0x131c26288a5022a 0x1f41b3810f09be 0x9542bd87ff0c6a 0x144065873705da) (w 0x3cc02b80430bb6 0xb40278075014a 0xac3b44057802a 0x13c016807500ae)))) (q (q (q (w 0xb4028837d0206 0x5b2015c02d0e0a 0x10c074805106fa 0xdf4010404f8bb6) (w 0x1a43b4804f0eaa 0x1cdc015804300a2 0x4c049802d0bb6 0x1a43b4804f0eaa)) (q (w 0x1cdc015804300a2 0x5e2009c02d0bb6 0x5405b809104ca 0x8403a81028043) (w 0xd4023823b0e4a 0x1bb411280a50122 0x8600a802d0026 0x15fc16385cf00d9))) (q (q (w 0x117406282ad0af6 0x494347402b85da 0x220c0be84a90056 0x10c010804b00b2) (w 0x176c39b805105da 0x1bb400780970ed2 0xb402687550026 0x1441be8103002a)) (q (w 0x4e0168705005a 0x4a010c5530dc9 0x13439d402b8726 0xd60158013073e) (w 0xae01a802b0ded 0x4a01ac5530239 0x4a021c01504a2 0xe7c01a40338066))))) (q (q (q (q (w 0x4c015837d000a 0x1a42a98438806b 0xac0198035000a 0x154c3a640338026) (w 0x574002839f0066 0xe7c01040338026 0x860098033000a 0x1bf2019c0130082)) (q (w 0x10c37a803580d2 0x84009815d0bb6 0x12015c02b0066 0xac010803391ee) (w 0xac4a080128057 0x8601086db0042 0x84009826d120d 0x1340194021802a))) (q (q (w 0x154441c402b8042 0x4c01580210067 0x4c0158941000a 0x4e00a8244800b) (w 0x2aa010c015092d 0x5405c402b802a 0x11e00a82248087 0x141a026c0150a09)) (q (w 0x54158404f802a 0x600a800080a3 0xeba02bc0150311 0x540b0405b802a) (w 0x17e00a824080bb 0x67a030c0150a59 0x542754065802a 0x1ae00a855e80cf)))) (q (q (q (w 0x6b2036c015061d 0x541984071802a 0x1de00a826a80eb 0x2ea03dc01504d9) (w 0x540184081802a 0x22600a808e8063 0x242007c015001d 0x5407c408d802a)) (q (w 0x24600a80e4811f 0x49a049c0150201 0x8c4764015802a 0x1de2011c0e90d0e) (w 0xb43aa40959076 0x26618480d4812f 0x17e03a805f0071 0xae01580430071))) (q (q (w 0x10e02180890025 0x35a03ac1d50411 0xb43b0404d809a 0x26e1c987048113) (w 0x4e002804d0025 0x17a026c02d0ee9 0x57402e825f0132 0x22202ec07b008e)) (q (w 0x44c3ba405f800a 0x9c0168089825e 0xfe40354099888e 0x161c4af801d000e) (w 0x1ae2ad8096803b 0x44c04ec38f0eea 0x9c01687470ef2 0x25a04fc02d0ef2))))))) (q (q (q (q (q (q (w 0x154c04f40a18aa6 0x28c1c780968147 0x25a052c02d0e8e 0x25a053c0a3073a) (w 0xb432c80a30742 0x235c1f080868147 0x608483cf0002 0x138c15f85a900e9)) (q (w 0x154400086770532 0x1ffc0758635065a 0x17042bd85ef0022 0xadc2a982550eaa) (w 0x1424205808b026a 0xb14217827f013e 0xbb407a81930196 0x1cdc22980a50146))) (q (q (w 0xb4376805f014e 0x1241aa82d08003 0x461768453028a 0x1d540e080830051) (w 0xa60748149005e 0x54c0df803f1211 0xd9c03e86ab05a2 0x168419685510eaa)) (q (w 0x1a3c00886350052 0x32c05387370002 0x29401686ed0146 0x6045805f013e) (w 0x4601c80510459 0x5e0468047002d 0x97a008c02b0021 0x10c02d8011016e)))) (q (q (q (w 0x400b808d008e 0x6002842f081e 0xae400588430f9d 0x2e0028079097e) (w 0x25c25f80150b39 0xb43b4874701ee 0xb43a3809d0002 0x5601685a10023)) (q (w 0x543aa83a10cb1 0xadc0424017805a 0x1f4347801f1302 0x2c03c84bf00fe) (w 0x3a4013832d073a 0x43b486ed002e 0xb400a87550022 0x1da4057825e8017))) (q (q (w 0x2c023808d005a 0xec3bb40018002 0x404081db0ab6 0x2c01d883a8017) (w 0xcc2a9800b8002 0x2c000808103b6 0x113c005c0450003 0x76c381854f0002)) (q (w 0x437c800b0102 0x262000c00b073e 0x284022400b8852 0xe92005c4290016) (w 0x192a008c00b0806 0x2e0058011073a 0x46000800500ad 0x2c00883a30b41))))) (q (q (q (q (w 0x5601683a30e0a 0xb400a83a30ea9 0x40138056802b 0x1bd44778017800a) (w 0x2e00a872d0016 0x24d400d80550005 0x8402d801300ce 0x403d804700c2)) (q (w 0x4e1ce800a8007 0x4c005802d0685 0x4e05084468017 0x22400ac553088d) (w 0x6e1d380970b42 0x34409780930029 0x19640ae8653031e 0x194432786430c76))) (q (q (w 0x6e00280010036 0x7422383a70141 0x6c00e8447027e 0x4a00dc00b005a) (w 0x1dc04783a7009e 0x196403880148027 0x6c01680130c9e 0x42d080568027)) (q (w 0x5740374015800a 0x2c00dc057002a 0x66200fc001000a 0x1b943aa802302ba) (w 0x2c025801f0043 0x1a4237401f8002 0x1b943aa815d0e9a 0x7c00b80208047)))) (q (q (q (w 0x4c005802d0096 0x1400d40178002 0x5c00e80230002 0x4009800b005a) (w 0xc43cc876a802f 0x15c00a815d0aa6 0x14a00dc0050002 0x314168401d80e2)) (q (w 0x5743a683930e76 0x1c443aa86871076 0x3c025801b0e96 0x6e0008005003a) (w 0x5400fc00300b9 0x74074805706fa 0x7a00ac0050002 0x6c00a8755006e))) (q (q (w 0x3a400b802d003a 0x400582ff0026 0xb402087048027 0xdf408340158026) (w 0xd436d40178022 0x4400b815d0002 0x2c00a86f905fe 0x26c1d640118026)) (q (w 0xc02e8000802f 0xb400e809b002e 0x4c008801501d2 0x15a001c00b05fe) (w 0x46002800100d2 0x1104009c02d0621 0x1dd200ac0030ea6 0xc32b8015074e)))))) (q (q (q (q (q (w 0x5742208774802b 0x5402b80110ece 0x400187530016 0x5740264011800a) (w 0x1941f380c90ece 0x1d7c32b801300ee 0x4e00286eb008e 0x1d9c3bb82e704c1)) (q (w 0x1dd40ae807b00e2 0x1c7c0488057005a 0x3a437580470ebe 0x1d4c00880130096) (w 0x14000800b0006 0x21f2001c0030e06 0x46001802d0742 0x1da434780250079))) (q (q (w 0x4e1cf800100d2 0x1a4009839f00c5 0xb442a88590002 0x4e00180110016) (w 0x352006c1fb0019 0x3ec13380730012 0x1aac0e281c70106 0x3140df88830d1e)) (q (w 0xb440c68059017a 0xbfc3b483bd05da 0x1b404a80470096 0xe7c3b087230806) (w 0xf72004c0050002 0x61c0d281b3001a 0xf8427a84f70896 0x253c2a287ad000e)))) (q (q (q (w 0x415c84bf008e 0x314260857b0bc2 0x1d1c00486ad0d1e 0xb43b08469071e) (w 0x2c008804b073e 0x4009800f0006 0xe7c0224007800a 0x132003c003000e)) (q (w 0xe0018007073e 0x1cea003c02d0f45 0x1402b872d0722 0x11843ab40098002) (w 0x241be802d0ef2 0x9c003800309a6 0xc2a880070012 0x1ce41c785ba800f))) (q (q (w 0xc2a88007073a 0xec0358002800f 0x15c2374009888e 0x62005c001000a) (w 0x1ac0ae800b06fa 0x400380030012 0x1402b80968017 0x156c001400d8002)) (q (w 0x3c2248756801f 0x372006c00d06fa 0x24006815d00f6 0xbfc00184d30016) (w 0x15440008005000e 0xb419640018006 0x1600180a509a6 0x6002839f0001))))) (q (w 0x40f34005808a 0x118437c4007800a 0x1c1be800309a6 0x12000c001000a) (w 0x1073e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h64 h81 h95 h96 h106 h108 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742937 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1193,Z2430,Z3792⟩,⟨Z404,(R u21 Z1462 21),Z2686,Z3968⟩,⟨(R Z666 u69 69),Z1822,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4074 u96 96)⟩,⟨(R Z930 u81 81),(R Z2192 u44 44),Z3437,(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1245 57),Z2580,Z3875⟩,⟨Z471,Z1533,Z2753,Z3999⟩,⟨Z761,Z1905,(R u57 Z3124 57),Z4096⟩,⟨Z970,(R u108 (R u106 Z2262 106) 108),Z3522,Z970⟩⟩,⟨⟨Z149,(R Z1336 u122 122),Z2639,Z3923⟩,⟨Z516,Z1659,Z2838,Z4030⟩,⟨Z790,(R u101 Z1987 101),(R (R u127 (R (R Z3259 u95 95) u123 123) 127) u128 128),Z4127⟩,⟨Z1041,(R u106 Z2356 106),Z3614,Z1041⟩⟩,⟨⟨Z288,(R (R Z1390 u95 95) u123 123),Z2659,Z3944⟩,⟨Z555,(R u106 Z1755 106),(R Z2911 u128 128),Z4053⟩,⟨(R u21 (R u1 Z849 1) 21),Z2052,Z3321,Z4145⟩,⟨(R u85 Z1111 85),Z2382,Z3716,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1205,Z2488,Z3825⟩,⟨(R u65 Z434 65),(R u85 Z1493 85),Z2693,Z3974⟩,⟨Z671,(R Z1840 u44 44),(R u57 Z2951 57),Z4079⟩,⟨Z941,Z2196,Z3465,Z941⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1271 121),(R Z2591 u122 122),Z3896⟩,⟨(R u106 Z492 106),Z1545,Z2792,Z4009⟩,⟨(R Z775 u95 95),(R u101 Z1934 101),(R u127 (R u121 Z3143 121) 127),Z4100⟩,⟨(R Z985 u81 81),(R u108 Z2266 108),Z3550,(R Z985 u81 81)⟩⟩,⟨⟨Z159,(R Z1340 u122 122),(R Z2645 u123 123),Z3927⟩,⟨Z521,(R u37 (R u1 Z1678 1) 37),Z2842,(R Z4035 u96 96)⟩,⟨Z796,Z2009,(R u64 Z3275 64),Z4131⟩,⟨(R u85 Z1064 85),(R u106 Z2362 106),Z3639,(R u85 Z1064 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1422,Z2663,Z3948⟩,⟨Z565,Z1765,(R u57 Z2921 57),Z4058⟩,⟨Z897,Z2064,Z3327,Z4151⟩,⟨(R u21 Z1133 21),Z2395,Z3724,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1218,Z2541,Z3854⟩,⟨(R u65 Z447 65),Z1507,(R u37 (R u21 Z2710 21) 37),Z3979⟩,⟨Z718,(R u37 (R Z1888 u5 5) 37),(R u57 Z3002 57),Z4085⟩,⟨Z946,(R u108 (R u106 Z2251 106) 108),Z3505,Z946⟩⟩,⟨⟨(R u65 Z117 65),Z1288,Z2607,Z3905⟩,⟨(R u106 Z501 106),(R Z1550 u96 96),Z2796,(R Z4019 u96 96)⟩,⟨Z780,(R u101 Z1941 101),Z3192,Z4107⟩,⟨(R Z1013 u28 28),(R u37 Z2287 37),Z3569,(R Z1013 u28 28)⟩⟩,⟨⟨Z179,(R Z1362 u28 28),Z2649,Z3932⟩,⟨Z531,(R u101 (R u65 Z1704 65) 101),Z2855,Z4041⟩,⟨Z808,Z2028,(R u64 Z3279 64),Z4136⟩,⟨(R u21 Z1077 21),Z2369,Z3658,(R u21 Z1077 21)⟩⟩,⟨⟨Z336,Z1430,Z2667,Z3953⟩,⟨(R (R Z591 u28 28) u44 44),Z1785,(R u57 Z2928 57),(R Z4065 u96 96)⟩,⟨Z903,(R u121 (R u106 Z2093 106) 121),Z3339,Z4157⟩,⟨(R u85 Z1156 85),(R u127 Z2416 127),Z3776,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1230 u96 96),Z2567,Z3863⟩,⟨Z459,Z1516,(R u101 (R u85 Z2736 85) 101),(R Z3987 u96 96)⟩,⟨Z724,(R u101 Z1894 101),(R u57 Z3015 57),Z4089⟩,⟨Z959,(R u108 Z2257 108),Z3514,Z959⟩⟩,⟨⟨(R u65 Z129 65),(R Z1312 u28 28),Z2616,Z3918⟩,⟨(R u106 Z505 106),(R Z1577 u63 63),Z2804,Z4024⟩,⟨Z785,(R u37 Z1961 37),(R (R Z3207 u122 122) u128 128),Z4112⟩,⟨Z1030,(R u101 Z2317 101),Z3577,Z1030⟩⟩,⟨⟨Z247,(R Z1366 u28 28),Z2653,Z3937⟩,⟨Z546,(R Z1734 u42 42),(R Z2906 u128 128),Z4048⟩,⟨(R Z824 u96 96),Z2045,(R u64 Z3283 64),Z4141⟩,⟨(R u85 Z1106 85),(R u106 Z2373 106),Z3665,(R u85 Z1106 85)⟩⟩,⟨⟨Z395,(R Z1441 u96 96),Z2680,Z3959⟩,⟨Z647,Z1813,(R u121 Z2941 121),(R Z4070 u96 96)⟩,⟨Z924,(R u108 (R u106 Z2154 106) 108),Z3417,Z4165⟩,⟨(R u85 Z1171 85),(R u127 Z2424 127),Z3784,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1195,Z2435,Z3820⟩,⟨Z405,(R u85 Z1478 85),Z2688,Z3969⟩,⟨(R Z668 u69 69),Z1828,(R u57 Z2947 57),(R Z4075 u96 96)⟩,⟨(R Z932 u81 81),(R Z2193 u44 44),Z3439,(R Z932 u81 81)⟩⟩,⟨⟨Z87,(R u57 Z1251 57),Z2586,Z3881⟩,⟨Z473,Z1536,Z2770,Z4001⟩,⟨Z763,(R u37 Z1906 37),(R u127 (R u121 Z3132 121) 127),Z4097⟩,⟨Z971,(R u108 (R u106 Z2263 106) 108),Z3524,Z971⟩⟩,⟨⟨Z150,(R Z1337 u122 122),(R Z2641 u123 123),Z3924⟩,⟨Z518,(R u37 (R u1 Z1666 1) 37),Z2839,Z4031⟩,⟨Z793,(R u101 Z1995 101),(R (R u127 (R (R Z3260 u95 95) u123 123) 127) u128 128),Z4128⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2358,Z3620,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z289,(R Z1391 u123 123),Z2660,Z3945⟩,⟨Z557,(R u106 Z1756 106),(R u57 Z2914 57),Z4055⟩,⟨Z883,Z2053,Z3322,Z4146⟩,⟨Z1129,Z2383,Z3718,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1206,(R u57 Z2490 57),Z3830⟩,⟨(R u65 Z437 65),(R Z1496 u95 95),Z2696,Z3975⟩,⟨Z677,(R Z1842 u44 44),(R u57 Z2953 57),Z4080⟩,⟨Z943,(R u108 Z2205 108),Z3467,Z943⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1274 121),(R Z2592 u122 122),Z3897⟩,⟨(R u106 Z495 106),Z1546,Z2793,Z4011⟩,⟨(R Z776 u95 95),(R u101 Z1937 101),(R u127 (R u121 Z3144 121) 127),Z4104⟩,⟨Z989,(R u108 Z2268 108),Z3563,Z989⟩⟩,⟨⟨Z161,Z1341,(R Z2646 u123 123),Z3928⟩,⟨Z522,(R u101 (R u65 Z1692 65) 101),(R u127 Z2849 127),Z4036⟩,⟨Z797,Z2011,(R u64 Z3276 64),Z4133⟩,⟨(R u85 Z1066 85),(R u106 Z2366 106),Z3641,(R u85 Z1066 85)⟩⟩,⟨⟨Z331,Z1423,Z2664,Z3949⟩,⟨(R (R Z588 u28 28) u44 44),Z1770,(R u57 Z2922 57),Z4061⟩,⟨Z898,(R u57 Z2076 57),Z3328,Z4152⟩,⟨(R u21 Z1140 21),Z2400,Z3756,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1221,Z2562,Z3858⟩,⟨(R u65 Z449 65),Z1511,(R u37 (R u21 Z2716 21) 37),Z3981⟩,⟨Z719,(R u101 Z1889 101),(R u57 Z3003 57),Z4086⟩,⟨Z954,(R u108 (R u106 Z2252 106) 108),Z3508,Z954⟩⟩,⟨⟨(R u65 Z125 65),(R Z1309 u28 28),Z2612,Z3909⟩,⟨Z502,Z1554,Z2797,Z4020⟩,⟨Z782,Z1957,Z3204,Z4108⟩,⟨(R Z1014 u28 28),(R u101 Z2304 101),Z3570,(R Z1014 u28 28)⟩⟩,⟨⟨Z180,(R Z1363 u28 28),Z2650,Z3933⟩,⟨Z532,Z1712,Z2859,Z4042⟩,⟨Z812,Z2029,(R u64 Z3280 64),Z4137⟩,⟨(R u21 Z1078 21),Z2370,Z3660,(R u21 Z1078 21)⟩⟩,⟨⟨(R Z349 u69 69),Z1435,Z2674,Z3954⟩,⟨Z618,Z1808,(R u57 Z2929 57),(R Z4066 u96 96)⟩,⟨Z906,(R u121 (R u106 Z2096 106) 121),Z3341,Z4158⟩,⟨(R u85 Z1159 85),Z2417,Z3780,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1235,Z2568,Z3864⟩,⟨Z460,Z1518,(R u101 (R u85 Z2742 85) 101),Z3990⟩,⟨Z747,(R u101 Z1896 101),Z3052,Z4090⟩,⟨Z962,(R u108 Z2259 108),Z3515,Z962⟩⟩,⟨⟨(R u65 Z130 65),(R Z1314 u28 28),Z2618,Z3919⟩,⟨Z506,(R u64 Z1615 64),Z2806,Z4025⟩,⟨Z787,(R u37 Z1970 37),(R Z3209 u122 122),Z4124⟩,⟨Z1038,(R u101 Z2322 101),Z3578,Z1038⟩⟩,⟨⟨Z284,Z1370,Z2655,Z3938⟩,⟨Z548,(R Z1737 u42 42),(R Z2907 u128 128),(R Z4050 u96 96)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2046,(R u64 Z3284 64),Z4142⟩,⟨(R u85 Z1107 85),(R u106 Z2374 106),Z3668,(R u85 Z1107 85)⟩⟩,⟨⟨Z400,(R Z1446 u96 96),Z2681,Z3965⟩,⟨Z648,Z1814,(R u121 Z2942 121),(R Z4071 u96 96)⟩,⟨Z926,(R (R u106 Z2168 106) u122 122),Z3432,Z926⟩,⟨Z1182,(R u127 Z2425 127),Z3786,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1199,(R u108 Z2462 108),Z3821⟩,⟨(R u1 Z408 1),(R u85 Z1481 85),Z2690,Z3971⟩,⟨(R Z669 u69 69),Z1837,(R u57 Z2948 57),(R Z4076 u96 96)⟩,⟨(R Z934 u81 81),(R Z2194 u44 44),Z3452,(R Z934 u81 81)⟩⟩,⟨⟨Z88,(R u121 Z1265 121),(R Z2588 u122 122),Z3889⟩,⟨(R Z484 u42 42),Z1543,Z2790,Z4003⟩,⟨(R Z773 u95 95),(R u37 Z1911 37),(R u121 Z3137 121),Z4098⟩,⟨Z980,(R u108 (R u106 Z2264 106) 108),Z3545,Z980⟩⟩,⟨⟨Z155,(R Z1338 u122 122),(R Z2642 u123 123),(R Z3925 u96 96)⟩,⟨Z519,(R u37 (R u1 Z1672 1) 37),(R u127 Z2840 127),Z4032⟩,⟨Z794,(R u101 Z1998 101),(R (R u127 (R (R Z3262 u95 95) u123 123) 127) u128 128),Z4129⟩,⟨(R u85 Z1060 85),Z2359,Z3632,(R u85 Z1060 85)⟩⟩,⟨⟨Z291,(R (R Z1392 u95 95) u123 123),Z2661,(R Z3946 u96 96)⟩,⟨Z558,(R u106 Z1758 106),(R u57 Z2917 57),Z4056⟩,⟨Z894,Z2054,Z3323,Z4148⟩,⟨(R u21 Z1130 21),Z2387,Z3721,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1214,(R u121 Z2516 121),Z3835⟩,⟨(R u65 Z440 65),Z1500,Z2697,Z3977⟩,⟨Z697,(R Z1843 u44 44),(R u57 Z2955 57),Z4083⟩,⟨Z944,(R Z2222 u123 123),Z3495,Z944⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1277 121),(R Z2593 u122 122),(R Z3903 u96 96)⟩,⟨Z497,(R Z1547 u96 96),Z2794,Z4013⟩,⟨Z777,(R u101 Z1938 101),(R u121 Z3150 121),Z4105⟩,⟨Z992,(R u108 Z2274 108),Z3564,Z992⟩⟩,⟨⟨Z173,Z1352,Z2647,Z3930⟩,⟨Z528,(R u101 (R u65 Z1698 65) 101),(R u127 Z2850 127),Z4037⟩,⟨Z805,Z2016,(R u64 Z3277 64),Z4134⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u106 Z2367 106),Z3652,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z334,Z1424,Z2665,Z3951⟩,⟨(R (R Z589 u28 28) u44 44),Z1773,(R u57 Z2926 57),Z4062⟩,⟨Z899,(R u57 Z2080 57),Z3335,Z4155⟩,⟨(R u21 Z1142 21),(R u127 Z2411 127),Z3763,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1224,Z2563,Z3859⟩,⟨(R u65 Z450 65),Z1512,(R u37 (R u21 Z2719 21) 37),Z3983⟩,⟨Z720,(R u101 Z1890 101),(R u57 Z3013 57),Z4087⟩,⟨Z956,(R u108 (R u106 Z2253 106) 108),Z3509,Z956⟩⟩,⟨⟨(R u65 Z126 65),(R Z1310 u28 28),Z2613,Z3915⟩,⟨(R u106 Z503 106),Z1558,Z2802,Z4021⟩,⟨Z783,(R u37 Z1959 37),(R (R Z3205 u122 122) u128 128),Z4110⟩,⟨(R Z1015 u28 28),(R u101 Z2310 101),Z3572,(R Z1015 u28 28)⟩⟩,⟨⟨Z184,(R Z1364 u28 28),Z2651,Z3935⟩,⟨Z541,Z1724,(R u64 Z2868 64),Z4046⟩,⟨Z818,Z2030,(R u64 Z3281 64),Z4138⟩,⟨(R u21 Z1080 21),Z2371,Z3661,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z352 u69 69),Z1436,Z2675,Z3957⟩,⟨Z621,Z1811,(R u121 Z2939 121),(R Z4067 u96 96)⟩,⟨Z922,(R u121 (R u106 Z2100 106) 121),Z3384,Z4162⟩,⟨(R u85 Z1167 85),(R u127 Z2418 127),Z3782,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z1239 57),Z2573,Z3866⟩,⟨Z462,Z1519,(R u101 (R u85 Z2745 85) 101),Z3993⟩,⟨Z749,(R u101 Z1898 101),(R (R Z3076 u28 28) u44 44),Z4092⟩,⟨Z967,(R u108 (R u106 Z2260 106) 108),Z3517,Z967⟩⟩,⟨⟨Z139,Z1325,Z2620,Z3920⟩,⟨Z512,(R u64 Z1626 64),(R Z2830 u63 63),Z4026⟩,⟨Z788,(R u101 Z1985 101),(R (R Z3210 u122 122) u128 128),Z4125⟩,⟨Z1039,Z2325,Z3579,Z1039⟩⟩,⟨⟨Z286,Z1375,Z2657,Z3940⟩,⟨Z550,(R u106 Z1749 106),(R Z2909 u128 128),Z4051⟩,⟨(R u21 (R u1 Z842 1) 21),Z2047,(R u64 (R Z3285 u63 63) 64),Z4143⟩,⟨(R u85 Z1108 85),Z2375,Z3670,(R u85 Z1108 85)⟩⟩,⟨⟨Z401,Z1447,Z2682,(R Z3966 u96 96)⟩,⟨Z656,Z1815,(R u121 Z2943 121),(R Z4072 u96 96)⟩,⟨Z927,Z2170,Z3433,Z927⟩,⟨Z1187,(R u127 Z2427 127),Z3789,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1200,(R Z2485 u128 128),Z3823⟩,⟨(R u1 Z411 1),(R u85 Z1490 85),Z2691,Z3972⟩,⟨(R Z670 u69 69),(R Z1839 u44 44),(R u57 Z2950 57),(R Z4077 u96 96)⟩,⟨Z936,(R Z2195 u44 44),Z3460,Z936⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1268 121),(R Z2589 u122 122),Z3895⟩,⟨Z491,Z1544,Z2791,Z4006⟩,⟨(R Z774 u95 95),(R u101 Z1932 101),(R u121 Z3138 121),Z4099⟩,⟨Z982,(R u108 (R u106 Z2265 106) 108),Z3546,Z982⟩⟩,⟨⟨Z156,(R Z1339 u122 122),(R Z2644 u123 123),Z3926⟩,⟨Z520,(R u37 (R u1 Z1677 1) 37),(R u127 Z2841 127),Z4034⟩,⟨Z795,(R u101 Z2000 101),(R u127 (R (R Z3263 u95 95) u123 123) 127),Z4130⟩,⟨(R u85 Z1062 85),(R u106 Z2361 106),Z3635,(R u85 Z1062 85)⟩⟩,⟨⟨Z293,(R (R Z1393 u95 95) u123 123),Z2662,Z3947⟩,⟨Z560,Z1761,(R u57 Z2918 57),Z4057⟩,⟨Z896,Z2057,Z3325,Z4150⟩,⟨(R u21 Z1131 21),Z2389,Z3722,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1215,(R Z2537 u81 81),Z3841⟩,⟨(R u65 Z443 65),Z1501,Z2698,Z3978⟩,⟨Z707,(R u108 Z1855 108),(R u57 Z3001 57),Z4084⟩,⟨Z945,(R u108 (R u106 Z2250 106) 108),Z3501,Z945⟩⟩,⟨⟨(R u65 Z116 65),(R Z1282 u81 81),Z2594,Z3904⟩,⟨(R u106 Z498 106),(R Z1548 u96 96),Z2795,Z4018⟩,⟨Z778,(R u101 Z1939 101),Z3158,Z4106⟩,⟨(R Z1011 u28 28),Z2276,Z3568,(R Z1011 u28 28)⟩⟩,⟨⟨Z178,Z1358,Z2648,Z3931⟩,⟨Z530,(R u101 (R u65 Z1703 65) 101),(R u127 Z2852 127),Z4040⟩,⟨Z807,Z2022,(R u64 Z3278 64),Z4135⟩,⟨Z1076,(R u106 Z2368 106),Z3656,Z1076⟩⟩,⟨⟨Z335,Z1429,Z2666,Z3952⟩,⟨(R (R Z590 u28 28) u44 44),Z1774,(R u57 Z2927 57),Z4063⟩,⟨Z901,(R u57 Z2083 57),Z3337,Z4156⟩,⟨(R u21 Z1144 21),(R u127 Z2414 127),Z3775,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1227,Z2565,Z3862⟩,⟨Z455,Z1513,(R u37 (R u21 Z2720 21) 37),Z3985⟩,⟨Z723,(R u101 Z1891 101),(R u57 Z3014 57),Z4088⟩,⟨Z957,(R u108 Z2255 108),Z3512,Z957⟩⟩,⟨⟨(R u65 Z128 65),(R Z1311 u28 28),Z2615,Z3916⟩,⟨(R u106 Z504 106),Z1559,Z2803,Z4022⟩,⟨Z784,(R u37 Z1960 37),(R (R Z3206 u122 122) u128 128),Z4111⟩,⟨Z1026,(R u101 Z2311 101),Z3574,Z1026⟩⟩,⟨⟨Z191,(R Z1365 u28 28),Z2652,Z3936⟩,⟨Z544,Z1728,Z2886,Z4047⟩,⟨Z821,Z2035,(R u64 Z3282 64),Z4139⟩,⟨(R u85 Z1105 85),(R u106 Z2372 106),Z3663,(R u85 Z1105 85)⟩⟩,⟨⟨Z353,Z1440,Z2678,Z3958⟩,⟨Z645,Z1812,(R u121 Z2940 121),(R Z4069 u96 96)⟩,⟨Z923,(R u121 Z2109 121),Z3385,Z4163⟩,⟨(R u85 Z1168 85),(R u127 Z2420 127),Z3783,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z1242 57),Z2579,Z3868⟩,⟨Z470,Z1532,(R u101 (R u85 Z2746 85) 101),Z3997⟩,⟨Z757,(R u101 (R Z1904 u69 69) 101),(R (R (R Z3100 u122 122) u123 123) u128 128),Z4095⟩,⟨Z969,(R u108 (R u106 Z2261 106) 108),Z3521,Z969⟩⟩,⟨⟨Z141,Z1331,Z2630,Z3922⟩,⟨Z515,(R Z1627 u28 28),(R u127 Z2837 127),Z4027⟩,⟨Z789,(R u101 Z1986 101),(R (R u127 (R Z3258 u123 123) 127) u128 128),Z4126⟩,⟨Z1040,Z2339,Z3610,Z1040⟩⟩,⟨⟨Z287,(R (R Z1389 u95 95) u123 123),Z2658,Z3941⟩,⟨Z554,(R u106 Z1752 106),(R Z2910 u128 128),Z4052⟩,⟨(R u21 (R u1 Z847 1) 21),Z2051,Z3319,Z4144⟩,⟨(R u85 Z1109 85),Z2379,Z3689,(R u85 Z1109 85)⟩⟩,⟨⟨Z403,(R u21 Z1449 21),Z2684,Z3967⟩,⟨(R Z665 u69 69),Z1818,(R u121 Z2944 121),(R Z4073 u96 96)⟩,⟨Z929,(R Z2191 u44 44),Z3436,Z929⟩,⟨Z1189,(R u127 Z2428 127),Z3791,Z1189⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
