import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2693879 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3441023) (lf 286727) (lf 286727)) (lf 417827) (lf 8486466157489704943750) (lf 57731273498697)) (node (node (lf 110511187370117) (lf 109961766567966) (lf 110511187370117) (lf 110511187370117)) (lf 90673421238059478307602444) (lf 14966972559) (lf 1657385142991847472)) (node (node (lf 117108525703317) (lf 136351522422836) (lf 117108525703317) (lf 117108525703317)) (lf 532533) (lf 66526426882121) (lf 3424531)) (node (node (lf 85837127663781805736280076) (lf 15301697636) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115691307167) (lf 6376087583) (lf 3473749))) (node (node (node (lf 4630683653) (lf 117657408552976) (lf 4630683653) (lf 4630683653)) (lf 125905692565637) (lf 1044949476249747652) (lf 136904835916005)) (node (node (lf 918828892453732493) (lf 548899) (lf 918828892453732493) (lf 918828892453732493)) (lf 7449600047) (lf 114912858284177) (lf 1876181)) (node (node (lf 2080563207) (lf 14227767363) (lf 2080563207) (lf 2080563207)) (lf 8120705049) (lf 14967087323) (lf 3244331)) (node (lf 88521357615255) (lf 1153027620231151776) (lf 53332690051161) (lf 3440993))) (node (node (node (lf 4764917767) (lf 116558433779736) (lf 4764917767) (lf 4764917767)) (lf 3288670245) (lf 1679437) (lf 876643)) (node (node (lf 114910844690577) (lf 876579) (lf 114910844690577) (lf 114910844690577)) (lf 4362477609) (lf 51132995624981) (lf 1711436586065559612)) (node (node (lf 2214797321) (lf 16913031292) (lf 2214797321) (lf 2214797321)) (lf 68723839311901) (lf 68725987057693) (lf 3391803)) (node (lf 53328528777241) (lf 55530236715013) (lf 1153045214430625952) (lf 3457383))) (node (node (node (lf 40134925950983) (lf 13087506460) (lf 40134925950983) (lf 40134925950983)) (lf 1532077) (lf 5436465223) (lf 909415)) (node (node (lf 46732801122323) (lf 125355600674856) (lf 46732801122323) (lf 46732801122323)) (lf 33538661834773) (lf 12617969311018801217558) (lf 141304157438144)) (node (node (lf 102815008792731) (lf 136353669906516) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472861) (lf 139103322218653) (lf 3375433)) (node (lf 123705863954577) (lf 47833655336967) (lf 56631493189671) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 83572547584016) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 40136939708425) (lf 7047274537)) (node (node (lf 110512261177481) (lf 125354929586206) (lf 110512261177481) (lf 110512261177481)) (lf 15906250925) (lf 6510223439) (lf 1007667)) (node (node (lf 99516339626117) (lf 109964048269376) (lf 99516339626117) (lf 99516339626117)) (lf 532521) (lf 66526963769429) (lf 3326235)) (node (node (lf 121506572181645) (lf 15435915366) (lf 121506572181645) (lf 121506572181645)) (lf 1581121) (lf 105784551419033653416149022) (lf 3408215))) (node (node (node (lf 11074084997) (lf 136349106503696) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 1044949476249731208) (lf 136904835915945)) (node (node (lf 43432789811215) (lf 13422362659) (lf 43432789811215) (lf 43432789811215)) (lf 16040468655) (lf 123709085556881) (lf 206716307046488)) (node (node (lf 118207768879251) (lf 15033172035) (lf 118207768879251) (lf 118207768879251)) (lf 12819341499) (lf 1810525) (lf 3506477)) (node (lf 8191075032088930599054) (lf 1597507) (lf 106389051217826615441096736) (lf 3539297))) (node (node (node (lf 11208302727) (lf 126454038577176) (lf 11208302727) (lf 11208302727)) (lf 128104984289447) (lf 6241755205) (lf 1941613)) (node (node (lf 7674638256168252850312) (lf 16643981347) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783081) (lf 12544200349672429731860) (lf 1153060608667254972)) (node (node (lf 720660063086346376) (lf 125357748158536) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570745373) (lf 68725718491165) (lf 3375425)) (node (lf 53328528744465) (lf 97926681079912863791333380) (lf 59930162520133) (lf 3408241))) (node (node (node (lf 40133852274697) (lf 123155772080156) (lf 40133852274697) (lf 40133852274697)) (lf 1925295) (lf 7449731143) (lf 909359)) (node (node (lf 29139004465157) (lf 138549740404776) (lf 29139004465157) (lf 29139004465157)) (lf 3557072917) (lf 14899929286) (lf 3252619)) (node (node (lf 837756402579759250) (lf 126458199326806) (lf 837756402579759250) (lf 837756402579759250)) (lf 9298010295745849426076) (lf 9298167940976811344028) (lf 3490121)) (node (lf 123705863938201) (lf 98531217785703672605851654) (lf 13208364209916567142438) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 10939924496) (lf 1597575) (lf 1597575)) (lf 55528894275589) (lf 99135754527527676485877768) (lf 7047258185)) (node (node (lf 15944059559941) (lf 136350046027806) (lf 15944059559941) (lf 15944059559941)) (lf 12684992653) (lf 6510223437) (lf 1666398938913718322)) (node (node (lf 7822122132367603810436) (lf 125357211287616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 991273) (lf 66526426865689) (lf 3522847)) (node (node (lf 8117414157133615939732) (lf 16643981419) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691323553) (lf 123710025162911) (lf 3539287))) (node (node (node (lf 13221601413) (lf 10200834072) (lf 13221601413) (lf 13221601413)) (lf 88859811084653856798556166) (lf 1794253) (lf 128108474212521)) (node (node (lf 113810124972175) (lf 14362001443) (lf 113810124972175) (lf 113810124972175)) (lf 12819226767) (lf 1008921229322190992) (lf 8389615707)) (node (node (lf 118208171532435) (lf 15435874371) (lf 118208171532435) (lf 118208171532435)) (lf 1548349) (lf 68725718605909) (lf 3473717)) (node (lf 8191210140077751713934) (lf 811075) (lf 12986944727638820388896) (lf 3375461))) (node (node (node (lf 13355835527) (lf 138548666662936) (lf 13355835527) (lf 13355835527)) (lf 792726454291169416) (lf 14832771277) (lf 8389501005)) (node (node (lf 1812111379) (lf 98967321215016) (lf 1812111379) (lf 1812111379)) (lf 106114751766673) (lf 121510330671253) (lf 210014908956734)) (node (node (lf 87971199107208) (lf 136352864600136) (lf 87971199107208) (lf 87971199107208)) (lf 139101174472891) (lf 139103053766869) (lf 3227973)) (node (lf 88521357631641) (lf 117111478853765) (lf 13134568226422340206628) (lf 3506545))) (node (node (node (lf 110510650499207) (lf 136349911810076) (lf 110510650499207) (lf 110510650499207)) (lf 1417261) (lf 100949364644900102929432590) (lf 7449976937)) (node (node (lf 83417800140907063963435012) (lf 109963242962996) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103366241058964) (lf 122060220711062) (lf 3391749)) (node (node (lf 1286173) (lf 138552827412566) (lf 1286173) (lf 1286173)) (lf 532543) (lf 1826911) (lf 3244363)) (node (lf 106113677861009) (lf 127008023060679) (lf 130857454854310) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 9664225296) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 114912455614601) (lf 8121032777)) (node (node (lf 112710479126669) (lf 12080021539) (lf 112710479126669) (lf 112710479126669)) (lf 4228259887) (lf 5436416017) (lf 2039989)) (node (node (lf 2080579607) (lf 136352327729216) (lf 2080579607) (lf 2080579607)) (lf 8120705077) (lf 66526426767385) (lf 3309861)) (node (node (lf 52231030431771) (lf 138555109113976) (lf 52231030431771) (lf 52231030431771)) (lf 141300197728417) (lf 1008928926708973774) (lf 3211615))) (node (node (node (lf 7231862348606289805445) (lf 105563317338136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1035923583015338118) (lf 1925327) (lf 1117020815994978472)) (node (node (lf 1187857) (lf 15301640227) (lf 1187857) (lf 1187857)) (lf 4362477615) (lf 6107619411) (lf 2072701)) (node (node (lf 963857191810515078) (lf 1925315) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723570860061) (lf 68725987057749) (lf 3408183)) (node (lf 53328528793629) (lf 46734412161093) (lf 1153045214564942032) (lf 3506533))) (node (node (node (lf 7305658333200028598407) (lf 92369446043676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1044931881915941000) (lf 13758931085) (lf 110016824868412175078228012)) (node (node (lf 10403111059) (lf 109962437656616) (lf 10403111059) (lf 10403111059)) (lf 434227) (lf 52232775721031) (lf 141304224751809)) (node (node (lf 50029859676187) (lf 125358553464916) (lf 50029859676187) (lf 50029859676187)) (lf 106115557138589) (lf 139103322218709) (lf 3211591)) (node (lf 88521357598865) (lf 1630279) (lf 1062977070777794724) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 92369580261406) (lf 84122371432581) (lf 84122371432581)) (lf 4094009381) (lf 14966972615) (lf 7315726417)) (node (node (lf 99516339626131) (lf 125356405981236) (lf 99516339626131) (lf 99516339626131)) (lf 4228276263) (lf 48934106603545) (lf 3514795)) (node (node (lf 51131384569883) (lf 15772418144) (lf 51131384569883) (lf 51131384569883)) (lf 4228341791) (lf 53332690001951) (lf 3178833)) (node (lf 8265006124671624773776) (lf 127007486173319) (lf 130857387475110) (lf 3539325))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473791) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 811043) (lf 1646665) (lf 57731273498665)) (node (node (lf 110512261111941) (lf 116558836432926) (lf 110512261111941) (lf 110512261111941)) (lf 11879686309) (lf 1712209) (lf 1657384043480219696)) (node (node (lf 99516071190661) (lf 138550545711156) (lf 99516071190661) (lf 99516071190661)) (lf 434217) (lf 48934106505241) (lf 3178773)) (node (node (lf 85837127663781805736230924) (lf 15772450916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 105565935583390) (lf 6376054863) (lf 3490133))) (node (node (node (lf 4630814725) (lf 123154966773776) (lf 4630814725) (lf 4630814725)) (lf 6641602578041397330052) (lf 936859236700815496) (lf 128108608659657)) (node (node (lf 918828892453707908) (lf 1597475) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 123709085573265) (lf 1876149)) (node (node (lf 5838725143) (lf 14228676692) (lf 5838725143) (lf 5838725143)) (lf 1531963) (lf 14832853147) (lf 3309867)) (node (lf 122606352326811) (lf 9445602264933595480224) (lf 53332690051153) (lf 3473761))) (node (node (node (lf 4765048839) (lf 117657945423896) (lf 4765048839) (lf 4765048839)) (lf 7046832169) (lf 5436448837) (lf 1007723)) (node (node (lf 6493974569610265067656) (lf 1925155) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288670225) (lf 51133264076869) (lf 14020088513050138345532)) (node (node (lf 88520954929301) (lf 116561655005256) (lf 88520954929301) (lf 88520954929301)) (lf 33538661785629) (lf 68725718556749) (lf 3473723)) (node (lf 35736342732817) (lf 55531042086981) (lf 6913040483) (lf 3506535))) (node (node (node (lf 40133315338245) (lf 109961632350236) (lf 40133315338245) (lf 40133315338245)) (lf 1925293) (lf 6376005711) (lf 7449927759)) (node (node (lf 46731190542357) (lf 126455112319016) (lf 46731190542357) (lf 46731190542357)) (lf 29140480991253) (lf 12617996333166656798742) (lf 3162371)) (node (node (lf 120407194837147) (lf 138552693194836) (lf 120407194837147) (lf 120407194837147)) (lf 103915996946589) (lf 139103053717709) (lf 3408201)) (node (lf 123708011454623) (lf 56630687948871) (lf 13208364209916567371846) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 85771570872336) (lf 1597573) (lf 1597573)) (lf 55528357437477) (lf 99135754527527676485877828) (lf 66527500755017)) (node (node (lf 110512261243017) (lf 126454441230366) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 5436465169) (lf 811091)) (node (node (lf 117108525670533) (lf 116561118134336) (lf 117108525670533) (lf 117108525670533)) (lf 532505) (lf 53332287332377) (lf 3522845)) (node (node (lf 121508719730837) (lf 15772467302) (lf 121508719730837) (lf 121508719730837)) (lf 35738356260913) (lf 123710025195735) (lf 3424599))) (node (node (node (lf 13221568645) (lf 138548129792016) (lf 13221568645) (lf 13221568645)) (lf 6912548903) (lf 12175328519692063703106) (lf 128108608430249)) (node (node (lf 87420906365063) (lf 13423108168) (lf 87420906365063) (lf 87420906365063)) (lf 12819226791) (lf 123709085524113) (lf 17249018089)) (node (node (lf 87421443301511) (lf 15033983072) (lf 87421443301511) (lf 87421443301511)) (lf 12685107355) (lf 53332555817045) (lf 3178801)) (node (lf 8191210140627843104918) (lf 565315) (lf 12986944728738600517664) (lf 3228003))) (node (node (node (lf 13355786375) (lf 10201423896) (lf 13355786375) (lf 13355786375)) (lf 97318121808009) (lf 7315497029) (lf 8389501029)) (node (node (lf 7674638256168252833928) (lf 16644333688) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524493969) (lf 12544182333624451366932) (lf 7449862207)) (node (node (lf 720660063086346376) (lf 126457259802696) (lf 720660063086346376) (lf 720660063086346376)) (lf 95507501207548606221221916) (lf 123709890978005) (lf 3522881)) (node (lf 53330676293657) (lf 117111747322053) (lf 59930162520101) (lf 3441009))) (node (node (node (lf 40134926016521) (lf 125354795368476) (lf 40134926016521) (lf 40134926016521)) (lf 1532067) (lf 5302181903) (lf 7449927759)) (node (node (lf 46731190509573) (lf 105565196386356) (lf 46731190509573) (lf 46731190509573)) (lf 33538661720085) (lf 122060220711062) (lf 3293443)) (node (node (lf 981886983952629915) (lf 14362173526) (lf 981886983952629915) (lf 981886983952629915)) (lf 1564735) (lf 9298167940976811278492) (lf 3539273)) (node (lf 106113677893777) (lf 98531217821735768159698950) (lf 128108608413863) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 92368640737296) (lf 1335443) (lf 1335443)) (lf 88253503491431971867082756) (lf 99135754527527676485861384) (lf 7047258153)) (node (node (lf 24740957921293) (lf 138549069316126) (lf 24740957921293) (lf 24740957921293)) (lf 15906218125) (lf 53331750395921) (lf 2072825)) (node (node (lf 7822230220957683957892) (lf 126456722931776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 991257) (lf 66526963769417) (lf 3326241)) (node (node (lf 8117414157133615939724) (lf 16644923512) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 141300197744817) (lf 123710025097375) (lf 3391835))) (node (node (node (lf 11074183301) (lf 10939990040) (lf 11074183301) (lf 11074183301)) (lf 127005338443943) (lf 1925325) (lf 136904835670185)) (node (node (lf 96217938911367) (lf 14362632278) (lf 96217938911367) (lf 96217938911367)) (lf 16040583343) (lf 5839167571) (lf 8389615675)) (node (node (lf 118208171532423) (lf 15436636262) (lf 118208171532423) (lf 118208171532423)) (lf 68723839311931) (lf 51133398294557) (lf 3506485)) (node (lf 1318945) (lf 1614019) (lf 141302345490641) (lf 3391845))) (node (node (node (lf 11208417415) (lf 86871887822876) (lf 11208417415) (lf 11208417415)) (lf 1044931881915957412) (lf 15906513101) (lf 8389500973)) (node (node (lf 82814444134824463330082835) (lf 105564391079976) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751733905) (lf 120960574849172) (lf 210014103650366)) (node (node (lf 87971199090824) (lf 138551887888456) (lf 87971199090824) (lf 87971199090824)) (lf 103916399665309) (lf 121510733455517) (lf 3293509)) (node (lf 88521357631633) (lf 125907571875973) (lf 13134550210374361710628) (lf 3359091))) (node (node (node (lf 92919001325703) (lf 138548935098396) (lf 92919001325703) (lf 92919001325703)) (lf 3288703013) (lf 14027448519) (lf 7449976913)) (node (node (lf 86321931657363) (lf 116560312827956) (lf 86321931657363) (lf 86321931657363)) (lf 516135) (lf 53332287348821) (lf 3416479)) (node (node (lf 18143888236565) (lf 125359358771296) (lf 18143888236565) (lf 18143888236565)) (lf 4362592303) (lf 6510338139) (lf 3293515)) (node (lf 123705863905425) (lf 118210990497927) (lf 1071984270166769830) (lf 3441021)))) (node (node (node (node (lf 1409359877) (lf 13087408144) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 128106595147913) (lf 8121032745)) (node (node (lf 95118293049477) (lf 12080930868) (lf 95118293049477) (lf 95118293049477)) (lf 7449485359) (lf 6510223377) (lf 2072805)) (node (node (lf 47830433718279) (lf 138551351017536) (lf 47830433718279) (lf 47830433718279)) (lf 8120606761) (lf 1794139) (lf 3227943)) (node (lf 86440483642843358226989070) (lf 141300197630113) (lf 1008928926708908190) (lf 3318163))) (node (node (node (lf 1105927) (lf 10201096216) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 1794243) (lf 1925227)) (node (node (lf 97316511015049) (lf 15302156388) (lf 97316511015049) (lf 97316511015049)) (lf 3288719377) (lf 5839151123) (lf 68727732019293)) (node (node (lf 1253401) (lf 16643981379) (lf 1253401) (lf 1253401)) (lf 35738221977629) (lf 53332555767837) (lf 3473719)) (node (lf 53328528793625) (lf 55530505183301) (lf 1013431976714698912) (lf 3359079))) (node (node (node (lf 1122313) (lf 98966515908636) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 14832738445) (lf 1067481769849749676)) (node (node (lf 84672462880915) (lf 116559507521576) (lf 84672462880915) (lf 84672462880915)) (lf 483379) (lf 52232641470535) (lf 141304224555201)) (node (node (lf 10404224882845128286226) (lf 126458065109076) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139101174472885) (lf 123709890928797) (lf 3227975)) (node (lf 106113677910169) (lf 47834058006599) (lf 1892455) (lf 3375481))) (node (node (node (lf 92918464454789) (lf 98966650126366) (lf 92918464454789) (lf 92918464454789)) (lf 3020201997) (lf 16040714439) (lf 1657385143260479568)) (node (node (lf 117108525670547) (lf 126455917625396) (lf 117108525670547) (lf 117108525670547)) (lf 4228276247) (lf 53332287348809) (lf 3547567)) (node (node (lf 33537319477269) (lf 136354475212896) (lf 33537319477269) (lf 33537319477269)) (lf 516143) (lf 6510338127) (lf 3375445)) (node (lf 1335331) (lf 127008023044231) (lf 1908841) (lf 3359103))))) (node (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (lf 1351843) (lf 44535120453701) (lf 8121032807)) (node (node (lf 92919001391241) (lf 117658348077086) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 53331750412361) (lf 1007715)) (node (node (lf 117108257235077) (lf 12885450816) (lf 117108257235077) (lf 117108257235077)) (lf 434201) (lf 66526426882073) (lf 3227925)) (node (node (lf 88521223397525) (lf 136354743648356) (lf 88521223397525) (lf 88521223397525)) (lf 105565935485086) (lf 6376054815) (lf 3539285))) (node (node (node (lf 78582687194285503361908741) (lf 125353990062096) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8412490009117514285188) (lf 1044945627757707400) (lf 128108608659625)) (node (node (lf 17043571204103) (lf 1335363) (lf 17043571204103) (lf 17043571204103)) (lf 12819243183) (lf 123709085556937) (lf 1745077)) (node (node (lf 5838659591) (lf 14362001475) (lf 5838659591) (lf 5838659591)) (lf 4228358203) (lf 14967070875) (lf 3326251)) (node (lf 105014032031895) (lf 1153027620231053472) (lf 53332690051105) (lf 3490145))) (node (node (node (lf 9597689991) (lf 123155503644696) (lf 9597689991) (lf 9597689991)) (lf 97318121824421) (lf 6241787981) (lf 1941739)) (node (node (lf 7674566190327676371080) (lf 1335403) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4362477585) (lf 51132995510293) (lf 14020088513050138345532)) (node (node (lf 84122774184073) (lf 117661166649416) (lf 84122774184073) (lf 84122774184073)) (lf 68723570810925) (lf 51132995575837) (lf 3178813)) (node (lf 53328528777233) (lf 55531042021381) (lf 106993846205060452603936802) (lf 3309933))) (node (node (node (lf 40133852209157) (lf 116558702215196) (lf 40133852209157) (lf 40133852209157)) (lf 1433763) (lf 7449747535) (lf 7449927727)) (node (node (lf 46730922074117) (lf 15771959336) (lf 46730922074117) (lf 46730922074117)) (lf 4094074917) (lf 12617996332616565440534) (lf 3187075)) (node (node (lf 120407060603027) (lf 123159664394326) (lf 120407060603027) (lf 120407060603027)) (lf 139100905971885) (lf 139103053717661) (lf 3424585)) (node (lf 88521223381137) (lf 56630687883271) (lf 13208364209916567371814) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 86871082516496) (lf 1204359) (lf 1204359)) (lf 55528894308389) (lf 99135754491495030974873608) (lf 66527500754985)) (node (node (lf 7379454313395251101828) (lf 10604077086) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611185293) (lf 53331750395977) (lf 811059)) (node (node (lf 117110136348821) (lf 117660629778496) (lf 117110136348821) (lf 117110136348821)) (lf 991297) (lf 66526426865737) (lf 3408159)) (node (node (lf 6936696433977169445004) (lf 136354877866086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 11806208975238779502624) (lf 123710025195679) (lf 3473751))) (node (node (node (lf 10000375941) (lf 85772107743256) (lf 10000375941) (lf 10000375941)) (lf 6912598055) (lf 1695949) (lf 136904835899593)) (node (node (lf 113809185431687) (lf 14227767331) (lf 113809185431687) (lf 113809185431687)) (lf 11745419407) (lf 1008921229322191048) (lf 17181909224)) (node (node (lf 118208171548823) (lf 15301640259) (lf 118208171548823) (lf 118208171548823)) (lf 12819325083) (lf 68725987057755) (lf 3326257)) (node (lf 8191210140627843104910) (lf 581699) (lf 12986944728738600452128) (lf 3309923))) (node (node (node (lf 10134610055) (lf 15771828248) (lf 10134610055) (lf 10134610055)) (lf 128104984289445) (lf 7315628109) (lf 7315693645)) (node (node (lf 1204243) (lf 16912449571) (lf 1204243) (lf 1204243)) (lf 106114751783057) (lf 12544200348022960848916) (lf 210014909087838)) (node (node (lf 87971199107220) (lf 13422649416) (lf 87971199107220) (lf 87971199107220)) (lf 106115557187765) (lf 139103322218715) (lf 3547567)) (node (lf 53330676293649) (lf 112713432342661) (lf 55531981545509) (lf 3457393))) (node (node (node (lf 79790579942186610048679940) (lf 126454307012636) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1925307) (lf 7449862223) (lf 7449927727)) (node (node (lf 46732801187861) (lf 12080144436) (lf 46732801187861) (lf 46732801187861)) (lf 11363464594523139899412) (lf 14899929238) (lf 3326211)) (node (node (lf 981886983818403986) (lf 15772336214) (lf 981886983818403986) (lf 981886983818403986)) (lf 4362592315) (lf 9298154428528259072156) (lf 3162443)) (node (lf 123705863938193) (lf 118211393167559) (lf 131407143297191) (lf 3375485)))) (node (node (node (node (lf 1597587) (lf 98965710602256) (lf 1597587) (lf 1597587)) (lf 88255274378863047984037892) (lf 114912455614661) (lf 66527500738633)) (node (node (lf 42333143965709) (lf 11274616867) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 6510223433) (lf 2040037)) (node (node (lf 1237015) (lf 12885778496) (lf 1237015) (lf 1237015)) (lf 4362510377) (lf 53332287234073) (lf 3178789)) (node (node (lf 8117414157133615890572) (lf 16912449643) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557105825) (lf 122610245099679) (lf 3440987))) (node (node (node (lf 13221666949) (lf 92369177608216) (lf 13221666949) (lf 13221666949)) (lf 127004935774343) (lf 1695939) (lf 1117020816129425608)) (node (node (lf 113810124955783) (lf 15033172003) (lf 113810124955783) (lf 113810124955783)) (lf 8781505959783715618958) (lf 6107603027) (lf 1007707)) (node (node (lf 711652314142883974) (lf 1925187) (lf 711652314142883974) (lf 711652314142883974)) (lf 33539064504349) (lf 68725718605853) (lf 3522869)) (node (lf 18144022470673) (lf 1630403) (lf 141302345474257) (lf 3424613))) (node (node (node (lf 13355901063) (lf 10469269532) (lf 13355901063) (lf 13355901063)) (lf 1044928033423917192) (lf 14027432077) (lf 68726792429645)) (node (node (lf 10134659219) (lf 11274838056) (lf 10134659219) (lf 10134659219)) (lf 797232803100295312) (lf 1761367) (lf 1720442135247568958)) (node (node (lf 17044376608787) (lf 117661971955796) (lf 17044376608787) (lf 17044376608787)) (lf 139100906021045) (lf 139103053766813) (lf 3342661)) (node (lf 106113677910173) (lf 8412634141899923931268) (lf 13134568224772871192612) (lf 3391859))) (node (node (node (lf 110511187370119) (lf 10603487262) (lf 110511187370119) (lf 110511187370119)) (lf 4094042157) (lf 14966989007) (lf 7449944145)) (node (node (lf 99516071190675) (lf 117659824472116) (lf 99516071190675) (lf 99516071190675)) (lf 516119) (lf 48934106603593) (lf 3449251)) (node (node (lf 33537319477275) (lf 126458870415456) (lf 33537319477275) (lf 33537319477275)) (lf 4362592287) (lf 53332690001999) (lf 3342667)) (node (lf 123708011454617) (lf 127007083520135) (lf 127558852591782) (lf 3473789)))) (node (node (node (node (lf 2483101701) (lf 109960827043856) (lf 2483101701) (lf 2483101701)) (lf 125906229469349) (lf 114912455598217) (lf 7047028777)) (node (node (lf 112710479093893) (lf 12885426211) (lf 112710479093893) (lf 112710479093893)) (lf 4228243495) (lf 101553310987325458780586000) (lf 2072789)) (node (node (lf 5838675991) (lf 13422362691) (lf 5838675991) (lf 5838675991)) (lf 8120606745) (lf 6376104027) (lf 3326247)) (node (lf 86441664369572614550798358) (lf 869299194305052832) (lf 1004422578034032798) (lf 3375457))) (node (node (node (lf 4764803079) (lf 13087473688) (lf 4764803079) (lf 4764803079)) (lf 26940786663461) (lf 1925339) (lf 893035)) (node (node (lf 114908697059465) (lf 15435874339) (lf 114908697059465) (lf 114908697059465)) (lf 4362477613) (lf 1744981) (lf 1711436586065690716)) (node (node (lf 18143619768341) (lf 16644595832) (lf 18143619768341) (lf 18143619768341)) (lf 68723839311925) (lf 68725987057741) (lf 3506487)) (node (lf 53328528793617) (lf 55531042054213) (lf 1153045214564941984) (lf 3408231))) (node (node (node (lf 40133315338247) (lf 105563585773596) (lf 40133315338247) (lf 40133315338247)) (lf 1433773) (lf 15906480269) (lf 1135037413930401964)) (node (node (lf 1220629) (lf 117659019165736) (lf 1220629) (lf 1220629)) (lf 417811) (lf 12617996333166656897094) (lf 141303956119745)) (node (node (lf 10404369013426366930962) (lf 14227955796) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115557073053) (lf 139103322218701) (lf 3293511)) (node (lf 123705863954585) (lf 56630151028807) (lf 57731273252903) (lf 3408249))) (node (node (node (lf 110510650499205) (lf 105563719991326) (lf 110510650499205) (lf 110510650499205)) (lf 7315234853) (lf 13893165199) (lf 1657385143260479536)) (node (node (lf 86321931657349) (lf 12080472116) (lf 86321931657349) (lf 86321931657349)) (lf 4228177943) (lf 66526963769431) (lf 3383707)) (node (node (lf 51131384602653) (lf 138553498501216) (lf 51131384602653) (lf 51131384602653)) (lf 516127) (lf 6510338079) (lf 3391829)) (node (lf 303139) (lf 7896134315035445444742) (lf 7047274597) (lf 3383707))))) (node (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (lf 1368227) (lf 57729259987013) (lf 7047274569)) (node (node (lf 110511187435657) (lf 123155906297886) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 5436465225) (lf 1007699)) (node (node (lf 117110136316053) (lf 13087801408) (lf 117110136316053) (lf 117110136316053)) (lf 991285) (lf 53332287332425) (lf 3293467)) (node (node (lf 103914654638235) (lf 138553766936676) (lf 103914654638235) (lf 103914654638235)) (lf 105015844126878) (lf 6375989279) (lf 3359063))) (node (node (node (lf 10000343173) (lf 15771762704) (lf 10000343173) (lf 10000343173)) (lf 8412526040113556504708) (lf 1044949476249747592) (lf 136904835915977)) (node (node (lf 25840603766799) (lf 1597603) (lf 25840603766799) (lf 25840603766799)) (lf 11879702671) (lf 114912724066449) (lf 2039929)) (node (node (lf 87421443301523) (lf 14362894422) (lf 87421443301523) (lf 87421443301523)) (lf 94905178124558541550665754) (lf 122060556427418) (lf 3440941)) (node (lf 7010483411371519295630) (lf 1153027620096835744) (lf 12986944728738600517712) (lf 3514795))) (node (node (node (lf 10134560903) (lf 125354526933016) (lf 10134560903) (lf 10134560903)) (lf 97318121824393) (lf 7315529805) (lf 1958123)) (node (node (lf 7674638256168252850316) (lf 1925283) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 91880723694654925561987088) (lf 12544200349672429731908) (lf 1711436585126035516)) (node (node (lf 88520954929289) (lf 123158724870216) (lf 88520954929289) (lf 88520954929289)) (lf 68723570810909) (lf 68725718556701) (lf 3350935)) (node (lf 53330676293661) (lf 97926090784102505085681668) (lf 1876069) (lf 3375473))) (node (node (node (lf 40134925950981) (lf 117658213859356) (lf 40134925950981) (lf 40134925950981)) (lf 1532079) (lf 6375989319) (lf 909391)) (node (node (lf 46732801155093) (lf 136350717116456) (lf 46732801155093) (lf 46732801155093)) (lf 4094074901) (lf 122609976533143) (lf 3227907)) (node (node (lf 120407194820755) (lf 125358687682646) (lf 120407194820755) (lf 120407194820755)) (lf 139100905971869) (lf 9298167940976811344076) (lf 3457353)) (node (lf 106113677893785) (lf 98530627489893313900199942) (lf 13208337187768711561254) (lf 3539321)))) (node (node (node (node (lf 1335431) (lf 9663963152) (lf 1335431) (lf 1335431)) (lf 55528894341157) (lf 99135754527523827993837576) (lf 8121032805)) (node (node (lf 1155085) (lf 15771877406) (lf 1155085) (lf 1155085)) (lf 15906218149) (lf 5436448841) (lf 679987)) (node (node (lf 6641530511650192507012) (lf 123158187999296) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 335897) (lf 48933972287513) (lf 3440927)) (node (node (lf 8117288054694580748428) (lf 138553901154406) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115691421873) (lf 123710025162959) (lf 3490135))) (node (node (node (lf 11074117765) (lf 86871619387416) (lf 11074117765) (lf 11074117765)) (lf 6912532487) (lf 1679555) (lf 136904835899561)) (node (node (lf 96217938927759) (lf 14228414548) (lf 96217938927759) (lf 96217938927759)) (lf 16040452263) (lf 941365585509941392) (lf 1024123)) (node (node (lf 118207768879239) (lf 15302418532) (lf 118207768879239) (lf 118207768879239)) (lf 104466222637210) (lf 53332555816989) (lf 3424565)) (node (lf 8191210140627843072142) (lf 680003) (lf 12986944728738332016672) (lf 3342691))) (node (node (node (lf 11208351879) (lf 136349643374616) (lf 11208351879) (lf 11208351879)) (lf 128104984289417) (lf 14027432133) (lf 7315693613)) (node (node (lf 1543675923) (lf 16912769148) (lf 1543675923) (lf 1543675923)) (lf 106114751766697) (lf 12544200349672429617172) (lf 210014909087806)) (node (node (lf 84122707067016) (lf 15772221512) (lf 84122707067016) (lf 84122707067016)) (lf 106115557187741) (lf 123709890977949) (lf 3178821)) (node (lf 87045020344130017658339344) (lf 125908377215173) (lf 13134568226422340206660) (lf 3482023))) (node (node (node (lf 84122371432583) (lf 15771861020) (lf 84122371432583) (lf 84122371432583)) (lf 1053944579064430754) (lf 7449731087) (lf 131407344681134)) (node (node (lf 46732801122309) (lf 13087703092) (lf 46732801122309) (lf 46732801122309)) (lf 12685058197) (lf 14430027926) (lf 3350935)) (node (node (lf 981886983952621714) (lf 136353804124246) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362592287) (lf 9298167940976408625308) (lf 3195211)) (node (lf 123708011454621) (lf 127007486189767) (lf 130857454854342) (lf 3391869)))) (node (node (node (node (lf 873787397950718084) (lf 105562780467216) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413531813) (lf 128107132035271) (lf 57731139051561)) (node (node (lf 86321394720901) (lf 11275624488) (lf 86321394720901) (lf 86321394720901)) (lf 3288719399) (lf 53331750363153) (lf 2040021)) (node (node (lf 47830433718291) (lf 15772155968) (lf 47830433718291) (lf 47830433718291)) (lf 4362510361) (lf 66526963769369) (lf 3227941)) (node (node (lf 1302559) (lf 16913358972) (lf 1302559) (lf 1302559)) (lf 141300197728433) (lf 122609976598687) (lf 3490139))) (node (node (node (lf 13221798021) (lf 98966247473176) (lf 13221798021) (lf 13221798021)) (lf 783718705347707014) (lf 1794255) (lf 1049465172316979368)) (node (node (lf 927837190414786694) (lf 15033720928) (lf 927837190414786694) (lf 927837190414786694)) (lf 1450033) (lf 5704933395) (lf 1007675)) (node (node (lf 963853893275631750) (lf 1597547) (lf 963853893275631750) (lf 963853893275631750)) (lf 68723570860085) (lf 53332555767885) (lf 3359031)) (node (lf 35736342749213) (lf 1613893) (lf 123709890896033) (lf 3457381))) (node (node (node (lf 13356032135) (lf 10940022812) (lf 13356032135) (lf 13356032135)) (lf 1044931881915957384) (lf 14832738501) (lf 68726792429613)) (node (node (lf 10403094675) (lf 13087604776) (lf 10403094675) (lf 10403094675)) (lf 864788446912544912) (lf 52232775721043) (lf 141304224751841)) (node (node (lf 32437673631771) (lf 123159530176596) (lf 32437673631771) (lf 32437673631771)) (lf 106115557138605) (lf 123709890928845) (lf 3162439)) (node (lf 123705863954589) (lf 8412670172895966150788) (lf 13134568226422339960868) (lf 3506547))) (node (node (node (lf 110512261111943) (lf 10940039198) (lf 110512261111943) (lf 110512261111943)) (lf 7315267629) (lf 16040730831) (lf 7449944113)) (node (node (lf 117108257235091) (lf 123157382692916) (lf 117108257235091) (lf 117108257235091)) (lf 319511) (lf 66526426882133) (lf 3482023)) (node (node (lf 33537051025429) (lf 15033262176) (lf 33537051025429) (lf 33537051025429)) (lf 516155) (lf 6510338135) (lf 3359055)) (node (lf 123708011454609) (lf 127008023109831) (lf 1071984270166769830) (lf 3506557)))) (node (node (node (node (lf 2483200005) (lf 116557896908816) (lf 2483200005) (lf 2483200005)) (lf 125905424130181) (lf 128107132035209) (lf 66527500509225)) (node (node (lf 918828891648401540) (lf 12886237248) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468967) (lf 123709085573321) (lf 2072757)) (node (node (lf 5838659603) (lf 13423370312) (lf 5838659603) (lf 5838659603)) (lf 4362412057) (lf 104576584825608357357961242) (lf 3162411)) (node (lf 86441664369572614550765582) (lf 1153027620231151792) (lf 1843297) (lf 3408225))) (node (node (node (lf 4764852231) (lf 109961363914776) (lf 4764852231) (lf 4764852231)) (lf 2751782949) (lf 1053962173398220994) (lf 909419)) (node (node (lf 114909770817673) (lf 15436374118) (lf 114909770817673) (lf 114909770817673)) (lf 3288702993) (lf 51132995625029) (lf 1711436586065690684)) (node (node (lf 2214797333) (lf 16912449603) (lf 2214797333) (lf 2214797333)) (lf 68723839311917) (lf 53332555702301) (lf 3522871)) (node (lf 53330676293663) (lf 46734143692805) (lf 1153045214564843680) (lf 3424615))) (node (node (node (lf 40133852209159) (lf 10469531676) (lf 40133852209159) (lf 40133852209159)) (lf 1417379) (lf 1695823) (lf 1957999)) (node (node (lf 46731190509587) (lf 123156577386536) (lf 46731190509587) (lf 46731190509587)) (lf 1482805) (lf 12617996333166656897046) (lf 141304157634784)) (node (node (lf 87421711769747) (lf 15772319828) (lf 87421711769747) (lf 87421711769747)) (lf 139101174472877) (lf 123709890863261) (lf 3342663)) (node (lf 106113677910161) (lf 56630687899719) (lf 61029808365639) (lf 3424633))) (node (node (node (lf 92919001325701) (lf 13087522846) (lf 92919001325701) (lf 92919001325701)) (lf 7315365933) (lf 16040845519) (lf 1657385143260282928)) (node (node (lf 99516339658901) (lf 15772057652) (lf 99516339658901) (lf 99516339658901)) (lf 1396149972701069334) (lf 53332287348761) (lf 3178761)) (node (node (lf 85837127663781805736280084) (lf 126459138850916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115691405471) (lf 6376087639) (lf 3424597)) (node (lf 319523) (lf 8486430125394151096454) (lf 66527500755045) (lf 3408255))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x266e28985091285 0x26761ef84fb09b9 0x267e4aa84fd12ad 0x267c28484f712c9) (w 0x1bc03c8016933f 0x42410d82f09343 0x269635786d09347 0x12cc26f49a786fa)) (q (w 0xa2c146818c9353 0x1af434384c69357 0x1bdc3f98781135b 0x175c3da87b70dea) (w 0x26be32583bd0c22 0x5a4d8c6870da1 0x1eca4d9c0750102 0x26de3e489b58fe2))) (q (q (w 0x1e1a4dcc459013d 0x26f63b089bb8ffa 0x1fba4dfc57d134d 0x270e3cf89c18fe2) (w 0x271e2d589c58d7a 0x5a24e4c6610d9d 0x5ba0c2c18501ae 0x5be0c781950656)) (q (w 0x272e25984f50991 0x273607a8103002d 0x1fb44e7c7fd0ff5 0x274e36086d113a3) (w 0x5a4eac6af0b0a 0x13824ebc1270256 0x276625984f50246 0x1af44edc9c10f91)))) (q (q (q (w 0x1a7c4cc49dd8cf6 0x243a4f0c69913bf 0x246a4f1c6d90dae 0x278e4f1897d0dba) (w 0x9ba4f2c1dd02a1 0x5424f3c37f0702 0x170c2f149e983b6 0x1fec3fe87da93d7)) (q (w 0x27be349890293db 0x1ff43bd49f19202 0x78c48c49f38f0e 0x221a4fac97b1122) (w 0x5444fbc1f503b6 0x27ee3fe879c93f3 0x27fe2d789fd8ff6 0x2806167821704a1))) (q (q (w 0x1a42501c9f30995 0x1a023e9c6fd0fa6 0x27e44874a058c0a 0x7d40ee887c93f3) (w 0x1624fcc15113f2 0x1f3c3c6405987e6 0x18cc3564a078f82 0x282e34585d29413)) (q (w 0x22444408a0910f1 0x283e3f8877c941b 0x18bc4884a118f3e 0x1e1a509c8d31232) (w 0x285626e89fb93f6 0x13ba3d2c7a70f49 0x1abc3664a1787e2 0x286e3f0877e9433))))) (q (q (q (q (w 0x1b3250ec59109d9 0x288626e8a1f8d0e 0x1df4379879f0b61 0x289617a86d09447) (w 0x1b42513c3f309d5 0x74442e4a2986e2 0x214a515c15113d2 0x28ac43e8a2d83ce)) (q (w 0x1ff43f64a2b82a2 0x28c60e881a6945f 0x28ce42d810710c9 0x28d60e880ff10f5) (w 0x9ba51bc5770b59 0xf2c2694a39859e 0x28f60e881a89477 0x28fe46d810711a1))) (q (q (w 0x29064a1810711e1 0x1eec521c7fd0f8d 0x291e34c89ee948b 0x2926480810712c1) (w 0x1a4c525c69d12c1 0x293e34e88f2949b 0x1fc43e44a518d3e 0x1c8c3cd877294a7)) (q (w 0x240252ac25b0856 0x23c252bc69f0d26 0x296e4a88a598d32 0x11ae235846f1441) (w 0xbc2237c3f3002d 0x1bbc3924a21842e 0x79c0a8472584b6 0x133252ec8651216)))) (q (q (q (w 0x27f44d34a5f9362 0x23ca531c5ad14c3 0x28ce51980ff0202 0x2996212844f084d) (w 0x5a533c28304dd 0x1e02534c8cb127a 0x29b63db8a6b8f9e 0x166a537c60f108d)) (q (w 0x17f44ee4a718a4a 0x29ce357864b0cc2 0x29d6176868f0999 0x1e0a511ca23099d) (w 0x14e44284a778f4e 0x23dc0fa88ea94f3 0x11be1da846e94f7 0x29f64ab81f51215))) (q (q (w 0x29fe4b281f51219 0x2a060f481e7121d 0x2a0e0f481d1110d 0x2a16102820704a9) (w 0x1f72543c7e10fbd 0x1ff43dd4a89941e 0x2a3635a86d09517 0x69a547c6890da1)) (q (w 0x1c8c12d4a9181ae 0x2a4e29485c08e47 0x2814521ca430ff5 0x1b3a54ac6610da6) (w 0x8d412b4a979486 0x1bdc3f14a998c56 0x5960b285268def 0x137a54dca890d51)))))) (q (q (q (q (q (w 0x4a400b4a9d9362 0x3fc0a94a9f825e 0x21fc00b4aa183ce 0x4bc094887f90ee) (w 0x275c4424aa3825a 0x2a8e55188b3124e 0x220a552c5410305 0x2a9e49188af13ae)) (q (w 0x2aa60f38361074d 0x250a555c7e10fe5 0x15043604aad8d2e 0x2ac634b8954955f) (w 0x14542858aad07e2 0x2ad635786c09567 0x1b2c55bc1c50b59 0xadc169867f1042))) (q (q (w 0x10a412c88670906 0xbfc01a803301fa 0x76c08a89d702a6 0xb644df888513d2) (w 0x1b2e11482070116 0x237255cc08702a1 0x1e7c3e486cb0606 0x1bf437987370ff6)) (q (w 0x192c35e87ed0fde 0x14e4180890d0d5e 0x25c447a895512ce 0x1a4c34c86970d2a) (w 0x17ac1da83f11086 0x1abc35f47379566 0x25142838ab09577 0x2af629486c09563)))) (q (q (q (w 0x2afe4a9850712c5 0x2b06478850711e5 0x2102561c9d10d7d 0x2562562c83f0a0e) (w 0x1b0435f85390c96 0x3f40798016958f 0x1a641818ac09593 0x236a565c7370d2e)) (q (w 0x2a42566c8d90a0e 0x1b4405b801706d6 0x5442b8808500fe 0x4b40ed84ed029a) (w 0x1fec4df88811523 0x192c35e87ed0dfa 0x252418089090d5e 0x220a567c5070a72))) (q (q (w 0x2a4635789bf1522 0x14b41a2833714a9 0x1afc33486670a7a 0x1f1c3f6867b0d7a) (w 0x184454887fb0dfa 0x242c35784950c96 0x250c4ae8921115a 0x8cc56789590602)) (q (w 0x1a5455f8ac1159a 0x1a5c56286930d32 0x15c10383b51596 0x2acc39b8ab107ee) (w 0x35407e80168e6f 0x219452e81e702a6 0x2adc40f4a91868e 0x219416984830a82))))) (q (q (q (q (w 0xd407e82590852 0x27a44eb81530066 0x1e7c4df888303b6 0x1fbc37e86f30ff6) (w 0x1afa558c08b0fda 0x22c3258ab11522 0x242c46d86af0aee 0x250c10383010606)) (q (w 0x23cc27f884109f6 0x13cc34a89590d32 0x2ac607e81529523 0x17ac39b83b51521) (w 0x1cdc279896300ae 0x14942cc47378d26 0x1cde34b87369523 0x1e2a559c57709b9))) (q (q (w 0x2b164008abf8fc2 0x1f843b24acb89ba 0x1044568c7a1159f 0x1f643734ad38b5e) (w 0x2b5e001872115ab 0x1974144828f04b1 0xd541b2826e95b3 0xc56a877086ab)) (q (w 0x1fb435e43658856 0x27142d34ad58dfa 0x1bcc3f786c0938b 0x2b764e186c095b7) (w 0x1f643b84adf8b62 0x2b8e34285d095c3 0x1dec37e87871565 0x1df43f8876295cb)))) (q (q (q (w 0x1ee03d825895cf 0x58e0b185550a4d 0x1bb2574c9fd0da1 0x6cc51146ed8dde) (w 0x1a2c2e746ef81ba 0x1df43d984c715d7 0x81c11b47b38de6 0x2bbe3d285a695db)) (q (w 0x26fc2be8af1900a 0x2bd62cf86e095e7 0x169c35e86730d99 0x1bd43ce87ed1002) (w 0x13743c3878b0dfa 0x2bde3d3878e8f17 0x132257cc6af0d79 0x1a4257dc53b01da))) (q (q (w 0x132426382e10b92 0x14e435786c10d7a 0x1a4c34a8851108e 0x1e1c37e87ed0ef6) (w 0x13743c486f30faa 0x12cc1ec85770e6e 0x20da57ec6971082 0x174a57ecafd0d32)) (q (w 0x26ba57fc20d0c2e 0x1bd43bf84cf05d2 0xfc441f83bd0fe6 0x211c29c8afd1086) (w 0x214434c88370d2a 0x1cdc34b88410d26 0x2c0632586bc95fb 0x211c29c86af15fa))))))) (q (q (q (q (q (q (w 0x210434988510d2a 0x28542d54afd8d2e 0x24441de8908942b 0x2c1650885aa9607) (w 0x16aa583c4b309b9 0x194c35f4b0995ba 0x2c363d387689617 0xe9c1d2835d13cd)) (q (w 0x126c2d74b0f83aa 0x2c4e18288f29623 0x216a58ac3bd098d 0x286c3f94b1781c6) (w 0x1b0434384c89633 0x1bd437c87f30f06 0xa37ac72f0e66 0x1322373c6e90dce))) (q (q (w 0x16aa374c4b315ca 0x1e1c37e879d027e 0x12cc2bb86e91566 0x1bf632589488df3) (w 0x1cbe2bb857d1109 0x2b9647883bd11f1 0x1cfa58dc44b0d79 0x8cc1374b1d8df6)) (q (w 0x2c8632588f8963f 0x1b3a591c64b11c1 0x1cd2592c39d06d6 0x2b5c12d46fb8df6) (w 0x1bcc3b1840a8e6b 0x1af43f78611092a 0x23e456bcb2115ca 0xf6434a830511e2)))) (q (q (q (w 0x14e41f886af0e6e 0x14e456b88f09643 0x1a645908afc95af 0x2b4656885b09643) (w 0x1322390c72104b5 0x1af2593c6bd1632 0x1dec3f684c90d0e 0x2cae34285ce9653)) (q (w 0x9ba3b8c7710855 0x27043b14b2d869a 0x192c1de840b0d7a 0x218c597c611092a) (w 0xbc2598c53910d6 0x2cd62e98b338412 0xd4e1b1835304dd 0x131c1b1c6870d81))) (q (q (w 0x1df6379877d0fde 0x1e8c59bc7cf0f99 0xef4308840a9673 0x1d8a59ec4951677) (w 0xc144754b3f936a 0x1f3c3b34b418616 0x2c5e0738b169687 0x20725a2cae70995)) (q (w 0xa5a3c4950936 0x291a371c6e50dc6 0x2bf459086e5860a 0xadc198839c9643) (w 0x2d2e2598ab29693 0x2bf25a6c53b0b55 0x77c1ce4b4f8dca 0xc1434c88f496a3))))) (q (q (q (q (w 0x14e437c8afd1642 0x2bf439b83d9169e 0x28562bb8a148df3 0x2752590c57d1105) (w 0x1fbc35e4b4f86fa 0x2c4a379c64b0de6 0x1be657e86f90d32 0x2bf608a857109d9)) (q (w 0x652589c15f0321 0x27ec2d7409b8136 0x15dc46e4b5389c6 0x1be634b86f896ab) (w 0x1ba2361c6af0d85 0x1ee42eb4b578a76 0x3b45ab4b598f4e 0x30c22a84ac96af))) (q (q (w 0xc0448d4b5b8192 0x2d7e18188e896bb 0xc0443981e71235 0x1e1c3fe877b15f6) (w 0x224a5b0c4b31696 0x15c42be84ed025a 0x53403f8a9e96c7 0x14ec4398ac902a6)) (q (w 0x1e842d785a70366 0x125459d87650fc2 0x81c5b1830311d2 0x261c02b83b507b2) (w 0x254c34b89630d2a 0x1be439b83f10d26 0x1fc4eb4b63948e 0xc0c1be88e91126)))) (q (q (q (w 0x5340a9811505fe 0x1cf457d88731592 0x1e3c3fe87a70ef6 0x12cc5a58b610f0e) (w 0x258c16c8b6312e2 0x8a452386930d2e 0x15c1da83d9040e 0x53239ec6f90e6e)) (q (w 0x2b1a3c7cac903a2 0x1e1c17387fd0fda 0xf643578b4b0dd2 0x1ba629c86970d2a) (w 0x1ffc3658b3d1289 0x1ce43b1879f0f92 0x192c35e87ef0fe2 0xc04181890d11ba))) (q (q (w 0x1cdc2f583b507b2 0x1a544b385390df2 0x1cdc374873d0d5e 0x150456a45eb8e7a) (w 0x2b2427188650f0e 0x1b2e0a88153022a 0x11f40a680d70351 0xff400b89d708f2)) (q (w 0x76c365808b00fe 0x11f64aa83b507b2 0x48c4038b1d05fd 0x11f444189a706fa) (w 0xc0c48588db0c96 0x256435785770602 0x81c11485eb12aa 0x1cf437c873700ae)))))) (q (q (q (q (q (w 0x11f616c86970d2a 0x125452e805b0821 0xbfc1a381150c22 0x1fb43b0873f158e) (w 0x201c18087fd0e9a 0x15f44d3837d0ff6 0x1a5434b895905b2 0x125420845eb8d5e)) (q (w 0x1fc402d87630c22 0x2b1c48587ef13d2 0x1e3c43283470602 0x1abc2f58883025a) (w 0x81c11489591286 0x1a5402b83b507b2 0x21411b45eb8d2e 0xdac0d382ad016e))) (q (q (w 0x35c3f887ff0da2 0x9c56380170fde 0x27a4598814d068e 0x1a5c34a83d903b6) (w 0x81c1da80570f1e 0x2b1c58c84ce846f 0x2c0c42e834701da 0xc0429c86970d2a)) (q (w 0xed402b878f046e 0x13b42b886af040e 0x202a11bc5eb025a 0x5440a680851592) (w 0x2c8c0d981bd022a 0x1af42d582ff068e 0x1fb43ce873f158e 0x201c18187fd0e9a)))) (q (q (q (w 0x15f44df837d0ff6 0x15c1da82070452 0xab616c86970d2a 0xab44448b2f1101) (w 0xf6434a86af0a72 0xfc41fb85eb046e 0x1cf437c873708fa 0xd1c0dc8b08846f)) (q (w 0x11f6276896c855b 0x1afa2f5c5290d79 0x522365c653068a 0x22c0a946e980b6) (w 0x1a5456b88f88df3 0x1e3e34c83d90d5e 0x1e3c52ec69711e5 0x1cf439b83f10d32))) (q (q (w 0x15dc3c5478f846e 0x23cc29c84b30d5e 0x1cf439b83d911ea 0x8de34b878f046e) (w 0x8da39bc3571659 0x290c33e42378d32 0x13e447a473d8d9a 0x1ec23c5c83711e6)) (q (w 0x74437c478f8ffa 0x16141ba86d0958f 0x2b5658c86c09593 0xd1c07685471396) (w 0x2cb617286be95af 0x178a54bca970cf9 0x1cda597c4e10d16 0x2cc61d283a1059a))))) (q (q (q (q (w 0x13224e5c5471395 0x2d862a38ad595aa 0x2bc0644b638d5e 0x2d9e33086cc96cb) (w 0x29525b4c5470991 0x1fea5b5c15702b2 0x290c34047fb8f1e 0x20025b7c6cd16db)) (q (w 0x18842fa4b718fc2 0x2dd655587b496e7 0x2de62eb8b778d7e 0x13a25bdc58f09d1) (w 0x1a1435e4b7d8b16 0x2e060718b6296ff 0x2e0e4d489f30991 0x2e161ad89970e6d))) (q (q (w 0x2e1e1a7835d04dd 0x1afc517ca2f0f75 0x2e262e1864b0bca 0x2e2e2f48a0709c1) (w 0x19ba5c6c56d0b71 0x2cfc2074b8f88f6 0x19ac3368a549723 0x2e562a38ab49727)) (q (w 0x1f2a4dec9bd081d 0x1efc33e8b978fc2 0xdec2bf8a549733 0x118c223865306ee) (w 0x1a0433e86cf0d9a 0x1ff43f087c71002 0x8ac2f487bb0f7e 0x17923ddc6610d5e)))) (q (q (q (w 0x13c25ccc64b1732 0x1240a844f1825a 0x1abc3308b889737 0x1a6418188ea973b) (w 0x170c3308b98973f 0x2e862c289a69733 0x1cec36a868905fd 0x1f043f087cf1002)) (q (w 0x26dc33e473b8f7e 0x1ab25d2c5d11747 0x19842f14ba78dba 0xd1c2a38a749753) (w 0x198433e4a7581da 0x2eb618188369757 0x1d34346873f05fd 0x2e8439d88070bca))) (q (q (w 0x1cfe1be81230b0a 0x2ebe2ae84a50b81 0x1b1239dc73b0bc9 0x2ece2668bb19632) (w 0x17425dac7e10f69 0x195c10586c516ea 0x29b653685ce976f 0x2e64325823f1749)) (q (w 0x1efa11fc6610b86 0x1abc5b74b7196e2 0x1f063e787c096df 0x2eda5d2c571134d) (w 0x139c2004bb78692 0x10bc1e680050846 0x62c2b68113085a 0x5440a9852101aa)))))))) (q (q (q (q (q (q (q (w 0x12ac04385bf0b82 0x2ee60408ab0879b 0x23e25ddc303148d 0x2eec11f8bbd8606) (w 0x2daa11fc6990d2a 0x151c4ea4bbf814e 0x29c39a4bc1868e 0x67c0ab8155014a)) (q (w 0x8fa052c1b5033a 0x29e5cf8ba70bf6 0x23ea0abc64b0d7d 0x29e05386990606) (w 0x170211fc3d90bf1 0xdac4d247358906 0xcc42de83a10ae2 0x200c35e86bf0a52))) (q (q (w 0x1a0c3e687cf0fea 0x23d25e1c5fb0d5e 0x1a2c2c884c709ea 0x1ed44d385cf10f6) (w 0x1fc43f087ff0efe 0x1abc35e87ef0fe6 0x170429485710c96 0x192c5e184830b7e)) (q (w 0xc0c4798a5b15ca 0x7d43538bbb177a 0x1ab431386210bf6 0x1dfe36e86990d2e) (w 0x1ed61de864b16f1 0x2de64b885851125 0x1e0a529ca530d05 0x29d25acc64b16b2)))) (q (q (q (w 0x1b425ddc7810e62 0x1f3c3db4bbd8d0a 0x544013814c9787 0x1fbc24c8a52978b) (w 0x294e07f82f08fdf 0x5440a680f51341 0x1dfc5cf4bc783e6 0x2e5c3b240a7814e)) (q (w 0x126420986830ecb 0xa8c1d2477f80d6 0xd5c39b89e7173f 0xe9c16889e69793) (w 0x2bc15a4bcb8742 0x1cdc5e489e7059a 0xbb215acbcb06ae 0x2bfc3d3868d0e66))) (q (q (w 0x1f3c26387b70f06 0xef45dd854701da 0x1a645d64733841a 0x1f7a3c1c30f014e) (w 0x1ede35486c11556 0x26ec3ed47cf8d5e 0x13dc2a387ce9557 0x2eee4f686a8975b)) (q (w 0x12cc3548aab09bd 0x5841974bc989ee 0x2f3e1db8422979b 0x26925e8cac51351) (w 0xa41784bd39776 0x3745994bd5804e 0x1aa454484c897af 0x2e6e0298b9a9513))))) (q (q (q (q (w 0x256a5ecc3111325 0x19842f24bdb8cc2 0x174c3c7878697bb 0x170c1ef83bd09c2) (w 0x1e3e1528a668f0f 0x48c2c28bd11741 0x2f4602585f494cf 0x2f7e3d387690821)) (q (w 0x1da43d387e50d51 0x1af44ed86828ed3 0x2f8e351898497c3 0x20a424c8be10c96) (w 0x21c42a3893d178e 0x7d40a68a4901fe 0x2e825f2c6af05be 0x22444b786bd13a2))) (q (q (w 0x29244eb8a9f0a8e 0x2a840a988710206 0x2f9e357893d05be 0xbc45d083311585) (w 0x2fa6112896f1122 0x26cc0408129024e 0x26ce0a286af127a 0xcc441487ef0d7d)) (q (w 0x2fa23f7cbd500f2 0x25443f789d7153e 0x192c357893d1366 0xe723f7c145130a) (w 0x2f5414189d7070e 0x974130835705e2 0x192c5f381450fde 0x7d411d86a3130a)))) (q (q (q (w 0x1fbe1c48783127a 0x273403a8be512a1 0x7d43f7814d02a2 0x1fbe1c48783127a) (w 0x1e0c3f7861317c5 0x16145e447838712 0x1e0e18887828fdf 0x17024d9c4990825)) (q (w 0x1bb400149cd88a6 0x60c0498b6a8ddb 0x2d3a4ebc1b502fe 0x13d45334be58a8e) (w 0x2fae3578be097d3 0x29ac2634bed8932 0x1ac20947678ece 0xcc41b583a094d7))) (q (q (w 0x1e0c18889e097df 0x1e454f896e8f07 0xb0c4488829169e 0x21c44b089e70a8e) (w 0x1a643528993127a 0x2fc61618828953f 0x54a39fc6610e7d 0xd6419883a5153e)) (q (w 0xadc0fa83a706ae 0x7d41d382ef0f06 0x2fc254fc783056e 0x5325e3c93d178e) (w 0x7d41d38a9f05de 0x2a7e4f08783056e 0x25bc5f8cbe91121 0x21c094812712a2)))))) (q (q (q (q (q (w 0x25843258be71342 0x24f435186a5130a 0x26645e382c31052 0x7d454f86dd0db6) (w 0x2ac06447838f06 0x1e0e1888782927b 0x1b024d0c37513a9 0x120c2df49d58a8e)) (q (w 0x1a043b28410953f 0x24625e3c4990cc2 0x17923c1c7830612 0x2a6c5b44be78b86) (w 0x1aa25f9c4b309ee 0x1f7a37bc7cd0dee 0xc443c147cd972e 0x1c00281388f07))) (q (q (w 0x1e0e34c87828fbf 0x2cca5cbcb45081d 0x151c4d04b338662 0xc4448c49a18682) (w 0x1d343a54bf58612 0x201c5fbc38d0e97 0x2fee24c868297f3 0xf7c5fec5c30bcd)) (q (w 0x2b1656284de97ff 0xcc41ac8bad1059 0x19841ef8b8a9803 0x300e161882a9717) (w 0x213a281c50312a1 0x279c1d24c05861e 0x1a646024c0783c6 0x1b4a3c1c7830622)))) (q (q (q (w 0x2d642654c0596e2 0x302627a89a896b3 0x2da23dfc7e10f7d 0x232a605c4f70966) (w 0x1e0c1888c0d8d32 0x303e2b885bc8f07 0x30461af835104dd 0xda2609c0ed16d1)) (q (w 0x2e0a60ac25d04ce 0x12645b74b838966 0x3b45b14c178586 0x306e35787b49833) (w 0x2692388c74d0e21 0xc444804c1d9586 0xac46084c1f8606 0x21c25583cd0192))) (q (q (w 0x1ab41d383a50c4e 0x1a5447c43cd8dba 0xe9c19886af0f6a 0xf3447886931206) (w 0xadc12088ff097a 0xb0c40a88eb0dba 0x29c2cf8a7b0486 0x29743c18c1f0612)) (q (w 0x303a053c783183e 0xc0c05342418a52 0x29c1878836814f 0x226a053c3030f06) (w 0x29e3c180a70606 0x1d42121c6af1591 0xf361e4842b15c2 0x261a3a8c1231115))))) (q (q (q (q (w 0x8923c1c953077a 0x26e2564c02f051a 0x81456449b98062 0x10061da84009593) (w 0xff21ffc3b507fd 0xecc1eb43fd876a 0xf561d983d487af 0x19ba11cc2070471)) (q (w 0x191432d466f8c8e 0x1976322865c8cb7 0x88a112c2050449 0x8141134223840a) (w 0x1e3e102878e844f 0x1962570c647171d 0x7fc11846598c7a 0xf261d583c88463))) (q (q (w 0xfaa1f3c3ad07cd 0xeb41f443eb875a 0x84e0fe821287d3 0x17121e3c3ab078d) (w 0x7f410a45c58c82 0x2a6603b8a98842b 0x2ffa5a5c4f31695 0x191456c4b8f8c02)) (q (w 0x2b660ef8bca8c8b 0x2e725ccc5fd1731 0x184460d4b9d8bfa 0x11ae2c1846a9797) (w 0x1dfa156c5410559 0x18443da477f8586 0x2e2e3038b8a8f6b 0xad25c9c63f1725)))) (q (q (q (w 0x17f45c442b583be 0x2f1e3038bc69713 0xa3ddc6090f75 0x1bc401240038dd6) (w 0x34e38080d2804b 0xa0212dc71f04b5 0x1ca414046eb8e4e 0x1bc63a083268503)) (q (w 0x10aa193c743064d 0x1dbc21547018eda 0x1c9e3b9842a8e3f 0x11c2215c7750855) (w 0x1e4c28f44718eee 0x1d063cb851e8e53 0x171228fc7950a3d 0x1ebc2e247438f56))) (q (q (w 0x17163d685c48edb 0x1a423b7c7d50d21 0x1ff423846918fae 0x963f8802488e3) (w 0x1ca2378c7f10de1 0x1fc43b747298fe2 0x34e3f080d28edf 0x1c2a3a0c7a70e81)) (q (w 0x1fa43ab470b8e9a 0x96e3f4825a8e9b 0x1c7a380c7e90e01 0x1f64382471f8fd6) (w 0x1c5e3ec87168e0b 0x1d6a38dc7d90e35 0x1f643a147578fb2 0x1c1e3cd87068e87))))))) (q (q (q (q (q (q (w 0x1d723a9c79b0ea5 0x1e6c001475b8f36 0x1c9e3cd87268007 0x1c72384c7470e11) (w 0x1d1c389471d8e8e 0x1cb63a3872c8e27 0x5a3a3c939002d 0xecc00b4435886a)) (q (w 0x1d7645180168767 0x5a3b9c937002d 0xed400b43a98752 0x10be2178016876b) (w 0x5a21dc43b002d 0x24bc00b477591ae 0x1e4e48f80168eef 0x5a3cac923002d))) (q (q (w 0x250400b4797920e 0x1e9e49380168f37 0x5a3d5c933002d 0x24ac00b47ad907a) (w 0x1f5647780168f5f 0x5a3ebc81b002d 0x5421f401790c2 0x1f66453843e802b)) (q (w 0x10fa005c00b087d 0x231c3ec40118022 0x1d1e4638746887f 0x1dca3aec1fb0eb9) (w 0x22941d44773918a 0x1db6101876c8753 0x1d0a2e2c2030b89 0x225c3ba47438406)))) (q (q (q (w 0x1dde45d87768eeb 0x1e523c9c8ab0f25 0x227c3cb4795915e 0x1e6e467879a8f2f) (w 0x1eaa3d3c8b30f4d 0x20cc3d647ab917e 0x1ebe45b87ae8f5b 0x1f5a3eac89b0fa9)) (q (w 0x215c00b47d79022 0x1f662798b56802f 0x1cca3bfc61d0efd 0x18043c34733868e) (w 0x1f8610685d68f0f 0x2c008801514d1 0x5e435e47e99326 0x1c444e0819d02ae))) (q (q (w 0xdf45d088070ffe 0x5e632586af0b0a 0x2a6412a8283044d 0x1dd23f5c2350c56) (w 0x2fea3f8c0f7020a 0x250a3fec2c50c96 0x23ea408c4f70a02 0x1b9a40dc8f107be)) (q (w 0x137c27184bb07c2 0x218633088fa907b 0x2202451c60f11f1 0x2522453c8890c2a) (w 0x250a46bc60f0c32 0x261a477c9590c2a 0x13dc4d449078c1e 0x248e27b8a66923f))))) (q (q (q (q (w 0x249e19e834110b5 0x2a40ce8bbf033d 0x1f3434140a9833e 0x67630c84990d52) (w 0x30a0cfc50b12c1 0xf1a3e6c2a50562 0x2b240ca492b8e9e 0x2dfc2e8492f85e2)) (q (w 0xd92499c9b51382 0x133a1b2c4b7096a 0x1254209493781c6 0x250656884129273) (w 0x131c06e868b1669 0x2b4650789b5099e 0x2cd616882cd04dd 0x170c330822b0bc9))) (q (q (w 0x2dfe2b98a8c96af 0x2efe24484910855 0x2f9a5fdc64d0cf5 0x18fc33e4bff8456) (w 0x16540b14c0f8c7a 0x57c09880da82c7 0x1f1432c4c1b81f2 0x27f42d546598e4e)) (q (w 0x308629584c68f8b 0x14ac611c5730b55 0x309e4d884c8984b 0x1e7c3ce8a0f139e) (w 0x14bc6114c298b56 0x308e14182248a5f 0x2f9a168c2d10145 0x15f43694c2b8cc2)))) (q (q (q (w 0x1d942094c2d86fa 0x2ea62e18ba88ecb 0x30be1ec83f1131a 0x2c00880150f2d) (w 0x25c03e80ca9863 0x24f6038893c80fb 0x22e21bcc3790da1 0x30ce0fe82030ba2)) (q (w 0x173a513c133144d 0x24b449f8c358c96 0x265261bc3ab0762 0x30e631e86430d7e) (w 0x256461dc6af02ad 0x1d141a54c3d92c6 0x116401883d48697 0x116632186bc8063))) (q (q (w 0x1b022cbc59709d5 0x29a23a2c3390d66 0x2be249ec07d127a 0x4cc5344c3f8c96) (w 0xa6c3674c418262 0xfc427442998532 0x116631e84589887 0x311614d829717cd)) (q (w 0x21ca623cbc30fc5 0xf1a624c35b06b2 0x170c2e743c78886 0x190c31f86cc9897) (w 0x313e35b86d0989b 0x258a628c44d0b9d 0xfc42f74c538d4a 0x195c13a86be98ab)))))) (q (q (q (q (q (w 0x316659586be98af 0x2b8e32b8ae318ad 0x2c00a80110eed 0x314e34f8c5298b7) (w 0x2e1262ecb0d0fc9 0x30c25c2c35b119e 0x1adc3674c31922e 0x318600a83b498bf)) (q (w 0xfac631c7570ee1 0x2c00887a698cb 0x24f2633c96d002a 0x30145ff41d383a6) (w 0x31a65ba85ce927b 0x109a635c37b0e45 0x1f144d24c6d87e2 0x31be2be88928f8b))) (q (q (w 0x4d627480550269 0x15f4638c6af1611 0x15ec2b9872698e7 0x15ec2b9877098eb) (w 0x308625a8c2098ef 0x1cda63cc4730959 0x2b6415a8b310566 0xd6442b42b583be)) (q (w 0x31f60f583a698f7 0x16a263fc49b17d5 0xcc43be45a98f3e 0x192c3d94c8195a2) (w 0xd641784c838a72 0x321e4da85ce990b 0x257c44182b5103d 0xfcc6304c89915e)))) (q (q (q (w 0x1ac435e4c6187da 0x29941eb84249917 0x109c0158420991b 0x32461eb8420991f) (w 0x28462d58a110991 0x19f2649c0470845 0x2cdc2e88be7047a 0x16ac4fe86cc992b)) (q (w 0x32661eb8422992f 0x19ba64dc9fd1349 0x14e44d74c9d88ee 0xeec32a85ce993f) (w 0x328e02183e69943 0x119623284610bc5 0xeb41d5840b1239 0x329e13e8212994b))) (q (q (w 0xf161e280e5099d 0x1aa23dbc6870f6d 0x32ae3d08ca9950e 0x139c1fe4cad8b56) (w 0x15a2273c05508f2 0x1f922b4c56f0862 0x32be2d5856f8f4a 0x2a72658c30711a1)) (q (w 0x2d9a659c37d0246 0x2d3265ac4df0d0e 0x107c2e04b4d8a12 0x151c42c4cb78d5a) (w 0x1b5c07988db11d2 0x1d465b87750fe2 0x14a45e2814d02a2 0x32e634988e8996f))))) (q (q (q (q (w 0x54c08288db0a8e 0x1dd45dc808110b2 0x32de65b81270256 0x164c65dc49f0b7d) (w 0x198435789dc997b 0x23a4660c64b197f 0x2c2c685bd0a9a 0x10042118483094a)) (q (w 0x18b447188e1197a 0x1b7435685fb0c4e 0x40c468830111a6 0x1dd40408153006a) (w 0x2394093812b025a 0xac405b4401996e 0x163465bc1ab0352 0x127c25280151987))) (q (q (w 0x330e21b8cc2998b 0x32f42dd86d70ad9 0x234a2c9c0150b26 0x269465c4cc78602) (w 0xcec1c68749139e 0x1ffa19dc2c50386 0x26942e187498ede 0xb6447188e10d5e)) (q (w 0x2ebc313862d11d2 0xcec46986dd0d5a 0x1b741d2433b86d6 0x2dc153830111a6) (w 0x2374259833b034e 0x10b465b85710b22 0x21644688cc30b26 0x3cc07a88db198a)))) (q (q (q (w 0x1dd43f8881301ae 0x5340a88075010e 0xa9e4728401178a 0x3052069c15501a5) (w 0x1cf219dc2df0d26 0x192c200c6610d5e 0xcec1b0859391d2 0xa1415b85fb05aa)) (q (w 0x189c47183a1074a 0x1b74356862d11c2 0x30442c9433b8ae2 0x23942b8833b059a) (w 0xadc2fd83a1112e 0x238431388e3074a 0xb3636e86ad0c5a 0x15642a6800b0225))) (q (q (w 0x5440c580d5182a 0x129420f82d502a6 0x16fc2de84ab093e 0x1ab41d28285059a) (w 0xb7c47286dd0742 0xb364e081568317 0x62c663433b8ffe 0x107e04381528317)) (q (w 0x62c2c9c69911a1 0xe0c13383848317 0xe0e153818b0712 0xca435c8c15070d) (w 0x1b7415b83a71972 0x2b0c367438591a6 0x1cf632586610d5e 0xdac1c28aa911d2))))))))) (q (q (q (q (q (q (q (q (w 0xe9c198862d11c2 0x1ab431388e3056e 0x5e21c2c8d30dba 0x1a641c241798246) (w 0x116c0c480a2870b 0x3140648287005a 0x192c3578a968313 0xe143308cb9050f)) (q (w 0x189c31688e311c2 0x234c36e86ad0bf6 0xa9c0c5836b0706 0x13dc2598a888317) (w 0x3d403a8774854f 0x32c21c1c14d02a2 0xe160c588e70d3e 0x2043f8c10302a5))) (q (q (w 0x2e0a1c1c3831513 0x4bc46e84f70b0a 0x3d442c87750a8e 0x45406e8a3f01fe) (w 0x2a5e4688a890706 0x1a9446e892311b5 0x54c03a87750252 0x23445448383152e)) (q (w 0x239c1c288e9060e 0x1dd21c2c8790316 0x2a241c181270256 0x239c1c2830711a2) (w 0x164c473418b8316 0x234c1c1c30d0602 0x62e0c5838583ea 0x239a54bc60b0d51)))) (q (q (q (w 0x1a7c46883070d26 0x32de3ee86a89587 0x2382661c30d11cd 0x197c1434cc58d2a) (w 0x331e34a85f911c2 0x286c5da8aeb0999 0x151c664c6c70fe6 0x12643b287fc9997)) (q (w 0x26a412086c48ecb 0x173c2eb868505ca 0x29dc4dd8bc30fee 0x13d4265877b0f02) (w 0x2eca120c3bd0966 0x1b125d9c6850d16 0x29dc3fa84cd0d0e 0x33362e787b91786))) (q (q (w 0x2164665c3471995 0x2374097877501fa 0x45434c88d10482 0x54c0a880dd01aa) (w 0x234c1c286390dba 0x2b0c474864b0706 0x62c46c88e1077a 0x1ee453b84cc8c73)) (q (w 0x334628686a8999f 0x1434669cba711cd 0x3fc42c4cd591a6 0x1af4468854705e2) (w 0x175c342820905ca 0x32da172c3310b9e 0x30ec1728cb7936a 0x2e9c4738ca90fe6))))) (q (q (q (q (w 0x23641de863919aa 0x192c1c188d30316 0x18e656188e911c2 0x32a6183869711cd) (w 0x18e446d8153147e 0x1a544734639870a 0xe140a98a3f060e 0x302c09788dc947f)) (q (w 0x1f7442c8775141e 0x23443548aa10206 0x23a41c188d3060e 0x62c46c850d1586) (w 0xe140a880d501ba 0x216407f8cb09817 0x2eb442c4cb197e6 0x54a66ac33106b2))) (q (q (w 0x28fc34a88e71816 0x334a31cc3850c72 0x18e451fc5fb0c32 0xe0c469818b11b2) (w 0x302e0298aec8c73 0x3745618cb111d1 0x1b12658c385029a 0x104c2e584831526)) (q (w 0x1f4c5a187f705da 0x1dec3c08a770df6 0x33141de84cb0f0a 0x1abc1d0833105b2) (w 0x1b1636e84b309ea 0xcc41ae8b6310b1 0x2f1a1aec4b309ea 0x331c4714a9387be)))) (q (q (q (w 0x234024804b1526 0xe9c56c82b71026 0x1b141b589e706ba 0x13d402d889711ca) (w 0x239c2c986dd11b2 0x5345e280dd1962 0xe1456188e90316 0xd7631c838311a6)) (q (w 0x90417382e91795 0x234434a88e10c96 0x2b0c47483850d32 0xd7408a818b11b2) (w 0x16f41988abc8483 0x1f742b88bd51382 0xc1c3548bc911a2 0x1abc1c2824111ce))) (q (q (w 0x236427a8ac311d2 0x49c3ba81150316 0x90631c835d008e 0xc1c4688cd517a9) (w 0x1dd412086dd11ce 0x23a41ae8047024e 0x18e41c188d31586 0x9045f488788483)) (q (w 0x2b0c474818b11b2 0xd7602583fe8483 0x1b1627684ef0b1e 0x26d44e082e502ad) (w 0x4b450e42e58c96 0xb943ff89a6943b 0xef456188e90d5e 0x62c46c869511c2)))))) (q (q (q (q (q (w 0x90446e8a1d10f2 0x1dd403c84ae85cb 0x15422884730252 0x16f427485bf09da) (w 0x2a4c2b882e49527 0x234c1c2818b0dba 0x90446e86390706 0xdf450e887885cb)) (q (w 0x2af62868bd31527 0x1044658c3d909d1 0x2364286863900b6 0x17ac2dd46398316) (w 0x1b3c31c84830ce6 0x2c3455e85711526 0x1f6c3f289c1139e 0x239c28686a90fba))) (q (q (w 0x236412088dd05ca 0x23a435783850316 0x1245e842419586 0x236451f82408093) (w 0x62e1c188d30316 0x236c18386a511a1 0x236c34b88e70316 0x270c2d6418b8316)) (q (w 0x16ac4fd84de8483 0x1aa42b785ae85cb 0x15f435782ac8707 0x1abc56d87fe855b) (w 0x18643544385934a 0x186424a83828bd7 0x18e603c81528707 0x137a51fc0f30ee9)))) (q (q (q (w 0x28964dd89cf144a 0x1dec36082e70991 0x14e43578a250fda 0x32e4549c4f30966) (w 0x237c18388e716aa 0x237465488db0316 0x2b0e4df88e8957b 0x534277804b147d)) (q (w 0x79c09689e9178a 0x23645668b3c947f 0x238c34a83f111c2 0xf642b886cd0cc2) (w 0x21e409684ef09da 0x1fcc4e78acf137e 0x14e41a386c10fda 0x1a4c47486af11b6))) (q (q (w 0x1af434a8b2291c3 0x21e44df87ff1382 0x1abc4708859147e 0x2af434988e90a72) (w 0xc0418388d311ce 0x62c46f8ca911b6 0x26ac351822491c3 0x2f54178877501b2)) (q (w 0x2a841ac814d008e 0x330a471c0ff03ce 0x234447188d30d32 0x11e41ff48e391c2) (w 0x1dd24d5c4ef09da 0x54c093812b00f2 0x54251fc1d9029a 0x1bc0ec8abd8256))))) (q (q (q (q (w 0x198c1ee85e2959b 0x2c8e33086d295b7 0x32ca2c9c8e10b25 0x16ac3ce89bb139e) (w 0x3d43ba4b3d8af2 0x28fe5668a3f0206 0x2d322c9c5931985 0x28fc4094bd19956)) (q (w 0x204e0dc81c510f2 0x247a51fc12f02a1 0x76c43c491f8246 0x32a607a857d029a) (w 0x21e43ba81db1789 0x23a2654c57d1952 0x32ce198835b156a 0x32e60818bd5029d))) (q (q (w 0x76c34f8ac310f1 0x32e43ba80f5029a 0x1e744e089cf1966 0x14ec6548b4d0f3e) (w 0x15f41c14ac39026 0x1d40ed88d910f2 0xe0e284814f029a 0x27a446cc04b09dd)) (q (w 0x12cc46e837d10f2 0x30a43cf8a0f0992 0xe0c06e8509169a 0xe0e29d88131586) (w 0x13ac43c804b13d1 0xe0c2b8857d16aa 0x12cc17243839586 0x23a246ec8dd16aa)))) (q (q (q (w 0x1e744e789bf0d3e 0x4b443c857d169a 0x14241c1811511ba 0x164c46988db0a76) (w 0x234447188591026 0x62e0c588df11c2 0x239a1c1c49b197d 0x2384468818b0d32)) (q (w 0x238446886a50317 0x53402381528b27 0x2c2434382e49027 0x1b8c3a783c890b3) (w 0x21e65078afa8e9f 0x2faa469c1231811 0x37437448dd8c96 0x132c17485d28dd3))) (q (q (w 0x17bc11b85f091bf 0x283c4da88de91c3 0x3f403c814891bf 0x24de1de893691c7) (w 0x2c3a561c60f1955 0x16aa5aac34f166a 0xc4c4734c2995d2 0x32ce31088e09953)) (q (w 0x234265cc6670d99 0x11ac2384cc3860a 0x273c4dd866707b6 0x11c650385e288d7) (w 0x170c61a4cc589c6 0x334e1f88420998f 0x2d9c521ca430cf5 0x2d5456c4cd58cc2))))))) (q (q (q (q (q (q (w 0x2d5632589dc95b3 0x164c41a86991985 0x164e2c988351952 0x2cba034c0691365) (w 0x274a41ac9bb1516 0x274e3578547068e 0x2e32597cb710d9d 0x29b42654b8d83de)) (q (w 0x24de28789369953 0x132a5c5c4b31715 0xef42674cc395d6 0x17f42e84cd78a0e) (w 0x4742704cd98b86 0xe84196878e99b7 0x1abc49f4cdd874e 0x338636e85bc99bf))) (q (q (w 0x1a644764ce383ea 0x339e03f8ab099cb 0x33a6482830119c9 0x33ae319862907fd) (w 0x2c42659c65f1965 0xc1c4764ced837a 0xb92678c69f19df 0x33ce09185790372)) (q (w 0x134a67ac6a51241 0x20ea085c10b07a2 0xc344824cf78626 0x33ee10e82f099f3) (w 0x103a04ec09d02dd 0x76c0a6416f98ba 0x33f61b086c898bb 0xbc267fc08b029d)))) (q (q (q (w 0x323c6484cdd99ba 0x13b423c84ee991f 0x34060fa814c9923 0x340e1d783ad09c1) (w 0x34160ec80850291 0x16aa683c2d90fa5 0x1abc5144d09837e 0x343637c88d49a17)) (q (w 0x343e31480a711a9 0x30dc4768d070f61 0xec41d786990d2a 0x13a402a84ec9a0f) (w 0x344e23f866e9a23 0x19ea68ac05309dd 0x33a24dbc5cf136e 0x337c6834ce98dba))) (q (q (w 0x337e35685fb0d26 0x95a683c5771a15 0x279c1ce4d1780e6 0x346e03989e89a33) (w 0x16f268ec3f50849 0x1b2268fc1f50db6 0xb643b749cd939a 0x4bc68189249a43)) (q (w 0xd640c84d03822a 0x7d467c4d2383de 0xf3c2694cf999ee 0x4a407a80da9a4b) (w 0x34a610482549a4f 0x20ea695c0dd0295 0xc4c1888cf91a1a 0x34b62c585269a1b))))) (q (q (q (q (w 0x3434697c10719ed 0x30dc2a38cce9a1b 0x3fc42f869f127e 0xebc06e83131076) (w 0x1a8c496860f0756 0x1be242fcd0d1242 0x3434188818b19f2 0x54a0c5ccf710be)) (q (w 0x16c40c885f83e6 0x2c34652840f0932 0xeac1d686a90fca 0x2474490850d0c32) (w 0x1a94189883b0316 0x20ec08389209033 0x542652c5190a1a 0x340c207805b19f2))) (q (q (w 0x3d44dd8b430752 0x20ec3bd87810206 0x34bc49083130996 0x186440c80dd194a) (w 0xebc1d6818b123a 0x22c213418b8756 0x17de1f885f69033 0x16fa0c5c18b19dd)) (q (w 0xcfc585483b83ea 0x2a2c1d68ba8867f 0x343c4984b0b925a 0x62c49d86951616) (w 0x17f45d44b0b8bf6 0x24ec58586ac9753 0x1ab449d4b0b8316 0x17f44964ca58316)))) (q (q (q (w 0x30de3498695186e 0x333e16284990d01 0x1ec40c58c371275 0x2bfc6724c379616) (w 0x18a448e892d11aa 0x30dc49886270c42 0xeac58587b1194a 0x33a40c5893b0762)) (q (w 0x1b4a0c5c18b1276 0x2c0449648d593fe 0x14e43e986950fda 0x241436c893f0d5e) (w 0xb6434b89210602 0x62c49483b1075e 0x32a498cce519be 0x321c3c449ff8132))) (q (q (w 0x2c2e2bc85aa95ff 0x24ea61bc3ff09d1 0x642643c93119e2 0x952652c1e701fe) (w 0x183c4964cdf846a 0x24b6498893b0d46 0x142429c8a9b098d 0x62c49483ab075e)) (q (w 0x24b467a89311276 0x24c449d8cef127e 0x24b630786a88317 0x5420c5cc870315) (w 0x7a40a6493180ea 0xb8e171876e990f 0x16ea672c4310b35 0x22c0a84ce98ae2)))))) (q (q (q (q (q (w 0x33c60f4814899df 0x254c4b884f512c5 0x2c00a879499eb 0x1e5267bc95f0022) (w 0x1e5267cc0f50206 0x19ba681c0f301fa 0xb2451c4d0d8552 0xd426883d69473)) (q (w 0x2bec0dc8b0487af 0xdec52a44d18a76 0x1abc4e34b0586ee 0x32dc2e74d0f8a72) (w 0x1abc64b4cb78c96 0x181c56d4d2f8a72 0x38407786ec95b7 0x1df629c877c9a63))) (q (q (w 0x2c00880150f59 0x15346964d33909a 0x34d6196816c9a5b 0x34de24f84a50021) (w 0x94269cc32904dd 0x6a269dc033004e 0xd1c5574d359a6a 0x6f42d74aaf8d5e)) (q (w 0x7640a44d3d892e 0x35064e782429a7f 0x179a3c3c4b30f0d 0x350e10181ff07be) (w 0x1af26a2c6a51159 0x22e43258c3316ea 0x351e1de85d296eb 0x1d726a4c20303fa)))) (q (q (q (w 0x137a6a5c0f50206 0x7fc5ee4a1f943e 0xc4444a4bdd8406 0x353e18988c89a9b) (w 0x1ab26a8c3131061 0x76c1d04d538c5e 0x355e2848d449aab 0x19846164d598d52)) (q (w 0x35760e28b109ab7 0x17926afc3111191 0x15c45b34c05980a 0x804259876e9ac3) (w 0x15dc5b34d638406 0x32cc45e4d658d5e 0x1b326b3c6cd16ce 0x23226b4c6af0aee))) (q (q (w 0x1d726b5c699061a 0x5340a9812900fe 0x8cc1284d6d83ea 0x54c1788737072a) (w 0x4a43ae807f0436 0x35ac44e88c303f6 0x22e20fdc3fb1a96 0x125c56986a30c2a)) (q (w 0x6cc0f8805b101e 0x13b40a6814f0ae2 0x22746a58d6d116a 0x203e34c88c91ad6) (w 0x3204461c7dd19a1 0x203a569c3bd0c2a 0x35b445a8d5703f6 0x35ac44e86991192))))) (q (q (q (q (w 0x352c1f888a907b2 0x1a646af41fb87f6 0x23240fd8d4c901f 0x12542d341fb8d32) (w 0x233445685391903 0x1a943f287a50d3e 0x35360fd84e90ae2 0x28742748ba510e9)) (q (w 0x35325d2c69f119a 0x23245d288b51aae 0x1f6c4e781fb0d32 0x41c0978d6c974b) (w 0x144c45684ef116a 0x23245d286a919a2 0x22546b5889d0d32 0x232430c81fb101e))) (q (q (w 0x29845a6480f8d32 0x6cc0fa8855116a 0x1a945448aa1115a 0x15c443a875d0102) (w 0x13a4096812f0252 0x7ec40788a9142e 0x1a7c46686991192 0x23220fdcd6b113a)) (q (w 0x16c23aec6990c32 0x311c619480f892e 0x23240fd8d5090eb 0x41c37c41fb8d32) (w 0x22b441881f514c3 0x13f427b8505116a 0x35ac44e86991192 0x311e3578d62974b)))) (q (q (q (w 0x353645c864b1865 0x1aa43ee89b50d46 0x22c4280869f119a 0x1d7434c88c903f6) (w 0x34660ed8d188ebb 0x183c32588750d51 0x1d744548ba51172 0x7ec4588311112a)) (q (w 0x1a64464869f119a 0x2a2c5ee41fb8d46 0x21d634c8d4e8ebb 0x1a8c45c85ff1ab1) (w 0x1a6446481fb117a 0x2e9428088a897bb 0x17fc3548311112a 0x7ec45e86a31172))) (q (q (w 0x352a5d2c6991192 0x7d40a88153025e 0x35ac44e8bdd116a 0x2e9445888751062) (w 0x1cc6a58d6c9a9f 0x22d45d288b11a9e 0x2324188889517ba 0x227443a88310d32)) (q (w 0x12d43b748759ad6 0xf9c3ac871f0d62 0x135435288ad077a 0x230445080010402) (w 0x26d42e98c330caa 0x1a7c46681fd0fba 0x2a2c2f385e508d2 0x17fc10188750fb6)))))))) (q (q (q (q (q (q (q (w 0x7ec45e86a31172 0x60ff86991192 0x7ee34f86af1199 0x22c40fd8d631a89) (w 0x643a87dd0002 0x23220fdc3031129 0x226434b8201860e 0xff22f3c8ad0002)) (q (w 0x226223dc5f108f6 0x10a232ac001060e 0xc1444c487588a6 0x19d45ba48a18002) (w 0x15dc6b48d670b4e 0x14e43ff879f0d5e 0x2e9c45a85e709e6 0x418088989183))) (q (q (w 0x227462388c0974b 0x179a460c5e7174a 0x18a40fd45e7988e 0x179c3de8d43117a) (w 0x23042fd80011132 0x22a431981fa8bcf 0x444c88c10bce 0x80600088990402)) (q (w 0x196a2f3cbcb1151 0x232222ec45d0526 0x15dc2d346558caa 0x22a46a488b89183) (w 0x2f2e31781fa9193 0x80446686930ca9 0x2f765d2889c8403 0x1dba5b2c2cb16c9)))) (q (q (q (w 0x18cc4644c338d6a 0x1a5c45685fb0c5e 0x192c34a88b89193 0x22d435785390d7a) (w 0x1ab436c86dd119a 0x2f0c34b88ad1192 0x227437d87f90e62 0x184c6a64c47974a)) (q (w 0x1a5434988b9119a 0x311c44a87311786 0x14e45e58b748e63 0x1b7446688b50d5e) (w 0x17ec00088990db2 0x22f25e5c697115a 0x232431487b10eba 0x227418a875d912a))) (q (q (w 0x17ec00088991796 0x22e431985e69193 0x1a4c46681fd0d2a 0x2e622f3c697115a) (w 0x179c19883a7056e 0xef453a885503ce 0x18cc31488a9117a 0x444c81fd03fe)) (q (w 0x22e43988697115a 0x1a546a687b914ee 0x1a4c46685fb1192 0x22640fd8ba5113a) (w 0xc3c3ae40018002 0x62fd80011062 0x22c1f883b70849 0x225445488bd0baa))))) (q (q (q (q (w 0x184c30885fd176a 0x1abc35e8b750fe6 0x1a5429c88b90c96 0x1a4c5d388cd116a) (w 0x80c0fe88a11062 0x1a5c45682011162 0x54a000cbdd0002 0x4a450b41fb80fe)) (q (w 0x7fe2ae89cc83fb 0x65426986a10061 0x8065b88b668063 0x1712000c0010ca9) (w 0xec43a142038762 0xec61d8876c8b8b 0x33e21ebc45707ad 0x17fc5fe4457820e))) (q (q (w 0x179e2ff8be68bab 0x2d5a32ac3591949 0x18443fe47318c12 0x1d7600689aa8e87) (w 0x1e1a3b6c507193d 0x143f5478789ea 0x196631e86588fd7 0x2e2a3fec5771525)) (q (w 0x183c65b483189ea 0x2256301893c90ab 0x1d9244cc27315c5 0x160c23547658c22) (w 0x22762868ad288d7 0x1faa450c60317fd 0x121c23547eb80ee 0x109401a8c8c88d7)))) (q (q (q (w 0x239c03b8a689153 0x14ac29b842a915b 0xb8e17184ca9163 0x1176364845d0329) (w 0xc943908b930b89 0x2694366827f0542 0x1ca440284590d7a 0x1e2457b89c10ede)) (q (w 0xb7408f80d11352 0x34600084b30316 0x9fc15083250e41 0x116435e89a50d9a) (w 0x1e2457b89c1100a 0x1b8c1f0812509c2 0x40c587030e0a 0x9fc1928c6a8e0b))) (q (q (w 0x201422c86bd134a 0x43c48af71382 0x1af413f87208e53 0x1f4c3ff87ed189a) (w 0xbec192837b0ede 0x5dc3a048b58002 0x1164170842b01e2 0x1ffc40289c10ede)) (q (w 0xf7c1d888b50da2 0x1bb439484dd07b6 0x49408e86e70006 0x1c1600087050316) (w 0x1c9c28f817702b5 0x269436683250cce 0x2704402870708b2 0x1e2457b8abf0e52)))))) (q (q (q (q (q (w 0x62c06887051352 0xef427a8a670966 0x1f4a068c3b9077e 0x47c17d86ed0762) (w 0x137c4d283e107be 0x62c4dd89cf09ba 0x344264415b8002 0x56c3f6877b0d82)) (q (w 0x12cc27a83bd077e 0x1c9432583b081a3 0xc941bd827f0d22 0x1af436083df05f6) (w 0x137426f89a5189a 0x29dc4dd89cf0fee 0x13d406884c70ef6 0x1d3a068c0010966))) (q (q (w 0x34c4458415b8002 0x5de0008b150996 0x178a348c62f04a5 0x1c1e2e1870587be) (w 0x316a154c2a91939 0x114c32d47299306 0x13b423c8a708e83 0x15bc2d8447989de)) (q (w 0x14089456f8d52 0xf7c270474f801a 0xeec32685ce916b 0x7440b648b98d16) (w 0x131a0b6c1af0362 0x1bb40ad842b0a62 0x2c6c263415b8002 0x6c64e08a0f0a86)))) (q (q (q (w 0x4371870301e1 0x18e6081863881e3 0x1b8e09480f50299 0x15ba381c1f502a5) (w 0x67245ec541092e 0xdf454e419d8c96 0x273c464c1230b0a 0x2f4a466c7db1376)) (q (w 0x1eba49ec58506fa 0x92c0a949ab824e 0x20340e28852939b 0x6e40de880a94e3) (w 0x2cd440e480b94e2 0x207624a849b129e 0x4400580150fad 0x27ec4d44a71904e))) (q (q (w 0xa5c14f868093f7 0xa7e3438cb8852f 0x19ec34082770cb1 0xac41488d388cb3) (w 0x6ac51e818f0322 0x14c02b84ea831f 0x11c02584ea8523 0x29d65b686d2947b)) (q (w 0x1744225864f14a9 0x2df2549c0010ba6 0x1c464c4a9d87e2 0x15fc3664ad3800a) (w 0x1d7c1f44ae38d6a 0x29c67785928ebf 0x15fc2c18a549637 0x11142d54b578002))))) (q (q (q (q (w 0x40524b6d8b5e 0x2dae0008b6a814b 0x1eea4ebc00113ad 0x45c947bb8002) (w 0xd96000836496eb 0x1b9a376c0010dd9 0x400146e78002 0x1c8e00087228007)) (q (w 0x1c92054c0010151 0x439047258002 0x96e000825a8e43 0x295241ec0011079) (w 0x45824a558002 0x60008d30960b 0x25fa5c5c0f314d1 0x29a25c9c6290c5e))) (q (q (w 0x31525d2c0f301fa 0xc3914bcb8c46 0x18cc045825897bb 0x2ffe042825097fb) (w 0x311e4a984971055 0x263412882291855 0x30ae2fd862b0116 0x170c33085fd1809)) (q (w 0x316e24a8a74980b 0x542635c4950d01 0x443d74c9980e6 0x327e4bc80150016) (w 0x1043b782e101e1 0x840bd85c9019e 0x1b0435e84dd1352 0x270455f84c9098e)))) (q (q (q (w 0x35a43ff8801141e 0x12cc0c586af1a5e 0x1bb421542e18aee 0x12141ed840a8b93) (w 0x95c0148252994b 0x14642878960996f 0x33e60fa85c09973 0x173a58fc207163d)) (q (w 0x28f402c4b919722 0x176202cc12f0522 0x118c33d42218442 0x1f6c4e786670d9a) (w 0x17d2698c7e3166e 0x3c269cc23507f6 0x14344aa40cf819e 0x253a078c811128a))) (q (q (w 0x33de0058cf70a1a 0x134a6a1c3b90b91 0x108a6a2c3d1020a 0x35261e884d3004e) (w 0x25e23b6c20d0ed9 0x23943b68d4b814e 0x18a44cb895f129e 0x1a4c34b87290c4e)) (q (w 0x1a6447f86950d5a 0xe4c21e84390866 0x353e18389929a9b 0x2bb42fc4d519a9a) (w 0x31541f8812f0c56 0x13dc4268c67142e 0x10cc13486470a22 0x319a6abc43d0872))))))) (q (q (q (q (q (q (w 0x143427b894f1796 0x10f421c84330c8e 0x357e02583fc9ab3 0x34ca6b1cbd911c9) (w 0x27341784d678626 0xc4c472884d020e 0x15c2f749cd8622 0x264a6b5c6470be2)) (q (w 0xe3c1c88d4d139a 0x359a4e6cd5111fe 0x10cc025805502a2 0x358a6b6c43d0872) (w 0x191c6b685f90492 0x102a6b6c9931ad6 0x14e458689790e6a 0x1aa444e87e50a52))) (q (q (w 0x1ca41de869f132e 0x10e4219843d0d46 0x358a39ac3d9129e 0x17ec4c987350c56) (w 0x35c61248aec9adf 0x9a43238d6f0bf2 0x2a8466d8d329adf 0x2fcc3ed886f1376)) (q (w 0x25b406e84b30d52 0x9141238c5505e2 0x17bc57683d90e6a 0x9a43238d6f0be2) (w 0x257c1c783930722 0x183c34f8997139a 0x354447f86a30e52 0x264c21c8433087a)))) (q (q (q (w 0x355c4a747359a9a 0x35344c987350a1a 0xe446b689cd12be 0x1d5c1f447359a9a) (w 0x2fcc43743e98ee2 0x21324e6c0dd01fe 0x10cc2888cf71512 0x33de4af843d0872)) (q (w 0xe1a3f8cbd50fe1 0x27344af4d4d825a 0x15dc06849cd820e 0x92c1124d518d5e) (w 0x17fc4e682f102a6 0x10e421982630e52 0x1a7c4cb87f1087a 0xe441c787351316))) (q (q (w 0x1cc6b145ff8d46 0x1b8c3a3812f02a2 0x1a644c985ff18ce 0x10f421c84330fe2) (w 0x23fa1c7c38f0722 0x355e1c785ff860e 0x35b60a880d502a5 0x93c6b7c30311c9)) (q (w 0x1d1c09583869ae7 0x9a46b981511ada 0xe3c47f839104da 0xe4c6ab89930d5a) (w 0xc6e18d89929aaf 0xd1c2a3864b1999 0x35ce3498996999b 0x1ca41de85c3199a))))) (q (q (q (q (w 0x10cc504862f129e 0x353c2fd843d0872 0xcc082825512be 0x1fc437815301ba) (w 0x8e41c8839319ce 0x23fc6ab800504d2 0x35bc39a898b071e 0x15ba1c7c38f11fe)) (q (w 0x1abc4e443918936 0x359a6b7c9cf1aaf 0x10cc21c843d071e 0x35d618e88fe871f) (w 0xadc143c661050d 0x35de39a898b06d6 0x257a6bcc30f11c9 0x35dc4cb4d7b8d2e))) (q (q (w 0x17f41c789930d26 0x260a39ac7351316 0x264c39a8d778d2a 0x14ec2b7438f871e) (w 0x35f6352895e8e6b 0x35b40a8812f0e8d 0x30de6888c369aff 0x29526c0c0a711c9)) (q (w 0x4146bf4d838ca6 0x4a40a64d8582a6 0x36261ec8ba89b0f 0x1c0a6b1c6991ac5) (w 0x36360408d8b820a 0x327c32585770801 0x10f421c84330dba 0x358c18188fe9b1f)))) (q (q (q (w 0x1a7c2ff4d6391ca 0x1a4c4c94d91932e 0x1c926c8c9971b22 0x2b6c2158279064a) (w 0x147465085d102ae 0xa744da89c11516 0x192c3e487c7197e 0x1a042e18b99050e)) (q (w 0x18bc24c872916de 0x2824356894f0bf6 0x18ec21e84390866 0x1c963578661126a) (w 0x9e4192851d14a9 0x2b6c14e86bd0ba2 0x2e643258ca102ae 0x1abc49a863b0b86))) (q (q (w 0xf7c20542798c0e 0x1a5413c87289b27 0x270454589cf0d9e 0x1a043e487c7136a) (w 0x10cc303849916de 0x1abc330843d0872 0x16fc0f7856c84f3 0x260c4bc86a10b72)) (q (w 0x15c432584830936 0x2cdc5b38bab140a 0x10cc3ed87e3139e 0x1abc35c8661087a) (w 0x2a2467383689b2b 0x22c0fa8d7f0742 0x14244268c6712f2 0x9b4131851109ee)))))) (q (q (q (q (q (w 0x365e21e84390866 0x10e42198a611acd 0x17fa530c5ff087a 0x365c6b3c95f0d4a) (w 0x181435c8d950d52 0xb4c53887251326 0x358c219843d0872 0x36566c882b7071e)) (q (w 0x144c426883b12f1 0x1f2c54385eb0a32 0x12645b78a050ae2 0x18146ca894f095e) (w 0x29c415b87251326 0x10cc21e843905a6 0x1c966b18d910cc2 0x319a3e5c50d1acd))) (q (q (w 0x257c67b84f71afe 0x10cc1838a6111fe 0x253c045843d0872 0x1c941cd8d630f96) (w 0x32fc3258d768f97 0x327c24d8b6f0b42 0xadc3e589930dba 0x10f421c82d314e2)) (q (w 0x36446b186610866 0x1a544c945a18e4a 0x1f2e2fe86051306 0xd455145a18b42) (w 0x54421485770afa 0x18cc04586f916de 0x327c258894f0936 0x10e453886dd04f2)))) (q (q (q (w 0x9e63308433087a 0x10a402a80350e8d 0x1be42138d6d02a2 0x260c4a786310116) (w 0x281432584830932 0x1aa43f18b371756 0x10e453882791326 0x1f2c3308433087a)) (q (w 0x358c16982b70b42 0x9e6392839b1b22 0x1a5c2d8853912bd 0x72434087d10f4a) (w 0x10cc36e8c9f0936 0x1f2c330843d0872 0x260c3518d748b43 0x1f8c59b8bab0c96))) (q (q (w 0x1f2c2d089930d52 0x253c530895e8b43 0x35ea3e5c5190a22 0x264c36e8c9f0a16) (w 0x9e469985a10f96 0x29c46c887250736 0x10cc15b8d6305a6 0x35e213cc43d0872)) (q (w 0x168613c898b0c52 0x16844708ba712f1 0x168613c898b0c8e 0x1d7a392c62b05a9) (w 0x231c40e475f8dda 0xc4c4c947cb84da 0x10cc69985a10fa3 0x327a2d0c43d0872))))) (q (q (q (w 0x1a0a40ecba711c2 0x265c64f864b0f96 0x10cc15b86d90dba 0x265a41dc43d0872) (w 0xe8419886931876 0x17fa41dc38f1076 0x298649689830d46 0x134c0a9802b07a9)) (q (w 0x15044af886f0202 0x1abc4e285290a72 0x10cc21e87290c96 0x15dc6b98a718872) (w 0x7c40538c9f0f96 0x18a431382d511ca 0x29844c9881d0c42 0x10cc134864704c6))) (q (q (w 0x9e44c5843d0872 0x4b423e4a618b42 0x29c42b8857d111e 0x265c0538c9f0f96) (w 0xb54472869303e2 0x207431086290c4e 0x1684134864704c6 0x10cc21c843d18ce)) (w 0x67bc2791316 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089819494550180372486),(1,1823994134176776196),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(18,126033025614159698469126149),(24,66498779292603295183642772),(36,127558852092039),(44,8191322753158112985223),(52,99135754527523827859267601),(61,8560081976655388745861),(62,62871559003799854209179781),(77,66497856833787026402869381),(78,4462669916623847844076646281920645),(82,389300641935207681905832873525591345864708),(83,1843241),(84,3189150858733424164177580376726053472253952017),(103,163423802254450953630540414980),(104,37783433291900095187034185),(105,1042370297902406326266942881811),(120,963886881912594521),(133,990909029500035205),(154,8191322729518545952914),(171,1711436586065633340),(173,254429624190180850772069485349912856758289860076290052),(177,1139531116677685405),(178,999920078253432979),(182,4503234731298638596562915014361230),(183,113945095817803035383988232),(187,31058091870267404045425355146334599523536998932486),(188,4612140929820655869981),(194,837758051981418645),(196,66800826099900788803485832),(197,67),(199,318541185977412686956187226029941211709588),(206,37783396429934945196441617),(207,9150539889658148102169),(216,126035128930331057606770765),(233,5030552625516973389041000359534712),(253,761196308224704645),(254,1040449724912705683),(255,9445872500153832145056),(256,197370525311070),(257,222108194734179),(265,10773132750418941878276),(266,10773348923201055662084),(272,8707908163811694452869),(273,810742502202318980),(274,1026915284316102788),(275,1026919682631049348),(280,10847144907794660253702),(283,1121523314164293729),(284,126455515504774),(287,130857387212871),(288,14056855885013754445856),(289,1720443782971269151),(301,1751958533056086060),(316,129205569724519),(320,129359047465727611898200076),(323,4612154449420261769264),(328,122060220457095),(331,1657381842846081063),(332,210014908588079),(335,210013029818447),(339,4464580490782332067860),(340,16040730801),(342,4612122915973311488029),(346,77379886400857008009109649),(358,1878069772278341692),(360,61662338040781445480423556),(368,2535573577794057614653120601301016),(369,69292905601640972958278238598464970789),(370,240188780772721991280060792854),(397,136355212861481),(403,128150638163960843855085594),(413,1724947384947744828),(415,1711436586065338413),(421,117268165960611931365933084),(425,8633927506343123763357),(426,9335106447525834768546),(430,1035941177416278153),(433,1711436584052219964),(434,262468981064678267941168398340),(444,1720442134173540383),(449,37782916828108075578392593),(450,563001636642340924),(455,129205569839281),(456,36573843403009611417255953),(468,80273342496835),(472,224307217989731),(473,887298196832829572),(474,896305396087570564),(482,102762421323925919113617413),(483,11953868506667541897220),(484,11953940561512800755716),(486,2150183033198643116711202311913476),(490,1026932878649892996),(491,125359158239381),(499,12027664488512367419398),(500,2150187984958800258232302042628102),(501,12027736550504854511622),(510,963883583378350214),(511,1035941177416278150),(512,4612172464368661545008),(527,905311496300560529),(533,15053020595190753755202),(535,923326993851793540),(538,932334193106534532),(541,986377388634980484),(543,119860593524899),(555,815235655193903188),(556,208915598762076),(558,633901773084911518938060529812),(562,13208337187768711651407),(565,1860035030454755401),(567,7933005284632488460420),(568,12654961887705280823366),(572,1008924524635447446),(573,70126220897290830721892486),(574,129207515660374),(616,240188780625134525140777033757),(627,122608969900183),(632,999917328065093785),(641,9150485846462082768921),(655,126941712488478997090025498),(663,12986944727089064181789),(692,1135030266232471708),(695,36573843403009611417649184),(713,1376296),(715,968387732626989206),(720,129205569724568),(724,125731864331660682236395552),(738,218259904036963),(740,262470492037476332790507159556),(746,13208413748962578186278),(755,13208413752811003355174),(757,206716306915401),(763,8781695141207319584934),(767,15772057721),(796,815239503753126021),(802,9298226493818341236872),(810,8117436686676624883865),(812,61147003097275227364555517762478899266),(813,130307430383788),(814,138554371571884),(823,16040706222),(840,9187509969790390550692),(865,1711436585126035516),(866,8486515702033475092617),(869,1711436586065240109),(881,968373436425642131),(882,16711122969),(883,1787965337157812228),(884,720660063085305865),(885,126941195826498353548787724),(886,1842008532686258180),(887,398661728715755823303863435332),(888,126035017979635242799349786),(889,1878069772278341724),(890,93394131665628081068408852),(891,202868016349272),(892,905316444572688532),(893,3547445),(894,1026930674592751688),(896,14352044320389790793794),(897,1013416029299310728),(898,108202919607636519910301769),(899,108202919607636520111628361),(900,3350811),(901,3547421),(904,3547423),(905,3350817),(907,3252517),(909,3252519),(910,3350823),(911,14499618272979467206722),(912,1783483730447679532),(913,1819512527466643500),(914,70428452293635046798360720),(915,14942340130748496445506),(916,1026940575633997924),(918,3350833),(919,117658348167263),(920,196819494412329),(921,2535551290943898797158613677056029),(922,299612925157436720685605191709),(923,8633945525140149616802),(925,272378244514564324465207197718),(926,563006585048645692),(927,4612154449419322048543),(928,130307430424748),(929,13577366643733887983633),(930,1711436584052023325),(931,129202415255684),(932,1724945734069534770),(933,3547457),(934,3187015),(935,954862087519248519),(936,1035914782559625239),(937,3318085),(939,3252551),(941,3318087),(942,1035946125218201747),(943,252563344724350999821138575364),(946,309515538445246095244879077384),(947,12138371980050819596356),(948,180877783793752),(950,37782658542155949037494313),(951,1878068121400131634),(952,14610298737421724516418),(953,80273342496875),(954,756685010740740136),(955,1026900988382969956),(958,126035128817741066922393660),(959,3984893076825209905169),(961,9298185943824139460677),(963,31133566489239492302766102),(965,7896161325634938413108),(967,1053947328648847525),(969,900800198816596040),(970,954843394345042004),(971,864771401797632064),(973,1134987379439861884),(978,3514721),(979,963850593599782998),(981,1035908187637710950),(982,684627416702812184),(983,1008886589873487968),(985,1032474637598514425730978979908),(986,37783433323421443348201508),(987,37783396443447944108728380),(989,309517050155985987236996186153),(991,3449191),(992,3481959),(994,37782510954696409776373792),(997,8670870540683714502737),(998,7047444454062500708488),(999,4612231011163079114812),(1000,16644923417),(1001,1860053722890649650),(1002,810728206269186100),(1003,657604719426961424),(1004,3579060210201176481821),(1007,117658348609669),(1008,107598382910851808959569961),(1012,1117012568181407864),(1013,8523422693281852891271),(1015,4464580488033418338326),(1016,846776246486638725),(1021,3137893),(1022,563003285574426677),(1029,711654512695975969),(1031,106389051208817216156074001),(1032,954873080286224471),(1033,87971199090823),(1036,8560226109437932544153),(1037,8486403092793753395252),(1038,616566079210716148911406940353),(1048,3800421139085892304918),(1050,1022571721747150195846537592854),(1053,63145794343082819113235505844987953253),(1054,8052963392049588138169152433209348),(1066,4612231009514214326340),(1068,2535541389237231524984684995149846),(1071,1013394038731186312),(1072,126455917699124),(1082,8744801638765309755528),(1084,126034095759538893072277533),(1087,711649014467035166),(1098,4058747622509366460457),(1100,114861087508177387602190381),(1102,54708505568571483967103049),(1104,1612349146651205673),(1105,1026919679208005684),(1107,8412616104406569263134),(1108,70126110207819738898407560),(1110,74960817064825511073480744),(1112,123314344747336099095494722),(1114,103366958002694580072947734),(1116,13134550210373355151433),(1118,2535600813381616239707491724926993),(1120,12986944727638820446288),(1121,1873563972419625033),(1124,1720563080050171935),(1126,207263848128543),(1129,12617996332616766791711),(1130,33249039131139350811099168),(1131,125357748330601),(1132,118207567437959),(1134,4612154448320146309168),(1135,8458022326779910829354518493823029),(1136,1121527164670107745),(1137,5903665252851260727429),(1143,8412670170691841892436),(1155,1135032458745421929),(1167,12618117933655130808351),(1169,563016479713959967),(1171,810733703222796349),(1173,14315051745353585434628),(1174,206716307021912),(1175,564567155771003225575670390932),(1176,905311496300576903),(1177,126035128867289459990429732),(1179,102762421323924269040902169),(1180,99135754568064471178706952),(1182,4612231011162810671135),(1184,2109610786955935926285395390889992),(1229,954873080286290009),(1230,103366958043230825345597513),(1231,1008923978503233625),(1232,4612077878328575647773),(1233,846776247090651269),(1234,210015110283326),(1235,210015110283295),(1236,12617996333166656921622),(1237,67705712652168438530211936),(1238,940937193163728710173769506884),(1239,37782658519639600973553700),(1240,210013029818430),(1241,99135754527523827859202056),(1242,3416421),(1243,33249445004552116728627268),(1244,108313439240333),(1245,3383639),(1246,103669226351078687398985736),(1247,210015110307871),(1248,3416445),(1249,3121505),(1250,309521886043776935682948923472),(1251,309521886043776935682948923424),(1252,210014909030462),(1253,102763306745121808962527252),(1254,581886528002841082799942598743),(1255,3383679),(1256,3137917),(1257,4612109403525766094877),(1258,14020088513048594579485),(1259,3166850113202627131669033295454382120826470417),(1260,12617964806319058239519),(1261,3121521),(1262,37783433363966486458892368),(1263,136351589564536),(1264,12147720312),(1265,1157562001754161216),(1266,1013397337601654920),(1267,8633945526239057166495),(1268,869282149525799048),(1269,13208364209916567396422),(1270,3137913),(1271,136901278269492),(1272,98964368982068),(1273,2810197),(1274,9150310206077084893214),(1275,869283249036984350),(1276,5645379301272462032926),(1277,13023824702788267057174),(1278,3137889),(1279,62871706577752443885592712),(1280,7121258459103539544200),(1281,12654862798066708676628),(1282,13577348634285194215472),(1283,2941271),(1284,140754200109225),(1285,13134550210373355077668),(1286,9445444600455944798238),(1287,3416405),(1288,240188780772721990180549165076),(1289,8597047495454515265576),(1290,29319845722928921512034336),(1291,127008023060630),(1292,210015110414430),(1293,3449173),(1294,123709487833241),(1295,115465033841591145481297942),(1296,846776247359185044),(1297,240188176162224716727684694036),(1298,15237560095721581633618),(1299,999917328266420359),(1300,210014908956737),(1301,5645379301270314270748),(1302,7121168378863580069916),(1303,3121511),(1304,57429843203460139597349006),(1305,689132662241525788),(1306,5940558740998611959838),(1307,12986944727638753280032),(1308,8633945523490613698722),(1309,990909029768831124),(1310,122060220211335),(1311,968361891083649159),(1312,7379386762146062336052),(1313,1724939137671037008),(1314,3023207),(1315,16711122996),(1316,9150274193224595308596),(1317,139104864895060),(1318,16979525716),(1319,139100301197364),(1320,16979230772),(1321,846776246755106969),(1322,262470492037476332793191841836),(1323,16979525684),(1324,136902620020788),(1325,109959216431156),(1326,136901277941812),(1327,945888952177100037259702812692),(1328,13873009995456765952087),(1329,37782510954696409239257119),(1330,1044947826982305928),(1331,562998337772101663),(1332,1116972980930379896),(1333,812120101089506725772176728081),(1334,12581165904211053658180),(1335,1026904286045216792),(1336,39050697260795914739609377336833278032),(1337,563006585048891472),(1338,4058752122259763609648),(1339,3514709),(1340,9297843613625530097688),(1341,6641553030194527731764),(1342,7822144650911939199040),(1343,7895931627206777421888),(1344,725165861937872960),(1345,725165861937872926),(1346,127554691555464),(1347,3449209),(1348,905323041642455173),(1349,3383655),(1350,210013029883966),(1351,210013029646387),(1352,1008928926440472731),(1353,484579704875981214396874133141171615416356),(1354,4464575988281746374704),(1355,1693419987257720905),(1356,1040442026653720711),(1357,187474853560408),(1358,1040455223679312073),(1359,1153045214564450385),(1360,869294244422164616),(1361,689133764974657566),(1362,703187724824897537175839735820),(1363,7822108621017824526366),(1364,9445872482559699689625),(1365,3088727),(1366,136902620119112),(1367,1711436584387518493),(1368,720662262310830213),(1369,12618009843965539008582),(1370,208915598639164),(1371,106389051217826614903808017),(1372,905311496300576913),(1373,208915598770236),(1374,720663361822457991),(1375,3449175),(1376,7822320306140880773172),(1377,194071923302488),(1378,14130629347210840129558),(1379,7416352313389977116820),(1380,125355601207437),(1381,14130629347210840129606),(1382,87421443252359),(1383,3449161),(1384,8458230324885248585012813404741700),(1385,564564738657337360201624461447),(1386,309521885453440587979123294228),(1387,37783433260371048564957213),(1388,77379886400846562447302801),(1389,1612345298024783945),(1390,1589839396126556220),(1391,309521885637926044763861516320),(1392,16040648878),(1393,210014103625815),(1394,8412616116498780954676),(1395,2793801),(1396,194071990353982),(1397,13134568226422340083780),(1398,95668787273862),(1399,15827743316089871466576),(1400,14130642861308592717904),(1401,4612122918174683955231),(1402,141304157175905),(1403,3514711),(1404,208915598770268),(1405,102762273731957281459183645),(1406,14429184023),(1407,12654952880505891864644),(1408,1711436586065633372),(1409,8412616123095850721344),(1410,32039854985043497655459884),(1411,12617996333166656921670),(1412,309521885637935054162676383776),(1413,106389051208817217095598111),(1414,3514697),(1415,77379886400854259230040221),(1416,12986944728738331623441),(1417,66497856775239681491239059),(1418,102762421323925919114084425),(1419,810733700538114069),(1420,3121493),(1421,1013420427815624854),(1422,3547447),(1423,8634116660276118233255),(1424,954849988931477588),(1425,210013633888318),(1426,115459537063183035778678894),(1427,309521886043754414385807376404),(1428,124523971592764575579807764),(1429,13134635782615975370820),(1430,14020088513050138026021),(1431,197370525368382),(1432,633896029395861152452834492561),(1433,99515734925349),(1434,8633945523490613641361),(1435,3481969),(1436,3023201),(1437,99135643847065983477424198),(1438,3579082729849721454623),(1439,2924873),(1440,12886376473),(1441,3481929),(1442,12138353964002841231380),(1443,109960827248721),(1444,869299192425062449),(1445,1540284404713824326),(1446,106389936675054051691593757),(1447,563000536795152415),(1448,7121298999746992791697),(1449,240188780625143531241661005846),(1450,37783433363964287234310224),(1451,262472003526792244406432153644),(1452,2535558722513254117167997837934612),(1453,554659404659050867546205044872),(1454,138551351017525),(1455,138549740404789),(1456,309521885305853122939820679188),(1457,37782178872765186920652820),(1458,62870599741582824055120008),(1459,210014909030494),(1460,102763306749625409193877524),(1461,2150128559605231334346751075393563),(1462,12986944728738331992096),(1463,4612181471567312191536),(1464,3137895),(1465,1121523316177813670),(1466,33551491928950896100589612),(1467,1607853794636169276),(1468,1135024764445753439),(1469,123709488226502),(1470,123709756727494),(1471,210013231210558),(1472,37782178872765186920652825),(1473,28413151358217949831938068),(1474,869298644079460476),(1475,8633945525139679756445),(1476,37783433363963737478234150),(1477,74959193782878819228614776),(1478,42540407589477549259013689881365323937),(1479,13208332683068834390054),(1480,2190757759251544668348219971371016),(1481,1121524411662123108),(1482,1711436583582269469),(1483,2109588501919387212659114977165320),(1484,563006585048530982),(1485,91819959591047),(1486,563006585048629286),(1487,9445602264932722991264),(1488,210015110225951),(1489,1607845547359404080),(1490,9150292209824074612856),(1491,136904768757953),(1492,196819494412358),(1493,1657384043480408112),(1494,37783396443445195128143901),(1495,9445872500153832251552),(1496,12581242475300793319484),(1497,309517654471344368206515503124),(1498,3449189),(1499,2535603289261842429467073706270749),(1500,905311496569036933),(1501,210564597743704),(1502,210013365452862),(1503,15053020599039849799746),(1504,37782141979266043915526173),(1505,3481957),(1506,87971199107205),(1507,31133086810834933056151560),(1508,4464580491881843695638),(1509,1071983720276877513),(1510,855787295844065437),(1511,936859236700323909),(1512,299612925157463743932972400669),(1513,4612231011163213332542),(1514,103366240837765),(1515,103366240018453),(1516,16644923433),(1517,126458065182804),(1518,262463237744553761983627837444),(1519,129661131472797063147208712),(1520,37783433354957087375491120),(1521,136351589531748),(1522,4612077878328240103453),(1523,13208364209916567396390),(1524,562997787881971743),(1525,4612172464367923232816),(1526,37782916828102026653466641),(1527,1153027618216861757),(1528,74959230550250231008239689),(1529,37783396443445195127889940),(1530,16644571177),(1531,15975173135897138167840),(1532,14130498728526183006240),(1533,13577299091390624038989),(1534,9187383869000824160409),(1535,6494015113553259995281),(1536,32071459221906423614198497944621719576),(1537,1134986279256465449),(1538,463926293265104934),(1539,633896030576466281221019943071),(1540,12617996332616766791702),(1541,95668787273879),(1542,12148039800),(1543,202317321011248),(1544,9335106449725394895010),(1545,102763306749625409194074141),(1546,1135011022027219100),(1547,37782990615079421003243537),(1548,37782178872765186920849437),(1549,968373436358566035),(1550,4612235516961863745596),(1551,16644472873),(1552,12544222869320035377220),(1553,1026918033095172228),(1554,12986944727089064615968),(1555,945888952177100038910111105044),(1556,36875816589985437895344160),(1557,59487983425897504250148460537895125093),(1558,210014103674911),(1559,886440029462153668466274271333),(1560,981897982156210240),(1561,1878054926790836274),(1562,13134644787616005505092),(1563,1035949974515990728),(1564,208924121587772),(1565,208915598712892),(1566,14020660528483909926972),(1567,208915598712924),(1568,9150553421901131186296),(1569,127008492937417),(1570,13208337187768912715823),(1571,9298059812248247607377),(1572,869298644079050780),(1573,13134568226422474448964),(1574,25636462686),(1575,210013029646395),(1576,107598235323386772811522116),(1577,12147720276),(1578,1071984270166909129),(1579,14020088513049668231213),(1580,940942028867007175288410374204),(1581,33249297399070479692054576),(1582,869282149525799060),(1583,210014103388219),(1584,579421832775745762476176982148),(1585,12064648055249806393410),(1586,2150187984959095415146879673450502),(1587,981902380337037398),(1588,14056905430107817787460),(1589,13577299091390355546160),(1590,8560329699926614810760),(1591,1134993975838253151),(1592,37782510954696409776357408),(1593,37782510945687009619083295),(1594,14942340134597927993410),(1595,14610298741271156064322),(1596,1008921229187940551),(1597,869298644079370268),(1598,9445602263833278390417),(1599,37782916828104776707604497),(1600,12986944728738600517705),(1601,1032479775533247790653750550596),(1602,869294244891959444),(1603,1013396238090027156),(1604,77379074744117759553290256),(1605,1711436585126035547),(1606,70126110207819738898301060),(1607,70126110207823587592184006),(1608,14430101654),(1609,7674750867053080666247),(1610,70622499260158320462221832137971875881),(1611,36876296218843253006073888),(1612,761196308224721031),(1613,194072191680574),(1614,16040730798),(1615,1008926177124515936),(1616,107599010100150317097787465),(1617,12027664488512367419431),(1618,812120101421584155593287475268),(1619,10773389459995748507652),(1620,2190757759251544668354817846444052),(1621,194071923327064),(1622,36573843403010711197777952),(1623,13909281932424078098464),(1624,14899929159),(1625,1121523316177100897),(1626,115465033810065948089704470),(1627,1044931881915957381),(1628,1117009261793714201),(1629,9445746397715132653728),(1630,9445746389468392456351),(1631,4612172464368661528656),(1632,4612154449420262015056),(1633,7221379650771543236786418746949652),(1634,2231322579063310946033274303594518),(1635,13134644787616139747396),(1636,2535568626940742411793932019531796),(1637,2535568626940742380259387772215316),(1638,2535558722513623052041774440882196),(1639,13577299091388744867857),(1640,1693419987324805193),(1641,8560329699926614810820),(1642,4501491999926404235344),(1643,102762421346446116274118676),(1644,1603340847884836900),(1645,12617969311018801217561),(1646,633896029395852145253445492884),(1647,8560329674634894049415),(1648,9187491980684071280800),(1649,9187491980684071280793),(1650,1008928925903593630),(1651,761196308493181061),(1652,1013430876397371487),(1653,9187528000683587739782),(1654,12986944728738331615249),(1655,905316444572688534),(1656,8301741982433502462088),(1657,29319845722928921511714845),(1658,9298122900031526633561),(1659,9187537000734539841622),(1660,9445746396615688069273),(1661,1031427680908943508),(1662,9445872506202152771741),(1663,905316444102901908),(1664,1013416029299327124),(1665,7822126636516986896468),(1666,6235715653377287422097),(1667,1720443783642538049),(1668,106389051217826615440973855),(1669,210015110283329),(1670,16040706225),(1671,37782916796577929780437024),(1672,14899929223),(1673,16040845486),(1674,118210788909191),(1675,8560081976655523029127),(1676,579414275993122874328551252121),(1677,7121204408210355830919),(1678,8560329692229227577479),(1679,9335065933273747693721),(1680,1878068121400131637),(1681,68010194790009567702106260),(1682,1031445275242733716),(1683,968373436022988947),(1684,1044928033423687717),(1685,720660063086247957),(1686,1139534415481462938),(1687,37782990583554224618643488),(1688,1697924136976580687),(1689,981897982155882520),(1690,4503234731599910820776388678795406),(1691,8634089656273023344775),(1692,1044962121572753543),(1693,792726454291046533),(1694,106389051217824415410806801),(1695,5866753748655930482824),(1696,1860055371419754527),(1697,17614096571487847391846150224063021060),(1698,990909029500002437),(1699,107598235323386772274618404),(1700,8117526773515532419205),(1701,15771369513),(1702,7932960241490194538647),(1703,16644923445),(1704,4612122918174616887369),(1705,140754200338601),(1706,9445602264933595340953),(1707,210015110357054),(1708,8671010172059614126165),(1709,210013633912863),(1710,12986944728738331598865),(1711,963883583378350217),(1712,210021687181415),(1713,1925288),(1714,1720443784045273175),(1716,1720443784515035223),(1717,129208187412615),(1718,87971199082632),(1719,227057540587582),(1720,1049436031634694278),(1721,16712032380),(1723,16712032356),(1725,16712032340),(1726,15772065876),(1727,8670938076534572908676),(1728,15772426408),(1729,2535571103424878000936832075251758),(1730,8670938105672100946056),(1731,968361891083747475),(1732,196825936879717),(1733,8301994206003068993669),(1734,8301994210403799998597),(1735,42706500266471885430049949157606219824),(1737,812120101642945084477869203524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693879,get4 s2693879 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693879 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x260c30c8bcb129d 0x319c323892d0d52 0x262c2198439087a 0x298467b899304f2) (w 0x298634f8996925b 0x10e421e881d1a9d 0x9e44c586470866 0x189c41d87289acf)) (q (w 0x10f421c84330c42 0x1f744e082791316 0x17ec49687e3166e 0x35d607e81489077) (w 0x98c16a81f11075 0xc6c41dc5a104d2 0x137a18dcd6711ca 0x18a46a74d79823e))) (q (q (w 0x9e44c58d670636 0x3d408187468637 0x154028816c9acf 0x49c0a6416d801a) (w 0x164a6cac0f51b23 0x36541da4d97814e 0x1b8c1da4d959512 0x76c463812d178a)) (q (w 0x36541fe4d998b42 0x76c21c88c71b32 0x4144af4d958b42 0x35b44c983b509ee) (w 0x231c20d862702a6 0x366621c83fd12da 0x49c6cdc0f70299 0x25e44af8d8d076a)))) (q (q (q (w 0x20744c984fd09ee 0x191c4b683fd1b32 0x10f421c8433118e 0x2ec05b481d83b6) (w 0x5441da80d7034e 0x20740968bc5029a 0xe3c21c8269118e 0x16840ed82791316)) (q (w 0x2ee6ca88ff0636 0x35b4045808705a9 0x231c1318d8d076a 0x7d421c83fd04d2) (w 0x1a5c4c940d78b42 0x35c4bc84fd103b 0x189c5d340d792da 0x13dc279899312f2))) (q (q (w 0x9e44c580d712be 0x35e21c83fd12da 0x25b406b88cd1259 0x16f205dc0bb111e) (w 0xd641cb84e70ada 0xed43f88bc506b6 0x10cc46381f50dc6 0x262c05d83f1087a)) (q (w 0x168418d88ff04f2 0xff6351898281af 0x25e43e5840b077a 0x23fc1ec84bd01ae) (w 0x24b43f28b0d0636 0x135467b89930c32 0x262c05d83f1129e 0xc6c47f8d7d04f2))))) (q (q (q (q (w 0x1fc03c82d481af 0x1684134826302a6 0x1a5c289899285ab 0x139e2d081f512f2) (w 0x53416a81290769 0x35c27385a1118e 0x262c05d83f1129e 0x3dc1da42d584f2)) (q (w 0x139c16a8d85004e 0xfc44a785a1118e 0x35c13c898b0176 0x2e9c6758d80804f) (w 0x1434283899312f2 0x253c06b802712be 0x262c21c80bb07e2 0x5b4447402784f2))) (q (q (w 0x26ec58389d90ae2 0x9b427a892d0fb6 0xf642d0838f087a 0xfd44a783fb12da) (w 0x2ee13c898b004e 0x52446481db111d 0x1f6c08389bb139e 0x168418d892d11fe)) (q (w 0xfec4b680550096 0x257c13c898b004e 0x140440e40d78176 0x2ec4af80d702db) (w 0xfec1fa896d129e 0x9e13c898b004e 0x1c9402981f102a1 0x191c1318d6b0bf2)))) (q (q (q (w 0x9c13c898b04d2 0x5b44a785a100ea 0x17e46b885ee8177 0x262c13486470176) (w 0x302a05dc02704f2 0x17e42f784ef0492 0x9a432380bb12da 0x2ee01382791316)) (q (w 0x924472883b17b1 0x23fa06bc5f90bde 0x2ee05d831b0d4a 0x5b61988b951709) (w 0x9e44c5864701ad 0x141c6a540d7804e 0x9244728627129e 0x257c06b85ef0bf2))) (q (q (w 0x262c01386470176 0x2b4c57642d584f2 0x253c4bc87250956 0x264c28685091ab2) (w 0x17e42f7824905aa 0x9c05d895f01ae 0x191c13182791316 0x53a013c43304d2)) (q (w 0x245a05dc12901ee 0x264c01380d7861a 0x1a6418088fe8493 0x9240138263922e) (w 0x9260968148804f 0x95213cc5fd050d 0x109a143c07f0436 0xc2448b42d5810e)))))) (q (q (q (q (q (w 0x1ac429886bc8637 0x10ce0378746871f 0x16aa02bc0571a29 0xb52273c53909e6) (w 0xb564138a8b1b12 0x12543038b551305 0x1984357894f0d2a 0x14e432388e11316)) (q (w 0x1b744bc869712be 0xb5435686d9132e 0x1af4241849b0fda 0x192c2fe853913ba) (w 0x1a5434b898312be 0x1b644cb86af109a 0x25e4470898b0cc2 0xb5635686470dba))) (q (q (w 0x2f9c1e2804306c9 0x2c9c5458a1b1752 0x1fb43f984910912 0x23fc35e89dd01ce) (w 0x260c34c864b0bfa 0x257c34a850b0a72 0x262c33082d50d2e 0x25e44cb86af11c2)) (q (w 0x18ec32386dd0db2 0x98e13186ad126a 0x15dc24a84fb15dd 0xf160f3886e85ab) (w 0x15dc4e28a710a82 0x125432585c709f6 0x35fa2b6c6af129e 0x1b8c31c874700de)))) (q (q (q (w 0x8f447245a183e2 0x253c66c85e50c66 0x200424a89b50f7e 0xd6443746478ffe) (w 0x336411e85e48e4b 0x239411ec9b50f7e 0x35a431987ff1002 0x98c2fd8d8f0ada)) (q (w 0x15b6330864b0b86 0x125466a8571186d 0x98c2fd8439129e 0x1f2e32586af1316) (w 0x1fd45458bb51929 0x1fc62e187ed0fe6 0x1fc435e85391af5 0x25b43e5863311ca))) (q (q (w 0x1abc13185fb0ada 0x15b64c586610c96 0x15dc6b4864719a9 0x170c13185fb1b1e) (w 0x191e330864b0d5e 0x1c1240ec3df1751 0x2afc3df899d0d16 0x20ee2bb8d691002)) (q (w 0x257c34c876d11fd 0x18844c188e50d2e 0x365c4bc8627129e 0x231e6b982630c52) (w 0x2952466c30f1099 0xa7462b848f064a 0x19ec0ab86bd0a3a 0x2b6c5b38d570cfa))))) (q (q (q (q (w 0x273c3e487f517ce 0x1ec44da8bc31516 0x1a5c4af83bd0b9e 0x35cc32586610d5e) (w 0x18cc4c1894f0b86 0x17ec49a863b0c5e 0x18ee463898b04c6 0xcc42a083c5074d)) (q (w 0x192c3f881570d7a 0x19843578d77004e 0x231c4c582630bf6 0x18ec6cb897911ca) (w 0x18ec47288cd1ae6 0x1f2c323896c878b 0x262c31786331306 0x265c36e897904c6))) (q (q (w 0x10cc41346478db2 0xb0c5e281510eba 0x166c5b781db025a 0x239421e84390ae2) (w 0x20ec4b684950c8e 0x15b44c1862d129e 0x262c33086dd12f2 0xf1436c8997118e)) (q (w 0x25b461b82630bf6 0x260c316894f1076 0x98c2fd84390ada 0x1b644cb86dd12f2) (w 0x231c1e2898b0cc2 0xf1432388e5119a 0x13ec4604263918e 0xe2c4e443c5892a)))) (q (q (q (w 0x1f1c40181570cfa 0x1ef454587c11382 0xe2e35786610c96 0x10ce2e78b3f0815) (w 0xc6a21cc63b11c9 0x532131c43904c6 0x193452a431b8202 0x2c6458a44398c9e)) (q (w 0x2d9a2b6c6bd087b 0x4b4276463b9596 0x1a2c3df87048c8f 0x19845b3863b1002) (w 0x1bc0a8464d87be 0x1f2e13187d08e0b 0x21323e8c57d111d 0x14e444e47cb8f96))) (q (q (w 0x174c65385ce909b 0x15ec33586cc918f 0x118414f84dc919b 0x118c333868091cb) (w 0x24b625585ba922f 0x1476358851d0d79 0x45e08b811b0dd9 0x46e35983370d7d)) (q (w 0x19ea49ac6af16cd 0x270432886bd088a 0x260e3f18b370fba 0xdb61b9836d0e45) (w 0x264a0d8c4b30361 0xdce3e58263139a 0x262e1b98d010f95 0x33f2015c02b09a5))))))) (q (q (q (q (q (q (w 0x359a4cbc6db0ac2 0x1f2c0a6815100e6 0x98c06b8992939b 0x276603f870281af) (w 0x262c093812b0e8e 0x1f6c4e78ba1111e 0x1be44a785010d52 0x264c3e581f506e6)) (q (w 0x1d1a1b9ca6104c6 0x1b8c0978d6703f6 0x7d41b9896d139a 0x17fc6cb87cb01ae) (w 0xdce4bc82631326 0x98c4c9860f07f9 0x353a1b9c37307fb 0x223e47f874784c6))) (q (q (w 0x14a41e2437386e6 0x25e607f814c929f 0x2d9c4c5c6850bc9 0x2f246be4a718cc2) (w 0x15dc131899305ea 0x4540a64acb86e6 0x2b2c5e98a6095a7 0x264c27e874711fe)) (q (w 0x1d1e1b9857704c6 0x64247fc07f1ae9 0x4943734a618a52 0xa7415085e49597) (w 0x714392839c95db 0x2c441b980270366 0x1684413402786e6 0x1aa43f287a5004e)))) (q (q (q (w 0x264c352895f0a12 0x1d1c4b6837304c6 0x21ba013c7cb01ae 0x264c0d981e7169a) (w 0x27341b987cb04c6 0x1e946a686a512be 0x257c28486a90fca 0x9a40138d630d4a)) (q (w 0x1f2c131899304da 0x35c3a3896d06e6 0x9e13189930bfe 0x282a06bc1e70635) (w 0x1f441b94263877a 0x1d1c23e4269804e 0x9a2013c0270ae2 0x1d1c4b68027025a))) (q (q (w 0x9e44783fd0f96 0x131a134c041019d 0x2862136c3c318a2 0x160c26e831b88d2) (w 0x7540f7888686e7 0x11f615b83a287fb 0x10aa2d0c2750d05 0x15fc2c186af0362)) (q (w 0x3fc1ac892e8bff 0xefc1ed85c88e4b 0xd6c36d83a68e8f 0x1c960f387248f97) (w 0x3ac29985450b91 0x1184234867a8a67 0x1f461dc842a8a8b 0xde23e5c1f50f95))))) (q (q (q (q (w 0xddc62743798d6e 0xf7c3938202904f 0x14c43b8486f87b6 0x1f44263488f8a86) (w 0x137401082688fa3 0x1f6c50789bb098e 0x12cc3548bc90fba 0x1d1a134c18b09ee)) (q (w 0x214a497c3b907c2 0x8ac2f4495f83ba 0x14ce06f853292db 0x279a137c02704dd) (w 0x9c5874993804e 0xd4e0138352939b 0x2e1a39bc0270e6d 0x9c3c749e7804e))) (q (q (w 0x282e0138c068f1f 0xd52577c0271821 0x9c5984355804e 0x2e013800a961f) (w 0x42598c0271669 0x9c00a4011804e 0xad601382b4802b 0x337259ac02718c1)) (q (w 0x9c56c4b3f804e 0x28e60138a3895b3 0x63a5a6c0271a6d 0x9c68c418f804e) (w 0x9e0138b1e96ab 0x1f4a58fc2db0fa5 0x27dc0a44b8585f2 0x2e56093879a970f)))) (q (q (q (w 0x20ba58fc6b3163d 0x2f664fb884503c6 0x301e0f381f510d1 0xe72605c539054d) (w 0x2c3ea4c11856e 0x24cc59986c6989f 0xd2e12d834a8d8f 0x1082499c0f50f2d)) (q (w 0x27043634b338c56 0x31461148be68d8f 0x192c35486c70fb9 0x315e5078b148d8f) (w 0x118e23384630815 0x214a4f9c9f31169 0xff61fe886903c6 0x54627c011189d))) (q (q (w 0x32560768c0698c3 0x329e4c98a390739 0x28b266eca390749 0x86412c4a2d83b6) (w 0x34d40d74cf796aa 0x1be205ac12b016a 0xf842704cfd83d2 0x34660ee86f89a2b)) (q (w 0x2c5c41680ed106d 0x34560928d149a6b 0x257e541895f10d1 0x254a541c08502a5) (w 0x175a69bc8e90df2 0x24441048d4b8c96 0x2c0a6a6ccfb05e2 0x3640c84d4f8d46)))))) (q (q (q (q (q (w 0x102c1f085329ab3 0x1f945078b0d0996 0x358e27b84b30fba 0x359e07980fd0f5d) (w 0x35ae51681d110f9 0x35c60eb81ef10f9 0x35ce0fa81e910b9 0x139a6bbccef1211)) (q (w 0x532273c4f71956 0x3743d285ab0366 0x13dc35482a70fca 0x25e2655cbc9022a) (w 0x25e26b5c85d1ad6 0x4400b497983a2 0x131a6bdc00b002a 0x12cc3ee8a0f1a9e))) (q (q (w 0x63a6bec40309ee 0x57c3ea4d7f82be 0x5240c7807f00e6 0x1a8c3c1418f9136) (w 0x108c31887409b03 0x164a3a0c08b084a 0x11842154d858622 0x16bc6128b6d022e)) (q (w 0xeb42bb813d01ca 0x9a40bd87ce81cb 0x15dc27b853909ce 0x9a634f8850822f) (w 0x2f240728837022e 0x2acc3f287a50aee 0x12cc35487db1376 0x9a441b40e589ee)))) (q (q (q (w 0x3960728c0b0626 0x82458084c51a95 0x37467d82f1108e 0x27044da86af1802) (w 0xc4c27b86a90fba 0x20e2273cd85022f 0x139e2738ab38626 0x2db60d6804d0355)) (q (w 0xfe454c8d5f04a1 0xfe632f82350bf2 0x85c600c161194d 0x302e1ac8d2305e2) (w 0x2db6600899316d9 0x355c36783f91091 0x9c410b82cf160a 0x302c07c87ad16da))) (q (q (w 0x20bc41683591346 0xff418988451066 0x15c40728d8509aa 0x6c42c1857f0b0a) (w 0x2fcc3ed89cf0d5e 0x132429484cb0756 0x1f7450784b309ce 0x39655984f70d52)) (q (w 0x20da1fccc010321 0x39607283fd8626 0x139e1ce82cf07f1 0xe7422d82d3013d) (w 0x30044c983f9031a 0x9a618982689817 0x1fba072c3fd01ca 0x45c13447ef8246))))) (q (q (q (q (w 0x177c1f441179b0a 0x47c17d892f0fa6 0x1b341d5804108d2 0x26ec4e784cb09ba) (w 0x1f6c2a18531141e 0x1aa41538bc90fba 0x13dc25986af17a6 0x39408b8269054f)) (q (w 0x1f5a072c3fd1566 0x4ac3bb8793033a 0xb4c1258b87024e 0x85c67d8b55056e) (w 0x27dc37c82f10436 0x22041de8d4a822f 0x82437c81171112 0x26d44fb82f119f6))) (q (q (w 0x45e27b86a90fba 0x2d5c6ab8203163d 0xa543258653160a 0x45c19887370d7e) (w 0x1f6c4e789c10966 0x1aa43ee81b10e4e 0x160c2bf86af09ee 0x45e2bb85850316)) (q (w 0x994178816d18f5 0x1f744e08117040a 0x2b4208bc4f70d52 0x20ac3ee84991ac6) (w 0x302c16988730d52 0x2de43c1898716aa 0x86c37c869f12a6 0xbc467d8205042e)))) (q (q (q (w 0x160c0c584f709aa 0x45c2bb858513ee 0x14cc37687d082db 0x1f6c50789bb1a2a) (w 0x3ac06f86a90fba 0x5b41ad8c491a6e 0x13dc25980dd022e 0x160c2bf818b0622)) (q (w 0x6762bb858513ee 0x80e039812b13f1 0x3d4081801710a6 0x15dc5f9811701fe) (w 0x132a08bc19d0b0a 0x1aa43ee8a0f1b02 0x12cc0b6835b0df2 0x15dc2c289f709ee))) (q (q (w 0x1e6a0b6c117033a 0x135434f8b790406 0x3d408b85770b0a 0x3946c2816d0206) (w 0x33ec5818d4c822f 0x1cc095814882db 0x92e0938d7e833b 0x67412581fb0f2d)) (q (w 0x2eb43e7885d0a52 0x15c437c816d0662 0x243c43e81dd113e 0x13dc35487dd136a) (w 0x21720b6c5770b0a 0x5b406e80ff17e6 0x9a634f891a82db 0x3946c2811702da)))))))) (q (q (q (q (q (q (q (w 0x216c04d83f8822f 0x21bc58a85290a8e 0x6437682dd0ede 0x45409384e10faa) (w 0x283c0ce889b0316 0x26e25984f71a2a 0x3ac294818f10b5 0x1b9c1df84cb098e)) (q (w 0x52403f87d5019a 0x13dc2598d150136 0x26e507819d0316 0xb74325886f0edd) (w 0x138400c83e10dda 0x63c12581150faa 0x1f3c35f885b0a52 0x1dc404d8331175a))) (q (q (w 0x27042ff81b11376 0x1abc35487dd0fb6 0x15c40c584f70966 0x23ac44d85830afe) (w 0x23c42c2887b033a 0x39453d8d850df2 0x264a04dc1170aee 0x35541d3816d859e)) (q (w 0x92e51c8a0a831f 0x1b6c0c7835f06a2 0x3cc10187d485f7 0x3745f9885b01fa) (w 0x21ec17d89030136 0x226c47b8a7b11d6 0x36142bb8585022e 0x26ec48f409b81ca)))) (q (q (q (w 0x1aa429d87db145a 0x27da08bc4f71956 0x2f2208bc1170fde 0x45c07242038246) (w 0x2b4c5e441178136 0x39404d811707f3 0x45464c879a8a67 0x40c153869f1792)) (q (w 0x45c29980dd01ea 0x45e04d80e51b0a 0x14ec08a81231ad5 0x14ce4878cab1792) (w 0x14cc0ee820310f9 0x14ce29d8caa8407 0x45c04d820301c9 0x104c24c88168407))) (q (q (w 0x13140a4805b010a 0x1f946be8115161a 0x13dc15386a91792 0x39404d86f91212) (w 0x9a408b82031b0a 0x100c6a74269822e 0x4545078d770996 0x12cc3548bc90fba)) (q (w 0x80c13480dd09ee 0x26c0728d85022e 0x79c299885a822f 0xfe4101c8eb14f6) (w 0x9a608b80e50136 0x3f40798c990fa9 0x14cc5e4885b022a 0x3614072820311ee))))) (q (q (q (q (w 0xfe608b809b04d2 0xfe417d87ef10f5 0x9a406e82a71206 0x45c44d88eb0406) (w 0x26e6c280e50136 0x8c2072c3bf1a85 0x19a436741178e3a 0x9a604589e48407)) (q (w 0x20da153c3b11865 0xc3404d43b18642 0x3b44af81488137 0x19a433e43f981ba) (w 0x3bc373888e898b 0x14ce26584c701c2 0x177e65b822704a5 0xef407286ed054d))) (q (q (w 0xc1c04d42a7877e 0xcc46088c0e8137 0x24540f1869f1872 0x15dc1b5837112ee) (w 0x232436686cf111a 0x27044dd89cf166e 0x1aa43ee87db0fc6 0x26c27b863f0c86)) (q (w 0x33f22ffc09b11fa 0x34843ee463f81fe 0x17fc32084b30c86 0x26e04d84f70d52) (w 0x2ec22ffc2c913cd 0x19066098547068e 0x1c7645a8a07171d 0x1f46430838b17cd)))) (q (q (q (w 0x11ee314847b0be9 0x213a3f7cae10be1 0xcba40bc87101c6 0x2bfc45a432f81b2) (w 0x1a02437c64b0b86 0x18a447d488d9672 0x2c5458c8b00913f 0xa8413f834a9193)) (q (w 0x1b0435e8325123f 0x1abc29c89a51432 0x1abc1a08b60925f 0x1f463e888fa940f) (w 0x151c357864b164d 0x2ace34a8a4711f2 0x2d9c3668cb311f5 0x2bfe4ed815695a7))) (q (q (w 0x2ce616588290e86 0x8a4119871d1319 0xcc41a98b3904a2 0x29a410d89a300fe) (w 0x45446581270256 0x2ce6185884e8e3b 0x10f455a471d8e3a 0x21c25b0c3410a8e)) (q (w 0x12cc4a88b610e3a 0x26c53388910d5e 0x2de631f8b388e3b 0x205a5c3c71d0136) (w 0x21c450380dd1a32 0x2244259871d170e 0x29a238ec09b14ce 0x23225c3c1270256)))))) (q (q (q (q (q (w 0x2eb64388b8f8a8e 0x2c9c06e86f9102d 0x24ba5d8c8710a8e 0x20143608d0b02f6) (w 0xb943c48af71382 0x15dc29c8b831352 0x302a0bdc6af0966 0x24be1ac89a31442)) (q (w 0x2db4167805304a1 0x26a46a585710412 0x1e0402389bb1786 0x35426581370ef6) (w 0x268c5c3892f01ba 0x26c46584b306b2 0x2eb4510c11509aa 0x224435784b3077a))) (q (q (w 0x108a5d6c09b14ce 0x264c5b683a10b66 0x22b402980551402 0x268c06a83b7026e) (w 0xd6431f892f1442 0x26c465823b09aa 0x192c5d689511762 0x25ec38e891913ea)) (q (w 0x1abc259811502f6 0x4de04d8a671122 0x524414805b0ec9 0xef459c80ff1a0a) (w 0x299c44881d712a2 0x1c7604d8b790136 0x5ec08e8979109d 0x299c448871d12f6)))) (q (q (q (w 0x254238ec1370136 0x2d8406e881719fe 0x12cc38e8871140e 0x17e238ec1370136) (w 0x16ec11a825d193a 0xf642b8898d16da 0x26ec2708c09116a 0x25441de84cb0ef6)) (q (w 0x3e453480dd0966 0x26c46581d5125e 0x108a270c3591346 0x16cc16980511372) (w 0xe841ce81a70326 0x7544c98c0116da 0x355c5b88be680a3 0x8a41b5898d0cc2))) (q (q (w 0xb3c500839d1532 0x14a427088ad00a2 0x5ec4bd864b164e 0x3fc534884f023a) (w 0x268c49780dd01f2 0x8ec259835903aa 0x299c44886af1196 0x26c38e8919026e)) (q (w 0x33fc58a895080a3 0x1fcc06e88171436 0x151c3258b01164e 0x1abc09b805110e2) (w 0x103a028c09b0966 0x13865a1813780b6 0x36a38ec1cd101d 0x203e07c876582be))))) (q (q (q (q (w 0x213c0ee8a89170d 0x4ec4a8826912a2 0x12cc4f98b14902f 0x24be1628bf6915b) (w 0x19a417f81171161 0x1b4c5478b230cce 0x26c02889de822f 0xd9e1b38a5280a3)) (q (w 0x14604d805117c5 0x94412c862b0471 0x1ffa142c25d050a 0x1abc5d086f38de6) (w 0x151c40b889112f3 0x13d44a8863f10e2 0x13e442784f312f6 0x18ac66f49a397c6))) (q (q (w 0x277e1ec84e49373 0x27ce31583f51151 0x268e04d89a313c1 0x1424fac69b1309) (w 0x6cc17240519346 0x7ac1ce49a3822a 0x10f621e86c083d7 0x2806039812b13c9)) (q (w 0x3542510cb2b1601 0x2e3c4344a538a72 0x2cae35784b314a6 0x2ce603f80730f35) (w 0xbc25b8cd6f0fd9 0x222a5bcc0ff06a6 0x336c4284b8f94ce 0x1f0c3b78af70d5e)))) (q (q (q (w 0x2eb62e18ba90f7a 0x9525c7cb8f131d 0xa642624bb18452 0x179417c86ce9793) (w 0x1ec454589cf0fa6 0xbe62e1866119b2 0xbe25f1c2730cf9 0x317a17cc6af0c96)) (q (w 0x1d2635b82db0e92 0x17924dcc0771371 0x360a332c665045a 0x1a640284bf38ca2) (w 0x54c0f9881480a3 0x10cc02d80dd0932 0x206c2e18b911952 0x23e447884b311f6))) (q (q (w 0x49c3ea443395ca 0x339c643819d17ef 0x8240398cde9817 0x3740798b590faa) (w 0x216c4af8ce71816 0x23ac5f48b6110f6 0x192c2198629174e 0x26c48084b311ee)) (q (w 0x294c57288f911e2 0x10ce02888f1106e 0x21be314886f11f5 0xcc41a78b8110b5) (w 0xb3c51c89930742 0xc2c47586dd03c6 0x21ec44d84b304b2 0xa2c1d34b5994ce))))))) (q (q (q (q (q (q (w 0x89a145c1e31416 0x914141847b000a 0xc2c47586dd0516 0x2d64104878711f6) (w 0x23e4478889b09aa 0xa2e533887b023a 0x23ec40d89bd1169 0x2c5c55949bd91e2)) (q (w 0x91c4e64ab390b6 0x26f4559804908f6 0x16c18588eb0dba 0x1354533887b0516) (w 0x10cc08e886f1136 0x240447888f915ca 0x12625980510136 0x52123c2091761))) (q (q (w 0x23da145c54f0abe 0x2d02024c0510092 0x12448144338dba 0x23c44818a5300a2) (w 0x144480869500a2 0x3f442d40498136 0x4ac06e87d5140e 0x77413486f91ada)) (q (w 0x2e9c4758a6710f6 0x9a604586330966 0x28d447589271611 0x5444f4814f0366) (w 0x1abc533811510f6 0x11ee29c857702f6 0x23da437ca6d098d 0x2404045826908f6)))) (q (q (q (w 0x12402889030136 0x24042198a0884d3 0x9a441b80490136 0x5ec47b404980a2) (w 0x9a441b811d0092 0x2a4a024c0511206 0x1d84652417b8d0a 0x1a4c024426988d6)) (q (w 0x126028809b1202 0x23ec3e8824705f1 0x2ee46b687d4848f 0x2f82219c1e905f3) (w 0x2ff421482b70906 0x35b40898033006a 0x268443d81dd0df2 0x1fac219885b0a8e))) (q (q (w 0x12f447c864b048e 0x2e9c475808b0966 0x26c48086af0c66 0x23dc47889f10d2a) (w 0x12427984f50f16 0x135425e80511202 0xef443740498136 0x153c1458c4e80a3)) (q (w 0x15342ae8c60848f 0x1e2450782e28517 0x13d425988b50f0e 0x122171c5c3077a) (w 0xae4262447b8602 0x1e1e0958b94898b 0x1f462c183e31989 0x19844f584d916cd))))) (q (q (q (q (w 0x26f602a879a90df 0x18c410f83d30bb1 0x281e0eb814c93e3 0x1e6a1f0c3e10b91) (w 0x18cc4a54a3599ce 0x15e46844a6d8c52 0x2c5e3b18b3a9567 0x2d4a5accb2f17cd)) (q (w 0x15e441583d90936 0x224c0d981e5191a 0x135456386f90fbe 0x2b1e0458633022a) (w 0x35445480fd1379 0x2b1e0458633158e 0x8e25a9c1d111fd 0xa8e12c82550546))) (q (q (w 0x2d86434895f19cd 0x2b5c3cb80f310b9 0x1b2c58286ce9703 0x15fc3f681b1100a) (w 0x20d43c48af70b06 0x198445a864d07be 0x6420d8c6af0966 0x2d8a0c8c4e7034a)) (q (w 0x37443881a5868e 0x2e1c03f815319ce 0x22440fa80490966 0x139e04d897b14ce) (w 0x273c2f482fd0d9d 0x394265877b1516 0x6c42c1857f023e 0x12cc330864d07be)))) (q (q (q (w 0xe5c5b64b958d5e 0x346c5344b6d859e 0x21c447f8a0701e6 0x139c677895115ae) (w 0x7d43578a671122 0x26c024897b1232 0x69606e81a489cf 0x1fc673815310ba)) (q (w 0x77409581270f2e 0x12cc36e8a6710fa 0x1abc56b8b60940f 0x221c09581270f5e) (w 0x11ec2738a0714ce 0x6945b04bb18092 0x1ebc5d889470df2 0x221c4fb812b024e))) (q (q (w 0x12cc503890f14ce 0x69623d84e70092 0x1cc6bb8b810299 0x21f44fc81dd00fe) (w 0x281e36e86af14ce 0x14cc1fc84e10f01 0x47c09280e5172a 0xf7c0d885830afe)) (q (w 0x1abc0c584b30c9a 0x1cc6b344e194ce 0x2b5c43489e918ba 0x243c53388870d5e) (w 0x11ec27381a5140e 0x22c4f445338092 0x299c4438533128e 0x139c0d28a07121e)))))) (q (q (q (q (q (w 0x1a020d2c47b0092 0xc1442744e7856e 0x281e04d80490a67 0xb3c1cb8c010325) (w 0x281e0d28a068327 0x20e45c0c2df1681 0x150c2988a54972b 0x1b745a088389763)) (q (w 0x11ec02482df140e 0xc144224a07834a 0x6940248a071817 0x6944f18998834b) (w 0x1b7a0d2c47b0136 0x27c44c24a078b3e 0xb4c3128258981f 0x281e50381a49823))) (q (q (w 0x246c609c7fd0091 0x2c9a612c1a508f6 0x12cc3578d690ce6 0x273c3cf85a70a72) (w 0x30ce264877b141e 0x30e602487fd0349 0x30ce29c84b31865 0x24e4205803d02ed)) (q (w 0x12cc3c1898704d2 0x1e345a18789141e 0x5de34a84950806 0x1a5456342698092) (w 0x2bec439826912a6 0x4544d48789141e 0x62c02484b3097a 0x30e42bb8851140e)))) (q (q (q (w 0x1a142384269834a 0x19341ef899d08e3 0x73a4cec6610aee 0x1e7c49c85af00c6) (w 0x132c3c08a0f1686 0x1d1c38980010dda 0x14ec29b852b1162 0xf6c24a818b0966)) (q (w 0x283c15384c6839f 0xf6c0e785a70f3e 0x137468a811f0246 0x12544ce81771352) (w 0xb642bb818b0966 0x224c268887282ef 0x22c67789e903ce 0x15dc134817712a6))) (q (q (w 0x1242598c3910a2 0x281c61281a508f6 0x73e2bb8c32834b 0x724134c49b0b61) (w 0x12418281a48393 0x17cc164866e834b 0xfa43158a9908be 0xbfc27285e1131a)) (q (w 0x200458e876f157e 0x16141be88070ffe 0xec02980551742 0x3f45c38a691122) (w 0x150c2a3853110e2 0x1abc08a89510966 0x18c42208644854f 0x17344c283cd13e2))))) (q (q (q (q (w 0x1f4c50d82ed099a 0x1fe43f687f30df6 0x2ee44388347156a 0x16144488b870032) (w 0x33bc25985830afe 0x254437c80dd0116 0xf364cc86af03ea 0xf644c6862b0849)) (q (w 0x26ec4e784e5126a 0x21c41a38ab50fda 0x1be40458bb9006a 0x1bb60fa8cef022a) (w 0xedc4c286310849 0x283c4e084cd1602 0x1c4e02a8ba10ffe 0x1bb45c38a691122))) (q (q (w 0x1abc16c82a7079a 0x22c37c8d6d01ba 0x213c4a881f519de 0x12cc4cc897b1232) (w 0x62c27a84f30092 0x26c23d81a509f2 0xadc24188dc879b 0x10a448885470ddb)) (q (w 0xd434a885d17fa 0x1be43cb80fd0066 0x18cc0ee812b024e 0x2dcc48947478116) (w 0x8a41ec85e11152 0x35cc17f84e50df2 0x2f0458e876f157e 0xdf440387ff1002)))) (q (q (q (w 0x1d1c43e8ba10b0a 0x18cc25984bd022a 0x1d1e16c86af0116 0x35cc503c37d1781) (w 0x22c3a3815113f2 0x278c48788391212 0x151c37689728e8f 0x2d8434a8bfd0852)) (q (w 0x1be43d78033006a 0x221c4fb812b024e 0x25d2376c08b0c66 0xf642f088a916e6) (w 0xbfc27286f90452 0x2c743b78abf180e 0x201c3ff88011782 0x1bb45d0858506fa))) (q (q (w 0x18cc25984bd022a 0x1bb616c86af0116 0x5444fc8a07180d 0x21144a3808b0dda) (w 0xf344f187470dba 0x69427c84f309ea 0x173a0d2c04908f6 0xef417188ad0d76)) (q (w 0x22d43c489b50b86 0x11ec48c42e38966 0x299c44843cd8136 0x232c56b8871139a) (w 0x294c4bd46bb8d5e 0x21c41a7818e8ddb 0x1aec56b88911472 0x7d446586af14ce))))))))) (q (q (q (q (q (q (q (q (w 0x6944cc83cd109e 0x2664376809b0092 0x303c5c3434f8136 0x2c9c44886490c96) (w 0x12cc3578a67054e 0xb6406e89511276 0x7d467786f91ada 0x2544045899912f6)) (q (w 0x1241a787fd109e 0xc141e6809b1332 0xc0448c434f8092 0x27c443a87e88d77) (w 0x6b44c2858d0c62 0xbb426680b70b9a 0x1f4c50d82d30656 0x282c1b489930df6))) (q (q (w 0xa143fc87ed0fe6 0xcc01a86c1182a 0x2e1c095833101fa 0x232c16f818f197a) (w 0x37404581511332 0x2de16c81f50df2 0x2dc44887130271 0x135435782d9054e)) (q (w 0x266449d80490966 0x22c6b68151034a 0x25440fa86f901ba 0xf34279897b09ea) (w 0x26c1a784f9109e 0x6b631486ac816f 0x32a45c8805b07f1 0x170c08a8123050b)))) (q (q (q (w 0x2c0c32583df05c6 0x18a43178a131226 0x20e450489090d5a 0x8ec04d84b308f6) (w 0x167c05b81a50092 0x1245c0804916ba 0xd3e3308706854f 0x28241b4c6951291)) (q (w 0x28245298908879b 0x11ec48780b7034a 0x2d7402442a7854e 0x17fc4e642a7854e) (w 0x21b4376c18f07f3 0x12cc3578641171e 0x21240fa864b117e 0x18a45d3470792ea))) (q (q (w 0x221c4fb86ec8e27 0x1bb645b8be91656 0x21123a3c0ed1995 0x1bb638387130dda) (w 0x1bb63768a6d0d59 0x54406e805b172d 0x2eb2383c1f51a02 0x1c1c16c83df0966)) (q (w 0x4541ef83bd0966 0xa123fec6ed05c6 0x2114091864b077a 0xf7c17181150ffa) (w 0xa1637685c30966 0x1fb40c7833102ad 0x1abc53387d3141a 0x170c04d823b0966))))) (q (q (q (q (w 0xa9c0d281f505b2 0x251c41f88ab0092 0x12437682851412 0xa1605b82a7034a) (w 0x14e417042e394a6 0x252c470865f05c3 0xb82376ca6d1412 0xb8c14286ed0cc2)) (q (w 0x94a142c0b7034a 0xa12170c205040e 0x1382142c049060a 0x2e4c42381b1022a) (w 0x6c60c580490c5e 0x1a54171cba712e5 0x2dc15382850362 0xa1405b81a5079a))) (q (q (w 0xc1402441b19826 0x12418281b0850b 0x45457b88b48363 0xf7c1a787070f86) (w 0x18bc4c789870f06 0x254c2598ba70c52 0xd3c0bb897c869f 0x1244288a0912a6)) (q (w 0x2dc1538389034a 0x5de02483050362 0x1dbc3de87ff10dd 0x29b416c85c30d5e) (w 0x12425986ad079a 0x5dc27a80b7034a 0x6c45048cf48363 0x12f40d280b702ee)))) (q (q (q (w 0x1b6c35d40b789aa 0x25ec05b804902ef 0x21e443841a58136 0x2e1c6048ce70f12) (w 0x24e20d8c4b3022a 0x53402d80dd168a 0x12cc0ed81b113d2 0x20145de41b18136)) (q (w 0x30243c48af711be 0x6c4448812306fa 0x12cc2bb83011232 0x6941de809b109e) (w 0x69604d89510092 0x12404d8177016d 0x2dc0d289f48363 0xb4c0e941a58136))) (q (q (w 0x169c241849b1052 0x49c07e81910a52 0x6460f388cb170e 0x8a4549862b1a51) (w 0x199c334898d0d0a 0x2c8c3688b7f05fe 0x22441be8c2d06f2 0x2bec43883610322)) (q (w 0x283c4da879d100a 0x1e244dd8af7163a 0x12cc08a89a90f22 0x22c04d893b016e) (w 0x74e02482d90aee 0x1994391820f1525 0x1dbc3e087270d6e 0x1e3429b852b136a)))))) (q (q (q (q (q (w 0x26a45c187d10f12 0x170c16c85770966 0xbdc60242a78cc2 0x1a0217bc2a70aee) (w 0x20a43e3834f8936 0x2f9c15b82d31516 0xbdc1b582fd073a 0x1fac4c68661054e)) (q (w 0xd8447f80f314d2 0x24ec05b804905be 0x3740e985c70136 0xa346158258854f) (w 0x32c5b28aef16aa 0x714241882905a6 0x2a2c3cf85ab0b4e 0x2bec29d877b141e))) (q (q (w 0x76c0a682a710e2 0x232c05b80490966 0x25ec0e985770116 0xa9c0a6428d8136) (w 0x2244268887103ce 0x11ec48c81d3051a 0x12cc0d8897b0aee 0x28e20d8c0490136)) (q (w 0x1541da8393065e 0x8a44c685f304ae 0x30b417f8b230cbe 0x22443ef82d906fa) (w 0x21c435d83610322 0x283c3ce880515f6 0x1e244dd8af7163a 0x135408a89a90f22)))) (q (q (q (w 0x18c404588cb0966 0x26c0bb897b0aee 0x53447f8b8a83a7 0x27c0c9428d83ce) (w 0x12042cc84310aaa 0xe4c5b68c011462 0xd8467b82cf05a6 0x45a0c9c1e711fe)) (q (w 0x1e4457b8b1d100a 0x48c1be89a91706 0xec06e81931122 0x13540f3828d029a) (w 0x15dc465893b0476 0x2bbc67b411792f6 0x120c41482d316ca 0x76c2d585a7038a))) (q (q (w 0x134450788910f3e 0x45c4388afb0a76 0x25ec2bb81d30d76 0x6c44c2863102ee) (w 0x232c05b80490966 0x213c0d2808b0136 0x224208bc2850136 0x24640fa82fb0b0a)) (q (w 0x1fa20c9c84f1196 0x2ebc2de8cbd0a9a 0x11ec0c941a592a2 0x15dc04d80b712f6) (w 0x25ec5d789508327 0x15841b0845c8363 0x7d406e80ed10e2 0x265c167874083a7))))) (q (q (q (q (w 0x4e408980551552 0x1be46778d6d0fbe 0xedc1de89510116 0x1e2450781d30996) (w 0x24640fa82fb1352 0x12cc26a84bd08f6 0x232c05b804905be 0x64c2e3884f022e)) (q (w 0x1fa20e9c09b12f6 0x224211dccbd0b1a 0x7d417d82858246 0x25ec0e9847b1232) (w 0x26c42788cb016e 0xa9e00088b083a7 0x63c4148ced1121 0x79c554836105a6))) (q (q (w 0x283c3ce8afb10e2 0x12cc4d487891376 0x12423d89191196 0x26c4278117016e) (w 0x2e2a0c9c1d30326 0x74e0a68b530fd6 0xd7c1a8899319b9 0x224417bc1db031e)) (q (w 0x64c23d89190246 0x213c08b88cb016e 0x7740d241178136 0x8ea0c9c97b109e) (w 0x7744a881930362 0x27d20c9c97b109e 0xc1404d80b7022e 0xa9c26341178092)))) (q (q (q (w 0x49c0958796834b 0x2dc34981168477 0x18ec23884dc816f 0x30b2153c66107be) (w 0xbee2bb8123158a 0x27340b6c16d0741 0x5b41d3432f83aa 0xc0c2c9416d83c6)) (q (w 0x117624b8a6a86a3 0x5440a680751265 0x392238ca890476 0x2cc13740e58756) (w 0x224426888708167 0x45c18188e68757 0x1206349809b022f 0x1204270c69f1201))) (q (q (w 0x35d2240c09b0d26 0x19a452a458d8102 0x2dfc36983c30912 0x201426385a706f2) (w 0x26ec57b8a0f0f3a 0x199c0bd45998f12 0xde436986d10cd2 0xde60e28a1082f7)) (q (w 0xeae0f381db0755 0xfa2376c0750291 0x1244472867515c6 0x27ec0c847918b4e) (w 0x1e420c8c1d3022a 0x1044dd89cf0f3e 0x1f645c1877b141e 0x15dc25980ed15f6))))))) (q (q (q (q (q (q (w 0x19dc047828083a7 0x63417482e70ce2 0x3641be82fb0b32 0x64409c889101e6) (w 0x2bdc5c184b30756 0x1fac14681151352 0x184c47382df0b8e 0x21c41b0857709aa)) (q (w 0x74e4a8898d03a6 0x64409c80f31ab1 0x14ec4388361051a 0xeac26a81d30a52) (w 0x239c3f584b30aee 0xb7c2e389510c26 0x120442789f5131a 0x25ea0c8c6930316))) (q (q (w 0x1a6c3f541d39b2e 0x22c6778d6d0272 0x1b6c0fa819303a6 0x213c26a819112f6) (w 0x1a4c4a882df131a 0x283c24d85a88323 0x18444fa42818af2 0x18444c2428d8d26)) (q (w 0x1204146819085cf 0xa36183819194ae 0xba65428a3904ad 0x25ca17dc57909a1) (w 0x22c54243ab8c1e 0x186c46844d19156 0x16a634d88a28b33 0x134441946778d3e)))) (q (q (q (w 0xa3433b81908f23 0x9c17441918902 0xa363cf85a6804f 0x26c307869b1301) (w 0x6460c886931322 0x45a013c08b004d 0x27d208bc4e11322 0x1a4c0c881170bfa)) (q (w 0x2a2c4e78a70822f 0x1206302809a85d3 0x225a08bc191022e 0x2544eb419189a2) (w 0x1fbc2fa40958306 0x295c182811689a3 0x2c008879289c3 0xc4c2704677802a))) (q (q (w 0x18144bf4117822e 0x1f4618388ea89c3 0x1f66307869b1221 0x26a3f7c07713e5) (w 0x1a4c08b89190fb2 0x1f665d18cd8822f 0x22e23fec1011a05 0x7cc496486f8c22)) (q (w 0xd961d7836490eb 0xe2a43cc6051755 0x13ec652438b8bfa 0x33e0c580ce915b) (w 0x9a3afc3ad0ebd 0x15f467640278c56 0xfa61d683e89163 0x63a05ac00d0169))))) (q (q (q (q (w 0x18f45f9418f83b6 0x10e631e84389173 0x3332068c6af01a1 0x181c326463d81da) (w 0xa9e30382a68c9b 0x1f623a4c3770e91 0x18243f847d98bfa 0x2a60da80a88fe3)) (q (w 0x2d20adc36502b5 0x13ec4ce40b5886e 0x1b1e30786c691bf 0x1722472c3bd0995) (w 0x2da033c48f00ce 0xc0408b48e78bfa 0x24b6545896c91ff 0x23fe34988ff1201))) (q (q (w 0x1d7e33386610ebd 0x103a47fc69f11fd 0x19e30e840b00ce 0x1a4c47f84f303a5) (w 0x2aa4167865a83a7 0x33bc3ef8113132e 0xc0448c81531ada 0x25ec25e84d50362)) (q (w 0x213c4a881d30116 0x13cc0c985c71202 0x1a4c47f84f509f2 0x64c0fa86ba8327) (w 0x13e442784f312f6 0x5dc349890111fe 0x240447f84f312f6 0x1ad452a41778d26)))) (q (q (q (w 0x1a4c0bb89f48327 0x13d44a341778d3e 0x3b443641b189e6 0x1876185883683a7) (w 0x5dc27b830d022d 0x138630784e0822f 0x22ea35dc60f10d5 0xc641d847df8c1e)) (q (w 0x23fe30288fa8763 0x2fda3a7c1e90e9d 0x2b842fa49338256 0x223644685ae9303) (w 0x2c40d784750191 0xa96152826e8163 0x15fc25c86b50a3d 0x12e443787708a3f))) (q (q (w 0x2c4a25cc4df107a 0x1414281483d81f6 0x10441dd83e08a07 0xc4c48043bb8826) (w 0x15442b18c6087c3 0x12ee25d8d788aa3 0x243a2b1c47f0b75 0xc1c4b0499d8602)) (q (w 0x1a4c08b869d11e6 0xe9c1558aee93af 0x101441f49f3874a 0x27ee3c8889693eb) (w 0x2c40d38a91035d 0x9841c341a7815e 0xc0c44b4a0784ba 0x283628089469417)))))) (q (q (q (q (q (w 0x284e2828501107d 0x283240cc62b1031 0x7044244a0d89fa 0x14fc2d84a3190da) (w 0xdac574448d891a 0x307a1cfc39f0b56 0x714404453f8d4e 0xebc26e4a57905a)) (q (w 0x1a1c15343ad875a 0x8ac17442a78c9a 0x29ae03781488c9b 0x198e33183e313d5) (w 0x137426f804107d1 0x29b608084d287d3 0x2bba538c1050fa9 0x3241d383a50562))) (q (q (w 0xac6169808503e2 0x1f5a25cc3db0971 0x3c102820717fe 0x2b2a542c0130012) (w 0x136c2f14a91823e 0xc1c4514a938d16 0x244430a8908956b 0x23ec30588f0958b)) (q (w 0x2b2e3078910958f 0x22aa018c1010061 0xbf42f44ae3903a 0x20e217eca8b106a) (w 0xb4c5a84835861a 0x12e625c84e295d3 0x2542589c0730f5d 0xa9a595c97b09f6)))) (q (q (q (w 0xd4441b4b458aee 0x1caa5a8c593061e 0x13ec5a2472b84b6 0x13ec27f883e96c3) (w 0x5ee546817a96cb 0x3a404880630049 0x320a012c2110782 0x13a2048c611077a)) (q (w 0x7bc67040e988e6 0x2db631385ee951b 0x2c225b9c64b1a1d 0x8b45ac4b09868e) (w 0x192c4e24b5986f6 0x1a5427687770ae2 0x126c52985070f4e 0x1f5c3d787930a72))) (q (q (w 0x1ff45d280f3174e 0x28ac62e808b049e 0x2d4c1be83710d5e 0xdf4516839d15d2) (w 0x16144694a2b86d6 0x5dc5f8899891a7 0x2ba61558b9e945b 0x364195818702d1)) (q (w 0x61401c4b538342 0xed41308293051e 0x344432d84150832 0x2d4c364869b09d2) (w 0x13b4147c0d90342 0x16f421882939a5a 0x12bc2a685b91196 0x10dc526811712de))))) (q (q (q (q (w 0x16f40f085b90862 0x242a0f0c6930a9a 0x45c34e88410642 0x24341908842882b) (w 0x149c0d084ed0643 0x78c0ee81e1082a 0xec20d0c54d0b7a 0x9ac0b441e18d3e)) (q (w 0x34b427680d9051e 0x7a42dc81a10862 0x23d2147c54d0b7a 0xa3c08b869f0632) (w 0xa3c53f41e183c2 0xc662a685bd0b3e 0x1a7c1d8c30707f9 0x78608b81e10632))) (q (q (w 0x16e42de81f3095d 0x784218854d086e 0x68409a84ec8633 0xc8209ac54d02ca) (w 0x143441f4165822e 0x1a6c32d43218a22 0x2d4c0b486c904c2 0x34b40b4c4ed01b2)) (q (w 0x12bc0fb81ed02ca 0x10c421b81e10632 0x6842a685bd0b72 0x16f4218816882cb) (w 0x4d469681a10a9a 0x7dc185890c826b 0x10dc09a8843095e 0x15342dc85bd0862)))) (q (q (q (w 0xa4c4b74135822e 0x10c409a86931196 0x45c2a685b90b7a 0xa3c4b7413582ca) (w 0x4d40b281170d26 0x10dc09a81f3095e 0x15342dc85bd0862 0x1a74186890a826b)) (q (w 0x59609a854d1a3e 0x21020b4c13514a1 0x5940b4869d063a 0x4d609a8a4d026a) (w 0x5965728cc311f1 0x5a6479811711e9 0x5de4b781771499 0x68634e81170f29))) (q (q (w 0x312a0f0c3ed09d1 0x32e44a841ed936a 0x312a147c4bd0a22 0x1d8c4da8293877a) (w 0x7862c781e08633 0x44a20ac58f1975 0x34ec0514419802a 0xac44f987cd0952)) (q (w 0x2aa40a9835f15de 0x2141d383a5150a 0x7d436d80b905a6 0x15642a684188147) (w 0x28c34f84af19f2 0x1b6c6cb82c91552 0x20a418388148563 0x4841938bdc86bf)))))))) (q (q (q (q (q (q (w 0x83c33380a516d6 0x944e782ed0daa 0x1d845a187110df6 0xef4206876b0ec6) (w 0x22444a88871130a 0xb6418389611322 0x1032193c48306d6 0x23c4572850d0ed2)) (q (w 0x1a6c34f8a511202 0x1c8409086e68833 0x94176820f014a 0x1dac3b187110df6) (w 0x261435b83bd081a 0x2934448895110e2 0xc9c16c83070c86 0x17c42fd835f0832))) (q (q (w 0x13bc36283d90d36 0x3340948d6d00b6 0x120c34e85710226 0x11042ae8cf90b7a) (w 0x1a4c0c580dd0562 0x2ba414a80a30d3e 0xcc4554826505ee 0xe94159836b074e)) (q (w 0x7d46cb86db0592 0xac618387d4819b 0x534409812914d2 0x7d434f8693019a) (w 0x33469d81fa819b 0x7d436d82c915d2 0x162c09a40cd9b2e 0x2c57781fe826b)))) (q (q (q (w 0x232a193c6db0012 0x7fc577889b060e 0x7d434f86db0d26 0x273c0768c2683ff) (w 0x1f743ed8d7b141e 0x1aa429485610ae2 0x143467c85bf0c32 0xdf434e8795095e)) (q (w 0x19dc00882f710fe 0x10fc63080150fd2 0x1a4c066832703fe 0x7d434f86db026a) (w 0x16fa051cd970146 0x28c2c781f501d2 0xb2412840a38db6 0x28c5748d970116))) (q (q (w 0x265a066c6db03ea 0x1a7c16781130e82 0x2bbc1d38d970df2 0x10fc1d9869d166a) (w 0x2ebc0058011002a 0x7d40518415026a 0x2aa408941ff8db6 0x1b6c37c869f0592)) (q (w 0x1e3c1d042f783ea 0xbdc11187cb06b6 0x7fc12e8267019a 0x4d400580150d3a) (w 0x1b6c0518baf082a 0xc4c3d640a383ea 0x4d61f984ee819b 0x7fe2bd86670da5))))) (q (q (q (q (w 0x28ca111c6071b25 0x99e47e88f50092 0x67a17bc5071445 0x8f4400419f8a2e) (w 0x24d433084010ffe 0x23c211ec64b0b86 0x92a193c815010e 0x365c0b68357069a)) (q (w 0x10361da84e886bf 0xe8220ac49117f5 0x295220cc1ef13ce 0x1fc589443f9942) (w 0xfc410385f48a9b 0x1a740b445599166 0xf9c3ab872082d3 0x158610385f88abb))) (q (q (w 0x190e34c83010fa9 0x18bc45d465b8f2e 0x1b5618087968d93 0x24007865b1195) (w 0xc0c3ba465b8026 0x2418687968e83 0x15823b0c013001e 0x26c457456187e2)) (q (w 0x64630681908ed7 0x64232dc7610cb5 0x1dda0c8c5fb0c16 0x1a4c467869504f2) (w 0x1d8600780090026 0x104a3e5c3bd0eed 0x12641de864b0632 0xb8434885fb0eee)))) (q (q (q (w 0x81400780090026 0xe5c5154319840e 0xadc12786ad0ec2 0x2140b887d70632) (w 0x544467811300b6 0x33bc349879318ba 0x4c18383511196 0x76c16f800f0012)) (q (w 0x21dc25e865b1066 0x93e41980091546 0x1a5c18cc30714d1 0x4c12787950d23) (w 0x5a127c00f0012 0x2f7c3e14761868e 0x18bc3bb8ae30932 0x243c983df0bf6))) (q (q (w 0x22da3e6c013001e 0x1f345d388b3968a 0x54402d80850fae 0xd444658cef0f26) (w 0x3c0048013060e 0x196c419887703b6 0x2e9c45987908f9b 0x14a458048b38cb6)) (q (w 0x22d44678ce10d0e 0x270457b86930ae2 0x1ef43e188b7198a 0x2b8c5a2866107be) (w 0x18cc3bb87930b86 0x232c45985fb0c5e 0x24009830706a2 0x1f3408a865b001e)))))) (q (q (q (q (w 0x196c419887703b6 0x18cc3c8424f849e 0x18344fd47c38806 0x183604d85fb0c16) (w 0x79c45b82ad002d 0x196c34988cf03ea 0x4c00780091066 0x14e424a8af28f9b)) (q (w 0x1f0c3c98693119e 0x22ce009800f0012 0x16c04289b30fad 0x265e00780090026) (w 0x150c031805d06c9 0x1f5c47284cf1366 0x9440a982d301ba 0x1ee45868a77132e))) (q (q (w 0x1ddc32583bd0526 0x22dc5d386950bf6 0x1f0c3c987cd1166 0x233c4628207040a) (w 0x24127865b0d26 0xd44419800f0026 0x93e34b879480c7 0x3c004801300c6)) (q (w 0x3c00980090632 0xc6623983fe80c7 0x2400986330e81 0x135c49a4741801e) (w 0x1ef43e0876f1006 0x135e2e186af103a 0x273c3b7c37d1aad 0xa4c50e87b110fe)))) (q (q (q (w 0x135c3d38697115e 0x282c31787770c96 0x1d043c985fb05b2 0x196c5d38693119e) (w 0x4c00780091066 0x4c283824e89af 0xd423a0c00f0012 0x22dc3a088ab0f86)) (q (w 0x18c18388cb09ae 0x135e301823c80c7 0x22bc306876f1545 0x180e00488330d4a) (w 0x18c42a38b010eed 0x225c31f8791002e 0x142418888ab116e 0x270454386a919a2))) (q (q (w 0x2400987ff1002 0x20cc35288af001e 0x7d458d47418d5e 0x1dd23c8c8330cb6) (w 0x76c67787bd8622 0x1e4445b89bf10ee 0x2432d87410c06 0x20cc0c88013001e)) (w 0x1a8c45d47919136 0x3e6c89b109a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089819494550180372486),(1,1823994134176776196),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(18,126034243265919892595023877),(19,69822882543159460287029401),(21,990909025943101573),(24,66498779292603295183642777),(36,6235476935654773530676),(40,2190757759251544686370865824809033),(43,14429773959),(44,8191322753158112985223),(49,734143369345146904),(51,3657466507238196670886502792290760390305005574),(52,99135754527523827859267601),(61,8560081976655388745861),(62,62871559003799854209179781),(72,126035128835760413435666505),(74,3166850113202627106908418604445470220431294481),(77,66527433515093),(78,4462669916623847844076646281920645),(81,1139534415212847257),(82,389300641935207681905832873525591345864708),(83,1843241),(84,389300641935232441916208542080267184160785),(88,512564606734553706001419346056),(89,6862963503626974257287),(90,67103020661321796974485639),(91,6235476935654840655957),(93,968391028141875336),(102,684627416702812281),(103,15717068780757343856017412),(104,4612109407375734775881),(105,1042370297902406326266942881811),(107,959372834039341206),(114,262470492295739760873408970758),(116,122060220801231),(120,963886881912594521),(133,990909029500035205),(139,16979255381),(141,1711436585125765173),(154,118210990096519),(155,99136972084698533400723524),(171,1711436586065633340),(173,31058303734152935885262387139378409663627901583364),(177,1139531116677685405),(178,484618587310121850950385709353812378419220),(180,139102583685172),(182,77379554359467529997664415),(183,113945095817803035383988232),(187,139104865665144),(188,4612140929820655869981),(189,63477857599023357052303988529347985439),(194,837758051981418645),(196,66800826099900788803485832),(197,67),(199,77378373745318368619258009),(200,734170860021948519),(201,304565289076457720656460890156),(206,6235720160275651002503),(207,1117009262330716185),(208,1139490979067232343),(210,3791270979592454923381399418954843681475174406),(211,37222724788103240020365959704943403144),(214,140754200354985),(216,1008916273667170389),(228,12986944727638819938321),(231,4612122915975593631764),(233,8486204891529061244949),(240,123709488226505),(245,7121298999746992775313),(246,15385071003415039746116),(253,761196308224704645),(254,1040449724912705683),(255,210013231112254),(256,197370525311070),(257,210014908694575),(265,10773132750418941878276),(266,10773348923201055662084),(272,8707908163811694452869),(273,99135717634043377827258436),(274,1026915284316102788),(275,1026919682631049348),(280,10847144907794660253702),(283,1121523314164293729),(284,126455515504774),(285,7084265880767993774144),(286,4612154449420262031401),(287,130857387212871),(288,14056855885013754445856),(289,1720443782971269151),(291,68010231742057156204273716),(292,7932820615056929751176),(293,633893309312749000191349375135),(295,1121476580557750356),(301,1751958533056086060),(305,107598235323379625314820132),(307,529892744711714045547099095068),(308,12986944727638819995665),(310,7221379649562506723196548432937037),(311,102266259734690),(316,563006585048645680),(320,844304426638352276399358992401),(322,1116979577060253719),(323,8560104494653659881605),(325,9335065932723052249140),(326,15348127970173423124560),(327,1117002664724045849),(328,122060220457095),(329,107598382910852910686052425),(331,1657381842846081063),(332,210014908588079),(335,210013029818447),(337,8560325171035266678918),(338,860289795288826018),(339,463922444571959369),(340,16040730801),(342,4612122915973311488029),(344,810728206269186169),(346,9445602259984048185489),(358,1878069772278341692),(360,61662338040781445480423556),(362,1932097572630618185),(368,127555161366691),(369,9187523509178185056352),(370,240188780772721991280060792854),(371,1117018059967373385),(372,1860043827621642278),(379,240188176051521730438999834644),(380,497706303358270781672630829108),(381,240186967199511615049595871261),(382,1022571721747150195846537592895),(396,1035942826683719814),(397,1720443783441145927),(400,900803496478711893),(403,6641516992599805034512),(407,77378373745318368619258013),(413,1724947384947744828),(415,1711436586065338413),(421,262462633392378466706752110620),(423,13577299091390355341329),(424,1376309),(425,851279847053607069),(426,1139514621721690274),(430,1035941177416278153),(431,9445746381770468901023),(433,1711436584052219964),(434,32039670540121858879045636),(435,1139510222534189209),(436,136902620250184),(438,1819512527936544812),(441,115465033909141841289822287),(444,1967626492090138543559058558976017),(449,37782916828108075578392593),(450,563001636642340924),(453,1616860992615784513),(455,1711436585126027349),(456,36573843403009611417255953),(463,42539210835689464714122129626433781792),(468,80273342496835),(469,1026943868463816800),(470,1540282755513507907),(472,12080840825),(473,887298196832829572),(474,896305396087570564),(477,245448422574926069058715598029328151317532899547348996),(482,1585320401323089993),(483,11953868506667541897220),(484,11953940561512800755716),(486,1153058405146722376),(490,1026932878649892996),(491,125359158239381),(496,136351521865753),(499,12027664488512367419398),(500,465523892287826507657146433288890399424584),(501,12027736550504854511622),(508,77378373749821968246628509),(510,98966248038452),(511,1035941177416278150),(512,4612172464368661545008),(518,8191322731717166416004),(522,13577299091390624178253),(524,77379554359468629844836509),(527,905311496300560529),(533,15053020595190753755202),(535,923326993851793540),(537,557133772842391774619338063924),(538,932334193106534532),(540,32946955232168386186657838),(541,986377388634980484),(542,2535603288354815978322932972199996),(543,32519805371484503681167479345375530309060292624428),(555,815235655193903188),(556,208915598762076),(558,812120101421584147895967621137),(561,99135754559057272326660164),(562,13208337187768711651407),(565,1860035030454755401),(567,7933005284632488460420),(568,60755606800598924652650560),(572,1008924524635447446),(573,6235476935654773530689),(574,9445602264933595349041),(576,66527366406229),(582,106389051190796770332639261),(604,484618917142421687413428570242665848946692),(605,1540282755513507859),(610,1657384043480096815),(616,127558852395174),(619,563006585048907817),(624,126459139006569),(627,1657421977034227792),(632,999917328065093785),(641,1117002664724062233),(654,1711436585126060123),(655,1891562427138105370),(663,12986944727089064181789),(665,136349643374645),(671,12080586793),(674,1657384043480211527),(678,8264902537481343279200),(680,9335047913926496256052),(684,1044962120633180246),(686,2150148367250544283765036835766278),(688,1071983719337238691),(689,8818557098109563429024),(692,1135030266232471708),(694,2535603290470768222057908778188873),(695,36573843403009611417649184),(710,7416311779893550694533),(713,1376296),(715,968387732626989206),(716,810740300024455220),(720,13577290084189959856173),(724,1139509669892268084),(738,218259904036963),(740,262470492037476332790507159556),(746,13208413748962578186278),(751,70126110063690805182537894),(755,13208413752811003355174),(757,206716306915401),(763,8781695141207319584934),(767,7121294490099581730973),(769,945840899921686772293730885656),(774,6014183560214913654808),(782,98966247579700),(796,815239503753126021),(797,36876037950912123319763014),(798,309516445619338751469943169053),(799,8301940156211544694937),(800,309521886043736398337828888605),(801,1121476580557750337),(802,9298226493818341236872),(803,122060220391577),(806,1860043827621642281),(810,8117436686676624883865),(812,61147003097275227364555517762478899266),(813,1573027),(814,138554371571884),(817,13208337187768913027151),(818,1612345848116297775),(823,16040706222),(827,981897982156275784),(840,959346993972412469),(861,1026906485068472348),(865,1711436585126035516),(866,8486515702033475092617),(867,54709354136824268836274264),(868,1121524411662622820),(869,1711436586065240109),(874,864771401797632053),(881,968373436425642131),(882,16711122969),(883,1787965337157812228),(884,720660063085305865),(885,126941195826498353548787724),(886,7416311777694326096007),(887,398661728715755823303863435332),(888,126035017979635242799349786),(889,1724947384947744860),(890,93394131665628081068408852),(891,202868016349272),(892,905316444572688532),(893,3547445),(894,1026930674592751688),(896,14352044320389790793794),(897,1013416029299310728),(898,720660063086321799),(899,306286200957823011018280459768704463847492),(900,3350811),(901,3547421),(904,3547423),(905,1121523315909337257),(907,3252517),(909,3252519),(910,106389051208817216156344337),(911,14499618272979467206722),(912,1783483730447679532),(913,1819512527466643500),(914,68916889154720540321357977),(915,14942340130748496445506),(916,1026940575633997924),(917,1373656164356964396),(918,3350833),(919,117658348167263),(920,196819494412329),(921,2535551290943898797158613677056029),(922,299612925157436720685605191709),(923,869298644079460514),(925,272378244514564324465207197718),(926,563006585048645692),(927,4612154449419322048543),(928,115761325683610893194952728),(929,13577366643733887983633),(930,1711436584052023325),(931,309517654655852341340257296413),(932,60479716868155),(933,3547457),(934,3187015),(935,68009899583546597808709767),(936,1035914782559625239),(937,3318085),(939,3252551),(941,3318087),(942,1035946125218201747),(943,4095501482570561929220),(944,47153494017794987226800181),(946,716158662482231443),(947,12138371980050819596356),(948,180877783793752),(949,954852739321233495),(950,37782658542155949037494313),(951,210015110357023),(952,14610298737421724516418),(953,80273342496875),(954,756685010740740136),(955,1026900988382969956),(958,126035128817741066922393660),(959,3984893076825209905169),(961,9298185943824139460677),(963,9297875169613139968124),(965,7896161325634938413108),(967,105015844151461),(968,60754536637219626130243608),(969,900800198816596040),(970,954843394345042004),(971,864771401797632064),(973,1134987379439861884),(978,3514721),(979,963850593599782998),(981,1035908187637710950),(982,684627416702812184),(983,1008886589873487968),(985,1032474637598514425730978979908),(986,37783433323421443348201508),(987,37783396443447944108728380),(989,309517050155985987236996186153),(990,756685010740740217),(991,3449191),(992,3481959),(993,1121506819476578328),(994,37782510954696409776373792),(997,68914158770858309687255109),(998,49268339380303453187809332),(999,4612231011163079114812),(1000,105565196853312),(1001,1860053722890649650),(1002,810728206269186100),(1003,657604719426961424),(1004,4058770141607484588068),(1007,125355265302633),(1008,107598382910851808959569961),(1012,1117012568181407864),(1013,8523422693281852891271),(1015,69823878752916079658573959),(1016,14056914439506230026281),(1021,3137893),(1022,707149264137011284),(1029,711654512695975969),(1031,815238954265788563),(1032,954873080286224471),(1033,87971199090823),(1035,614086268241384489682369183816),(1036,8523332621290513440921),(1037,8486403092793753395252),(1038,1612345298226176073),(1043,25636356155),(1048,3800421139085892304918),(1050,105563317805080),(1053,37782990615084370416558153),(1054,66498779238544706425299091),(1062,54708505568571484302647369),(1066,4612231009514214326340),(1068,2535541389237231524984684995149846),(1071,1013394038731186312),(1072,126455917699124),(1079,1603336998251765833),(1082,8302034753246343667857),(1084,1657391190574424112),(1087,711649014467035166),(1094,272378244293185377884856254496),(1095,119688268305299409180672066),(1098,4058747622509366460457),(1100,114861087508177387602190381),(1102,54708505568571483967103049),(1103,9187527986387922763828),(1104,1612349146651205673),(1105,1026919679208005684),(1107,8412616104406569263134),(1108,70126110207819738898407560),(1110,99135754568063921825587268),(1112,1585320401054195729),(1114,103366958002694580072947734),(1116,37782953658532082238308398),(1118,2535600813381616239707491724926993),(1120,12986944727638820446288),(1121,1873563972419625033),(1123,7221260807318735326679160785797124),(1124,309521885785499997353873653833),(1126,1720442134777831503),(1129,1540278907021369375),(1130,33249039131139350811099168),(1131,125357748330601),(1132,118207567437959),(1134,4612154448320146309168),(1135,3837386691425358987337),(1136,1121527164670107745),(1137,5903665252851260727429),(1138,102762421305909871135760404),(1139,51081027052388001918935125),(1143,8412670170691841892436),(1151,1035926878462746676),(1155,1135032458745421929),(1163,1657381843852976176),(1167,2251617368972795316747496375877660),(1169,563016479713959967),(1171,810733703222796349),(1173,14315051745353585434628),(1174,15237506058024617820201),(1175,15975173135897138036753),(1176,905311496300576903),(1177,6641544022998964535348),(1178,210015110357086),(1179,102762421323924269040902169),(1180,99135754568064471178706952),(1182,4612231011162810671135),(1184,2109610786955935926285395390889992),(1191,1585388571379556425),(1199,725163659088871452),(1206,13208364209916567142441),(1212,563005484933242911),(1216,1076487869793943718),(1217,13909408048608015351885),(1221,13208422760010325221414),(1225,869299742987010207),(1229,954873080286290009),(1230,123158187999285),(1231,1008923978503233625),(1232,4612077878328575647773),(1233,398662333178674640016930168914),(1234,210015110283326),(1235,210015110283295),(1236,12617996333166656921622),(1237,67705712652168438530211936),(1238,940937193163728710173769506884),(1239,37782658519639600973553700),(1240,210013029818430),(1242,3416421),(1243,33249445004552116728627268),(1244,1040442026183917703),(1245,3383639),(1246,9298055312498387615868),(1247,210015110307871),(1248,3416445),(1249,3121505),(1250,309521886043776935682948923472),(1251,309521886043776935682948923424),(1252,210014909030462),(1253,102763306745121808962527252),(1254,9445602257235269116061),(1255,3383679),(1256,3137917),(1257,4612109403525766094877),(1258,14020088513048594579485),(1259,16980017239),(1260,8301904120816382148741),(1261,3121521),(1262,37783433363966486458892368),(1263,12618469214426065682454),(1264,12147720312),(1265,1157562001754161216),(1266,1013397337601654920),(1267,869298643609600157),(1268,869282149525799048),(1269,13208364209916567396422),(1270,3137913),(1271,136901278269492),(1272,1062975419631083653),(1274,7379382221162167181336),(1275,869283249036984350),(1276,5645379301272462032926),(1278,3137889),(1279,62871706577752443885592712),(1280,1013402835562471559),(1281,12654862798066708676628),(1282,13577348634285194215472),(1283,12819210398),(1284,140754200109225),(1286,1008916275814670423),(1287,3416405),(1288,240188780772721990180549165076),(1289,900803496478711895),(1290,29319845722928921512034336),(1291,127008023060630),(1292,210015110414430),(1293,3449173),(1294,123709487833241),(1295,115465033841591145481297942),(1296,940942028867007175288410570820),(1297,240188176162224716727684694036),(1298,15237560095721581633618),(1299,999917328266420359),(1300,210014908956737),(1302,9150296695277598974025),(1303,3121511),(1304,8486204919017993150497),(1305,689132662241525788),(1306,623972862819375629482782146684),(1307,12986944727638753280032),(1308,869296994543542434),(1309,990909029768831124),(1310,122060220211335),(1311,968361891083649159),(1312,7379386762146062336052),(1313,1724939137671037008),(1314,3023207),(1315,16711122996),(1316,9150274193224595308596),(1317,139104864895060),(1318,16979525716),(1319,139100301197364),(1321,563003285574426697),(1322,262470492037476332793191841836),(1323,5756068777312087449624),(1324,136902620020788),(1325,109959216431156),(1326,136901277941812),(1327,945888952177100037259702812692),(1328,6936696433977169444957),(1329,37782510954696409239257119),(1330,1044947826982305928),(1331,562998337772101663),(1332,1116972980930379896),(1333,5903647236803349586055),(1334,990909029164490905),(1335,1026904286045216792),(1336,64381941411478205394632756),(1337,563006585048891472),(1338,4058752122259763609648),(1339,3514709),(1340,9297843613625530097688),(1341,6641553030194527731764),(1342,7822144650911939199040),(1343,7895931627206777421888),(1344,725165861937872960),(1345,761196308224704657),(1347,3449209),(1348,905323041642455173),(1349,3383655),(1350,9187491980684071280797),(1351,210013029646387),(1352,1787976885251268612),(1353,108202919607636519708975187),(1354,4464575988281746374704),(1355,1693419987257720905),(1356,1040442026653720711),(1357,187474853560408),(1358,1040455223679312073),(1359,1153045214564450385),(1360,869294244422164616),(1361,689133764974657566),(1362,703187724824897537175839735820),(1363,7822108621017824526366),(1365,3088727),(1366,136902620119112),(1367,1711436584387518493),(1368,720662262310830213),(1369,106389051208817217095868447),(1370,125356406153321),(1371,106389051217826614903808017),(1372,905311496300576913),(1373,208915598770236),(1374,720663361822457991),(1375,3449175),(1376,7822320306140880773172),(1377,194071923302488),(1378,8412616123098266935360),(1379,8486403092796035375156),(1380,125355601207437),(1381,1026926276277772352),(1382,87421443252359),(1383,3449161),(1384,8458230324885248585012813404741700),(1385,945861454095721041457677320244),(1386,309521885453440587979123294228),(1387,37783433260371048564957213),(1388,9445602249538486378641),(1389,1612345298024783945),(1390,1589839396126556220),(1391,309521885637926044763861516320),(1392,16040648878),(1394,8412616116498780954676),(1395,2793801),(1397,13134568226422340083780),(1398,13208337187768711503919),(1399,1139516821281816738),(1400,14130642861308592717904),(1401,4612122918174683955231),(1402,141304157175905),(1404,208915598770268),(1405,102762273731957281459183645),(1406,14429184023),(1407,1661896990164557884),(1408,1711436586065633372),(1409,8412616123095850721344),(1410,32039854985043497655459884),(1411,12617996333166656921670),(1412,2535603287145963963700644466130973),(1413,106389051208817217095598111),(1414,3514697),(1415,77378373754332164943773841),(1416,12986944728738331623441),(1418,102762421323925919114084425),(1419,125732011878587825320960070),(1420,3121493),(1421,1013420427815624854),(1422,3547447),(1423,1860055372158091323),(1424,954849988931477588),(1425,210013633888318),(1426,115459537063183035778678894),(1427,309521886043754414385807376404),(1428,124523971592764575579807764),(1429,9150593976835685163095),(1430,14020088513050138026021),(1431,197370525368382),(1432,869296994543485073),(1433,8523332621290513662121),(1434,65894390187793823386845316),(1435,3481969),(1436,9297920205609078169724),(1437,99135643847065983477424198),(1438,3579082729849721454623),(1439,77378373745324965554774164),(1440,12886376473),(1441,3481929),(1443,109960827248721),(1444,869299192425062449),(1445,1540284404713824326),(1446,1013429776953188487),(1447,563000536795152415),(1448,12080971928),(1450,58337607564905675761115289),(1451,262472003526792244406432153644),(1452,4501501007125659033647),(1453,554659404659050867546205044872),(1454,138551351017525),(1455,138549740404789),(1456,56631359103049),(1457,37782178872765186920652820),(1458,900803494868099159),(1459,210014909030494),(1460,102763306749625409193877524),(1462,1121527164602753222),(1463,4612181471567312191536),(1464,209465354543166),(1465,37782658542160897846714400),(1466,33551491928950896100589612),(1467,1607853794636169276),(1468,6678505071188846551193),(1469,123709488226502),(1470,123709756727494),(1471,210013231210558),(1472,12885336089),(1473,28413151358217949831938068),(1474,15237560097920202039335),(1475,9150301217023463555192),(1476,37783433363963737478234150),(1478,42540407589477549259013689881365323937),(1481,1121524411662123108),(1482,105563317338165),(1484,563006585048530982),(1485,91819959591047),(1486,563006585048629286),(1488,210015110225951),(1490,9150292209824074612856),(1491,136904768757953),(1492,196819494412358),(1496,2535563671855448907461402672087084),(1497,309517654471344368206515503124),(1498,3449189),(1499,2535603289261842429467073706270749),(1500,905311496569036933),(1501,210564597743704),(1503,15053020599039849799746),(1505,3481957),(1506,87971199107205),(1507,31133086810834933056151560),(1508,14094969864054427680815),(1509,1071983720276877513),(1510,855787295844065437),(1511,936859236700323909),(1512,299612925157463743932972400669),(1513,4612231011163213332542),(1514,103366240837765),(1515,103366240018453),(1516,869283245211238424),(1517,126458065182804),(1518,262463237744553761983627837444),(1520,37783433354957087375491120),(1521,13577299093589848334373),(1522,4612077878328240103453),(1523,13208364209916567396390),(1524,562997787881971743),(1525,4612172464367923232816),(1526,37782916828102026653466641),(1527,1153027618216861757),(1530,16644571177),(1532,14130498728526183006240),(1534,9187383869000824160409),(1537,1134986279256465449),(1538,463926293265104934),(1539,869283249036984348),(1541,123155503644725),(1542,12148039800),(1544,69823915560818241636016264),(1546,1135011022027219100),(1547,37782990615079421003243537),(1548,37782178872765186920849437),(1549,968373436358566035),(1550,4612235516961863745596),(1551,16644472873),(1552,12544222869320035377220),(1553,1026918033095172228),(1556,36875816589985437895344160),(1558,210014103674911),(1559,886440029462153668466274271333),(1560,981897982156210240),(1562,13134644787616005505092),(1563,1035949974515990728),(1565,208915598712892),(1566,14020660528483909926972),(1567,208915598712924),(1568,9150553421901131186296),(1569,127008492937417),(1570,13208337187768912715823),(1571,9298059812248247607377),(1572,869298644079050780),(1573,13134568226422474448964),(1574,25636462686),(1576,13208620918393929523301),(1577,12147720276),(1578,1071984270166909129),(1579,126034243351507530727178313),(1580,940942028867007175288410374204),(1581,33249297399070479692054576),(1582,869282149525799060),(1583,210014103388219),(1584,981897982156111924),(1585,12064648055249806393410),(1586,2150187984959095415146879673450502),(1587,981902380337037398),(1588,14056905430107817787460),(1589,13577299091390355546160),(1590,8560329699926614810760),(1591,1134993975838253151),(1592,37782510954696409776357408),(1593,37782510945687009619083295),(1594,14942340134597927993410),(1595,14610298741271156064322),(1596,1008921229187940551),(1598,9445602263833278390417),(1599,37782916828104776707604497),(1600,12986944728738600517705),(1602,869294244891959444),(1603,1013396238090027156),(1604,77379074744117759553290256),(1605,1711436585126035547),(1606,70126110207819738898301060),(1607,70126110207823587592184006),(1608,14430101654),(1609,7674750867053080666247),(1610,58336611337101117405700117),(1611,36876296218843253006073888),(1612,761196308224721031),(1613,194072191680574),(1614,16040730798),(1615,1008926177124515936),(1616,107599010100150317097787465),(1617,12027664488512367419431),(1622,36573843403010711197777952),(1623,13909281932424078098464),(1624,14899929159),(1626,115465033810065948089704470),(1628,1117009261793714201),(1631,4612172464368661528656),(1632,4612154449420262015056),(1635,13134644787616139747396),(1636,2535568626940742411793932019531796),(1637,2535568626940742380259387772215316),(1639,13577299091388744867857),(1640,1693419987324805193),(1641,8560329699926614810820),(1642,4501491999926404235344),(1643,102762421346446116274118676),(1644,1603340847884836900),(1648,9187491980684071280800),(1649,9187491980684071280793),(1650,1008928925903593630),(1651,761196308493181061),(1652,1013430876397371487),(1653,9187528000683587739782),(1655,905316444572688534),(1656,8301741982433502462088),(1657,29319845722928921511714845),(1658,9298122900031526633561),(1661,1031427680908943508),(1663,905316444102901908),(1664,1013416029299327124),(1667,1720443783642538049),(1669,210015110283329),(1670,16040706225),(1672,14899929223),(1673,16040845486),(1675,8560081976655523029127),(1678,8560329692229227577479),(1680,1878068121400131637),(1682,1031445275242733716),(1683,968373436022988947),(1685,720660063086247957),(1687,37782990583554224618643488),(1688,1697924136976580687),(1689,981897982155882520),(1690,810733705034899477),(1692,1044962121572753543),(1693,792726454291046533),(1694,106389051217824415410806801),(1695,5866753748655930482824),(1696,1860055371419754527),(1698,990909029500002437),(1699,107598235323386772274618404),(1700,8117526773515532419205),(1701,13134644787616005259300),(1705,140754200338601),(1707,210015110357054),(1709,210013633912863),(1710,12986944728738331598865),(1712,210021687181415),(1714,1720443784045273175),(1715,8264848494286016135264),(1716,1720443784515035223),(1718,87971199082632),(1720,1013398437381013534),(1721,1013398437112578076),(1725,981897982155915292),(1730,1376377),(1731,968361891083747475),(1732,196825936879717),(1733,8301994206003068993669),(1734,8301994210403799998597),(1736,720663361822556307),(1739,1843368),(1741,959354691829022867)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693879 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22dc0fa86c502a1 0x180c3c887930f9a 0x1e9c0c885db0e82 0x226c35288af0c1a) (w 0x3c00488330cb6 0x1edc26441918026 0x6460c888ce8c07 0x1a7c44d460d80c6)) (q (w 0x1b143068c0c8d8b 0x226a031c0631136 0x18363e183510d32 0x1b140c847419156) (w 0x1d040c8ca69060e 0x1d0600780090026 0x273c2f186851199 0x182c35487db1516))) (q (q (w 0x19ac3a083dd0a26 0x1a5445d460b80c6 0x200c50c479193d6 0x1a4c3c888cf0f82) (w 0x15ec30588cb0c0e 0x18c3a083dd0cd6 0x1f0440189348c17 0x225a3a0c693119e)) (q (w 0x17ec4b689eb0d92 0x1e9c55184ea8d93 0x4c2b885830b0e 0x1b223c8c00f0012) (w 0xf7432d8ba70e82 0x100c1ff87910cd6 0x22dc2ed800f08be 0x18e41980630c16)))) (q (q (q (w 0x18c45587c31b2d 0x240c8860b116e 0x2862031c00f0026 0x24414641919776) (w 0x1a94158428d8a72 0x3c00980090f2a 0x14e434d88ce87bb 0x1f943d285a70c17)) (q (w 0x186424a83dd19a2 0x233c34f82b087bb 0x1ddc35487dd0122 0x3c004801307ba) (w 0x1cac16343dd8c32 0x1cae352889a8d93 0x241ee8795060e 0x232a1eec00f0026))) (q (q (w 0xa323a0c3dd0d2a 0x233c127828d892a 0x232c3a087770d26 0x3c004801307ba) (w 0xb1e39682c687bb 0x14f452a811b0e55 0x147446288a515f2 0x2400987770c96)) (q (w 0x2264236829b001e 0x270459b86830cf6 0x17ac3ee87e3136a 0x1844325869714d2) (w 0x3c00480130eee 0x147646783dd092a 0x1472395c31314d1 0xddc62f451d8d42))))) (q (q (q (q (w 0x147634e851c8e5b 0x2cec32f823f117d 0x1abc3b189dd197e 0x233c29c80910c96) (w 0x184424a82070d26 0x3c00480130eee 0x172211fc51d115e 0x335c25b886f0036)) (q (w 0x26d446288a5162a 0x118c3ee8a0f1842 0x104c59d803d07ba 0x29a435487e5161a) (w 0x1ddc1de8611047e 0x22bc00780090026 0x18a00dc4950a3a 0x1d5c1f587418626))) (q (q (w 0xf400d85370ee2 0x308459d84630826 0x1f743f28a0f161a 0x8fc534809b0d52) (w 0x4c3bb8611077a 0x2314452800f0012 0x147445783dd092a 0x147430588ae8037)) (q (w 0x1a6c00d423f8036 0xdec45c4463919e 0x184072840a8c17 0x2c7c3ba83d9096e) (w 0x22e42f886250bf2 0x80c45f85c50cbe 0x1dc45828d570d9e 0x2be435786530ca2)))) (q (q (q (w 0x81c00780090026 0x27042e388c5114a 0x2c343ed89cf0fba 0x18630c8cd10fca) (w 0x17161dc86511359 0x1823c8c57b07b9 0x29a423187910ae6 0x125400780090026)) (q (w 0x6c28e88af07ba 0x18600d8695047e 0x1a5453486190135 0x22bc00780090026) (w 0x13a211fc01b0a3a 0x8fc3d384638ae2 0x1f94586841107b2 0x18428e88af19a2))) (q (q (w 0x4c0048a690c32 0x1861ee8495001e 0x18211fc30f0ee9 0x232a00dc01b0d2a) (w 0x6c2898507049e 0x6e00780090026 0x4c306850b049d 0x310a030c00f0012)) (q (w 0x1e9c45f85611a26 0x29a428b84fd00c6 0x3c004801300c2 0x18600d88ab04ca) (w 0xf9a1eec31d0fa9 0x328c2f1451d98c6 0x18ac3de47918bca 0x6843a088bf0ab2)))))) (q (q (q (q (q (w 0x24534801b1156 0x15623a0c00f0026 0x156631186a10ed6 0xf723b5c52d1915) (w 0x4c0048a690d46 0x1dd21eec8bb001e 0x22fc01385590c36 0xf74419865b00c6)) (q (w 0x22ac135825f1176 0x4c0048a690036 0x9c3de43dd801e 0x20cc32d8063117e) (w 0x3c004801304be 0x1a943ca426b84d6 0x270457c85390ab3 0xc7444d86a90fba))) (q (q (w 0xf74307864b04d6 0x245348741119e 0x22ac030800f0026 0x22416b40618036) (w 0x1b12135c25505c2 0x192c3bb42d785be 0x2400988cf0d2a 0x9aa170c061001e)) (q (w 0x994103820504be 0x9ae36c8a0884bf 0x3c0048013047d 0x14e463f87d6847f) (w 0x233c17082b705a6 0x8fc319826b04a6 0x3c0048013115e 0x1843068207040a)))) (q (q (q (w 0x18434b801b1156 0x225c319825e847f 0x4c11f8797063e 0x184306800f0012) (w 0x238200dc01b1156 0x1ddc2fe88bf1302 0x18400d85fb0d2a 0x81c00780090026)) (q (w 0x1b74504401b84ca 0x22dc103cd9700c3 0x29c45b423f8036 0x143c12742538036) (w 0x1ab431487ab00c6 0x97e00780090026 0x14a42de85711269 0x273c53b81ef099e))) (q (q (w 0x18f43d887b910ae 0x1eac07385c30526 0x1ab434c86290faa 0x1a4c467864b0c22) (w 0x97c34b88af077a 0x1e4c00d88b70dba 0x4c0078009047e 0x2e9c31488be847f)) (q (w 0x94c44b823f00c6 0x4c3bb801b116e 0x8fe34a800f0012 0x19843578aff0cf9) (w 0x1b52129c64b0bfa 0x3c0048013047e 0x2400986990faa 0x19bc2b0423f801e))))) (q (q (q (q (w 0x1b1a12fc1e104ca 0x8fc53480630a22 0x99600780130012 0x1e4c28687b71629) (w 0x286c13288bf04be 0x1f7c32586c30fe6 0x151c35182ef0eee 0x5c00d88b7115e)) (q (w 0x8fc53482d7119e 0xcc400780130012 0x1a8c3ef42658d4a 0x9ac04d855884d7) (w 0x4c004823f14d2 0x1a9408842e1801e 0x814004801305e2 0x1e9c13281118276))) (q (q (w 0x3c009800905c2 0x133c3e5879285df 0x37412f86a30a8e 0x1a9417888bf115e) (w 0x1f7450782ef00c6 0x6c45b82050d52 0xb5c13588cf002e 0x29a417087a704ca)) (q (w 0x3c0098009047e 0x97c286879284d7 0x18c35288bf115e 0x44400780090026) (w 0x22dc11f8a6904d6 0xb843d382650036 0x6e009800f0012 0x4c004823f0e55)))) (q (q (q (w 0x3fc6424111801e 0x44410288330cb6 0x8fc53482b10036 0x3e00780130012) (w 0x173a009c5070519 0x170c66a801b880a 0x1e4c3bb864b1752 0x1abc2fd86330c5e)) (q (w 0x8162a185c48223 0x1f52088c1110f55 0x190c3f4423f8d32 0x10ec21a842f061a) (w 0x3c206425f801e 0x9ae56d8a5484cb 0xa3626a837d1545 0xa3400783b509dd))) (q (q (w 0x1e4434584c6851b 0x1c8c582875b0896 0xddc33d8a0504ee 0xb5e330860506f6) (w 0x19ba170c74d07d5 0xabe2fa85ef055e 0xbbe14683050f59 0xa343d686990e55)) (q (w 0x12543038cc0851b 0xc7e3ab8790863b 0x1f521eec6090c99 0x442146c28d05de) (w 0x26d43df8d970c52 0x1e6c4d287ff1002 0x13a42b88ba70d26 0x10d412f8c31076a))))))) (q (q (q (q (q (q (w 0xa34007842f0876 0x1eb4182823e8223 0x13541da84ef1546 0x4442cd8197001e) (w 0x1034007843b086a 0x1e3c1d3425f801e 0x18fc33b42ef8742 0x14442868d971a66)) (q (w 0x1ddc2b8860f17a6 0xa341da86a309d2 0x151c6bd825f14d2 0x10ec21786a50f2a) (w 0x10163cd800f086a 0x2c04206c6a30e51 0x15c44d287ff1382 0x10d421d840504ca))) (q (q (w 0x1abc146800f085e 0x14242ac42658f36 0x1036307840c880b 0x327c202846317a5) (w 0x1e6c14683b504ca 0x10bc12f8a69081a 0x1a7c007843b086a 0xa3615787aa84cb)) (q (w 0x97c53482650561 0x24e40a085b084bf 0x14e404887630f3e 0xef43088515092a) (w 0x14b42ba8a548283 0x15bc2d7829b0a7a 0x12c2132c67b0d06 0xac621084250112)))) (q (q (q (w 0x17ec212808b0199 0x319c1da83b30136 0x10d421d867704be 0xc0c3ba800f085e) (w 0x1e5a066c6910f2a 0x22c03087ad062e 0x1fa431984250562 0xecc1818775019a)) (q (w 0x10d421d8677076a 0x8fc066c00f085e 0x10340248558847f 0x319c3b9823f14d2) (w 0x10bc21a843b04be 0x8fe06687d5001e 0x1a94534809b0f29 0x10d412f8c670d32))) (q (q (w 0x1f54007843b085e 0x182414640cd819a 0x8fc3ba80cd0bf6 0x3360078435076a) (w 0x1ca211fc629055d 0xac6325828d8d2a 0x47c072876700cd 0x19e27a84b3024a)) (q (w 0x10ec12f857f18cd 0x1016007842f086a 0x10ec12f858318cd 0x1036007842f086a) (w 0xea43b9840500cd 0x319c20680cd07be 0x10ec21a842f04be 0x338436a4067801e))))) (q (q (q (q (w 0x1f542b880670a52 0x48c43f81dd0d32 0x319c08e8d33193e 0x10ec21a842f04be) (w 0x33427a82a7001e 0x10bc21a825f18ce 0x1dd2033c00f0876 0x13d43b98067016e)) (q (w 0x334303825f18ce 0x3c21d842f086a 0x33430388de80cf 0x10d412f8c670966) (w 0x19c007843b085e 0x12540488b1680cf 0x175c1758c588123 0x283c4da89c111ca))) (q (q (w 0x340469942eb877a 0x1dd2073c0dd01ce 0x319c3b9831508f6 0x10ec217843504be) (w 0xc560668611001e 0x1ee40738a7711c9 0x18443b687e1193e 0x8fc3ba40e7877a)) (q (w 0xc5461880e7047f 0x12cc34c87d5076a 0xac408a80cd09ea 0x45c3cd80670f56) (w 0x10d4217825f18ce 0x10d4146800f0876 0x19e007843b085e 0x14a45468ad90b39)))) (q (q (q (w 0x26bc6bd87d70dba 0x834399877f193e 0xc5461883bd0eda 0x1e6c34a87770c96) (w 0x319c25984f5022e 0x10ec217843504be 0x33434c87d5001e 0x1e2445a87ab047e)) (q (w 0x1ddc308864b05d6 0x13d43cd80670d2a 0x319c1da81170966 0x10ec217843504be) (w 0x1a643ea80cd001e 0x39e3958067849e 0xce41a48bc914a9 0x1eb2106c5490a6a))) (q (q (w 0x1ff426940e781ce 0x8fe29485351af6 0x8fc58086a10e51 0x26c3ca83b30d62) (w 0x17ac3ee89c10c32 0x319c28081a10f36 0x10ec217843504be 0x3340338a69001e)) (q (w 0xb543f2423f81ce 0x97c63385010bd6 0x3c21d842f086a 0x93e066806714d2) (w 0x22b427183c11521 0x1c8452a85a507b6 0x1a0c08d829b04ca 0x1a843bb864b0cf6)))))) (q (q (q (q (q (w 0x14f435287d50d96 0xea43b98495049e 0x270430c809b0f2a 0x2c343ed89bb0fba) (w 0x1f8c59b87e50f4a 0x14040d0879b0bd6 0x10bc21a825f18ce 0x19c534800f0876)) (q (w 0x55a11fc23f019a 0x4043bb8017068e 0x1f744e084d30d42 0x14040d0879b0bd6) (w 0x1e5407386a50faa 0x29a406686190136 0x10d412f8c6700ce 0x3c1d9843b085e))) (q (q (w 0x156c3b086c0802f 0x1a943ea80170a52 0x26c3ca823f193e 0x17ac3ee89c10c32) (w 0x319c28081a10f36 0x10ec217843504be 0x3340338a69001e 0x319c0d0879b0d5e)) (q (w 0x10ec21a842f04be 0x163c6884017801e 0x39e2c58d1080cf 0x13d42638ae70445) (w 0x1a1402841a18966 0x276c33f40518d0e 0x722111c64b1602 0x8340ab423f8a2e)))) (q (q (q (w 0x192c3578af91a62 0x1f6c4e787dd1382 0x1af2106c7e3166e 0x3fc678424f80a2) (w 0x9962a3889c84bf 0xa3603c806f0f4d 0x323a14dc9c10d85 0x2b52158c62707de)) (q (w 0x1bd417686890d1e 0x26d413184c685ab 0x152452a4263941e 0xc5619c83490a6a) (w 0xcba1d4c59509d9 0x13a2197c9cd0bfe 0x2dea1d9c5ef08fe 0x194c36143c187ee))) (q (q (w 0xcc0fd43db8692 0x10160e288bc87df 0x103612a80570545 0x27c421484a50c89) (w 0x1cc6cb43d387a6 0x13ba21ac1510843 0x10dc2b5443b8252 0x15dc638444b885a)) (q (w 0x2cd41f6800a88c7 0x10b423b82b088ff 0x3182158cb6d055e 0x12c6290847508a2) (w 0x94e1298bef04f1 0xcc41b58b710d7d 0x94c15b83a7074a 0x23ec129c6af0c96))))) (q (q (q (q (w 0x45c068890289c7 0x8f611e88fa8a43 0x23c4316862711f2 0x16fc2b885218a42) (w 0x17ec02488d103ba 0x45c48188fd0d5a 0x23422acca1d11ea 0x23f42fd80490a42)) (q (w 0x88a290c1171206 0x23e440a88610586 0x120c31684ab0c4e 0x8ac41842238d5e) (w 0xee41df87711522 0x234447688fb0342 0x23c447e85fb0092 0x188446488f88343))) (q (q (w 0x88c47884f50342 0x1abc290857f0b06 0x17ec02488d10966 0x45c48188fd0d5a) (w 0x15642418a1d11ea 0xa6c3e441a194ba 0x12a42518c608447 0x10c42af809c8537)) (q (w 0x12ac0e18814813b 0xd41b88429071a 0x7745dc86f910b6 0x90c308887b11e2) (w 0x70e03f88fd0092 0x6cc0db8ce710b5 0x287443d836f071a 0x217a0e1c1c311ea)))) (q (q (q (w 0xb1412c88150066 0x70a121c07f056e 0x1fe43f6874b139e 0x90c357864b0d7e) (w 0x249c0f48ce68387 0x23e405388d10386 0x291c5d388eb0d2a 0x22820e1c69711e6)) (q (w 0x2741234243965e 0x32a04ec00701fa 0xa4a123c153005a 0x1b0c47987f3176a) (w 0x339c0a98927020a 0x18a403f81f311f6 0xb0416288d1102a 0x291c0e185fb0c96))) (q (q (w 0x33221b7c69511f2 0x3f4479892715ca 0xe3647c80dd020a 0x54c03c8bed1029) (w 0x192c1c688f106de 0x17ec523852911f2 0x1d0a1b7c6950386 0x7a440a89270446)) (q (w 0x23e4325836f03e6 0x23c42948a470d2a 0x305419483868447 0x2fac15b83a7074a) (w 0x17ec1e0809d0653 0x15b204ec5290d72 0x12cc27a836f80a2 0x1a5c479809d11ea)))))))) (q (q (q (q (q (q (q (w 0x68447881c30bf6 0x1a5447c864b0a52 0x1b742df8483148e 0x167c1118a7b11d6) (w 0x167c53d88f909c6 0x1a5411188eb0dba 0x1bcc4d3409d948e 0x2742b883878d5e)) (q (w 0x23ac36e81a110f6 0x291c34a88f90446 0x18cc6cb409d8a52 0x2760e1809d0447) (w 0x355a111c2230385 0x13a447a438d8ff6 0x2ea440e83d90863 0x27467188eb0716))) (q (q (w 0x1a5447c822311e2 0x70c31488fb148e 0x91a04ec0a711a2 0x126415b881503e6) (w 0x15c466a84010906 0x1fc47d86af013a 0x192c05388d10c52 0x70c2fd869511f2)) (q (w 0x27611188f1148e 0x23aa0e1c74311e1 0x21ec0d08a290dba 0x1fb44e78571070e) (w 0x1a5447c86af1602 0x1ffc0be82cc8447 0x91e35789a702f2 0x1abc68589270675)))) (q (q (q (w 0x216c2a38a5c859b 0x199c5d8433b8446 0x1b74129889e8953 0x12ae34a88f9174e) (w 0x121c40a832713fd 0x19ec15b82c50906 0xccc5d886670cfa 0x2cdc0ab833f098a)) (q (w 0x269c3ff88031382 0x16442c5887b18c2 0x23b402488f50b1e 0x192c357857111fa) (w 0x1fac219433383d2 0x17f447888fb0116 0x12ac47583330c22 0x1a5c47980a711a2))) (q (q (w 0x1a5447c833b03d2 0x1a0a111ca470446 0x1fd459b86ad0bf6 0x192c49385470d86) (w 0x216c16286931206 0x7cc0f48483102a 0x338c2de85b911d6 0x23cc111869511f2)) (q (w 0x2cdc50481c28667 0x249c36187f51b2e 0x29ec0f981e9102a 0x1a5447c864b0b3e) (w 0x192c1628bea8387 0xcee24185fb11f2 0x2fac25582c311a1 0x192c40a833b11d6))))) (q (q (q (q (w 0x1ab42fd869511f2 0x14a40e185bf0906 0xca219dc3330446 0x1a540d088f90c96) (w 0x16fc24186ad0bf6 0x68611189030386 0x23ac31482c111a1 0x2fac65f81a111f6)) (q (w 0x120c19d829b0a9e 0x1ab42fd81c30b7e 0x192c19985290446 0x1a4c34a88f91206) (w 0x4a43ea41a18d2e 0xe2c5d441c3825e 0x13b2194c8fb0583 0x1cc446843338386))) (q (q (w 0x21844f5881b0116 0x23d447d838b0bfa 0x23ac36b89030666 0x27411181a10dba) (w 0x95a19dc69511f2 0x9e446882b70c66 0x8a419d83710456 0xe2c4f58be71036)) (q (w 0x23d447d88610bfa 0x23ac36b89030666 0x23e404e82230dba 0x277a13cc1a10d2a) (w 0x127c47982af0966 0x297219dc6270d2e 0x16ec19d88f111a6 0xe1c55f81e90a52)))) (q (q (q (w 0x2e842c28801059a 0x23d408a893310f6 0x23ac36b89030666 0x27411181a10dba) (w 0xb3613c869511f2 0x184452e80491b2d 0x88c19988f511fa 0xcee34a88f9013a)) (q (w 0x2c6a19fc0f3190d 0x216c4d0887b03ba 0xac41fa87d5067e 0x23c4313869711e6) (w 0xccc47a82cd0676 0x1b7447586d71206 0x1a5404e82230342 0x15f41c3409d84f2))) (q (q (w 0x88e18488ea8343 0x2d9a13cc12d10f5 0x1d5c38f8c770d6a 0xc7c39042cd8eb2) (w 0xc7e09681508613 0x15c42be827909d9 0xcee18588ea84f3 0x16fa19fc71718ed)) (q (w 0x163c03384e90632 0x12642a38cbe8633 0x7bc478881510b6 0x192c129806103ee) (w 0x1b7447d85fb1b2e 0x23cc4f7869511f2 0x10ce36e86ad0d2e 0xf3c255c2cf044d)))))) (q (q (q (q (q (w 0x14c212825704aa 0x5446b687d500aa 0x23c40458a7b1b1a 0xe242828501106e) (w 0x12642ae43cf8b3e 0x2054191848b0c9e 0xb4c51c86810cfa 0x122e47e889b056e)) (q (w 0x193c43c827319b1 0x2ed400d89ea898b 0x170c3f687f31516 0x1b740d684328037) (w 0x13c443d44339b2e 0x15f41ec883711ea 0x2440a080490ae2 0x23cc56086110026))) (q (q (w 0x23f434a869711f2 0x1ea0a0c9ef0806 0x14e4479407b85a6 0x2c0456988f889c7) (w 0x1e7c3ce89c1139e 0x10cc0a088f68a0b 0x14e452e41419202 0x23e40098a5c8a43)) (q (w 0x10cc47b89ef0d2a 0x23d413c8b508ab3 0x23dc0a085590aee 0x138a0a0c9010866) (w 0xb0c0668beb01ee 0x53419380750936 0x23c40ed89e9178a 0x8f213cc6130c96)))) (q (q (q (w 0x9e443d857d142e 0x1a5447c861313de 0x3514479423d91e2 0x15f41c385290a72) (w 0x9e609681c310f6 0x7c429c83831029 0x17f434b8cef11e6 0x285c11e88fb11a2)) (q (w 0x1a5447c864b04f2 0x16b211ec8f113de 0x20542a0849b0a0a 0x6cc0f381f110b6) (w 0xde21c1c9ef0d5e 0x216c29c84f30966 0x33407b80f311e6 0x534193807501ba))) (q (q (w 0xde64788151178a 0x10ce4f786af0a09 0x21ec42d8bb91265 0x126c2d681bd038a) (w 0x6e4499887a8a0b 0x15664798a33020a 0x15762bb84f31705 0x32406283cb05a1)) (q (w 0x120c02a804d0846 0x40408285ad019a 0x3742ae88f30ab2 0x20541938d6d02a6) (w 0xde408a84330a0a 0x8f447a85770706 0x27bc29089ef11e2 0x8f62fe8c4a819b))))) (q (q (q (q (w 0xb92168ca5d1201 0x14e4259855d027e 0x20dc27f89ef05a2 0x23c410388f7019a) (w 0x2842168c9010282 0xb421bcc5390966 0x23dc0668837023a 0x24040a088f1040e)) (q (w 0xedc3138cd285a3 0x286c49a84cf11f6 0x2ca43f98483139e 0x192c580813f138a) (w 0x1a5447c86af16e6 0x23cc28589ef0a72 0x20dc16888f50d2e 0x23c410388f7019a))) (q (q (w 0x23ea066c9010282 0xb461ec83f11752 0x23e43f68a8b09d2 0x148458043838d2a) (w 0x23d434a88f90706 0x1abc06685710aee 0x23c410388f713de 0x169a066c9010282)) (q (w 0x81e29c814195ba 0xe0e1bb837b0695 0x177a219c3d912d9 0xb343c8450584ba) (w 0x148654589cf059b 0x2c042afc68b18d1 0x2b943258611162a 0x10122b0c40311f2)))) (q (q (q (w 0x2fe44d2456d8a26 0x165630c88f08aeb 0x228a2cdcd450385 0x70c277459d8d42) (w 0x43e3ea810f07f6 0x20522d2ca7b0299 0x17c37345bb8ada 0x1a841ea406580ca)) (q (w 0xf56269844f083a 0x6a40b3815f0ad5 0x35043ce41679266 0x59c3ea441d9566) (w 0x2f403c80bf00de 0xcca05fc4510962 0x13ec20e416780f2 0x334475816711ea))) (q (q (w 0x23dc47884b10a52 0x2fc468887b0a7e 0x13a205fc903010a 0x59e23981690962) (w 0x542199cc1f11a1 0x205409681a9017a 0x6cc0dc81c510f6 0x12c429484830ade)) (q (w 0x155442d852302d2 0x23cc284845118c2 0x59c14588f70aa2 0x33a05ec3fd0b52) (w 0x13744d480210082 0x283c4dd84c9098e 0x15dc2d3879f0f3a 0x10dc25640cf8966))))))) (q (q (q (q (q (q (w 0x59e05e84510ace 0x4b40b38a1711fd 0x33c57988f510f6 0x142448185290906) (w 0xff409d817111ee 0x59e47980bd0ad2 0x35b40d4c1130df1 0x153c1fe808b07a6)) (q (w 0x127c63085991146 0x17ec05e84510b2a 0x31820b3c1670b6e 0x59a145c49f153a) (w 0x1e9446041678b3a 0x23dc27e86a90fca 0x120c630849f083b 0x23d40b384510a52))) (q (q (w 0x1072227c4b11886 0x310c47a844f0a96 0x59c25885290906 0x113e4f888f8883b) (w 0x26c47a84b11885 0x10760b3841d11e6 0x365c03c83ef1821 0x1f945868b3b11f2)) (q (w 0xf6418686a911d6 0x23d427684e90386 0x12bc2a588f30136 0x1144258848318c2) (w 0xff420e88f102ce 0xafc21f40798b6e 0x1a1435886b30576 0x26d43258b010d06)))) (q (q (q (w 0x1f8c59b87dd1382 0x23e431285ee857f 0x120c47e88ed057e 0x2054239847708be) (w 0x1e46cb86a90946 0x2f448181670a52 0x23c203cc41d11e2 0x1f943d288f7129e)) (q (w 0x59c20e80790d52 0x12c403c8c790862 0x318203cc41d08a2 0x23dc479854b0782) (w 0x1404289850d11ea 0x114420e88f100f2 0x1a8466088f880f3 0x2f448185290906))) (q (q (w 0xafe03c88fb02ce 0x23ca1e0c57d14c5 0x10c215fc509057e 0x11cc24f88f10a02) (w 0x1144258854b18c2 0x365a20ec2bf11ee 0x32fc324864b089e 0x2c6c21fc8fb0386)) (q (w 0x144447a88f1106e 0x1074479809b0a1a 0x120c15f88f70b6e 0x59c05e89030a52) (w 0x2bcc47b42bf80f2 0x13b4096887b0906 0x240c29482bf0962 0x120c276843f017a))))) (q (q (q (q (w 0x2f448184b10a52 0xb5a20ec07902ce 0x154c4798d570af6 0x216c2508c610a36) (w 0x169c11f81c1102a 0x120c47e88ed0ade 0x100c26a84510a52 0x1f74507841d106e)) (q (w 0x1e943ed89cf1516 0x1aa43f18b370fca 0x2f448182bf02ce 0xe9a11fc07911f6) (w 0x19445ba8681056e 0xcc449386bd11d6 0xf6c26486030d0e 0x23cc42d8d350e8a))) (q (q (w 0x318428d854b0a9e 0x23dc2da85b7093e 0x283c4e08b37047e 0x23b435487dd0fc6) (w 0x240c22885290906 0x1e447d8167017a 0x23aa11fc41d057e 0xcc4493836b0746)) (q (w 0x1a0415b87cf1aae 0x17143a283db16ea 0x152c2a788f310b6 0x14a424188ed0a36) (w 0x1f744e08a0f02ce 0x1f8c59b87db139e 0x8fc47882bf0bd6 0x2f4481807911f6)))) (q (q (q (w 0x23aa16bc5b70b6a 0x333c340836b08fa 0x1f3c4308d570662 0x16dc16b829b102a) (w 0x59c29484830b6a 0x1f8c59b87db139e 0x8fc47882bf0bd6 0x2f4481807911f6)) (q (w 0x9fc1b8838285af 0x5c43e78cbf1aae 0x23f416b84ad0896 0x59c22885290906) (w 0xafc2f587db139e 0x1e447d823f11e2 0x2d5a11fc0bd1206 0x2d9c32886810576))) (q (q (w 0xa6c4308745102a 0x23dc2ad854b10b6 0x2cdc57c827f1182 0x1f8c4e089cf0f4a) (w 0x1aa43ee87db0fca 0x26c47986af0f9e 0x23ec15f823f11ea 0x2f4481816700f2)) (q (w 0x14a424188fd11da 0x18443258be080f3 0x23c4162869511f2 0x318414d849f102a) (w 0x1abc22885290906 0x24044f780cd11d6 0x12cc56a40bd80f2 0x153c47989271a6a)))))) (q (q (q (q (q (w 0x27429480bd0a96 0x27bc06688eb0d5e 0x1ab20b3c0791202 0x34442748d9719d6) (w 0x3a4630423f886e 0x12c40b388f5047e 0x16d403c890108a2 0x2a2c16888f882cf)) (q (w 0x1b0447887ed0d2a 0x13a447989270a1e 0x3a4630854b0a9e 0x20dc22884b10a52) (w 0x33447586af013a 0x59c03c890113de 0x1e2c2a580bc81d3 0x240404e816701d2))) (q (q (w 0x16b205ec8f700f2 0x3a62be83751936 0x1e40b3c0cd0675 0x273c68389ee847f) (w 0x21ea14dc79d04ff 0x27bc276812d01d2 0x15dc14d85ac81d3 0x3a641b80e911ea)) (q (w 0xaee279864711e9 0xaec32380cf11e9 0x216c43d855311e6 0x20dc07481c7037e) (w 0x12c42948483047e 0x3344758901017a 0xa6c47540cf80f2 0x1e448080bd019a)))) (q (q (q (w 0x14a424181cd146e 0x1e405e80cd11d6 0x128405f815281d3 0x3184074881503ca) (w 0x159c41b856b0202 0x114405e859f019e 0x1e448089ef0d72 0x318423984b10862)) (q (w 0x16c205fc451019e 0x13a447a84ff0536 0x318423980bf0396 0x12c42948483019e) (w 0x23ac48080bd08a2 0x240203cc079019a 0x2a6c30140bd861a 0x33e24d8ab6817f))) (q (q (w 0x1e603c859b09dd 0xc34128848b11d5 0x2cdc2e98ba90412 0x8b411789b50f7e) (w 0x1ffc40088030452 0xedc4308b23180a 0x135404580790846 0x23e447d85c30b3a)) (q (w 0x240c1e18a4e80f3 0x72e527890281d3 0x72c57282d11665 0x9cc46886830906) (w 0xedc0748a550416 0x199c43084390b9e 0x23f4476817b0cd2 0x1ad434286d3104e))))) (q (q (q (q (w 0x240c0b4837d0da2 0x1f6c54587dd136a 0x240435487e3166e 0x3a62e389a713de) (w 0x1ae44f785a91201 0x1ae44f780bc82f7 0x4c609887d4817b 0x72e32f8bcb10c1)) (q (w 0xff2105c12d13d1 0x27bc60f423f8146 0xf642f1429b8d72 0x5a215dc68b09d2) (w 0x1ae44f78901047e 0x2f4211fc0bd11d6 0x273c07442bf8a12 0x5ec074c6a90fb6))) (q (q (w 0x27bc480869b11f2 0x8fc47b857d0d72 0xb5e07b87d482f7 0x24040bd8509149d) (w 0x8fc47b86b913de 0xa6c67788d082f7 0x23ac0b481db025a 0xff40bd887b017a)) (q (w 0x2f635c89ef1202 0x3a20bdc42d19c9 0x11a420540e98afa 0x8fe2bd84850d9a) (w 0xa6e2bd84850b4d 0x273c35e891f1431 0x1f743ed83251382 0x1abc3548bd30f9e)))) (q (q (q (w 0xe2453d8b9a864b 0xdd6491887a8677 0xe0e42d81e71735 0x1643548571195d) (w 0x33459e88f50b3a 0x13f402b88f480b3 0x2f4481854100b2 0x53c089804f019a)) (q (w 0x2e6c0d981db10f6 0x1402980730676 0x13e1c18171001a 0x15c458882e90f39) (w 0x101448181690522 0x13c4788ac70a26 0x2e6c0d981f1102a 0x8d447d82290706))) (q (q (w 0x1aa2027c33b019a 0x12ac12a405791fe 0x28cc37c405984ae 0xba63128d388523) (w 0x351c00e823f06c9 0x24e422686870d16 0x2c340b28cd711ca 0x1f9450789b5139e)) (q (w 0x23f466887dd0fb6 0x23e406688f10c32 0x70c133401d95ca 0xdd20b2c15102a6) (w 0x33bc14889031266 0xba447888f502d2 0x79c0b288a30c32 0x334002807310b6))))))))) (q (q (q (q (q (q (q (q (w 0x216c0f3816511fe 0x5960398005019a 0x186447886a10351 0x3406685fb00b2) (w 0x5c40278073000a 0x15041e241a982ca 0x1aa43f287a502ca 0x13f40b489030352)) (q (w 0x21ea133c0cd11ea 0x54449985591616 0x1e9413388f10df2 0x240c2a086a90fca) (w 0x23d40b4804909fa 0x594039800511fa 0x23d2133c0cd0352 0x21ec0b48903127a))) (q (q (w 0x6a451f81511266 0xa460398005019a 0x23e44bc8585048d 0x23c414883cf0c62) (w 0x12447981691206 0x24cc43d88fd11ea 0x28fc13388f702a2 0x1cc06681a902ca)) (q (w 0x140449e4247800a 0x544499887b048e 0x28fc47a81691206 0x1cc00280cd0352) (w 0x240c2a083908353 0x33426a84fd02d2 0x271c3388c96848f 0x5a448185410d5e)))) (q (q (q (w 0x33426a84fd048e 0xadc1be8a94848f 0x1e2133c0cd04ae 0x144c47883f30c62) (w 0x1984133837d11aa 0x43c47d80cd0936 0x3400281710226 0x91c47a812f029e)) (q (w 0x20540ed887b0afa 0x6cc1c48a7b03e2 0x1cc02781650352 0x10543968a54801b) (w 0x19842e184c50cca 0x1e61fd84ee809f 0x13b406d852508fd 0xf2c44d859b0876))) (q (q (w 0xc4c0b3410f89a6 0x4bc2774165906e 0x59e47883f302ca 0x1a840a7827911f1) (w 0x1f546c6810511ee 0x240c18680bb11d6 0x22c19941a9817a 0x6a635381a9048f)) (q (w 0x1f5407b830d0b49 0x70c03f8d9684cf 0x514015427989da 0x41401541458386) (w 0x155c0a282670057 0x9e42c7858b18c2 0xcca0a2c4210b3e 0x99e0e1807f0d2e))))) (q (q (q (q (w 0x169a13cc69d1205 0x15c4148ca190ce6 0x273c3d28af909da 0x1f743ed87e51382) (w 0x14a42ce85130d52 0xba634e890304ce 0x1a9c174824711e1 0x2043ea80f7021e)) (q (w 0x5ba087c8f102ce 0xedc27786a907b2 0x23643ea416789a6 0xba4015816701ee) (w 0x51447b810f0a26 0x2402015c05b0b3a 0x99c015810f8d2e 0x5160f687c88057))) (q (q (w 0x54a0b3c4970781 0xc34475810503ce 0x5be01581c3021e 0x23ac0f885bb14f5) (w 0x4140b7885b02a6 0x70c087859d061a 0x19ea0b7c2790056 0x6a447841ed948a)) (q (w 0x5be097810f02de 0x23ac082800d0fa9 0xc3405d814f11a2 0x1a9c0b7802b183e) (w 0x17f44f5402b821e 0x4cc098410f8716 0x20dc34b83e08263 0x163c63041338056)))) (q (q (q (w 0x13c32c416f8b16 0x218424a8d5703fe 0x2dfc47d88fd11da 0x1abc2a08b08809f) (w 0x91e19682a48353 0x99e4da89c118b1 0x19f213cc2b30cdd 0x51633085fd028a)) (q (w 0xef43258aeb11c9 0x3232152c9b5141e 0xace04583f10c56 0x12741f3874d0ef1) (w 0x10040218461058a 0xe2c2f2810f19aa 0x1abc2e186610bfa 0x32e4420410f8c96))) (q (q (w 0x13bc20d835c85d3 0xce452a432d9922 0x22044d088628667 0x14644a2433b9212) (w 0xd76281896f1426 0x3e607c8109002d 0xd964b0811712dd 0xdd607b810514d1)) (q (w 0xe0e47c88551205 0x5da1d1c12b14d5 0x283459541778d26 0xd7609d835c8783) (w 0xeca0cec1db0339 0x141c04843b387ee 0xa2e252828a8123 0x98a1bcc4f306f1)))))) (q (q (q (q (q (w 0x180400d4263877a 0xf0e04183d28037 0x252106c60f0419 0xeb425c4095836a) (w 0x1a8c537809a836b 0x1f421d6c3b10626 0x1a8c56543c5861a 0xc3404d83c5878a)) (q (w 0xed45448ab4879f 0x13846b687ef1152 0x3c0fa808b0df2 0xed646b8d970bf6) (w 0xed435183070b29 0x5c183800c87a7 0x22c1e186a31ada 0xf3c0fa83b507a6))) (q (q (w 0x45c25e8d97075a 0x263a1d6c09b0bf6 0x80c39143b58c0a 0x18644a943cf8e4e) (w 0x2e005801687b7 0xf862be837d11a9 0x200409e8abf09bd 0x15dc3308b67192e)) (q (w 0xeb4486413d89fe 0x7ea1f3c9191216 0x299c4be43f78206 0x4ec5ec81f5022e) (w 0x4a409787ae87f7 0x10161868a5a87fb 0x17a218dc4670635 0x22d214ec29d0542)))) (q (q (q (w 0x246a20dc4b31406 0xf7c259847b0e0e 0x17ec4ca897119ea 0x1a54319878312a6) (w 0x18a44c7869712c6 0x53a20ec6e510a2 0xcb41ff81510e9e 0x278420e84ef1922)) (q (w 0x18a431986970d4e 0x2d72196c6e510a2 0x12dc069441d83ea 0x294391870f0006) (w 0xa4c5da86ea814b 0x193c10780930686 0xb4c191882b014a 0xadc180891b1472))) (q (q (w 0x8a4117822d1a76 0x21cc27485710e76 0x54c67383ff01ba 0xdf400c841d0632) (w 0x2ce4088866105b2 0x2874094812f1126 0x291c467893f132a 0x1aac2fd869712c6)) (q (w 0x263c2e1863312a6 0x214434a89870c52 0x24e19681150dca 0x7d45a1813702a5) (w 0x22d448d80dd0f1a 0xf7c259847b0836 0x454049897119ea 0x263c3728851065a))))) (q (q (q (q (w 0x18cc31489530f06 0x258c34a89950bf6 0x2e9c5ae40938d2e 0x24e4748093148e) (w 0x29625984f511c9 0x2142069c611016d 0x1e0c2094111860a 0x24e0538092826f)) (q (w 0x7d4116c30d1235 0xcb608181530633 0xffe04983ad1331 0x241c35183071205) (w 0x2662209c9990136 0xc44474441b861a 0x10861a88902883b 0x104c21082df148d))) (q (q (w 0x10c65b089528843 0x20ac29d828115f5 0x76c0f888731126 0x13cc25981b303ce) (w 0x263a140c3ff12fa 0x13cc05b44318862 0xffc4be8421132a 0x184434a89868877)) (q (w 0x112e5048953087f 0x11ac20381a50995 0x4540928cef12a6 0x283c4dd8b071352) (w 0x15dc2d7879f0f3a 0x12cc49f89950502 0x10841ff897d09e6 0xa066b68a34834b)))) (q (q (q (w 0x21441ff81a50dc1 0x104c210843b0896 0x21cc17d8892834b 0x13cc25981e503b2) (w 0x26f217dc3ff12fa 0x1be46778d6d006a 0x214213842905f6 0x126c24a882b12a6)) (q (w 0x10ec2fd81a50906 0x108442883ff12fa 0x246c169882a834b 0x224c12b81bf037a) (w 0x2ee4140878700a6 0x20aa029c08b0366 0x714019891b00f6 0x14c4398113038e))) (q (q (w 0x18cc37c8cef1ada 0x2da029c1b30116 0x25f42798995087e 0x254c210841307fe) (w 0x25f4209842100a6 0xb7c42884bd07fe 0x104a029c305034a 0x2822029c053148e)) (q (w 0x4a43cd407b8dc2 0x7641d141a5825e 0xbee18c897c8503 0x15c467781b3057e) (w 0x3d43cd83f309d6 0x258c0298971034a 0x1e6a18cc1030d4a 0x40c07a81a5026a))))))) (q (q (q (q (q (q (w 0x1a944b1805312e2 0xbc410d81a4826b 0x14c4b8813519fe 0x20aa09ac6a512c6) (w 0x15bc48d849b03e2 0x258c28481b3061a 0x312448d43a38d4a 0x25f41d1830d0a76)) (q (w 0x33fc0a981a5065a 0x1a944b1805312e2 0xe8a09ac1350116 0x21cc34c89990a76) (w 0x25c40d28cef01fe 0x40c352896300a6 0x40c0d28cef05f6 0x14c4b886991332))) (q (q (w 0x26641da86a512c6 0x3d43cd89b90d32 0x17ec45442fb8206 0xfcc17d821d0632) (w 0x40c07a88730f36 0x1a644cc808b01fe 0x1a944b1805312e2 0x2de406081f8843b)) (q (w 0xfc41198819072a 0xa8c143825905e2 0x69419685fb0436 0x54c09a812d025e) (w 0x22c4cc821d19fe 0x14c4b888cf0d32 0x5aa060c6a512c6 0x13b40d181358a4a)))) (q (q (q (w 0x2ce406d832b030e 0x258c0298971029e 0x312206dc2f10d4a 0x25f41168c6f17a2) (w 0x4b40d28147065a 0x14c4b881b301b6 0x3044a9850d07b6 0x36e17886a512c6)) (q (w 0x36c0a986e31671 0x1a944b1805312e2 0x311c351813681b7 0x14341ed805b010a) (w 0x1a944b180c112a6 0x311c39a8872826f 0x254c28681f103ce 0x3041ed822d0366))) (q (q (w 0x4da0a3c6a512c6 0xf6c0a381490ed2 0x69406089530a1a 0x1a944b1805312e2) (w 0x8b209bc0db0436 0x69409b897d1a02 0x14c4b880db0436 0x36e4f086a512c6)) (q (w 0x4de4a9850d0add 0x4dc62381f10459 0x6cc34c899907b6 0x1a944b1853b0182) (w 0x30606d80ff10e6 0x7d448d86990835 0x392060c0c112fa 0x542072c4b5096e))))) (q (q (q (q (w 0x3d40d28b390182 0x14c4b880db0206 0x1322060c6a512c6 0x107206dc4cf01ca) (w 0x4bc49840c18182 0x30434c899881cb 0x1f741e986a88183 0x100c2a380db141e)) (q (w 0x33a41c340db8a1a 0x120c351896707ae 0x108c34f89710a8e 0x29fc0a88aa300aa) (w 0x3fc433848312ca 0x251403a810712aa 0x4de07a81030f4e 0x54a0a3cb010791))) (q (q (w 0x5d4192416b8202 0x14b428f85ab0f9e 0x13f43f287a5150e 0xac47a41758aee) (w 0x142427e883711e6 0x39417c402b8a2e 0x6e441b885b064e 0x61e0d988f10376)) (q (w 0x349434583b70705 0x216c51983e914da 0x23f429485410a5a 0x1224248802b1206) (w 0xfa20d1c49511e2 0x68c35e86870d62 0x1a0c24a84910912 0x270404d890311fa)))) (q (q (q (w 0x2cdc3ed89bb0fba 0x88a0d1c02b0fc6 0x2ae20d2c6a7019a 0x69460f41f983e2) (w 0x88e380892a843b 0x2ee46b68055002d 0xe3c1e3405582a2 0x110c3918a550ea6)) (q (w 0x192c3b58bbe845b 0x158458c8c3e850f 0x187217cc8f90d5e 0x1a9c06688eb013a) (w 0xbee1ec82c0813b 0x1a9c06688eb13de 0x4c427783f111f6 0xf641f883288263))) (q (q (w 0x23e435380cd11d6 0xa8a18cc9ef0d2a 0xac447d43258bb6 0x10941e88037064a) (w 0x18cc00280830632 0xecc15743198d2a 0xe1a192c63307e2 0x27bc2b8813309c6)) (q (w 0x13a2193c09d11ee 0xc9447d832705f6 0x23e418c813110f6 0x33447589ef0d2a) (w 0x1a5417c41318d4e 0x27447b89ef0a72 0x4cc56088f311e2 0x4c604e88f70262)))))) (q (q (q (q (q (w 0x4c04885711961 0x4c40d288d08027 0x1be44d1814e8123 0xa0c01982268263) (w 0x22a411b825704aa 0x87446842278c66 0x69403d88d0843b 0x27bc04e86b911e2)) (q (w 0x1dea0d2c6a7019a 0x14e42598b1504fe 0x33447589ef14ba 0x23d40d284fb0d4e) (w 0x23e404e88f70122 0x19a445c40918d2a 0x33624285ae813b 0xac6b489ed00ad))) (q (q (w 0x69643080911202 0x140454b8aab1169 0x169c22386bc84ff 0x15f469e42838a7a) (w 0x76c0f8887b102a 0xbe604889010056 0xbee26786e91271 0x27a412c83ef1265)) (q (w 0x21ec0b2808b03b6 0x23ac10e89cf137e 0x240405e8903061a 0x68a18cc8f70122) (w 0xadc47c88a30c96 0x1f6c0b283190d42 0x69431585db0aee 0x24448080bd1206)))) (q (q (q (w 0x87409988f511ee 0x5942ce86a882cb 0x24448088f70056 0x2be433c88c082cb) (w 0x14e401587ed0f3a 0x240c0b288f30136 0x24448088f7017a 0xac2598577144a)) (q (w 0x23cc35780911202 0x2f448188f702ca 0x30a40de81868347 0x82c43d837d0afa) (w 0xec4186808b11d6 0x244480821d0056 0x23cc29c86af0806 0x2f448188f702ca))) (q (q (w 0x23e20b2c1a311ea 0x2f44818c3f0396 0x61e34d8902817b 0x1f3c36f8331031d) (w 0xbec57281870d72 0x169c2be887b025a 0x23cc10e889b092a 0xbe458687dd141e)) (q (w 0xac35487e50f4a 0xec40b288f10266 0x244480830d11d6 0x244480859511ee) (w 0x165448041a382ca 0xac07441a58122 0x72074c0911202 0x240447b802b1a56))))) (q (q (q (q (w 0x14e40c3401d8122 0x23dc09981a311e6 0x7fc2ed8c64830f 0x240447688fd009e) (w 0x4b400e404f8122 0xdc447581d50762 0x21ec02d803d009e 0x2b9459d80e91272)) (q (w 0x2cdc24a818711f2 0x26d454589cf161a 0x1f743ed87e50fc6 0x14ac42d81a50d52) (w 0x23cc0d1853b0a6e 0x240401584d50266 0x59447888f70122 0x2c142d08aba803b))) (q (q (w 0x1e9459b82831172 0xddc1bd89c108d6 0x1f6c3f287e302ea 0x12542f58bd30fba) (w 0xac47688fd0b2a 0xc34357857711e2 0x5a448180911202 0x23dc0b2801d11ea)) (q (w 0xae07b8a70803b 0x29ec6c682d70df1 0x746cb800d0b3e 0x24041d8830d11d6) (w 0x34015404f8122 0xc34475801d1b2e 0xae04889010762 0x365c0fd893318b9)))) (q (q (q (w 0xc341d88a7b11d6 0x742cf80911202 0x140449e887a81d3 0x23c42ca802b01d2) (w 0xeb448188f3009e 0x24448088f502d2 0x7ec0e1402b803a 0x167c53d8d97029a)) (q (w 0x240418683b1003a 0x2c14101404f8122 0x12d418d80e994aa 0x2c345b482050822) (w 0xd2450789c1139e 0x1f6c3f284990672 0x20542a380bf0fba 0x21442d850d0d52))) (q (q (w 0x3cc478859500b6 0x70c3ea8b1b02a2 0x167c53d88ed11fa 0x4cc4798d97001a) (w 0xec405189030d5e 0x240418688eb003a 0xac02780dd0122 0x273c10283ce817f)) (q (w 0x161c2c08a0f1382 0x1f743ed83390692 0x16542f587cf17a6 0x240447688fd11e2) (w 0xdf42a386af0122 0x273c05e86ce82cb 0x2f63ee87db1382 0x15c14583f11031)))))))) (q (q (q (q (w 0x151c3578165017a 0x23cc02780fd10b6 0xdf405189030266 0x2fc03f820b10f6) (w 0xac1d8801d1b2e 0x244480830d11d6 0x30fc51782d080af 0x10a4211863111f2)) (q (w 0x151c01a8d9700fe 0x13c05f80fd10b6 0x741d880a31206 0x1434478830d11d6) (w 0x23cc048890100ae 0x13a201ac02b0266 0x1294151816f082e 0x143447880350516))) (q (q (w 0x2fc03f83ef00ae 0x29ec015813311e6 0x746cb800d0b3e 0x24041d8830d11d6) (w 0x9d433e400d8122 0x9dc364401d8d7e 0x2d2015c67b0d02 0x30c22a84ad08ea)) (q (w 0xd6055806f0192 0x1a8c09b88dd12cd 0x25542a3838919a2 0x167c07f8867020e) (w 0x2d34213404f856e 0x146c1fa862300ea 0x36c45c8969128a 0x25ac33386690cc2)))) (q (q (q (w 0x15e01d8955124a 0x2464108499026d 0x54443a804d0311 0x24406d828d128a) (w 0x1a042b889170906 0x8344b380570d9a 0x3741c4892512d6 0x3d408187a70076)) (q (w 0xadc0fa859f0d5e 0x1f8c59b87db139e 0x13c3ee89c115f2 0x219c08389550a8e) (w 0x1f744e0874501fe 0x41c4aa8547009e 0x2c9201dc0ff10ce 0x2be436080570662))) (q (q (w 0x1f7410689c112ce 0x151c0fa892512d6 0x25a2027c6af12aa 0x2c6c54c8aa30ede) (w 0x15e35480f11b2e 0x1f7402789c10e89 0x1e9c06e803b00ae 0x151c0fa80f50206)) (w 0x3fc433810712aa 0x77 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089819494550180372486),(1,1823994134176776196),(5,981897982155833478),(6,1474612),(7,163),(8,119860593524871),(9,7932662957180375965769),(10,119860593524883),(11,9798992004),(13,115154243088435036375621705),(14,940945655644529072869722619949),(18,126034243265919892595023877),(19,69822882543159460287029401),(21,61146719133637255188899671666298519568),(24,66498779292603295183642777),(26,4543754980432328064379527609065607),(29,519988845533488977677122159593732403167318),(36,6235476935654773530676),(40,304565894498710824090293936201),(41,138546787311701),(42,7416487421928554045576),(44,574473094121388434720839237764),(48,1121520015763841193),(49,10939588632),(50,14647043593583743614985),(51,123709488226439),(52,99135754527523827859267601),(60,127008022642823),(61,9298280532615622033577),(62,62871559003799854209179781),(73,138555177050236),(74,386578382959305066761281567924922548912145),(77,66527433515093),(78,37783027531083367871692858),(81,1139534415212847257),(82,12544240881519320178708),(83,1843241),(84,389300641935232441916208542080267184160785),(88,512564606734553706001419346056),(89,6862963503626974257287),(91,6235476935654840655957),(93,968391028141875336),(96,138550613057660),(102,106389051217824415813804064),(103,12986944728738600034321),(104,4612109407375734775881),(105,51081027043373655771488329),(107,959372834039341206),(114,968384431541919879),(115,123709756727431),(116,7748182558004378719778423032987692),(120,963886881912594521),(124,99516339626118),(133,990909029500035205),(135,2535556246633470734847223599267905),(136,138548666662965),(139,16979255381),(141,1711436585125765173),(152,273615106049420621689759283361229658841170),(154,1004404982089482395),(158,302088503004570593076265033749),(160,309521885637935054162676547644),(162,486445391383396400),(163,7708117872316524970402188953690116),(171,1711436586065633340),(173,31058303734152935885262387139378409663627901583364),(177,1139531116677685405),(179,37782510945678761402818577),(181,959354692097482888),(182,77379554359467529997664415),(187,16980295800),(188,4612140929820655869981),(189,123160269267102),(194,837758051981418645),(197,67),(199,77378373745318368619258009),(200,4612231014462419353688),(201,304565289076457720656460890156),(206,7121204408210355814535),(207,1117009262330716185),(208,563005485268828191),(211,37222724788103240020365959704943403144),(212,37782510954694208404062237),(214,140754200354985),(216,1008916273667170389),(218,59157582658987022389334542265950060548),(228,12986944727638819938321),(231,4612122915975593631764),(233,8486204891529061244949),(240,123709488226505),(245,7121298999746992775313),(246,1616852746614145104),(252,905329638242435217),(254,1040449724912705683),(256,197370525311070),(257,210014908694575),(259,309521885637935051963451965500),(261,968380033428299912),(262,113945870729691062910599197),(265,10773132750418941878276),(266,10773348923201055662084),(272,8707908163811694452869),(273,2150158272584468679683760567369732),(274,1026915284316102788),(275,41376907169988688478973765749432189025),(278,34712057830203448895141745416022092771068114993156),(280,10847144907794660253702),(283,1121523314164293729),(284,126455515504774),(285,7084265880767993774144),(286,1603340847884836932),(287,7748692594136784169319252900782148),(288,14056855885013754445856),(289,4501501006575768682537),(291,860284847150874779),(292,7932820615056929751176),(293,633893309312749000191349375135),(295,7707625167042290613445145379119177),(297,9445602248436692607077),(301,1751958533056086060),(303,8301850071023783952520),(305,1032473428561973812063675949092),(306,54708505568571483497242653),(307,126035128867289459990233148),(308,12986944727638819995665),(309,487301963791058882442325576713708761366572),(310,7221379649562506723196548432937037),(311,102266259734690),(316,16040706239),(319,4464575984433589985302),(320,716156463324733575),(322,1116979577060253719),(323,1010273924621897149609019056194),(327,1117002664724045849),(328,945892580098333581509699272792),(329,107598382910852910686052425),(331,1657381842846081063),(332,210014908588079),(333,12986944727638820380745),(334,13208337187766832455727),(335,210013029818447),(338,1032479775533247785705746800660),(339,463922444571959369),(340,16040730801),(342,4612122915973311488029),(343,127558852657350),(344,75264192600717739834286278),(345,571997214854618546194724626564),(346,9445602259984048185489),(349,108207052178212438181470291),(351,36573843403010710727557149),(352,563006585048711233),(355,123615026459538941398024208),(358,34897343574407699979438028384001012552833482424386),(362,309512818362206001125912772628),(368,14352026303792258015238),(369,9187523509178185056352),(370,240188780772721991280060792854),(371,1117018059967373385),(372,9150539907249797234761),(373,69288544848915680617504722551562641461),(375,9445602263833949544608),(379,240188176051521730438999834644),(382,1022571721747150195846537592895),(388,3991983132392807325053002493891056829720805420),(394,309517049787010571166800003101),(398,4612149944720854581321),(399,968361891486441608),(400,900803496478711893),(407,9445602253386978418845),(409,20771337592410081520240228793716146205),(413,495234049983367369719439597640),(415,10810269462086988431426),(421,262462633392378466706752110620),(423,13577299091390355341329),(424,1376309),(425,851279847053607069),(426,1139514621721690274),(430,1117010368754556953),(431,9445746381770468901023),(433,1711436584052219964),(434,1139547059529613432),(435,1139510222534189209),(436,136902620250184),(438,1819512527936544812),(439,2535568626940742411795582428004425),(441,115465033909141841289822287),(442,9150544411403207360632),(444,37782510954693660795731988),(450,563001636642340924),(451,563005485067501599),(453,1616860992615784513),(454,196271215009854),(456,36573843403009611417255953),(463,42539210835689464714122129626433781792),(468,120410952949910),(469,1026943868463816800),(470,123703179010133),(473,127558852731087),(477,245448422574926069058715598029328151317532899547348996),(480,1117015866312695895),(481,76170886956419862454673541),(482,105561237299264),(486,1153058405146722376),(487,63473111515171870472424841486503723052),(490,8117526774061730963588),(494,227056064118825),(496,4058720593763836887071),(499,9150598488138068787264),(501,12027736550504854511622),(503,761199057473577093),(507,815244452025278597),(508,77378373749821968246628509),(509,58336611337101117607305301),(510,8265109703064537825376),(512,4612172464368661545008),(514,109955995148340),(518,8560325196324369891464),(522,13577299091390624178253),(524,77379554359468629844836509),(527,905311496300560529),(533,15053020595190753755202),(535,923326993851793540),(536,9298194951023394299991),(537,13208765033582005379113),(538,1013397887357468807),(540,32946955232168386186657838),(542,2535603288354815978322932972199996),(555,815235655193903188),(556,208915598762076),(558,812120101421584147895967621137),(561,37782510945687011431252000),(562,13208337187768711651407),(565,1860035030454755401),(567,7933005284632488460420),(568,60755606800598924652650560),(572,1008924524635447446),(576,66527366406229),(582,106389051190796770332639261),(596,2535576055185145854442073225543724),(605,1540282755513507859),(610,13578406986244940406829),(616,127558852395174),(619,563006585048907817),(624,126459139006569),(627,1657421977034227792),(632,999917328065093785),(642,70126110063690805383864486),(654,2150158273188931589491075288940550),(656,4605253625352399461445235152253288489507422274),(663,12986944727089064181789),(665,136349643374645),(674,1657384043480211527),(678,8264902537481343279200),(686,3579082729299831341076),(687,14056905430107817664580),(689,8818557098109563429024),(694,37783396443450691880722449),(695,36573843403009611417649184),(698,37782400143611083771740192),(710,7416311779893550694533),(713,1376296),(715,968387732626989206),(740,262470492037476332790507159556),(746,13208413748962578186278),(755,13208413752811003355174),(757,206716306915401),(763,8781695141207319584934),(773,37782953658532082238349370),(796,815239503753126021),(797,36876037950912123319763014),(800,309521886043736398337828888605),(810,8117436686676624883865),(814,138554371571884),(817,13208337187768913027151),(818,1612345848116297775),(827,981897982156275784),(840,959346993972412469),(861,1026906485068472348),(865,1711436585126035516),(867,54709354136824268836274264),(869,1711436586065240109),(881,968373436425642131),(886,7416311777694326096007),(887,398661728715755823303863435332),(888,126035017979635242799349786),(891,202868016349272),(892,905316444572688532),(893,3547445),(894,1026930674592751688),(897,1013416029299310728),(898,720660063086321799),(900,3350811),(901,3547421),(904,3547423),(905,1121523315909337257),(909,3252519),(910,106389051208817216156344337),(911,14499618272979467206722),(913,1819512527466643500),(914,68916889154720540321357977),(915,14942340130748496445506),(918,25636487227),(919,117658348167263),(923,869298644079460514),(926,563006585048645692),(927,4612154449419322048543),(929,13577366643733887983633),(930,1711436584052023325),(931,309517654655852341340257296413),(932,60479716868155),(936,1035914782559625239),(939,3252551),(941,3318087),(942,1035946125218201747),(943,4095501482570561929220),(946,716158662482231443),(949,1711436585126076507),(955,1026900988382969956),(958,126035128817741066922393660),(968,7261909808262209505806627541467208),(970,954843394345042004),(978,3514721),(981,1035908187637710950),(983,1008886589873487968),(985,1032474637598514425730978979908),(986,37783433323421443348201508),(989,309517050155985987236996186153),(991,3449191),(994,37782510954696409776373792),(999,4612231011163079114812),(1001,1860053722890649650),(1004,4058770141607484588068),(1015,69823878752916079658573959),(1016,14056914439506230026281),(1022,707149264137011284),(1029,711654512695975969),(1031,815238954265788563),(1032,954873080286224471),(1033,87971199090823),(1035,614086268241384489682369183816),(1043,25636356155),(1050,105563317805080),(1053,37782990615084370416558153),(1054,66498779238544706425299091),(1062,54708505568571484302647369),(1068,2535541389237231524984684995149846),(1094,272378244293185377884856254496),(1095,119688268305299409180672066),(1098,4058747622509366460457),(1102,54708505568571483967103049),(1107,8412616104406569263134),(1108,70126110207819738898407560),(1112,1585320401054195729),(1116,37782953658532082238308398),(1120,12986944727638820446288),(1121,1873563972419625033),(1123,7221260807318735326679160785797124),(1126,1720442134777831503),(1130,33249039131139350811099168),(1131,125357748330601),(1136,1121527164670107745),(1137,5903665252851260727429),(1138,102762421305909871135760404),(1139,51081027052388001918935125),(1143,8412670170691841892436),(1169,563016479713959967),(1174,15237506058024617820201),(1175,15975173135897138036753),(1178,210015110357086),(1179,102762421323924269040902169),(1180,99135754568064471178706952),(1182,4612231011162810671135),(1184,2109610786955935926285395390889992),(1199,725163659088871452),(1212,563005484933242911),(1217,13909408048608015351885),(1221,13208422760010325221414),(1225,869299742987010207),(1229,954873080286290009),(1230,123158187999285),(1231,1008923978503233625),(1232,4612077878328575647773),(1234,210015110283326),(1235,210015110283295),(1236,12617996333166656921622),(1237,67705712652168438530211936),(1240,210013029818430),(1242,3416421),(1243,33249445004552116728627268),(1245,3383639),(1247,210015110307871),(1248,3416445),(1249,3121505),(1252,210014909030462),(1253,102763306745121808962527252),(1254,9445602257235269116061),(1255,3383679),(1256,3137917),(1257,4612109403525766094877),(1258,14020088513048594579485),(1259,16980017239),(1260,8301904120816382148741),(1262,37783433363966486458892368),(1264,12147720312),(1265,1157562001754161216),(1266,1013397337601654920),(1267,869298643609600157),(1268,869282149525799048),(1269,13208364209916567396422),(1274,7379382221162167181336),(1275,869283249036984350),(1276,5645379301272462032926),(1278,3137889),(1280,1013402835562471559),(1283,12819210398),(1284,140754200109225),(1287,3416405),(1289,900803496478711895),(1290,29319845722928921512034336),(1291,127008023060630),(1292,210015110414430),(1293,3449173),(1294,123709487833241),(1295,115465033841591145481297942),(1296,940942028867007175288410570820),(1297,240188176162224716727684694036),(1299,999917328266420359),(1302,9150296695277598974025),(1303,3121511),(1304,8486204919017993150497),(1305,689132662241525788),(1308,869296994543542434),(1309,990909029768831124),(1310,122060220211335),(1312,7379386762146062336052),(1313,1724939137671037008),(1316,9150274193224595308596),(1317,139104864895060),(1318,16979525716),(1321,563003285574426697),(1322,262470492037476332793191841836),(1323,5756068777312087449624),(1324,136902620020788),(1327,945888952177100037259702812692),(1328,6936696433977169444957),(1330,1044947826982305928),(1331,562998337772101663),(1332,1116972980930379896),(1335,1026904286045216792),(1337,563006585048891472),(1338,4058752122259763609648),(1339,3514709),(1340,9297843613625530097688),(1342,7822144650911939199040),(1343,7895931627206777421888),(1344,725165861937872960),(1345,761196308224704657),(1348,905323041642455173),(1349,3383655),(1351,210013029646387),(1353,108202919607636519708975187),(1356,1040442026653720711),(1358,1040455223679312073),(1359,1153045214564450385),(1360,869294244422164616),(1362,703187724824897537175839735820),(1363,7822108621017824526366),(1366,136902620119112),(1367,1711436584387518493),(1368,720662262310830213),(1374,720663361822457991),(1375,3449175),(1377,194071923302488),(1378,8412616123098266935360),(1380,125355601207437),(1381,1026926276277772352),(1382,87421443252359),(1383,3449161),(1384,8458230324885248585012813404741700),(1387,37783433260371048564957213),(1390,1589839396126556220),(1391,309521885637926044763861516320),(1392,16040648878),(1398,13208337187768711503919),(1399,1139516821281816738),(1400,14130642861308592717904),(1401,4612122918174683955231),(1402,141304157175905),(1404,208915598770268),(1405,102762273731957281459183645),(1406,14429184023),(1408,1711436586065633372),(1409,8412616123095850721344),(1410,32039854985043497655459884),(1415,77378373754332164943773841),(1420,3121493),(1421,1013420427815624854),(1422,3547447),(1424,954849988931477588),(1427,309521886043754414385807376404),(1430,14020088513050138026021),(1432,869296994543485073),(1435,3481969),(1437,99135643847065983477424198),(1439,77378373745324965554774164),(1440,12886376473),(1441,3481929),(1443,109960827248721),(1444,869299192425062449),(1445,1540284404713824326),(1447,563000536795152415),(1450,58337607564905675761115289),(1451,262472003526792244406432153644),(1452,4501501007125659033647),(1453,554659404659050867546205044872),(1455,138549740404789),(1456,56631359103049),(1457,37782178872765186920652820),(1458,900803494868099159),(1459,210014909030494),(1460,102763306749625409193877524),(1463,4612181471567312191536),(1467,1607853794636169276),(1470,123709756727494),(1471,210013231210558),(1472,12885336089),(1474,15237560097920202039335),(1475,9150301217023463555192),(1476,37783433363963737478234150),(1478,42540407589477549259013689881365323937),(1481,1121524411662123108),(1482,105563317338165),(1484,563006585048530982),(1485,91819959591047),(1486,563006585048629286),(1488,210015110225951),(1490,9150292209824074612856),(1491,136904768757953),(1492,196819494412358),(1496,2535563671855448907461402672087084),(1497,309517654471344368206515503124),(1498,3449189),(1499,2535603289261842429467073706270749),(1500,905311496569036933),(1505,3481957),(1506,87971199107205),(1507,31133086810834933056151560),(1508,14094969864054427680815),(1510,855787295844065437),(1511,936859236700323909),(1514,103366240837765),(1515,103366240018453),(1516,869283245211238424),(1517,126458065182804),(1518,262463237744553761983627837444),(1521,13577299093589848334373),(1522,4612077878328240103453),(1523,13208364209916567396390),(1524,562997787881971743),(1530,16644571177),(1534,9187383869000824160409),(1537,1134986279256465449),(1538,463926293265104934),(1539,869283249036984348),(1541,123155503644725),(1547,37782990615079421003243537),(1548,37782178872765186920849437),(1549,968373436358566035),(1550,4612235516961863745596),(1553,1026918033095172228),(1556,36875816589985437895344160),(1558,210014103674911),(1559,886440029462153668466274271333),(1562,13134644787616005505092),(1563,1035949974515990728),(1565,208915598712892),(1566,14020660528483909926972),(1567,208915598712924),(1568,9150553421901131186296),(1569,127008492937417),(1570,13208337187768912715823),(1574,25636462686),(1576,13208620918393929523301),(1577,12147720276),(1578,1071984270166909129),(1579,126034243351507530727178313),(1581,33249297399070479692054576),(1582,869282149525799060),(1583,210014103388219),(1589,13577299091390355546160),(1590,8560329699926614810760),(1591,1134993975838253151),(1593,37782510945687009619083295),(1594,14942340134597927993410),(1598,9445602263833278390417),(1600,12986944728738600517705),(1602,869294244891959444),(1604,77379074744117759553290256),(1606,70126110207819738898301060),(1609,7674750867053080666247),(1610,58336611337101117405700117),(1612,761196308224721031),(1614,16040730798),(1616,107599010100150317097787465),(1622,36573843403010711197777952),(1626,115465033810065948089704470),(1628,1117009261793714201),(1631,4612172464368661528656),(1635,13134644787616139747396),(1637,2535568626940742380259387772215316),(1640,1693419987324805193),(1642,4501491999926404235344),(1643,102762421346446116274118676),(1644,1603340847884836900),(1651,761196308493181061),(1657,29319845722928921511714845),(1661,1031427680908943508),(1663,905316444102901908),(1670,16040706225),(1675,8560081976655523029127),(1678,8560329692229227577479),(1680,1878068121400131637),(1683,968373436022988947),(1687,37782990583554224618643488),(1688,1697924136976580687),(1690,810733705034899477),(1692,1044962121572753543),(1694,106389051217824415410806801),(1695,5866753748655930482824),(1698,990909029500002437),(1699,107598235323386772274618404),(1700,8117526773515532419205),(1701,13134644787616005259300),(1705,140754200338601),(1707,210015110357054),(1709,210013633912863),(1710,12986944728738331598865),(1712,210021687181415),(1714,1720443784045273175),(1715,8264848494286016135264),(1716,1720443784515035223),(1718,87971199082632),(1720,1013398437381013534),(1721,1013398437112578076),(1730,1376377),(1731,968361891083747475),(1732,196825936879717),(1733,8301994206003068993669),(1736,720663361822556307),(1739,1843368),(1741,959354691829022867)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693879 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183c027c6a312cd 0x270461f804e80af 0x219c2a3803b0ffe 0x15c083895501fe) (w 0xec34f80c08077 0x6e41be8c288077 0x15e39b800c809f 0x32048c6a30019)) (q (w 0xc4c42840ab86b6 0x4205ac69d0182 0x1bc2033c0e700ce 0x2f635b82db06ee) (w 0x261205fc53b12c5 0xc1442340c38626 0x1b3c23683ce81b7 0xe044f340e7934a))) (q (q (w 0x26c414f8b048267 0x59628086a8826f 0xc1c0b4c6a50019 0x5d607b801682df) (w 0x242a0c3c12f00f1 0x2b7a0c4c50d02de 0x283c1a38afb0d0e 0x68e29c85b10f3e)) (q (w 0xac41cd823704ad 0x18cc34b822702a6 0x70e03a8abc834b 0x70c0e5c127002d) (w 0x25c4029896283f7 0x81629c84c883ff 0x8e210ec6af1839 0x15dc1bc42278556)))) (q (q (q (w 0xa840208bdc846f 0x3bc6148345066e 0x118c69782e501c2 0x15dc11b8a150d5e) (w 0x5a11bc5390966 0x8e62c6814b00ea 0x5a13bc5571475 0xa0e54486e301ca)) (q (w 0x33fa145c813002d 0xf0a146c0f50252 0xeb4432429f8c62 0x15f414842a190ce) (w 0x1f943d287db139e 0x1aa43ee89c115f2 0x2952148c5390a12 0x2d40ff42a38236))) (q (q (w 0xaae0608850816b 0xb4629c854110c9 0x25f216bc305107d 0x34c48842e58126) (w 0xbe648a8909121a 0xdba127cb19049d 0x14e417dc64b0c22 0xc6e5218d688633)) (q (w 0x151c49b850f049d 0x31cc155424f8c96 0xac2192c33106b6 0x1a5c193c62707e2) (w 0x26a4020875e8653 0x13cc2bb8b4b1ad2 0xcae34c800c8083 0x2882196c0551151))))) (q (q (q (q (w 0xcde32589b51382 0x436006810d1909 0x5020e5c1cb0299 0x211a0a0c52d0d62) (w 0xdbe325835b8d2a 0x12ec26380210081 0x1fcc4dd89cf1436 0x73c35e80218fda)) (q (w 0x210427984b30a72 0x10635785770d2e 0x10452986971081 0xc04195404186de) (w 0xdde180800c86df 0x2382151c6cb0545 0x1254308831b0cbe 0x22c0d2431b8c96))) (q (q (w 0xc6c4a186ad034b 0x255c34989630b8e 0x2564314890b174e 0x21041b789550d2a) (w 0x1e543fe8d868637 0xde63148ce71a72 0xde418dc6990635 0xdbc485884103ce)) (q (w 0x125430889dc86f3 0x197c357864b1286 0x1a5447089590652 0x255c1bc82d10636) (w 0x242c3498ba712c6 0xc6e34b836f0c52 0x1a4c0ff80411085 0x82020c31b097a)))) (q (q (q (w 0x13cc0e784b30a72 0x35a2010ca530aee 0x19e433888c113fa 0x8422c86bd016e) (w 0xc6c29c84f30d5e 0x1ab434a81a48653 0x69631489450d32 0x192c61f86110abd)) (q (w 0x1a544b38319077a 0x7fc29c81a50a0e 0x7fc19484bd0d26 0x10418d84bd0d26) (w 0x6965d389648083 0x1bec3e985cb05d9 0xd1c32087850ef6 0x12cc69a882d014a))) (q (q (w 0x5b41fc800d09ea 0xb8c006882f05b2 0x20fc34a869917d2 0xc6c42280610dba) (w 0x2963578629001e 0x34e4bb84f501a5 0x1f4c17685cd1765 0x1b043fc87ed0df6)) (q (w 0x5b62a380ed068e 0x5b44348c0700a9 0x1a6400682b105b2 0x192c06989470116) (w 0xc6c25984bd05c6 0x18a40528ba70d5e 0x12f434981ff0d2a 0x18a402081a50636)))))) (q (q (q (q (q (w 0x151c02886408083 0x6b2028c6110c96 0x29602086b90dc2 0x18a404580550561) (w 0x13d417c40d38d2a 0x21746b980d31212 0xb64357864b02da 0x1a6434a800d1222)) (q (w 0xdbc48688390966 0x10418d84bd014a 0x34e34982e4814b 0x2bd435640a5814a) (w 0x29402086930c52 0x29618089088083 0x2b8468685ed0a09 0xc9c009883e82db))) (q (q (w 0xc6c25e8695108e 0x1c4c422869310a2 0x4e020836f1072 0x23840b6c16d055d) (w 0x18a41d986950d32 0x130417541a58082 0x18443258337054a 0xbfc57e89a6835b)) (q (w 0xac61be87390ffe 0x26d44e08b2d1a95 0x17c430882290562 0x192c35789091606) (w 0x287443e832702da 0xc6c25e8911121e 0xb641d9836f0d2a 0xb943148699001a)))) (q (q (q (w 0x1040098693034a 0x339c1fe814c82db 0x1d1c4348c071ace 0x192c4a383bd0c22) (w 0x5b438982e3064e 0x3469c81a505ca 0x4c34c86950d26 0x18a418d84bd0082)) (q (w 0x1a641a8800c8027 0x5b609780168083 0x99a009c0130081 0x13b2020c64b077a) (w 0x2f1400b41a582da 0x69409484ec84cf 0x11741318762834b 0xbae09685968563))) (q (q (w 0xd643718bd50515 0xbe60f38aa101fe 0x13a18cc12d1789 0x8461f404f8afa) (w 0x18e40e5431b8a72 0x1df20e5c1d9159a 0xc9e29c8ad10662 0x38e2a380e3164d)) (q (w 0x2a194c4ff08c5 0xbea005c0150022 0x463258c3f0abe 0x1d8c24385450815) (w 0xcc45eb42fb8f92 0x26d402082a51a96 0x30fa020c611077a 0x55e3578157062a))))) (q (q (q (q (w 0x42127c611049d 0x14e4008c3bd0c22 0x1af430586ce854b 0x1abc0c587f7100a) (w 0x1dec4e78a770e5a 0xcde182832a862b 0x129400540138026 0xdee3338b0486f3)) (q (w 0x88a1c1c2d318f9 0x2d640ab40238046 0x1abc33085fd0cc6 0x242436e8d5282af) (w 0x101448442238602 0x18bc11186ad0dba 0x24740ab82239292 0x1efc3ff89c1129a))) (q (q (w 0x252c3578b671002 0x8a0abc5710026 0x17442a385350a8a 0x170c61f8ba9047a) (w 0x24744a486fd0bfa 0x19dc2208695129a 0x55c4a2858b0b1e 0x26d44e087bf166e)) (q (w 0x2d9c3ff88011006 0x4c4a588630d5e 0x274461d40238ae2 0x1a5c4854157926a) (w 0x1ffc4e086c10a8e 0x244c42e8935068e 0x184009800d06ee 0x15c434c80930d5e)))) (q (q (q (w 0x8b2011c0930046 0x8f408d85450422 0x2ea466c8b5919aa 0x26d4330818b0c96) (w 0x200c59b88010f7e 0x1ffc4e086af0d96 0x16cc213422d926a 0xf340458a8100aa)) (q (w 0x184319859f1072 0x8b21bbc023060a 0x15c41bb822d8bfa 0x245400989130126) (w 0xdde1b7832b00c2 0x7bc1298d531291 0x8c18589090dba 0x24c1bb80131296))) (q (q (w 0x1b7412983cc871f 0x29640f483011212 0xddc4a5838f107e 0x1a4c00980930046) (w 0xdde18288428047 0x252c4a684f911cd 0xdb21c7c9430026 0x336433e875b04e6)) (q (w 0x2ed459b87911aae 0x1fcc3fa8465139e 0x170c61f89dd0fda 0x17f432586610716) (w 0x1d5c44742738d5e 0x150c08784670f22 0xb0433085fd04e6 0x1b5c48480930716))))))) (q (q (q (q (q (q (w 0x253448e859f0dba 0x43e009894b0b86 0x2e32139c31714b1 0x94c216843708e6) (w 0x1a4c04984e9186e 0x252c01182731212 0xe3c08789450026 0x7d448442739286)) (q (w 0xf6423982c10b7e 0x251408784e9186e 0x1a4c04980131296 0x151c4af85bc821f) (w 0x33544ee85850a52 0xc5e35786610b3e 0x7d40f481dd0675 0xc5e54f83168677))) (q (q (w 0xb0419e84d902ad 0xc5c36e80b71212 0x17f437e810f0676 0x20fc52c86930126) (w 0x253401185c704e6 0x88c4a180131296 0x7d412940238d2e 0x66443e410f8dba)) (q (w 0x5fe0d981dd02fe 0xa7c4888d891151 0x5fc37c8d6d0226 0x2a2c4e789351aae) (w 0x1b043fc87ed0e16 0x21742a380ed068e 0x1a4c04580131226 0x278c030890b0d5e)))) (q (q (q (w 0xb7c2cf86330d5a 0x1be434a88a88227 0x22c08981e900aa 0x1a5c19580230c66) (w 0x8c030836f1072 0x5fe1db84cc8227 0x18408986991681 0x124429040238046)) (q (w 0x17f458089dd0fda 0x1abc2e186610c96 0x1a4c011807a80c3 0x168c0f682cc80f7) (w 0x24d446680610a7a 0x192c35785fd0b86 0x151462282a280c3 0x1dac5d484150cfa))) (q (q (w 0x200c4e087bf166e 0x3403087ff1002 0x255c4ae89210d32 0x4c4ad85fd0046) (w 0x73a0ccc64b0d5e 0x14e428584b3027a 0x154646413d8d5e 0x21ac20681b307de)) (q (w 0x22242be82ad1a5e 0x18cc34c820b001a 0x282436c89870116 0x37409841ed8026) (w 0x259c2598577039e 0x261c29c808b03da 0x25fc3308a090db2 0xcb437c41318026))))) (q (q (q (q (w 0x2704557886b03ce 0x22242be89350ffe 0x259c34c820b001a 0x25fc045813109e6) (w 0x18cc0098847130e 0x222a098ca090db2 0x10341048cd90342 0x2ed4009808b0416)) (q (w 0x1abc32586bd0fe6 0x198403041a18c66 0x62c424884b00c3 0x25ac030896883db) (w 0x62c00981ed0342 0x192c35e87ed139e 0x19d405b41a18d5e 0x13cc6b488c1189a))) (q (q (w 0x273c3d281a10aee 0x14e435e87ed0fee 0xfba0d0c6af0c96 0x8a402c82570736) (w 0x224c206837d180a 0xaac045820b18de 0x6844c781ff10a2 0x1a5431980130262)) (q (w 0xcdc03d8a090db2 0x10a41db823c80b3 0x33543ff8483136a 0x192c35785fd126a) (w 0xadc1148b988263 0x22c3198bfd04aa 0x2a2c62882568343 0x33643ec87b1056e)))) (q (q (q (w 0x192c04581a10412 0x25cc42286610bfa 0x18cc009897513c6 0x6642bb81308343) (w 0x25644b188410116 0x68402c895b17b6 0x1ec50486d9066e 0x18cc01180130d2a)) (q (w 0x13cc29c84c680b3 0x1a5431b407b8966 0x14a098c0130d5a 0x2f3a0ccc1171396) (w 0xa2411041a187b2 0x8861ac800c83db 0x2f32111caf11269 0x73a11ec35906fe))) (q (q (w 0x17f4663425581ba 0xa264e88c3e84e7 0x19841f0406180c2 0xa8e0968c5c853f) (w 0x1742156c3ed05d5 0x32160c64f17c6 0x274455740ff81fe 0xa6434042cd926a)) (q (w 0x1a7c4eb42998cd2 0xbae34f800c85bf 0xd1c0b44317860e 0x85e10b800c865b) (w 0x3219dc34d0019 0x41c006433d86ae 0xbc6178800c820f 0x32084c1090019)))))) (q (q (q (q (q (w 0x40c00640f581ea 0x86e10d800c8207 0x321a6c9e10019 0xd4c00643579542) (w 0xd665ea800c86a7 0x321aac3550019 0x306c006436d961e 0xe2e568800c86ff)) (q (w 0x321c7cc530019 0xad4006439b9912 0xe8e544800c856b 0x321d8ccfb0019) (w 0x349c00643b3967e 0xf0e22b800c876b 0x321e3c6550019 0x227400643c98dc6))) (q (q (w 0xf3e426800c879b 0x321e9c7250019 0x205c00643d78d8e 0xf86407800c87b7) (w 0x321b3c3670019 0xd7c00643e988e2 0x97e12f800c86bf 0x3207cc0f90019)) (q (w 0x30400643ed87ee 0x996132800c8183 0x32141c2830019 0xaac006403b8076) (w 0x2d605a800c8557 0x32146c28d0019 0xbe40064325864a 0x72e0e5800c85f3)))) (q (q (q (w 0x32193c3270019 0x8f400640418082 0x2584009895a801b 0x25bc5168950847b) (w 0xfde37c8d9687df 0x144442181f50076 0xfe618380f112aa 0xffe0fa83131085)) (q (w 0x8843e785470541 0x1044b383b10662 0x251430c85eb0fba 0xc1c421803b0df2) (w 0xfe44aa8d970626 0xee1ff831703fe 0xfe611e811712d1 0x25821bcc49f06f1))) (q (q (w 0x1b044c285470d42 0x2aba1ffc6af1876 0xde2202c5410482 0x2ea2203cd4916fa) (w 0x26341ec83ff145e 0x5bc4c643ff87e2 0x2c54e840b8d2e 0x11c00b440d83c2)) (q (w 0xfc420380d50846 0xf2c13b840b142e 0x13ba023c40d094a 0x266206ac3f31926) (w 0xc1c4c88985045a 0x3dc031842e845b 0x14ca203c13b1a8a 0x101c0b4869702de))))) (q (q (q (q (w 0x9dc25283cb01aa 0xd1c1ff40d5808e 0xc1c4c2899910e2 0x1a84274869d0d2e) (w 0x9ca0b7c1690ae2 0xc344884277871a 0xf2e1898834871b 0x5a434e86970459)) (q (w 0x11c350840302de 0x3ec0338016808f 0x11e06a80470216 0x5a426983d10d21) (w 0x11e06a804700ce 0x162c27680d90a4d 0x3540f08047002a 0x152c0f0800a802b))) (q (q (w 0x68200ac0150aae 0x236c4f582730116 0x1fc42418a8b176a 0x30fc4ee87ed0fe6) (w 0x1abc2fe85db17b6 0xc4c42040478c96 0xcac18b896080cf 0x7ec1e1814c81ab)) (q (w 0x258206cc3a30386 0x76c06c40fb8d26 0x42e18b80fa81b3 0xa0c53e82d100c1) (w 0xe24201892112ba 0x2564045835709aa 0x14e08b805282df 0x45e4888b031869)))) (q (q (q (w 0xa9a0d0c3131231 0xd1c4ea41e189ea 0x15f41be8c04845b 0xc5e1508870854f) (w 0x21c21e8c4b31831 0x4bc0a543d387a6 0xec4cf414b80ea 0x14e401d896487ff)) (q (w 0x317c0c9403b897a 0x121c24789cf1392 0x26dc3d882b9057a 0x170c1de8293028a) (w 0x25c20a2c6610c02 0xdbc4b741938d26 0x1a4c12989708573 0x1b74009896912ce))) (q (q (w 0x167c15c890d14fe 0xae64b7869512de 0x25ba15ec5390639 0xaf4030431d8d2e) (w 0x25ac18e89550a72 0x25940098969124a 0x1a544b3896f0572 0x27f461642b992de)) (q (w 0x64a18ec5a7057b 0x255215cc96f0572 0x3fc0a9440782d2 0x9a60e282688817) (w 0x20a44cc82c30f75 0x10364c8896f131a 0x3472208c4530cb9 0x273c50f44138c46)))))))) (q (q (q (q (q (q (q (w 0xc140b444159376 0x273c2bb8cb4882f 0x209c391441b9376 0x4240ca441d8006) (w 0xa5c4c54097812e 0x273c54586610532 0x4263f18b370fb6 0x9aa0cac9a100a5)) (q (w 0x358415d426b95da 0xbda14bc6610d0e 0xaee29d81c7092a 0xbde1838693109d) (w 0xc1c17b80a302ed 0x14341744177860a 0xc844a142e98d4e 0x5dc17542e985d2))) (q (q (w 0xbde04888ee82ef 0xbc2190c31312c1 0xc344b744218436 0x76401a4423921a) (w 0x8061008ba8806b 0x30fa216ca5300a5 0x1ffc41689c10a8e 0x10be1298d5703de)) (q (w 0x10de4238615107d 0x21ca149c6010525 0x68a05fc2d1017e 0x9a440f443b838a) (w 0x110e52186ce887f 0x103a1bbc2b906ed 0x5a41ff40438086 0xae21ffc2b9121a)))) (q (q (q (w 0x111e04889670c1e 0x1f7401d89c1187d 0xe241ff84470d52 0x101c04889670572) (w 0xec17589708077 0xffe188897a8077 0x101e1958d8512f5 0x8a41198b9d12e9)) (q (w 0xe54060840704a2 0xbc419880ab00ae 0x40c0a98009006e 0x8bc2e4400992e6) (w 0x17540aa81590b0e 0x273c4ba8181134e 0x1fb41f8870b1516 0x99436089470ff2))) (q (q (w 0x5ec4bd84e907b2 0xcac2a386af0882 0xcf404780c10142 0xbc401c83310156) (w 0x221c4bb80190316 0x7c40d983570546 0xde0818153180e 0x4c4ba86610485)) (q (w 0x25cc3578d8512f6 0xffa01cc59306fa 0x164c01c80c10d26 0xa8c44380370436) (w 0x244ab89730206 0xde12c85928013 0x1f3a004c0910011 0x25ea01cc50d0c3e))))) (q (q (q (q (w 0x151c01c80a18656 0x8844a380c110d2 0x2042c983310156 0x1c004854d06b2) (w 0x260b4803b12ae 0x40c00489d91b2d 0x7d41e480168013 0x55611082f08073)) (q (w 0x2401c83c90f5d 0x76c23c41598076 0x1ebc1fe83b502b2 0x2601d80090072) (w 0x208c2c98571182d 0x251c0378073147a 0xe609780e502a2 0xd242c3858114a9))) (q (q (w 0x6444c181090672 0x143466884990f9e 0x198430286af0a8e 0x30fc048897280df) (w 0x15c449a87ff1382 0x1bc4a383f309d6 0x27dc4bb812f0316 0x301c2a381f11046)) (q (w 0x25d2037c32b12f6 0x255c097806f00f2 0x1e617580c080df 0x5a401d800900de) (w 0x5240398d8480df 0x9944b9410992f6 0x251c17580910182 0x42407f886912f6)))) (q (q (q (w 0x4bc4ab832b01ca 0xec0b4800900de 0x1bc0fa843480df 0x2601d8009025e) (w 0x552031c063117d 0x76c124406f81fe 0x55614888808213 0x566284816f12b5)) (q (w 0x13ac2708571195a 0x5a423780910566 0x6cc0818143001e 0x15f41cf4143851a) (w 0x15b4406416f864a 0x5bc453888110a6 0x5544a1416f8d5e 0x79c1d983c682ab))) (q (q (w 0x1b7c05f80ff0442 0xbac0bdc5290b3e 0x33fa0c0c6a702d2 0x31aa0b6c42102da) (w 0xa44444419197b6 0x13420c8c191079a 0x202c0378245049a 0xb2416981810ade)) (q (w 0x1b7c51c833b031e 0x3c353859f05d6 0x8bc37b8190845f 0x2d1c0c788d702aa) (w 0x28e4169833b0122 0x1b7c0c0800f056e 0x266c17580c10d4e 0x5ba0aac59f02d2)))))) (q (q (q (q (q (w 0xe9c0d981e703e2 0x235c3e78331031e 0x5a44cd800f0276 0x1b7c0c081550122) (w 0xbac06086a70b3e 0x13840ac87ce82ab 0xcc419e833b004e 0xa0c048814302da)) (q (w 0xbac0608155051a 0xec6c281690302 0x270c06740278012 0x21c4414857d187e) (w 0x22444c280c102f6 0x24417582f903e2 0xcac141808b0416 0x1844a5414382d2))) (q (q (w 0x25444a689490026 0x2614283801082ab 0x62c0aa832b12c2 0x24013814302d2) (w 0x1cc00b41438076 0x2440a14159978a 0xbe405f414380f2 0x5a401d814305d6)) (q (w 0x2444c241438012 0x29a20b7c02702db 0x22420bdc0e50792 0x273c0c0c2a3137e) (w 0x21c42a086c10fda 0x1abc08183310442 0xc9c3ff89be831f 0x64630b8507077a)))) (q (q (q (w 0x124c1be83490151 0x1e942d688290d82 0x21c408a87111382 0x1ffc40281b303e2) (w 0xe8c1ab814f100e 0x15f40c889510302 0x258408485391122 0x1abc0c7816906b2)) (q (w 0x2644004803b0316 0x164c03c8103004e 0x254423784ee8153 0x29a409788cb0213) (w 0xef424b8a228303 0x7140c0818f8a0e 0x21c406e80f50a76 0x2584004806f05e2))) (q (q (w 0x1be013803b02d2 0x714097818f0211 0x3d44388a690a76 0x232c00480dd01fe) (w 0x20a401d816912c2 0x50c0b780270152 0x4a40978a688213 0x8bc084814e845f)) (q (w 0x50c01380a90076 0x14ec1e9410982de 0xef415842438a52 0x13b2122c6170a0e) (w 0x61209ac2a3026a 0x29a41da813503b6 0x25440bd807503ce 0x8941308109048a))))) (q (q (q (q (w 0x8bc2c9806f0412 0x2a40b489610486 0x50c0b785c70076 0x1be01388290012) (w 0x185c28383bd08b9 0x22440ed817b12a2 0x1fcc4e78acf137e 0x30435786c10fda)) (q (w 0x20a403783310156 0x5a44b082430b26 0x5bc2e3803b0152 0x1be00480270286) (w 0x6bc52a8571104d 0x2bc11f8bb71942 0x1a2c25a8bb51326 0x1fcc44887630ffe))) (q (q (w 0x1b040c8877d087a 0x30443882950d5e 0x2ac110833d00ae 0x232c4c8818b0662) (w 0xef4283861703e2 0x167c36f82b480af 0x9c004806f1196 0x15f4640410985d6)) (q (w 0xe2c3cf81091122 0x185c28383bd00ae 0x1bc0f8817b12a2 0x5a44b0822f0486) (w 0xec0b785c70152 0x50c2c980270012 0x7c438240098656 0xee0b48960804f)))) (q (q (q (w 0xa2a02bc12b0dd9 0x1be0ed8d9103b6 0x76c037835902a5 0x256405f83d680df) (w 0xf5c44440a992ae 0xeac35d80bf19e6 0x267c05484b30136 0x13cc67940a989aa)) (q (w 0x25ec43888910a72 0x1cfa084c4b300a6 0x42401d412b8456 0x2a201dc0090656) (w 0x1e435c803b02d2 0xec46c240798012 0x27a01dc03b00f2 0xbc564845b0706))) (q (q (w 0xecc13083c7031a 0x79c178809105de 0xbc19586de805f 0x220a017c2eb0076) (w 0xee1d682f7127a 0xec03cc3ef12c1 0xe7201dc00909aa 0x2446118225140e)) (q (w 0x7d417881530052 0x204403c4029805e 0x135419581690076 0x1be417580c10012) (w 0x1bc01781f50052 0x15c1d180168053 0x21c42a0804e805f 0x30a201dc6af1122))))))) (q (q (q (q (q (q (w 0x13e357872f017e 0x248c02bc16912ad 0x1be004888712f6 0xfba03cc1f507ed) (w 0x24f204fc4d5075a 0x220c28080a98c32 0x4d604f894312c2 0x17ac106809112b1)) (q (w 0x25844ae85010287 0x244173416f9286 0x26441ed804902f7 0xc5c09a816f075a) (w 0x13540c586dd02d2 0x2ac06082210012 0x5be6cb80790052 0xcf404f88cb0495))) (q (q (w 0x61600483ad0676 0x30400481690269 0x5a4553418d8156 0x5341f6818d032e) (w 0x5bc195818503ea 0x1e601480791b2e 0x1abc2bb8add019d 0x5be432881f05a2)) (q (w 0x884198800902d2 0x61602b80ab0182 0x2840c6c61b0135 0x264c1d28a390b26) (w 0x151c5a7888717b2 0xcc4004813b10d2 0x3c19d833d0442 0x2ac0608079030a)))) (q (q (q (w 0x8436040a18052 0x28429c80218d5e 0x3041988009030a 0x28601480790156) (w 0x135429c872f0709 0x21a45f28886830b 0x1a5c0374185830a 0x2ab41e0406f92ae)) (q (w 0x21e27d8153010e 0x13a095c6090255 0x5a4432839b0372 0xdac0c2806f010e) (w 0x2e40f882b506da 0x2426a800f0142 0x2ac06082210662 0x2a0a027c0790052))) (q (q (w 0x1a844c2406f83e2 0xcc40c28056810f 0xdf405580c10442 0x1e40148009110e) (w 0x1e434b86de8143 0x2e601480ab009e 0x8f45b0841f1285 0x2e4168802102de)) (q (w 0x2ac06082210662 0x284014804f0732 0x1bc40540218012 0x534168811510b2) (w 0x13f4188859302d2 0x1354050872f0042 0x30411083310012 0xa402783990156))))) (q (q (q (q (w 0x2d1c103816e8043 0x72c0a68127005e 0x8f441d8942805f 0xcc4017406f97b6) (w 0x242bb86af0732 0x88405580c1009e 0xbe014802102d2 0x13ec27980d91285)) (q (w 0x840048169005e 0x28610d8258805f 0x2e604d89910091 0x53406cc3a303f5) (w 0x164c49687ec82df 0x15c2a380490d82 0x1abc4a3860707be 0x4c4ba816f0cc2))) (q (q (w 0x2ac06083310012 0x25dc010804f0732 0xa4110802f10d2 0x1534050404980f2) (w 0x17ec1cb80071b0a 0x6744d58c5c800f 0x255c04d80071b0a 0xbc024897b02d2)) (q (w 0x2403c804f0042 0x9fc52040078052 0x2a9c54982f51636 0x273c5d08b671aae) (w 0x41c1d681031516 0x8633086050d5e 0x2a9c580817d02f1 0x24458d8c3d12b2)))) (q (q (q (w 0x1fb43ed81651482 0x7d408186050042 0x1abc07f84d50542 0x241d681770182) (w 0x5b2010c007020e 0x3042a3889112f2 0x2426a831706ca 0x1c52480ff020e)) (q (w 0xf7c20640298042 0x70c566859312a2 0x176c26a818b1402 0x3d400b81f50052) (w 0x41c01083650206 0xcac00484d5000e 0xa627981ce8043 0x70a017c8871106))) (q (q (w 0x4ac017404983b6 0x304024810701ba 0x5c01080090d26 0xbe003810301ea) (w 0x2922027c09b0211 0x3fc02780798622 0x1e4003404f832e 0x26c014897a80f3)) (q (w 0xbc03c802980a6 0x2400380dd0c12 0x2e2017c5930042 0x41c004838900b2) (w 0x261203cc403000e 0x120403c85fd00b2 0x1c08380090712 0xbe01780910806)))))) (q (q (q (q (q (w 0x844ab80bf008d 0x304048895901fe 0x1c083802f01aa 0xbc5b08a40805f) (w 0x84003810712ae 0x1e7c13440478012 0x273c14e80e680f3 0x15fc3288b571516)) (q (w 0x2c9c1a483390ef6 0x6641ef81e10c0e 0x21a44a3854716c6 0x12cc35781cf12ee) (w 0x3740c581b100a6 0xbc010800701fe 0x2092010c009008e 0x2da41698a0f00f2))) (q (q (w 0x21ac4b98d170a76 0x3fc06e8091046a 0x13dc1d684b3000e 0x240c6859300a6) (w 0xbc048897e805f 0x3d408180170c1e 0xbe2fd8021000e 0x22a2023c0730b25)) (q (w 0x41c03a83f50122 0x3d40818a690bf6 0x84017898d000e 0x1cc0bd895080e7) (w 0x27418a402f805e 0xdcc59380d10afe 0x13d42a384b30e8a 0x1fdc3bd89cf1376)))) (q (q (q (w 0x14c357819914ee 0x37403cc18b00e7 0x254400380ff10e2 0x276004802f0136) (w 0x1ffc2098a0f02fd 0x22444bc8ba1130a 0x1d401481f50386 0x21c44c68547013a)) (q (w 0x12cc017809b14d2 0x40c06e800900a6 0x8400380f501fe 0xf0c04887ee8053) (w 0x84003810712b6 0x1b7c1cd402f9b2e 0x13c3f287a504d2 0x267c519861b0d52))) (q (q (w 0x8f435c800909aa 0x41c4ab82d10042 0x13e00380ff0052 0x25641698ac3087d) (w 0x13c2c980911532 0xf0c51980ff05a2 0x8f426a899f12b6 0x2401489570042)) (q (w 0x302027c007020e 0xa4017804f0216 0x302017c007020e 0x290407882df0286) (w 0x28cc26a818b005e 0x84004823d12ba 0xa600381070052 0x25fc4ba862d174d))))) (q (q (q (q (w 0x222c3a889790aba 0x3d43d580dd0092 0xfe406085470206 0x21b4353800909aa) (w 0xa4009895b01fe 0xbe0108007020e 0x37401780791295 0x4c436810712b6)) (q (w 0x8400380ff0052 0x1ac5e340078012 0x21b4129886a8013 0x1d540a3807a8043) (w 0x12440008a0f1382 0x2d9c11183e50ffe 0x14e42598b610c76 0x73c07785770d5e))) (q (q (w 0x6003818b09e6 0x74c0a68bb903f5 0x6cc4a5888b01ba 0x8dc5298a67039e) (w 0x1c0c580011312 0x2222000c4f30026 0x82014c10f14ce 0x18c014832f15ae)) (q (w 0x1abc003813b0026 0x18bc36e800107f6 0xcbc4364029974e 0x2e4c53380511116) (w 0x1c5d386dd0052 0x12cc09d801300c6 0x25d430380b68053 0x401489770026)))) (q (q (q (w 0x8c02c89468053 0x425e83890052 0x6c2000c00706a2 0x13d41a8802300b2) (w 0x12f400383890002 0x251c29c81548003 0x8c25e86a700b2 0x62c1c483510d2a)) (q (w 0x8b2011c001000e 0x15f420240298d5e 0x2f140138016805f 0x13e0f880130eba) (w 0x1a028c351000d 0x141c15240638606 0x1d740ac406b8046 0x4c0ed812d0416))) (q (q (w 0x4c094875c80eb 0x1ee0978c9880f3 0x4c445810f110d 0x840e98cca813b) (w 0x43c03d801719ce 0x4c00381f50dba 0x415c840300f2 0x164c1de85c70d4e)) (q (w 0x8c308864b00c6 0x8413b89748043 0x4c035809d06fa 0x18c2c98075077a) (w 0x415c80230806 0x28f404640218d4e 0x18e0ed820b178a 0x222c40682c30011))))))))) (q (q (q (q (q (q (q (q (w 0x4c27583d900c6 0x2222004c5930806 0x144031c69500ea 0x100c35380010572) (w 0x125457980230042 0x14601185070a72 0x1ae009869512fd 0x1ddc67389d310d5)) (q (w 0xb8c1be863700f6 0x1e400980070d2a 0x8402880230806 0x23635380010572) (w 0x27040468029180d 0x1ac00389350ffe 0x5a046c02100a2 0x1ec435809d99ce))) (q (q (w 0xc0c01485930d2a 0xdf46ab87ff1382 0x8c2018079000e 0x415c802100d6) (w 0xa6404a40a18d4e 0x1fd438589cf166e 0xa424c87f90fda 0x25dc41183470a8e)) (q (w 0x7d40f88c07192a 0x62c04685870142 0x8c30386af000e 0x236010805100d6) (w 0xe44438319002d 0x27dc03181310dba 0x1ac3038661011a 0x100c03c802100a2)))) (q (q (q (w 0x1a9c00082b90046 0x1a041ee87c68003 0x164c0048c030ae2 0x141c24a8075009e) (w 0x263c33082e50806 0x1a4c449812d0026 0x1a9c00080530572 0x254c02c8b5e8013)) (q (w 0x181c0044021897a 0x263c00383890042 0x2600080130d26 0x164c439807b0139) (w 0x1e414f83030372 0x1c2018507092a 0xb940048013131e 0x1a9c02982b90d26))) (q (q (w 0xdf444a40218002 0x1a5402c89870b26 0x242be802112a6 0x198417284bd0712) (w 0x40098693131e 0x20ac15e80ce8013 0x21cc05f889318de 0x240f381db03e2)) (q (w 0x4c4c784bd0cc2 0x6000869305ca 0x1a4c000869712c5 0x8653e82528013) (w 0x1a544ac80090712 0x2d8400086a7047a 0xc0c2c98a091286 0x4353823d000e))))) (q (q (q (q (w 0x1abc2be8cd48047 0x220c4a185fd092a 0x282401182b900ea 0x2432583030b26) (w 0x8f434a8959000e 0xe2401080010d4e 0x8f434a89590012 0x2c82010c6a70002)) (q (w 0x125415c8cd500ea 0x17f4009894300de 0x1c32583030b26 0x1a9c11e869512b2) (w 0x8435786dd12ae 0x162000c0090002 0xc0c2c980010806 0x365a000c0070712))) (q (q (w 0x1a5c00040098226 0xd1c2a086c28003 0x8e18380068043 0x25ec4cc854102cd) (w 0x21c40c088911052 0x2ec000869d0046 0x6cc01380d70416 0x9e097815103ea)) (q (w 0x46c365826b1aad 0x1f1c4e08a8b139e 0x19ec29e852d0f92 0x1abc32585c3197e) (w 0xe63038661092a 0x2102027c01312d1 0x6fc4294051875a 0xeb440f4059838e)))) (q (q (q (w 0x238a031c8211052 0x299c029406b83ca 0x1d65f4805280df 0xfa203dc31b00a5) (w 0x19b45ac408d800e 0x2861d78136813b 0x164a05bc2cf0b25 0xb242c940b9842e)) (q (w 0x3061698592817f 0x164a068c62f0b25 0x18942c940d58c66 0x39e318859281af) (w 0x164a078c62b0b25 0x2142c941078596 0x2260448592810b 0x164a045c08b0b25))) (q (q (w 0x1dc2c9407f80fe 0x42610d859280ef 0x164a085c2330b25 0x8642c9410f846a) (w 0x46e10f85928227 0x164a041c0830b25 0x95c2c9412b84a2 0x4de04584248263)) (q (w 0x4c42480011225 0x32c02280c68287 0x25840378890808b 0x1b74189806f92de) (w 0x31e36e835d082e 0xc2043cc3b010d 0xcc419688710ab6 0x1b7436d8999010e)))))) (q (q (q (q (q (w 0x2e843ff89c103ea 0x213c4cc8891026a 0x31c36e86db12de 0x20fc50980a88063) (w 0x2d40038843105e 0xc406386db060e 0x2a603f8d8a8063 0x9a05ac047002d)) (q (w 0x6244844027808e 0xfd408785f2818f 0x144419b897a826b 0x1f4a02bc30500ae) (w 0x51e54589cf052e 0x55a0aac04713f1 0x22c4fc4159868e 0x16002802682cb))) (q (q (w 0x2114000802312f5 0xc34011c90f00ae 0x8e1808022804f 0x15e081810905e1) (w 0x9c4bd80230655 0x9e37086ac8047 0x243a0b3c07f02a5 0x5a0b6c00106de)) (q (w 0x6bc0af81610166 0x1c48740b38356 0x5b44bd830d060e 0x57c185884482bf) (w 0x195c10785d082c3 0x5b61a2865716ee 0x5be023807f002d 0x32404c80ad0015)))) (q (q (q (w 0x79c5584045808a 0x2b6162834e8133 0x812064c1e90815 0x14e450789c106c6) (w 0x5ee04580c882f3 0x3660ee80d913c9 0xda0bec0c103d5 0x2022044c0c10112)) (q (w 0x10620bfca570722 0x6060f783a5017e 0x6b20c2c15f1089 0x49c0b74189877a) (w 0x1c423412782a6 0x46c01b418d9222 0x5a08dc08301ce 0x2ec0a98191820a))) (q (q (w 0x2ee0d9880b010a 0x16442e81b910f9 0x6660e8831e80b3 0x6764248607107d) (w 0x1ae140806b002d 0x52e0a5858d002d 0x2ee40728d6d002d 0x14e448d40e58116)) (q (w 0x110a0d5c90b121e 0xe442341ad8cc2 0x6be53c88408073 0x1a4c34b8c0b060a) (w 0x70e06a86ac8363 0x26920d8c1b10a65 0x273c3658a1906f6 0x1abc3cf879d1382))))) (q (q (q (q (w 0x74e33484a88397 0x13a42dc8473186d 0x56443241e18026 0x6220acc23d12b2) (w 0x24d43ff88630a1e 0x151c416886d10d6 0x94c4ac415982b2 0x10bc4234189847a)) (q (w 0xdac0c483051092 0x15c40ac81ef0302 0x1a540e1809303c2 0x4c36e86930d2e) (w 0x3c29481b10a66 0x6c40538301172a 0x20a4042813082b3 0x316c0de8229056e))) (q (q (w 0x15f41be829f054e 0x26620c4c4950cc2 0x11c5d241b18d36 0x6220ccc1990546) (w 0xb9c4c2898d0c6a 0x61c5d2418992a2 0x6f603f822e830f 0x6240c3814d02a6)) (q (w 0x141c0d881991122 0x21c40f380e512a2 0x24640ac8a4d0a76 0xc0c4cc897b0602) (w 0x534094816e830f 0x6660ac81530313 0x21c408081e70606 0x61c29c854112c2)))) (q (q (q (w 0xc0448c815912f6 0x140548174830f 0x8bc023815082eb 0x151c43880fd174a) (w 0x7d40cc817512c2 0x5640c380a31332 0x61c05383011232 0x1a5c34981aa808f)) (q (w 0x56402380010602 0xb640a387b082eb 0x21746b980e5022e 0x24c2e185470d5e) (w 0x1a4c488890b0bfa 0x4ec0a186950d2e 0x11c0ba80a70002 0xc22023c30102b2))) (q (q (w 0xea400540938cca 0x566007826e822f 0x27320bac00f1325 0x3c1a94187801e) (w 0x6c600789e68333 0xd520f0c00f15dd 0x3c59841eb801e 0x8160078b5483f7)) (q (w 0x91a107c00f06bd 0x3c0994217801e 0x86600782b48267 0x2ca10dc00f08dd) (w 0x3c0c040b3801e 0x6064e78d5a801f 0x9ec050833f0429 0x60e16c82ed0306))))))) (q (q (q (q (q (q (w 0xcd4050857b01d1 0x1a1c25a81830686 0x1c2c50789cf0992 0x1ea43cf879d0df6) (w 0x288c2d883bf0772 0x28628380ed092a 0xdc074c0d7044d 0xe7410281130256)) (q (w 0x2bc0588b5a8227 0xd408981e10702 0x224404280c1025a 0x6cc0e281b91052) (w 0x24ec4c880470142 0x25444bd88710a66 0x28648c8a4d0b8e 0x18d437f85db05c1))) (q (q (w 0x824108803700da 0x10e201ec03d00b6 0x175c34283350532 0x30401e8d4705da) (w 0x9a414d85731052 0x4ec49d84d50b4e 0x1e1437d82d90a66 0x2cdc5e1877b139e)) (q (w 0x125459d8a0f0f3e 0x335c3c08b431272 0xef417380ed008e 0x2844a88507130a) (w 0x25ec48c8871149a 0x3dc0b7403d8606 0x1b609689e90546 0x1b444880bb005d)))) (q (q (q (w 0x12544388533000a 0x164bd899912a2 0x1b7c4c280e90749 0xdc0d181b30022) (w 0xd1c16a82090256 0x14cc04280ed008e 0x141c21d88290182 0xd44bd8999092a)) (q (w 0x20a40dc80c11122 0x2584283843b0346 0x125448c8533000a 0xf44cc887112a2) (w 0x6e4017400592f6 0x161818004805f 0x4dc1db837d14bd 0x6044c683f101e2))) (q (q (w 0x1e7c3ce8a0f139e 0x15f452680470b5a 0x14cc045820b1122 0x54c016822e806f) (w 0x7c406081f90196 0x22c241849b1052 0x29340768037005b 0x22c10588910372)) (q (w 0x1448c897b10e2 0x224201bc3030a66 0xf62b8857d09e2 0x4b40ed804904cd) (w 0xbe017889080db 0x2464045802d0416 0x10cc01e40a18a66 0x1fb454589cf126a))))) (q (q (q (q (w 0x18242998aaf0cc2 0x286438898d0142 0x2464016806d005d 0x284181853303fa) (w 0x21c400280371332 0x4aa002c30112f6 0x25411488290182 0x454076803305fe)) (q (w 0x1fc5e2896102a6 0x15c42c381a50152 0xb641be89a70406 0x22440fa893b1322) (w 0x1fe43858b1d143a 0x1abc36087ed139e 0x28c4cc8347008e 0xc0405389190a66))) (q (q (w 0xc72002c871000a 0x5d41d0402d8afa 0x534079816e805f 0x5bc04c403382a2) (w 0x79c0198129045e 0xc0c48c8533000a 0x2dc01740058602 0x2142017c18703aa)) (q (w 0x62c42588490072 0x4c3498695060a 0x18444bf4037800a 0x1a4c00240398c0e) (w 0x254c030836880db 0x247402384d500da 0x14009894b129a 0x6c65f4037806e)))) (q (q (q (w 0x6e3258c3f0cc2 0xe601c89111226 0x21240ce801b06b5 0xb940098047060a) (w 0xb5c002803700da 0x4ec1808142806f 0x544377814e80c3 0x141c016887d025a)) (q (w 0x1984180890b1606 0x5bc34a800100c2 0x11c34b849500f2 0x44ce8005006e) (w 0xe2016c005006e 0x1a5400080130602 0xb4349859f05ca 0xb601b8005008e))) (q (q (w 0x1401680010149 0x50a016c303006e 0x51c3f64037860a 0x1abc2fe85c3187e) (w 0xdc34a82d901b6 0x1418086930222 0x243704037808e 0x70c000813b0806)) (q (w 0xb401b83030d26 0x4cc0074005800a 0x160c31d400f805e 0x11144db402d87c6) (w 0x160c10040378892 0xda01cc6af07c6 0x2ed40da4037889a 0x11e3f687f31376)))))) (q (q (q (q (q (w 0x2932030c0c10261 0x144b7899900a6 0x54c0828b8680db 0xea03cc1db13d2) (w 0x30ea04ac1db03ce 0x643508985008e 0x270c64040199322 0x182023c541155e)) (q (w 0x2614414822901ae 0x2c7432588b105fe 0x14f4403821d0396 0x224457989a706fa) (w 0x264449d8149170e 0x2d844c680190282 0x258402388710202 0x254424a86af040e))) (q (q (w 0xf0404a82d90aee 0x14cc2cf800512de 0xbc05f81b08033 0x27f469e4061830e) (w 0x640428829134e 0x167c1e089510a66 0x2244002896f0aee 0x1b7c023887100c2)) (q (w 0x25bc1e086b90aee 0x664a8859f000a 0x1b2050c0b702b1 0x90200cc9190032) (w 0x20a42a080210936 0x6cc0f381f110e2 0x31441440a38a66 0x16b4067808f0906)))) (q (q (q (w 0x1fdc38587a5154a 0x15040dc80210ff2 0x40409c8871009a 0x54c0a88d6d01ba) (w 0x224432585790146 0x14cc3508079130a 0x2612026c00512de 0x20a4325808901ce)) (q (w 0x8243fb82690042 0x5e416a8a770f3e 0x13cc25980ed15f6 0x258429c800512de) (w 0x86299808b009a 0x167c047c6df00c1 0x6401088710d72 0x1ba051c91900da))) (q (q (w 0x25bc052c96109e6 0x64045804d0146 0x14cc0368919000a 0x28e03c89608033) (w 0x29a200cc3030031 0x1240408b871b36 0x69a024c1db00f2 0x10242e74079810a)) (q (w 0x137434284390776 0x26c43688b7f104e 0x26ec4e7846b159e 0x1e8417a89b5004a) (w 0x20a46ae879f0f3a 0xe740f0829500f2 0xf0408a89911276 0x12544cc85770b3e))))) (q (q (q (q (w 0x22440ed811f12a2 0x14cc002896f0246 0x1a0c327872280f3 0x9459b86690006) (w 0xc8c3cf87a3111a 0x20a40ac8d5d038a 0xadc06080bf016e 0x25bc1e089911276)) (q (w 0x254424a859f000a 0xd41ba81488103 0x19a420e4035810a 0x1e7446a8025139e) (w 0x20a46ae81c50f3e 0xdac0ba8271006a 0x24ec438808100f2 0x15dc1b283c11322))) (q (q (w 0x76c092811f092a 0x224434d82e7130a 0x4544cc896f0246 0x254400285330b3e) (w 0xd60b78148804b 0xd842b28101107a 0x48c44881db004a 0xd9408a853312de)) (q (w 0x6448c80051332 0x11c0308870804b 0x1ae42cf86df0aee 0x5ba03cc00512de) (w 0x21c408081490eca 0x76c29c854112c2 0xbd44d240818a66 0x1abc36087ed139e)))) (q (q (q (w 0x204002896f0aee 0x246400c8115004a 0x64002896f050a 0x14c0518284804b) (w 0x14cc045800512de 0x79c12a81488103 0x844b0887109e6 0x454002896f009a)) (q (w 0x9404085330116 0x6618180191232 0x144b7842d1495 0x2984579402192a2) (w 0x224450382170202 0x1e41d083a710e2 0x266436f8347012a 0x246429984950042))) (q (q (w 0x167c1e080190662 0x25bc4a8842d12c2 0x2462010c303000a 0xd9401085330092) (w 0x182012c0051332 0x24642cf86df0606 0x941a388710d72 0x5ac05240258032)) (q (w 0x24640f3896f0116 0x9400280210606 0x64036834710e2 0x64200cc3010a66) (w 0x3c44c6402181ee 0x554010814c804b 0x2a40fa8197170e 0x21a010c91912f6)))))))) (q (q (q (q (q (q (w 0x25bc5d087ff1382 0x25ec0bb8999000a 0x26641a388910032 0x844bd891902ee) (w 0x10a2024c5330032 0x46c2ec81ed0822 0xedc2e6898501ce 0xbb42668b870412)) (q (w 0x1f4c50d808b02ca 0x1fb43f989510df6 0xa403988910ff2 0xb6449d86af169e) (w 0x25bc25983470a66 0x26642a380ed000a 0x644bd891902ee 0xa6438804912c2))) (q (q (w 0x22c1ea80310b81 0x2a401081010e06 0x25ec48c81f50ab6 0x2e1c03f80988043) (w 0x14cc48c81f50066 0xc6014801912f6 0x17cc21382a90261 0x13942f0898d01e2)) (q (w 0x2c746908abf05fe 0x161440387ff1002 0xb643578ba106fa 0x48c25981771332) (w 0x2e945cd80551122 0x258404f808b02a6 0xa4010803112de 0x25ec48c81f5000a)))) (q (q (q (w 0x8618085330032 0x82014c4f507a1 0x6600c897b014e 0x864cc81771231) (w 0xc61a3854115bd 0x1264368b6110c5 0x612026cb61107d 0x11c4a2406d860a)) (q (w 0x6a4024404790ce 0x2d844844047808e 0x1402340739226 0xc2023c0190026) (w 0x1abc4338945092a 0x11c218403192e2 0xc400c80130aee 0x14544214047800a))) (q (q (w 0x11c03ccb65128a 0x1a4c00c4047800a 0x210c0e0803080ff 0x11a018c07910ce) (w 0x134518404780fe 0xc402480470382 0x1fc00c8013000a 0xc04039403180da)) (q (w 0xae400c80010026 0xc6018815f000a 0x2452023c00506ed 0x9a024c84b0002) (w 0x2144181800101aa 0xc4182801900fe 0x211c0008910804f 0x15041a383288063))))) (q (q (q (q (w 0x50c2bb82cc809b 0x242a026c04d00e7 0x6203cc8410002 0x11c0138301009a) (w 0x7040e38072809b 0x9c0238019009a 0x4180885c804f 0x1361828019105a)) (q (w 0x34a013c06d004e 0x210a036c0190b3e 0x5b458240738572 0xe439e857f0a92) (w 0xc4100801b0b86 0x62c35680d10d5e 0x1cc1ef83470092 0xc0c00c8143000a))) (q (q (w 0x20fc009819d0dba 0xc1403680190002 0xbf46ab4031804e 0x6203fc661139e) (w 0xa448540818d2e 0x1cc01889090102 0xc140368347000a 0x70a014c301004e)) (q (w 0x2e0400440318dba 0x29c20180190062 0x2602680270052 0x204013c30500f1) (w 0x1400c819300a6 0x2e250800a8053 0xca014c3010051 0x5a026c1d1024e)))) (q (q (q (w 0x50a036c08300ee 0x4484407796c2 0xc0403b8083907e 0xc140c280730032) (w 0x44174077800a 0xf8c31d400190fa 0x12cc2a18bb116ae 0x30fc0ad40878d5e)) (q (w 0x12441f28a0f1382 0x3bc111863b0ffe 0x15dc0168d6901c2 0x12cc3578661039e) (w 0x1240a1853909e6 0x14039808100f2 0x6401484030316 0xc0403b8305030a))) (q (q (w 0x2040138018805b 0x3e36e800e804f 0xcc02680fd0475 0x35c4000800f1072) (w 0x9c02380750003 0xc1400c8009005a 0x3c1828082801f 0x17745b7400f8032)) (q (w 0x2afc15b82ff09ca 0x201c4008131163a 0x2e841be84831736 0x109c00b86610b0a) (w 0x45402a8d6d05b2 0x35cc0198bb90116 0x12cc18288390002 0x354018890d1226)))))) (q (q (q (q (q (w 0x640098005001e 0xb4014800902e2 0x29c0164001804e 0x8a000c3010002) (w 0xc1c000400589fe 0x25c40bb890c8003 0x3e05f80a08013 0x1c9a00cc17710a1)) (q (w 0x12342978c75019a 0xa607885f6804f 0x31b2004c00912c9 0x129c005402d86f2) (w 0x5c03880448017 0x2e00581fb00fa 0x2a7404580f10059 0x4b41568116805b))) (q (q (w 0x11600081688067 0x242023c0010655 0x408640498002 0x156186884e809b) (w 0x3fc0e8837f0471 0x2432038c001025a 0x1d60008843000e 0x2c006c0010019)) (q (w 0x40ea837f02c6 0x1e6186896080ef 0x3d203ec00105e1 0x408140818002) (w 0x24600082128107 0x2aa04ac00105d5 0x41a640998002 0x28e00081988143)))) (q (q (q (w 0xdfa052c00103d5 0x41c540a98002 0x2be000838e8157 0xf3a058c0010791) (w 0x41eb40bb8002 0x31600083e0817f 0xd9a065c0010695 0x404640cd8002)) (q (w 0x33e000820e811b 0x231a068c00104bd 0x415540d38002 0x35e000828281ab) (w 0x3fa06dc0010431 0x411040e18002 0x3a600080f881cf 0x25a020c0010081))) (q (q (w 0x400340978002 0x3b60008108800f 0x15a05cc0010171 0x40bd40578002) (w 0x32600080c881df 0x63206cc00101b1 0xc4c0c240018002 0x2ec445c801c81e7)) (q (w 0x3d61728998803b 0x263207bc04712c1 0x22c06c40f9808e 0x25ba06cc84f1122) (w 0x6f40a6404f809e 0x3f607081e90192 0x21604281070255 0x2ca07fc5090045))))) (w 0x1c42040b383ae 0xc3403941019216 0x40e03c890a80e7 0x3cc04500f1)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,125351036977176),(1,1823994134176776196),(2,123151275712537),(3,1581209),(4,963838496421363776),(5,539802612772142404926092492945),(6,106115422740637),(7,106115355779112),(8,4612140932573193478217),(9,2040039),(10,123709488275657),(11,9798992004),(12,1013416029232005144),(13,4612154449420262015049),(14,284383374490721733515084105100804364616864535270604846),(16,1117016410968490048),(17,15033172057),(18,9150634509782087417896),(19,8215247431306696713907042349482013),(20,8781690628810659381288),(21,61146719133637255188899671666298519568),(22,8523409190180961329192),(23,9445602263832137539624),(24,1121520015763841064),(25,968386083560874137),(26,5903647236803349594152),(27,4058752126109262520397),(28,563006585048850511),(29,74959230689864570450485336),(30,74961333807855550851719263),(32,15385147562958430838857),(33,812120101089475197824059637767),(34,213),(35,249),(36,229),(38,117110941712541),(39,117655798071382),(40,8301989679861305368600),(41,8322211925),(42,136349642924056),(43,103364361756712),(44,864778000343506977),(48,1153027618150522920),(49,9150598488138068394000),(50,14647043593583743614985),(51,116558434082900),(52,99135754527523827859267601),(53,48060594296453870786855057),(54,110510717607976),(55,9150548947439031615576),(56,968384431474843801),(57,117653516066840),(58,117653516058648),(59,76472491095906629052506257),(60,16643686465),(61,55531847475285),(62,12617810068),(63,124826203029659881677971526),(64,10268876947),(65,10268876933),(66,6457108113506708889640),(67,170158797820731854490010561390054348275756),(68,8560194579840212541480),(69,110511187370024),(70,905311496703254592),(71,76171477229694628018757672),(72,1315075283132653572),(73,487302628465918862921509093492560648159276),(74,253),(75,8117414157133615865989),(76,16980123837),(77,66527433515093),(78,549496336056885295),(79,9150598480437862654037),(80,1015928),(81,12685000861),(82,16980091054),(83,1843241),(84,118208171581587),(85,1032498816114906718314473103428),(86,13577299091390355480593),(87,1015892),(88,118208238657683),(89,557140120071947190191051161732),(90,689131016531509288),(91,106114751766568),(92,11611185192),(93,4612231009514147192905),(94,229252201406490),(95,5460799262298680819800),(96,106114751537192),(97,136354743484441),(98,87421711728787),(99,900825486711267392),(100,123705595469960),(101,32038895677780574146494492),(102,139099228053657),(103,140752589430943),(104,1013396238090027144),(105,881501563393400308432514646020),(106,16912449560),(107,118210990178457),(108,74961702756229676613746712),(109,140750441668753),(112,10537345173),(113,309521886043736398337828691993),(114,7933005263191676231720),(115,12953559197),(116,10537312390),(118,11074052136),(119,1013420427614298152),(120,128108608430120),(121,15033376864),(122,138546787582048),(123,14228062292),(124,15436021862),(125,139102448975956),(126,74961702819300419946086440),(127,123153423212629),(128,116553870213144),(129,136353670496340),(133,127005338427432),(135,127004801294376),(149,792724804889280552),(152,1044931881714384936),(154,8781695141206379520040),(158,4612149942521160179737),(161,136896043286552),(162,2190762711616275386630277261959230),(165,532374971318814406173913153682),(171,563006585048907836),(176,15033172033),(177,1139531116677685405),(179,720660062952005672),(186,106115691282591),(190,7121298999745717608488),(191,3164432275467397428359522270511128),(194,15033171992),(196,7932820611758059233320),(197,67),(199,250093207781356225952315768849),(202,391859901187743773),(207,1117009262330716185),(208,136352327270425),(213,9298167936027263213632),(214,4501491999926404120638),(215,9298113859840010592280),(228,12986944727638819938321),(231,4612122915975593631764),(233,309518561423967999809823391788),(255,138552828133500),(262,113945870729691062910599197),(269,968384434159108228),(279,9150553418602596302968),(280,10847144907794660253702),(295,4612140928723895689241),(297,9445602248436692607077),(301,1751958533056086060),(305,1032473428561973812063675949092),(308,12986944727638819971089),(310,7221379649562506723196548432937037),(313,1603350193733673028),(316,16040706239),(323,1010273924621897149609019056194),(324,210564866154588),(327,1117002664724045849),(328,4612231011163414634527),(329,13134568225872584286281),(343,127558852657350),(349,29319587400947448666103828),(351,36573843403010710727557149),(352,111234309981779505667915821),(355,123615026459538941398024208),(371,1117018059967373385),(372,954873082366861401),(381,125732270205064100492943428),(395,9150598488138068492316),(400,136353669611545),(409,20771337592410081520240228793716146205),(451,563005485067501599),(454,125357211459684),(482,105561237299264),(485,12886147193),(499,9150598488138068787264),(501,12027736550504854511622),(512,4612172464368661545008),(522,15237506052526053187606),(525,15237474528977929035798),(529,136353804714070),(533,15053020595190753755202),(539,8412616101108034379800),(562,13208337187768711651407),(610,13578406986244940406829),(619,563006585048907817),(627,1657421977034227792),(654,2150158273188931589491075288940550),(689,8818557098109563429024),(698,37782400143611083771740192),(746,13208413748962578186278),(755,13208413752811003355174),(818,1612345848116297775),(900,3350811),(909,3252519),(910,106389051208817216156344337),(911,14499618272979467206722),(918,25636487227),(926,563006585048645692),(929,13577366643733887983633),(932,60479716868155),(939,3252551),(978,3514721),(985,1032474637598514425730978979908),(986,37783433323421443348201508),(991,3449191),(994,37782510954696409776373792),(1043,25636356155),(1050,105563317805080),(1095,119688268305299409180672066),(1121,1873563972419625033),(1138,102762421305909871135760404),(1175,15975173135897138036753),(1178,210015110357086),(1184,2109610786955935926285395390889992),(1234,210015110283326),(1235,210015110283295),(1240,210013029818430),(1242,3416421),(1248,3416445),(1255,3383679),(1274,7379382221162167181336),(1287,3416405),(1292,210015110414430),(1299,999917328266420359),(1330,1044947826982305928),(1335,1026904286045216792),(1337,563006585048891472),(1338,4058752122259763609648),(1339,3514709),(1349,3383655),(1351,210013029646387),(1378,8412616123098266935360),(1381,1026926276277772352),(1408,1711436586065633372),(1409,8412616123095850721344),(1422,3547447),(1427,309521886043754414385807376404),(1435,3481969),(1444,869299192425062449),(1471,210013231210558),(1474,15237560097920202039335),(1475,9150301217023463555192),(1476,37783433363963737478234150),(1484,563006585048530982),(1492,196819494412358),(1498,3449189),(1505,3481957),(1506,87971199107205),(1508,14094969864054427680815),(1510,855787295844065437),(1516,869283245211238424),(1523,13208364209916567396390),(1530,16644571177),(1556,36875816589985437895344160),(1558,210014103674911),(1559,886440029462153668466274271333),(1565,208915598712892),(1567,208915598712924),(1568,9150553421901131186296),(1569,127008492937417),(1578,1071984270166909129),(1579,126034243351507530727178313),(1593,37782510945687009619083295),(1606,70126110207819738898301060),(1614,16040730798),(1628,1117009261793714201),(1640,1693419987324805193),(1642,4501491999926404235344),(1643,102762421346446116274118676),(1644,1603340847884836900),(1688,1697924136976580687),(1695,5866753748655930482824),(1707,210015110357054),(1714,1720443784045273175)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2693879 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1e603c80451215 0x4b405480e10295 0x34e38c80d2820b 0x6fc43881051121) (w 0x315a082c1b3038e 0x30a42d5879f0d0e 0x2a403541078a0e 0x7344488829025a)) (q (w 0xcc42ba80d480d7 0x3b402b82c5019a 0x794117857d1052 0x1c4072814f1122) (w 0xdc44a881050116 0x1aa082c84f01c2 0x282035c0e1037e 0xd2084c97b0a72))) (q (q (w 0x224409680a903a2 0x1ac08481070afa 0x261403c80e1020a 0xc34427897b06e2) (w 0x28201ac04917ea 0x1ae0248985070e 0x29d464686610049 0x20c162849b0436)) (q (w 0x7640a788290102 0xdc40358891025a 0x213c06b808b12f6 0x198405640258092) (w 0x2a2c4c688290f8e 0x224461783f103b2 0x2614012857d007a 0x254442780d712f6)))) (q (q (q (w 0xcc44840258092 0xfc401e8a6500d6 0x942fd85fd131a 0x261425e89510116) (w 0x21c429d8bf5109e 0x1e4186897b006a 0x172c06940258092 0x26d413187b30006)) (q (w 0x1e7c07580df00ba 0x125c38e818f1282 0xef428381c70a76 0x16c69f88288007) (w 0xaec4a0800301ba 0x224409684950c22 0x141c1de81070afa 0x21c429d81c7004a))) (q (q (w 0x62c4278bf5006a 0x25ec03c898506e2 0xe1858049061a 0xcc406a81ab18e5) (w 0x5c0768057019a 0x21f40d9812f0252 0x22c03880e5029e 0x9641c80e1121e)) (q (w 0x2ec019c09501a9 0x12f40128909006b 0x12407f8911121e 0xc03c891917ea) (w 0x6cc0468058804b 0x204041821a807b 0x21f4096814f09d6 0xf1415f85710afa))))) (q (q (q (q (w 0x2174487808b007a 0x9c0b980bc807b 0xa5438a871904b6 0x9f419880a50122) (w 0x2ac3d28cd7003e 0x35450782630f66 0x334405d87dd0fca 0xf456289091606)) (q (w 0x20e407f89151222 0x124487885d0a76 0x24640c5802517ea 0xc0d080790006) (w 0x5d41ce40038846 0x4aa00fc0e703aa 0x5d2012c0b70172 0x3b403e40278172))) (q (q (w 0x1144204017802e 0xf60018313000e 0x211200bc0e9002d 0xa442440598626) (w 0xa632f80070cc2 0x16e335851d0ba9 0x16c42480f118a9 0xa411482ff0242)) (q (w 0x26c432f868504da 0x30b45bf86d1151e 0x283c4da8a8b139e 0x1f9c3ee87db163a) (w 0xe24000818b0d52 0x100c1be857d1096 0x1c5378049000e 0xa4401940298092)))) (q (q (q (w 0x1240038029086e 0x62c10686a88053 0x20b442583890002 0x23c5378049000e) (w 0x12407f800701aa 0x8a4012801e80b7 0x126c34085e7056e 0x1b400588090cc2)) (q (w 0x7540548163001a 0x1241c48001000e 0x24c232802a8017 0x199426282690e5a) (w 0x2c416853b0cc2 0xe2400088490b86 0x1c014882f1096 0x2a2c3ee89b50806))) (q (q (w 0x1f943d287db139e 0x12435487e3166e 0x197c27381308017 0x5c0788135021e) (w 0x1dc03688090936 0xae00380990152 0x30404480270739 0x20b429d817f03be)) (q (w 0x2cdc00580f10056 0xa441786a90fc6 0x16c5378099000e 0xf407f8029105e) (w 0x2e0248003000e 0x40058035107d 0xc01e80070712 0x1c02c83130092)))))) (q (q (q (q (q (w 0x1d2005c3110006 0xe2400580278626 0x1140cf400b8006 0x25ec0018007109e) (w 0x1144b040298016 0x15f41be87c50a72 0xae003884f0376 0xae01580611121)) (q (w 0x20a43fb87a50391 0xec2a080db1602 0x261436f802b10e2 0x26643578007109e) (w 0xa4187804912f6 0xc003800b109e 0x2612001c047012a 0x1f2005c049071a))) (q (q (w 0x39c074801f0172 0xc02980ae8053 0x40c03d800a8057 0x2e0238003008a) (w 0x126c1438275058d 0x106c66a84010fda 0xd60ab85fd013a 0x3ec003805300cd)) (q (w 0xc26a805303fe 0x50a01dc0450016 0x2fc4e7884f1aca 0x73c61f80dd0fda) (w 0x442081af09e6 0x12435c80070712 0x16602480c2807b 0xf402c807b0641)))) (q (q (q (w 0xc00580450076 0x256409e897e80b3 0x135c01a405b8092 0x62c03d895d12b6) (w 0x192c3578577023a 0x1402c801300b6 0xe24022803b007a 0x584002c0030016)) (q (w 0xd600280f28017 0x2f9c6ab84db1709 0x2a2c4e7807f082a 0x170c01586af0046) (w 0x4c4ba85fd0cc2 0x4744b9803512f6 0x1240018005030a 0x21a429a83328077))) (q (q (w 0xb0401b8209009a 0x1f1c61f8c3b19b2 0x243c01d87ed0f62 0x25dc494809d0016) (w 0xc01c864b0d5e 0x17f433085c30056 0xd44bd801312ea 0x2e024800512e6)) (q (w 0x21a015c60f0135 0x1ec43e38c3f0582 0x1d2404e803b0fda 0x12cc4bb89290046) (w 0x19842e180530d5e 0x25ec00989750bfa 0xc00589570056 0xe024800512e6))))) (q (q (q (q (w 0x7a407081890191 0x5445e280b4800b 0x77409680b10017 0x8e07e884e8027) (w 0x8a002c0a70009 0x1600280a7106a 0x2e1c06880c50169 0x1c42e402380ae)) (q (w 0x1c48a402b905a 0x1c42740359096 0x1c02880379232 0x59a01cc4d507ce) (w 0x2c4005822f0106 0x20a449787f88017 0xd040db81f31876 0x261443888910016))) (q (q (w 0x4c019830d06e2 0xc0538389000a 0x11c03980550092 0x824042400b8616) (w 0x39c05480168067 0x310c2c782ae802f 0xee00180f107e2 0xf60058047006d)) (q (w 0x13602480471309 0x14600580471231 0x14e160872d0125 0x26d454589cf166e) (w 0x1f743ed87e31a62 0x170c330864b0d5e 0x289c00b40558bfa 0x24d41be85711122)))) (q (q (q (w 0x32a00bc0471aae 0xb0461d84bf0e92 0x26d44e08b3704e6 0x21c400b87ff1006) (w 0x170c33089910a8e 0x1abc02685fd013a 0x5e023804501ee 0x2ed459b846500a5)) (q (w 0x1fcc3fa8a8b139e 0x5c61f8a730fda 0x198402389910806 0x2c02685fd0b86) (w 0x1fd4396801c802f 0x2f0c17d87c90ffe 0xa4c1de80410a62 0x5c4a8828f0036))) (q (q (w 0x17f404e804501ee 0x13432586af0cc2 0x5e0238991007a 0x164462082710165) (w 0x209c44881d306d6 0xc4d38a19134a 0xdf40d6401b9322 0x25448d401d8932)) (q (w 0xc4c00c40538016 0x660298003000e 0x8607a86930041 0xc005859f0032) (w 0x151c1448d568033 0x5401681011226 0x8341be86a9018e 0x14009802b10fa))))))) (q (q (q (q (q (w 0xc05383130796 0x241448880190d4e 0x1240058acb122a 0x1241898000800b) (w 0x2e645ec8b488003 0xdac179837d1712 0x198435780030b3e 0x40426186a88027)) (q (w 0xc201801500aa 0x9cc00580350c0a 0x1ffc4e08c3f136a 0x1418980131aae) (w 0x9cc5d489f50032 0x1ffc40089b50f7e 0xc4c00981ad1aae 0x192c00280070d5e))) (q (q (w 0x2c00086050032 0xc053803a8027 0xba402088c2802b 0x5441f80450202) (w 0x1c00c83131092 0x43078013000a 0x17c02140018016 0x4fc47240058462)) (q (w 0x29dc1f5803f0336 0x57403287b9081e 0x1a3c16d82dd0b9e 0x46400282ff0d1a) (w 0x1e641b5801b0b12 0x7bc0be80970e12 0x1c7c38d875701ce 0x21c45e488290856)))) (q (q (q (w 0x14a42a18531111e 0x1f243ff82fb00d2 0x93c39c870d0ec6 0x3dc02083bd0022) (w 0x254402282e71972 0x264400b80f90076 0x192c0c58051008e 0x1abc000804d007a)) (q (w 0xc053859f0032 0x2c01380018092 0x7dc00e8820800b 0x33c1298945110a) (w 0x13c36e80310bfa 0x192c357800512de 0x44b38009121a 0xc2cf800b014e))) (q (q (w 0xc4c01c40018092 0x1a9c0008003008a 0x1e0508005861a 0x1ed4085803300c5) (w 0x1f2419880a30e86 0x5140208023131a 0x3bc4a8809f09ea 0x62c00084d50006)) (q (w 0x258442789910d5e 0x144c2864b06e2 0x260248045000e 0x3644a884f50021) (w 0x2418b81950a8e 0x1354001898512c2 0x11400380050002 0x29c18580470092))))) (q (q (q (w 0x167c01040078006 0x1cf2004c0050006 0xe74138836b0196 0x39c00181e3003e) (w 0x3c1c98bcc8017 0x170c04e87490016 0x2435786610bfa 0x158a005c0e7005e)) (q (w 0x17e42948279193a 0x9406e804b164e 0x97405c810f00fa 0x1abc00f8029073a) (w 0x258425989850c96 0xc0f18001000a 0x3a008c04901ce 0x2c4c68011001a))) (q (q (w 0x13e403780e3062e 0x192c02289610966 0xdc48c8991130a 0x1400084d50006) (w 0x12400380090d5e 0x180a7008e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h56 h63 h64 h91 h108 h120 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693879 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3883,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 (R u1 Z847 1) 21),Z1817,Z2650⟩,⟨⟨Z182,Z3969,Z182,Z182⟩,Z1102,(R u101 Z1999 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z498,Z4047,Z498,Z498⟩,(R u28 (R u27 Z1395 27) 28),Z2231,Z3405⟩,⟨⟨Z695,Z4142,Z695,Z695⟩,Z1587,(R u63 Z2398 63),Z3712⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3908,(R u1 Z44 1),(R u1 Z44 1)⟩,Z928,(R Z1865 u108 108),Z2675⟩,⟨⟨(R Z297 u69 69),Z3989,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1144 21),Z2044,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u27 Z529 27),Z4081,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u28 Z1413 28),(R u101 Z2304 101),Z3521⟩,⟨Z751,(R Z1655 u92 92),Z2436,Z3760⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3929,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u28 Z1000 28),Z1905,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z399,Z4005,Z399,Z399⟩,(R u56 Z1200 56),Z2124,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u28 Z582 28),Z4100,(R u28 Z582 28),(R u28 Z582 28)⟩,Z1516,Z2345,Z3591⟩,⟨Z790,Z1728,(R Z2487 u108 108),Z3789⟩⟩,⟨⟨⟨Z151,Z3948,Z151,Z151⟩,(R u85 Z1062 85),(R u37 Z1959 37),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨Z469,Z4026,Z469,Z469⟩,Z1294,(R Z2194 u59 59),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z647,Z4121,Z647,Z647⟩,Z1542,Z2371,Z3652⟩,⟨Z812,Z1774,Z2610,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3895,(R u65 Z22 65),(R u65 Z22 65)⟩,Z883,Z1822,(R u56 Z2654 56)⟩,⟨⟨Z186,Z3973,Z186,Z186⟩,(R u85 Z1106 85),(R u56 Z2019 56),(R u57 Z2925 57)⟩,⟨⟨Z502,Z4067,Z502,Z502⟩,(R u28 (R u27 Z1399 27) 28),Z2235,Z3449⟩,⟨⟨Z715,Z4148,Z715,Z715⟩,Z1606,Z2404,Z3718⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3915,(R u65 Z64 65),(R u65 Z64 65)⟩,Z936,(R Z1870 u108 108),Z2682⟩,⟨⟨Z309,Z3993,Z309,Z309⟩,(R u85 Z1159 85),Z2052,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨Z542,Z4085,Z542,Z542⟩,(R u85 Z1475 85),Z2329,Z3533⟩,⟨Z772,Z1659,Z2457,Z3764⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3933,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1022,(R u37 Z1910 37),Z2753⟩,⟨⟨Z404,Z4011,Z404,Z404⟩,Z1213,(R Z2140 u58 58),(R Z3208 u125 125)⟩,⟨⟨(R Z612 u92 92),Z4106,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1520,Z2349,Z3614⟩,⟨Z795,Z1735,Z2547,Z3827⟩⟩,⟨⟨⟨Z159,Z3952,Z159,Z159⟩,(R u85 Z1068 85),(R u37 Z1970 37),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z476,Z4032,Z476,Z476⟩,(R u28 Z1302 28),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3322⟩,⟨⟨(R Z665 u69 69),Z4126,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1551,Z2378,Z3658⟩,⟨Z816,Z1788,(R Z2619 u59 59),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3899,(R u65 Z27 65),(R u65 Z27 65)⟩,Z903,Z1843,(R u56 Z2659 56)⟩,⟨⟨Z258,Z3978,Z258,Z258⟩,(R u85 Z1110 85),(R u56 Z2025 56),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z507,Z4071,Z507,Z507⟩,(R u28 (R u27 Z1403 27) 28),Z2239,Z3467⟩,⟨⟨Z720,Z4156,Z720,Z720⟩,Z1640,Z2415,Z3724⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3920,(R u65 Z68 65),(R u65 Z68 65)⟩,Z959,(R u101 Z1891 101),Z2689⟩,⟨⟨Z335,Z3997,Z335,Z335⟩,(R u85 Z1169 85),(R Z2061 u120 120),(R u57 Z3111 57)⟩,⟨⟨Z551,Z4089,Z551,Z551⟩,Z1500,Z2335,Z3568⟩,⟨Z776,(R u37 (R u1 Z1678 1) 37),(R Z2461 u64 64),Z3775⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3938,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1036 u92 92),(R u101 Z1933 101),(R u56 Z2767 56)⟩,⟨⟨(R u1 Z411 1),Z4017,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1222,Z2161,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4111,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1530,Z2361,Z3635⟩,⟨Z804,Z1753,(R Z2563 u58 58),Z3831⟩⟩,⟨⟨⟨Z174,Z3958,Z174,Z174⟩,Z1076,Z1983,(R u56 Z2860 56)⟩,⟨⟨Z480,Z4038,Z480,Z480⟩,(R (R Z1335 u89 89) u92 92),(R (R Z2221 u108 108) u123 123),Z3330⟩,⟨⟨Z671,Z4131,Z671,Z671⟩,(R u63 (R u27 Z1560 27) 63),Z2382,Z3665⟩,⟨Z820,Z1799,(R (R Z2642 u113 113) u123 123),Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,Z3904,Z35,Z35⟩,Z922,Z1851,(R u56 Z2664 56)⟩,⟨⟨Z288,Z3983,Z288,Z288⟩,(R u21 Z1131 21),(R u56 Z2030 56),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u27 Z518 27),Z4076,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u28 Z1407 28),Z2243,Z3495⟩,⟨⟨Z740,Z4165,Z740,Z740⟩,Z1648,(R Z2429 u127 127),Z3752⟩⟩,⟨⟨⟨Z87,Z3925,Z87,Z87⟩,(R Z988 u91 91),(R u101 Z1896 101),(R Z2699 u120 120)⟩,⟨⟨Z353,Z4001,Z353,Z353⟩,(R u56 Z1191 56),(R u57 Z2076 57),Z3158⟩,⟨⟨(R Z564 u91 91),Z4094,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1510,Z2341,Z3574⟩,⟨Z781,Z1723,(R Z2482 u108 108),Z3782⟩⟩,⟨⟨⟨Z139,Z3943,Z139,Z139⟩,(R Z1041 u92 92),(R u101 Z1938 101),Z2778⟩,⟨⟨(R u65 Z443 65),Z4022,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2175,Z3303⟩,⟨⟨Z622,Z4116,Z622,Z622⟩,Z1538,Z2367,Z3644⟩,⟨Z808,Z1765,(R Z2590 u113 113),Z3854⟩⟩,⟨⟨⟨Z178,Z3963,Z178,Z178⟩,(R u21 Z1081 21),(R u101 Z1995 101),(R u56 Z2871 56)⟩,⟨⟨Z491,Z4042,Z491,Z491⟩,(R u27 Z1352 27),Z2227,Z3337⟩,⟨⟨Z681,Z4136,Z681,Z681⟩,(R u63 Z1569 63),Z2389,Z3689⟩,⟨Z827,Z1810,(R (R Z2646 u113 113) u123 123),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3884,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 (R u1 Z849 1) 21),Z1818,Z2651⟩,⟨⟨Z183,Z3970,Z183,Z183⟩,(R u85 Z1103 85),Z2011,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z499,Z4048,Z499,Z499⟩,(R u28 (R u27 Z1396 27) 28),Z2232,Z3412⟩,⟨⟨Z697,Z4143,Z697,Z697⟩,(R (R Z1602 u91 91) u127 127),(R u63 Z2399 63),Z3713⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3909,(R u1 Z45 1),(R u1 Z45 1)⟩,Z930,(R Z1866 u108 108),Z2676⟩,⟨⟨(R Z298 u69 69),Z3990,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1156 85),Z2046,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u27 Z531 27),Z4082,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1447,(R u101 Z2311 101),Z3524⟩,⟨Z754,Z1656,Z2437,Z3761⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3930,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u28 Z1007 28),(R u37 Z1906 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z400,Z4006,Z400,Z400⟩,(R u56 Z1201 56),Z2128,(R Z3182 u64 64)⟩,⟨⟨Z592,Z4103,Z592,Z592⟩,Z1517,Z2346,Z3594⟩,⟨Z791,Z1729,(R u57 Z2490 57),Z3791⟩⟩,⟨⟨⟨Z154,Z3949,Z154,Z154⟩,(R u85 Z1064 85),(R u37 Z1960 37),(R u56 Z2812 56)⟩,⟨⟨Z472,Z4027,Z472,Z472⟩,Z1296,(R Z2195 u59 59),Z3317⟩,⟨⟨Z648,Z4122,Z648,Z648⟩,Z1543,Z2372,Z3653⟩,⟨Z813,Z1782,(R Z2615 u59 59),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3896,(R u65 Z23 65),(R u65 Z23 65)⟩,Z896,Z1839,Z2655⟩,⟨⟨Z187,Z3974,Z187,Z187⟩,(R u85 Z1107 85),(R u56 Z2021 56),(R u57 Z2926 57)⟩,⟨⟨Z503,Z4068,Z503,Z503⟩,(R u28 (R u27 Z1400 27) 28),Z2236,Z3458⟩,⟨⟨Z716,Z4149,Z716,Z716⟩,Z1608,Z2409,Z3719⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3916,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u27 Z945 27),(R u37 (R Z1888 u5 5) 37),Z2683⟩,⟨⟨Z331,Z3994,Z331,Z331⟩,(R u85 Z1166 85),Z2055,(R u122 Z3089 122)⟩,⟨⟨Z543,Z4086,Z543,Z543⟩,(R u85 Z1481 85),Z2330,Z3545⟩,⟨Z773,(R u37 (R u1 Z1666 1) 37),(R Z2458 u64 64),Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3934,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1027,(R u37 Z1911 37),(R u56 Z2764 56)⟩,⟨⟨Z405,Z4012,Z405,Z405⟩,Z1214,(R Z2141 u58 58),(R u63 Z3231 63)⟩,⟨⟨(R Z613 u108 108),Z4107,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1521,Z2356,Z3619⟩,⟨Z796,Z1749,Z2548,Z3828⟩⟩,⟨⟨⟨Z160,Z3953,Z160,Z160⟩,(R u85 Z1069 85),(R u37 Z1971 37),(R u63 Z2823 63)⟩,⟨⟨Z477,Z4035,Z477,Z477⟩,Z1305,(R (R Z2218 u105 105) u108 108),Z3325⟩,⟨⟨(R Z668 u69 69),Z4127,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1553,Z2379,Z3660⟩,⟨Z817,Z1791,Z2630,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3900,(R u65 Z31 65),(R u65 Z31 65)⟩,Z904,Z1844,(R u56 Z2660 56)⟩,⟨⟨Z261,Z3979,Z261,Z261⟩,(R u85 Z1112 85),Z2026,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z510,Z4072,Z510,Z510⟩,(R u28 (R u27 Z1404 27) 28),Z2240,Z3475⟩,⟨⟨Z721,Z4157,Z721,Z721⟩,Z1641,Z2417,Z3735⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3921,(R u65 Z69 65),(R u65 Z69 65)⟩,Z969,(R u101 Z1892 101),Z2693⟩,⟨⟨Z343,Z3998,Z343,Z343⟩,(R u85 Z1170 85),(R u57 Z2067 57),(R u57 Z3112 57)⟩,⟨⟨Z556,Z4090,Z556,Z556⟩,Z1504,Z2336,Z3569⟩,⟨Z777,(R u101 (R u65 Z1692 65) 101),Z2469,Z3776⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3940,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1037 u92 92),(R u101 Z1934 101),(R u56 Z2768 56)⟩,⟨⟨Z429,Z4019,Z429,Z429⟩,Z1225,(R (R Z2165 u105 105) u108 108),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4112,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1532,Z2362,Z3639⟩,⟨Z805,Z1754,(R Z2565 u58 58),Z3833⟩⟩,⟨⟨⟨Z175,Z3959,Z175,Z175⟩,(R u21 Z1077 21),(R u101 Z1985 101),(R u56 Z2862 56)⟩,⟨⟨Z486,Z4039,Z486,Z486⟩,(R u28 (R u27 Z1346 27) 28),Z2224,Z3331⟩,⟨⟨Z672,Z4133,Z672,Z672⟩,(R u63 Z1562 63),(R u63 Z2385 63),Z3668⟩,⟨Z821,Z1800,(R Z2643 u113 113),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3905,(R u1 Z37 1),(R u1 Z37 1)⟩,Z923,Z1854,(R u56 Z2665 56)⟩,⟨⟨Z290,Z3984,Z290,Z290⟩,(R u21 Z1133 21),(R u56 Z2031 56),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z521,Z4077,Z521,Z521⟩,(R u28 Z1409 28),Z2276,Z3501⟩,⟨Z745,Z1652,(R Z2432 u127 127),Z3756⟩⟩,⟨⟨⟨Z88,Z3926,Z88,Z88⟩,Z989,(R u101 Z1898 101),Z2700⟩,⟨⟨Z385,Z4002,Z385,Z385⟩,(R u56 Z1192 56),(R u57 Z2080 57),Z3166⟩,⟨⟨Z565,Z4097,Z565,Z565⟩,Z1512,Z2342,Z3577⟩,⟨Z784,Z1724,(R Z2483 u108 108),Z3784⟩⟩,⟨⟨⟨Z141,Z3944,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1940 101),(R Z2802 u120 120)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4023,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u57 (R u27 Z1248 27) 57),Z2181,Z3306⟩,⟨⟨(R Z639 u5 5),Z4117,(R Z639 u5 5),(R Z639 u5 5)⟩,Z1539,Z2368,Z3645⟩,⟨Z809,Z1770,Z2594,Z3858⟩⟩,⟨⟨⟨Z179,Z3964,Z179,Z179⟩,(R u21 Z1082 21),(R u101 Z1996 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z492,Z4043,Z492,Z492⟩,(R u27 Z1353 27),Z2228,Z3339⟩,⟨⟨Z683,Z4138,Z683,Z683⟩,(R u63 (R u27 Z1571 27) 63),(R u63 Z2390 63),Z3707⟩,⟨Z830,Z1811,Z2647,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z862 65) 85),Z1819,(R u56 Z2652 56)⟩,⟨⟨Z184,Z3971,Z184,Z184⟩,(R u85 Z1104 85),Z2016,(R u57 Z2923 57)⟩,⟨⟨Z500,Z4065,Z500,Z500⟩,(R u28 (R u27 Z1397 27) 28),Z2233,Z3415⟩,⟨⟨Z698,Z4145,Z698,Z698⟩,(R (R Z1604 u91 91) u127 127),(R u63 Z2401 63),Z3715⟩⟩,⟨⟨⟨Z61,Z3910,Z61,Z61⟩,Z932,(R Z1868 u108 108),Z2677⟩,⟨⟨Z305,Z3991,Z305,Z305⟩,(R u85 Z1157 85),Z2048,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u27 Z532 27),Z4083,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u21 Z1449 21),(R u101 Z2317 101),Z3525⟩,⟨Z762,(R Z1657 u92 92),Z2439,Z3762⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3931,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1016,(R u37 Z1907 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z401,Z4007,Z401,Z401⟩,(R u56 Z1202 56),Z2135,(R Z3183 u58 58)⟩,⟨⟨Z593,Z4104,Z593,Z593⟩,Z1518,Z2347,Z3598⟩,⟨Z792,Z1732,Z2511,Z3816⟩⟩,⟨⟨⟨Z156,Z3950,Z156,Z156⟩,(R u85 Z1065 85),(R u37 Z1961 37),(R u56 Z2813 56)⟩,⟨⟨Z474,Z4029,Z474,Z474⟩,(R u28 Z1299 28),(R Z2196 u59 59),Z3318⟩,⟨⟨Z651,Z4124,Z651,Z651⟩,Z1544,Z2374,Z3654⟩,⟨Z814,Z1785,(R Z2616 u59 59),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3897,(R u65 Z25 65),(R u65 Z25 65)⟩,Z898,Z1841,Z2656⟩,⟨⟨Z190,Z3975,Z190,Z190⟩,(R u85 Z1108 85),Z2022,(R u57 Z2927 57)⟩,⟨⟨Z504,Z4069,Z504,Z504⟩,(R u28 (R u27 Z1401 27) 28),Z2237,Z3462⟩,⟨⟨Z718,Z4151,Z718,Z718⟩,(R Z1630 u64 64),Z2412,Z3721⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3918,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u27 Z954 27),(R u101 Z1889 101),Z2687⟩,⟨⟨Z333,Z3995,Z333,Z333⟩,(R u85 Z1167 85),(R Z2058 u120 120),(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨Z545,Z4087,Z545,Z545⟩,(R u85 Z1487 85),Z2332,Z3551⟩,⟨Z774,(R u37 (R u1 Z1672 1) 37),(R Z2459 u64 64),Z3773⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3935,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1028,(R u37 Z1913 37),(R u56 Z2765 56)⟩,⟨⟨Z406,Z4013,Z406,Z406⟩,Z1216,(R Z2142 u58 58),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4108,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1527,Z2358,Z3620⟩,⟨Z797,Z1751,Z2551,Z3829⟩⟩,⟨⟨⟨Z162,Z3954,Z162,Z162⟩,(R u85 Z1073 85),(R u37 Z1972 37),(R u63 Z2824 63)⟩,⟨⟨Z478,Z4036,Z478,Z478⟩,(R Z1313 u58 58),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3327⟩,⟨⟨(R Z669 u69 69),Z4128,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u63 Z1557 63),Z2380,Z3661⟩,⟨Z818,Z1796,Z2639,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3901,(R u65 Z32 65),(R u65 Z32 65)⟩,Z906,Z1845,Z2661⟩,⟨⟨Z262,Z3981,Z262,Z262⟩,Z1129,(R u56 Z2028 56),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z512,Z4073,Z512,Z512⟩,(R u28 Z1405 28),Z2241,Z3488⟩,⟨⟨Z723,Z4158,Z723,Z723⟩,Z1646,Z2421,Z3737⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3922,(R u65 Z70 65),(R u65 Z70 65)⟩,Z972,(R u101 Z1894 101),(R Z2694 u120 120)⟩,⟨⟨Z344,Z3999,Z344,Z344⟩,Z1180,(R u57 Z2070 57),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z559 u91 91),Z4092,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1506,Z2339,Z3570⟩,⟨Z779,(R u101 (R u65 Z1698 65) 101),Z2475,Z3778⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3941,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1039 u92 92),(R u101 Z1935 101),Z2770⟩,⟨⟨(R u65 Z434 65),Z4020,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1231 u120 120),Z2170,(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z619,Z4114,Z619,Z619⟩,Z1533,Z2365,Z3641⟩,⟨Z806,Z1761,(R Z2566 u58 58),Z3835⟩⟩,⟨⟨⟨Z176,Z3961,Z176,Z176⟩,(R u21 Z1078 21),(R u101 Z1986 101),(R u56 Z2865 56)⟩,⟨⟨Z488,Z4040,Z488,Z488⟩,(R u28 (R u27 Z1347 27) 28),Z2225,Z3333⟩,⟨⟨Z674,Z4134,Z674,Z674⟩,(R u63 Z1563 63),Z2387,Z3670⟩,⟨Z822,Z1801,(R (R Z2644 u113 113) u123 123),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3906,(R u1 Z38 1),(R u1 Z38 1)⟩,Z924,Z1857,(R u56 Z2666 56)⟩,⟨⟨Z291,Z3987,Z291,Z291⟩,(R u21 Z1140 21),Z2033,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u27 Z522 27),Z4079,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u28 Z1410 28),(R u37 Z2278 37),Z3506⟩,⟨Z747,(R Z1653 u92 92),(R Z2434 u127 127),Z3758⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3927,(R u1 Z92 1),(R u1 Z92 1)⟩,Z990,(R u101 Z1901 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z386,Z4003,Z386,Z386⟩,(R u56 Z1197 56),Z2117,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z566,Z4098,Z566,Z566⟩,Z1513,Z2343,Z3578⟩,⟨Z786,Z1726,(R Z2484 u108 108),Z3786⟩⟩,⟨⟨⟨Z148,Z3946,Z148,Z148⟩,(R u85 Z1060 85),(R u101 Z1941 101),(R Z2803 u120 120)⟩,⟨⟨Z459,Z4024,Z459,Z459⟩,(R u57 (R u27 Z1251 27) 57),(R Z2191 u59 59),Z3309⟩,⟨⟨(R Z643 u5 5),Z4118,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1540,Z2369,Z3649⟩,⟨Z810,Z1771,Z2604,Z3859⟩⟩,⟨⟨⟨Z180,Z3966,Z180,Z180⟩,(R u21 Z1083 21),(R u101 Z1997 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z496,Z4044,Z496,Z496⟩,(R u27 Z1358 27),Z2229,Z3341⟩,⟨⟨Z687,Z4139,Z687,Z687⟩,(R u63 (R u27 Z1572 27) 63),(R u63 Z2392 63),Z3708⟩,⟨(R u21 (R u1 Z836 1) 21),Z1813,(R u56 Z2648 56),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z868 65) 85),Z1821,(R u56 Z2653 56)⟩,⟨⟨Z185,Z3972,Z185,Z185⟩,(R u85 Z1105 85),(R u56 Z2017 56),(R u57 Z2924 57)⟩,⟨⟨Z501,Z4066,Z501,Z501⟩,(R u28 (R u27 Z1398 27) 28),Z2234,Z3447⟩,⟨⟨Z700,Z4146,Z700,Z700⟩,(R (R Z1605 u91 91) u127 127),(R u63 Z2402 63),Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3913,(R u65 Z63 65),(R u65 Z63 65)⟩,Z934,(R Z1869 u108 108),Z2681⟩,⟨⟨Z308,Z3992,Z308,Z308⟩,(R u85 Z1158 85),Z2050,Z3052⟩,⟨⟨Z539,Z4084,Z539,Z539⟩,Z1470,(R (R Z2325 u105 105) u125 125),Z3530⟩,⟨Z771,(R Z1658 u92 92),(R Z2456 u64 64),Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3932,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1021,(R u37 Z1908 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z403,Z4008,Z403,Z403⟩,Z1203,(R Z2138 u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z596,Z4105,Z596,Z596⟩,Z1519,Z2348,Z3613⟩,⟨Z793,Z1734,Z2541,Z3826⟩⟩,⟨⟨⟨Z157,Z3951,Z157,Z157⟩,(R u85 Z1066 85),(R u37 Z1969 37),(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨Z475,Z4031,Z475,Z475⟩,(R u28 Z1300 28),Z2214,Z3321⟩,⟨⟨Z657,Z4125,Z657,Z657⟩,Z1545,Z2376,Z3656⟩,⟨Z815,Z1787,(R Z2618 u59 59),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3898,(R u65 Z26 65),(R u65 Z26 65)⟩,Z901,Z1842,(R u56 Z2658 56)⟩,⟨⟨Z247,Z3976,Z247,Z247⟩,(R u85 Z1109 85),(R u56 Z2023 56),(R u57 Z2928 57)⟩,⟨⟨Z506,Z4070,Z506,Z506⟩,(R u28 (R u27 Z1402 27) 28),Z2238,Z3463⟩,⟨⟨Z719,Z4152,Z719,Z719⟩,Z1634,Z2413,Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3919,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u27 Z956 27),(R u101 Z1890 101),Z2688⟩,⟨⟨Z334,Z3996,Z334,Z334⟩,(R u85 Z1168 85),(R Z2060 u120 120),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z547,Z4088,Z547,Z547⟩,(R (R Z1496 u89 89) u125 125),Z2333,Z3566⟩,⟨Z775,(R u37 (R u1 Z1677 1) 37),(R Z2460 u64 64),Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3937,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1034,(R u101 Z1932 101),(R u56 Z2766 56)⟩,⟨⟨(R u1 Z408 1),Z4014,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1219,(R Z2143 u58 58),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4109,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1529,Z2359,Z3632⟩,⟨Z798,Z1752,(R Z2562 u58 58),Z3830⟩⟩,⟨⟨⟨Z172,Z3956,Z172,Z172⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1974 37),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z479,Z4037,Z479,Z479⟩,(R u122 Z1333 122),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3328⟩,⟨⟨(R Z670 u69 69),Z4130,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u27 Z1559 27),Z2381,Z3663⟩,⟨Z819,Z1797,(R (R Z2641 u113 113) u123 123),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3903,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z920,Z1850,Z2663⟩,⟨⟨Z284,Z3982,Z284,Z284⟩,(R u21 Z1130 21),Z2029,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z516,Z4074,Z516,Z516⟩,(R u28 Z1406 28),Z2242,Z3491⟩,⟨⟨Z724,Z4159,Z724,Z724⟩,Z1647,Z2426,Z3739⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3923,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z983 u91 91),(R u101 Z1895 101),(R Z2696 u120 120)⟩,⟨⟨(R Z349 u69 69),Z4000,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1182,(R u57 Z2074 57),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z562 u91 91),Z4093,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1507,Z2340,Z3572⟩,⟨Z780,Z1712,Z2476,Z3780⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3942,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1040 u92 92),(R u101 Z1936 101),Z2771⟩,⟨⟨(R u65 Z437 65),Z4021,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1232 u120 120),Z2171,Z3302⟩,⟨⟨Z621,Z4115,Z621,Z621⟩,Z1537,Z2366,Z3642⟩,⟨Z807,Z1763,(R Z2567 u58 58),Z3840⟩⟩,⟨⟨⟨Z177,Z3962,Z177,Z177⟩,(R u21 Z1080 21),(R u101 Z1987 101),(R u56 Z2866 56)⟩,⟨⟨Z489,Z4041,Z489,Z489⟩,(R u28 (R u27 Z1349 27) 28),Z2226,Z3335⟩,⟨⟨Z677,Z4135,Z677,Z677⟩,(R u63 (R u27 Z1566 27) 63),(R u63 Z2388 63),Z3680⟩,⟨Z823,Z1808,(R Z2645 u123 123),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3907,(R u1 Z43 1),(R u1 Z43 1)⟩,Z925,Z1863,Z2667⟩,⟨⟨(R Z296 u69 69),Z3988,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1142 21),Z2042,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u27 Z528 27),Z4080,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u28 Z1411 28),Z2299,Z3517⟩,⟨Z749,(R Z1654 u92 92),Z2435,Z3759⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3928,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u28 Z991 28),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z397,Z4004,Z397,Z397⟩,(R u56 Z1198 56),Z2122,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u28 Z577 28),Z4099,(R u28 Z577 28),(R u28 Z577 28)⟩,Z1515,Z2344,Z3579⟩,⟨Z787,Z1727,(R Z2486 u108 108),Z3787⟩⟩,⟨⟨⟨Z150,Z3947,Z150,Z150⟩,(R u85 Z1061 85),Z1958,Z2806⟩,⟨⟨Z466,Z4025,Z466,Z466⟩,Z1288,(R Z2193 u59 59),(R (R Z3311 u120 120) u127 127)⟩,⟨⟨Z645,Z4119,Z645,Z645⟩,Z1541,Z2370,Z3651⟩,⟨Z811,Z1773,Z2606,Z3860⟩⟩,⟨⟨⟨Z181,Z3968,Z181,Z181⟩,(R u21 Z1085 21),(R u101 Z1998 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z497,Z4045,Z497,Z497⟩,(R (R u27 Z1367 27) u59 59),Z2230,Z3351⟩,⟨⟨Z694,Z4141,Z694,Z694⟩,Z1582,(R u63 Z2394 63),Z3710⟩,⟨(R u21 (R u1 Z842 1) 21),Z1814,Z2649,Z3882⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
