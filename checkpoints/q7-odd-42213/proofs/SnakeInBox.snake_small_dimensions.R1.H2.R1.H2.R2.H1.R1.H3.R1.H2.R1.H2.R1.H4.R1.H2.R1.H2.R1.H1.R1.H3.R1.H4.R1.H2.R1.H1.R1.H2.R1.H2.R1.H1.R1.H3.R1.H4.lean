import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2695758 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15301640278) (lf 286725) (lf 286725)) (lf 8120606761) (lf 52232909938719) (lf 3309881)) (node (lf 14295474325) (lf 106115557105825) (lf 16712016041) (lf 3211631)) (node (lf 1368227) (lf 7315628109) (lf 9445818463007429755056) (lf 10469687324)) (node (lf 15906349229) (lf 121510599237829) (lf 1153060609606779068) (lf 131952670539816))) (node (node (node (lf 13221601413) (lf 138553766936676) (lf 13221601413) (lf 13221601413)) (lf 68723570860061) (lf 141302345441489) (lf 3408201)) (node (lf 1269787) (lf 1728707) (lf 62129722662989) (lf 3424633)) (node (lf 125906229436549) (lf 5436465167) (lf 2056371) (lf 704542)) (node (lf 8781505959783715618958) (lf 136354476007636) (lf 141303956250817) (lf 12885450816))) (node (node (lf 42333143965709) (lf 139100906021045) (lf 125909316706469) (lf 3473749)) (node (lf 8117414157133615939732) (lf 1026937276495052932) (lf 8855504637150434525356) (lf 3408255)) (node (lf 128104447385737) (lf 53331750412361) (lf 8121147479) (lf 1597603)) (node (lf 132503030833321) (lf 68725987057741) (lf 3383707) (lf 704579))) (node (node (lf 7674638247921714299016) (lf 4362592315) (lf 1908841) (lf 3473761)) (node (lf 53330676293649) (lf 12175328519692063703106) (lf 62129856716849) (lf 9664380944)) (node (lf 1532067) (lf 1080978823360118928) (lf 16980598971) (lf 16107462768)) (node (lf 1482805) (lf 139103322218653) (lf 3162411) (lf 15033172040)))) (node (node (node (node (lf 1597573) (lf 16643981398) (lf 1597573) (lf 1597573)) (lf 4228358203) (lf 15034212558) (lf 3326269)) (node (lf 99516339626117) (lf 1153027620231151792) (lf 136905372803241) (lf 3342703)) (node (lf 55528357437477) (lf 14832771277) (lf 1007735) (lf 131951865233436)) (node (lf 7449485359) (lf 972894631594852500) (lf 1720442135784570974) (lf 12080144436))) (node (node (node (lf 7231862348606289805445) (lf 16644923512) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35738221912093) (lf 9445746397715736690848) (lf 3162443)) (node (lf 10404369013426366930962) (lf 55530505183301) (lf 62129722466349) (lf 3539321)) (node (lf 8412526040113556504708) (lf 7449731087) (lf 137454121795762) (lf 16107044894)) (node (lf 35737416605713) (lf 14832853203) (lf 1157563659344150720) (lf 12885606464))) (node (node (lf 95118293082253) (lf 139101174472885) (lf 1062977070778040484) (lf 3408215)) (node (lf 10551960982613844549658) (lf 47834057990151) (lf 7584211023) (lf 3539327)) (node (lf 1044931881915957384) (lf 62127843418185) (lf 141303956185305) (lf 14228414548)) (node (lf 132504104607913) (lf 68725718556701) (lf 3178773) (lf 15301640259))) (node (node (lf 3422724115) (lf 4228243487) (lf 66527500738633) (lf 3309923)) (node (lf 106113677893777) (lf 1925325) (lf 13577312605488242360368) (lf 136349106503696)) (node (lf 4094042157) (lf 6107619411) (lf 14020088513050675347548) (lf 16912769148)) (node (lf 3557072917) (lf 9298167940976811344076) (lf 3309867) (lf 16107044936)))) (node (node (node (node (lf 4630683653) (lf 15772418144) (lf 4630683653) (lf 4630683653)) (lf 16845873339) (lf 12986944728738600452128) (lf 3473729)) (node (lf 1220745) (lf 1153027620096835744) (lf 876643) (lf 3457393)) (node (lf 55528894275589) (lf 15906480325) (lf 1007699) (lf 1335326)) (node (lf 12819243183) (lf 1540282755446358086) (lf 1720439936224313406) (lf 12080300084))) (node (node (node (lf 40134925950981) (lf 138554572243056) (lf 40134925950981) (lf 40134925950981)) (lf 68723570810909) (lf 1876195) (lf 3293515)) (node (lf 1286173) (lf 55531042086981) (lf 110016824868412175078228012) (lf 3391869)) (node (lf 1384615) (lf 16040730831) (lf 8121131061) (lf 11275624488)) (node (lf 62125695639569) (lf 53332555817045) (lf 3252619) (lf 15772155968))) (node (node (lf 43432789811215) (lf 103915996946589) (lf 16040927399) (lf 3539287)) (node (lf 35736342749213) (lf 57729259987013) (lf 16175194287) (lf 10939924496)) (node (lf 10994736881380318609442) (lf 62127843385361) (lf 140754200363224) (lf 15033720928)) (node (lf 8855301943827497320616) (lf 105181121517887267174711324) (lf 3293467) (lf 16107044931))) (node (node (lf 29139004465157) (lf 1581121) (lf 66528037642281) (lf 3424613)) (node (lf 15101075617) (lf 1794243) (lf 141303419363537) (lf 10940022812)) (node (lf 7315365933) (lf 1744981) (lf 14020088509751603462204) (lf 13087604776)) (node (lf 99517749035156) (lf 53332690034775) (lf 3375413) (lf 123159530176596)))) (node (node (node (node (lf 10000343173) (lf 15301697636) (lf 10000343173) (lf 10000343173)) (lf 1548349) (lf 1585320401323032608) (lf 3227973)) (node (lf 1777801) (lf 680003) (lf 1925347) (lf 3506547)) (node (lf 125906229469349) (lf 15906480269) (lf 679987) (lf 548894)) (node (lf 11745419407) (lf 136904298930389) (lf 141304224686305) (lf 15772057652))) (node (node (lf 11342585993) (lf 106115557187765) (lf 107598678076773038304280644) (lf 3293521)) (node (lf 33537050976269) (lf 125907840311429) (lf 139104396091597) (lf 3506557)) (node (lf 3288670217) (lf 13893165199) (lf 7852564565) (lf 12886237248)) (node (lf 132503030849705) (lf 51133398294557) (lf 3416479) (lf 589891))) (node (node (lf 82209907429028706310520840) (lf 7084401006900703232156) (lf 130857454813350) (lf 3318163)) (node (lf 53330676293663) (lf 12101532530700077023300) (lf 1974385) (lf 9664225296)) (node (lf 1925293) (lf 132505178595473) (lf 8389615675) (lf 1925155)) (node (lf 11289668610479358230546) (lf 123709890928845) (lf 3440927) (lf 16912449603))) (node (node (lf 10182836931262867980292) (lf 106115691421873) (lf 16712016101) (lf 3178861)) (node (lf 303139) (lf 6241787981) (lf 9445818464107210014896) (lf 10469531676)) (node (lf 15906250925) (lf 12544308438262509879316) (lf 141304224522429) (lf 123156577386536)) (node (lf 1564839) (lf 53332690001951) (lf 3506485) (lf 131955623329876))))) (node (node (node (node (node (lf 286739) (lf 876630) (lf 286739) (lf 286739)) (lf 8120705065) (lf 6376054863) (lf 3326265)) (node (lf 12147925125) (lf 141300197728433) (lf 136905372803301) (lf 3244399)) (node (lf 1466531) (lf 7315496973) (lf 974965) (lf 123155772080156)) (node (lf 15906218125) (lf 121510330671253) (lf 1139548160517701820) (lf 136350717116456))) (node (node (node (lf 11074183301) (lf 16107044971) (lf 11074183301) (lf 11074183301)) (lf 35738221977645) (lf 141302345441441) (lf 3424585)) (node (lf 17044376608787) (lf 1859779) (lf 62129722662957) (lf 3449251)) (node (lf 6641602578041397330052) (lf 6375989319) (lf 1859795) (lf 15033171998)) (node (lf 1450033) (lf 6376104027) (lf 141303956119745) (lf 13087801408))) (node (node (lf 9887797121271134789636) (lf 139100906021021) (lf 128108474179749) (lf 3490133)) (node (lf 8117414157133615939724) (lf 1630279) (lf 9298240007368015970476) (lf 3441023)) (node (lf 792726454291169416) (lf 62127843434569) (lf 974935) (lf 589859)) (node (lf 106114751766673) (lf 68725987057693) (lf 3244301) (lf 1597526))) (node (node (lf 7674638256168252850316) (lf 4362592303) (lf 66528037642341) (lf 3490145)) (node (lf 10805813393) (lf 1695949) (lf 62129722499121) (lf 123154966773776)) (node (lf 1053944579064430754) (lf 1728595) (lf 1135045110511911098) (lf 16643981347)) (node (lf 3557187605) (lf 139103053717709) (lf 3195179) (lf 15301640264)))) (node (node (node (node (lf 13020446852) (lf 16912449622) (lf 13020446852) (lf 13020446852)) (lf 12819341499) (lf 14967062734) (lf 3350935)) (node (lf 117110136348821) (lf 1153027620231151776) (lf 1117024664621449384) (lf 3375473)) (node (lf 29139809902597) (lf 15906513101) (lf 974931) (lf 136349911810076)) (node (lf 7449600047) (lf 990909030104334484) (lf 1720442135784570942) (lf 13087703092))) (node (node (node (lf 4764803079) (lf 16912449643) (lf 4764803079) (lf 4764803079)) (lf 68723839311917) (lf 9445746396616225063072) (lf 3195211)) (node (lf 12483526811) (lf 55531042054213) (lf 68726792429645) (lf 3187075)) (node (lf 1368103) (lf 100949364644900102929432590) (lf 8389599349) (lf 16643981342)) (node (lf 62126769446957) (lf 16846135515) (lf 1157563658807279808) (lf 123158187999296))) (node (node (lf 95118293049477) (lf 106115557073053) (lf 1044961022799544484) (lf 3424599)) (node (lf 10551960982613844549646) (lf 12027628456416746422278) (lf 7584210991) (lf 85771570872336)) (node (lf 1044931881915941000) (lf 62128917192781) (lf 17181909224) (lf 704547)) (node (lf 132503030800529) (lf 68725718491165) (lf 3277077) (lf 15302418532))) (node (node (lf 1220629) (lf 12953575611) (lf 66527500738601) (lf 3342691)) (node (lf 123708011454621) (lf 1695939) (lf 13577312604388730732592) (lf 138548129792016)) (node (lf 3288702989) (lf 5839151123) (lf 14020088513050675347516) (lf 98967321215016)) (node (lf 93091568025196665124454420) (lf 8265136760400524181660) (lf 3326251) (lf 16643981384)))) (node (node (node (node (lf 4630814725) (lf 131956428636256) (lf 4630814725) (lf 4630814725)) (lf 12819325083) (lf 1585320401457348640) (lf 3506497)) (node (lf 1777813) (lf 1597507) (lf 1007723) (lf 3482023)) (node (lf 99517413531813) (lf 13758931085) (lf 1007667) (lf 11274616862)) (node (lf 11879702671) (lf 1540295950055694418) (lf 141304224751857) (lf 123157382692916))) (node (node (node (lf 40134926016521) (lf 138555109113976) (lf 40134926016521) (lf 40134926016521)) (lf 68723570745373) (lf 1876069) (lf 3342667)) (node (lf 51129237069845) (lf 55531042021381) (lf 139104396091621) (lf 3416479)) (node (lf 1433767) (lf 14027448463) (lf 8389566565) (lf 12080021539)) (node (lf 62126769446929) (lf 68725987057755) (lf 3326211) (lf 131954281152576))) (node (node (lf 13825605775) (lf 139100905971885) (lf 15637995687) (lf 3359067)) (node (lf 53328528793629) (lf 57729796874311) (lf 132507191861423) (lf 92368640737296)) (node (lf 1433773) (lf 62128917192721) (lf 2056315) (lf 15301640227)) (node (lf 8855234388183685070992) (lf 123709890978005) (lf 3326235) (lf 16107724912))) (node (node (lf 46731190509573) (lf 35738356260897) (lf 62129453998121) (lf 3457381)) (node (lf 123708011454609) (lf 1925339) (lf 132507057660081) (lf 92369446043676)) (node (lf 11879686309) (lf 51132995510293) (lf 141304224768221) (lf 11274879016)) (node (lf 846776247694688404) (lf 6510338139) (lf 3391797) (lf 125358553464916)))) (node (node (node (node (lf 11074084997) (lf 15772450916) (lf 11074084997) (lf 11074084997)) (lf 35738222026805) (lf 141302345474265) (lf 3260741)) (node (lf 14563942549) (lf 811075) (lf 2056427) (lf 3252619)) (node (lf 125905424130181) (lf 1695823) (lf 111830139851395718072385586) (lf 1597470)) (node (lf 16040452263) (lf 15101272277) (lf 141304224686273) (lf 131953475846196))) (node (node (lf 92368641532036) (lf 106115557187741) (lf 107598678076773038304280612) (lf 3375445)) (node (lf 85837127663781805736280076) (lf 125908377182341) (lf 139104396091565) (lf 3539325)) (node (lf 7046832169) (lf 16040845519) (lf 7852564533) (lf 548899)) (node (lf 106114751783057) (lf 53332555767885) (lf 3449251) (lf 1597512))) (node (node (lf 82209907429036952849055752) (lf 9298023808194401632412) (lf 127558517047462) (lf 3375457)) (node (lf 35736342732817) (lf 12101532526851584983048) (lf 62129856946281) (lf 13087408144)) (node (lf 1433763) (lf 132506252353741) (lf 1007707) (lf 1335403)) (node (lf 1482931) (lf 139103322218709) (lf 3522847) (lf 16913031292))) (node (node (lf 10182981046450943836164) (lf 106115691421857) (lf 15638241449) (lf 3195245)) (node (lf 417827) (lf 7315529805) (lf 8892402629997261095088) (lf 13087506460)) (node (lf 12684992677) (lf 12544308434414017740820) (lf 139104127525053) (lf 125355600674856)) (node (lf 12752142502) (lf 6510338127) (lf 3522869) (lf 136353669906516))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1925206) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 171531867521064) (lf 6376054815) (lf 3178813)) (node (lf 14295408773) (lf 141300197728417) (lf 132506789388457) (lf 3285391)) (node (lf 1859747) (lf 100344827939109294114897932) (lf 1007733) (lf 125354795368476)) (node (lf 8707709976289488437388) (lf 990910679573217476) (lf 1153060608667254972) (lf 138549740404776))) (node (node (node (lf 13221666949) (lf 16108052592) (lf 13221666949) (lf 13221666949)) (lf 35738221977629) (lf 9445746397716005191840) (lf 3457353)) (node (lf 32437673631771) (lf 1613893) (lf 68727060930637) (lf 3473785)) (node (lf 8412490009117514285188) (lf 7449731143) (lf 1859763) (lf 15301640222)) (node (lf 62125695688745) (lf 8255152219) (lf 141303419248833) (lf 12885491776))) (node (node (lf 86321394720901) (lf 106115557138605) (lf 130307497435301) (lf 3539285)) (node (lf 8117414157133615890572) (lf 47834058006599) (lf 9298226494919463764140) (lf 3473791)) (node (lf 1044931881915957412) (lf 62128917192783) (lf 2039929) (lf 1335368)) (node (lf 132504104607917) (lf 68725718556749) (lf 3375377) (lf 15033172035))) (node (node (lf 7674638256168252850312) (lf 4362592287) (lf 62129454227529) (lf 3514795)) (node (lf 12953329821) (lf 1679555) (lf 13577312605488510992464) (lf 125353990062096)) (node (lf 1417261) (lf 5839167571) (lf 2072701) (lf 16644333688)) (node (lf 33538661834773) (lf 121510330736797) (lf 3244331) (lf 876616)))) (node (node (node (node (lf 1089541) (lf 125359358771296) (lf 1089541) (lf 1089541)) (lf 12685107379) (lf 1843297) (lf 3375425)) (node (lf 117110136283269) (lf 9445602264933595480224) (lf 893035) (lf 3408241)) (node (lf 55528894308389) (lf 14027432077) (lf 974899) (lf 138548935098396)) (node (lf 7449468943) (lf 990910679573102740) (lf 1720442135784439870) (lf 12080185396))) (node (node (node (lf 1122313) (lf 16913358972) (lf 1122313) (lf 1122313)) (lf 68723839311901) (lf 1859683) (lf 3244363)) (node (lf 14631010459) (lf 46734143692805) (lf 68726792429613) (lf 3219847)) (node (lf 11745435815) (lf 14027448519) (lf 8121131109) (lf 16912449566)) (node (lf 35737416572945) (lf 9224371956933029675162) (lf 1157561459784024256) (lf 125357211287616))) (node (node (lf 17043571204103) (lf 139101174472877) (lf 1062975421309026468) (lf 3473751)) (node (lf 1318945) (lf 13826056386) (lf 13503521126143666798638) (lf 9663922192)) (node (lf 368675) (lf 62128917192777) (lf 17181909208) (lf 1335382)) (node (lf 132504104607889) (lf 105180088500219139439820828) (lf 3326229) (lf 1597547))) (node (node (lf 46731190509587) (lf 12953575599) (lf 57731139051561) (lf 3375461)) (node (lf 12953329809) (lf 1794255) (lf 141303419363565) (lf 10469228572)) (node (lf 7315267629) (lf 14698586323) (lf 14020088513050675216444) (lf 105564391079976)) (node (lf 103366241173668) (lf 9298167940976811278492) (lf 3309875) (lf 16912449608)))) (node (node (node (node (lf 78582687194285503361908741) (lf 136354475212896) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 16845856923) (lf 12986944728738600452128) (lf 3522881)) (node (lf 1319049) (lf 565315) (lf 1941739) (lf 3359091)) (node (lf 125905692598437) (lf 15906611405) (lf 811091) (lf 12080021534)) (node (lf 16040468655) (lf 1540295949585891398) (lf 141304224751841) (lf 125356405981236))) (node (node (lf 9731907717) (lf 95507501207548606221221916) (lf 59930162520133) (lf 3391821)) (node (lf 51131384569883) (lf 97926681079912863791333380) (lf 132507057823949) (lf 3441021)) (node (lf 1384489) (lf 14966972615) (lf 8389566549) (lf 12080930868)) (node (lf 106114751783081) (lf 53332555816989) (lf 3350935) (lf 136352327729216))) (node (node (lf 13825851535) (lf 139100905971869) (lf 15235342503) (lf 3178845)) (node (lf 35736342749201) (lf 44535120453641) (lf 16040714415) (lf 98965710602256)) (node (lf 1417379) (lf 101553901283135817486237712) (lf 1024123) (lf 15302156388)) (node (lf 8855301943827497320592) (lf 139103053766869) (lf 3440925) (lf 16643981379))) (node (node (lf 46732801187861) (lf 4362592289) (lf 66527500509225) (lf 3506533)) (node (lf 1008911880453062800) (lf 1053962173398220994) (lf 141303419314385) (lf 98966515908636)) (node (lf 12685025453) (lf 12544308438262509879364) (lf 141304224768189) (lf 116559507521576)) (node (lf 103366241058964) (lf 53332690001999) (lf 3424565) (lf 14227955796)))) (node (node (node (node (lf 13221568645) (lf 131956697071716) (lf 13221568645) (lf 13221568645)) (lf 68723839311931) (lf 123709890896033) (lf 3342663)) (node (lf 14563942537) (lf 1614019) (lf 1941613) (lf 3375481)) (node (lf 99517413499013) (lf 6376005711) (lf 2056419) (lf 589854)) (node (lf 12819226767) (lf 16711885013) (lf 141304224555201) (lf 136351522422836))) (node (node (lf 1155085) (lf 139101174472891) (lf 107598678058756990325784612) (lf 3391829)) (node (lf 121508719763613) (lf 954875284410613892) (lf 139104127590605) (lf 3359103)) (node (lf 89464347790445215167578120) (lf 16040714383) (lf 7852433461) (lf 1597475)) (node (lf 132504104607919) (lf 68725987057749) (lf 3482023) (lf 14227767363))) (node (node (lf 6493974569610265067656) (lf 9298010295745849426076) (lf 130857454583974) (lf 3408225)) (node (lf 53328528777233) (lf 12101532530700077023240) (lf 62129856946257) (lf 9664266256)) (node (lf 1532079) (lf 132506252353681) (lf 1007675) (lf 1925283)) (node (lf 12550840499) (lf 123709890928797) (lf 3375401) (lf 14227767368))) (node (node (lf 10537312389) (lf 141300197744829) (lf 16712081641) (lf 3260781)) (node (lf 811043) (lf 6241755205) (lf 9445818464107209818288) (lf 10469572636)) (node (lf 11611185293) (lf 102762974726246480931749908) (lf 1153060609606910172) (lf 11275165736)) (node (lf 4362510377) (lf 6510338079) (lf 3211577) (lf 138552693194836))))) (node (node (node (node (node (lf 1335429) (lf 16107044950) (lf 1335429) (lf 1335429)) (lf 1405189058732654632) (lf 15034212570) (lf 3277117)) (node (lf 14295670933) (lf 869299194305052832) (lf 136904835899561) (lf 3309935)) (node (lf 1351717) (lf 14027432133) (lf 958547) (lf 15771861020)) (node (lf 4228259887) (lf 990910679573217428) (lf 8255299679) (lf 105565196386356))) (node (node (node (lf 13221798021) (lf 16643981419) (lf 13221798021) (lf 13221798021)) (lf 68723839311925) (lf 9445746397716005126304) (lf 3490121)) (node (lf 50029859676187) (lf 46734412161093) (lf 68727060930605) (lf 3506553)) (node (lf 8412526037914533249156) (lf 5302181903) (lf 1728691) (lf 1925150)) (node (lf 62125695672361) (lf 104576584825608357357961242) (lf 1157563659344281824) (lf 116561118134336))) (node (node (lf 95117487743109) (lf 106115557138589) (lf 1062977070778040516) (lf 3359063)) (node (lf 34636831121423) (lf 47833655336967) (lf 1957999) (lf 3506559)) (node (lf 1044928033423917192) (lf 53331750395977) (lf 1693419988264583272) (lf 14227767331)) (node (lf 106114751733905) (lf 51132995575837) (lf 3522833) (lf 15033983072))) (node (node (lf 7674638256168252833928) (lf 4228341791) (lf 62129454227497) (lf 3539297)) (node (lf 15100813469) (lf 1794253) (lf 13577312605488510992432) (lf 131951059927056)) (node (lf 3288703013) (lf 6107603027) (lf 68726792364093) (lf 16912449571)) (node (lf 4094074901) (lf 139103053717661) (lf 3260715) (lf 1925192)))) (node (node (node (node (lf 1409392645) (lf 15033262176) (lf 1409392645) (lf 1409392645)) (lf 12685107355) (lf 1585320401457348688) (lf 3408193)) (node (lf 1319061) (lf 1153027620231053472) (lf 909419) (lf 3441009)) (node (lf 55528894341157) (lf 14832738501) (lf 1007715) (lf 286750)) (node (lf 11879702695) (lf 12618104422856248672326) (lf 1720442135247568958) (lf 116560312827956))) (node (node (node (lf 40134925950983) (lf 136355548954736) (lf 40134925950983) (lf 40134925950983)) (lf 68723570810925) (lf 13060772240729089523746) (lf 3260747)) (node (lf 14631256219) (lf 55530236715013) (lf 110016382146554406048989228) (lf 3375485)) (node (lf 11745435815) (lf 14966989007) (lf 8121131093) (lf 11274616867)) (node (lf 62126769446953) (lf 1810525) (lf 3227907) (lf 12885778496))) (node (node (lf 25840603766799) (lf 139101174472861) (lf 15638225063) (lf 3490135)) (node (lf 18144022470673) (lf 44535120453701) (lf 16175194319) (lf 9663963152)) (node (lf 483363) (lf 53331750363153) (lf 16712007896) (lf 15033172003)) (node (lf 7084346957107568115856) (lf 105181121531399715726917660) (lf 3277083) (lf 1925315))) (node (node (lf 46732801122323) (lf 105565935583406) (lf 66528037642313) (lf 3391845)) (node (lf 15100813457) (lf 1925327) (lf 132507192107185) (lf 10469269532)) (node (lf 4094009381) (lf 119860996235458) (lf 114852565098911132447113276) (lf 11274838056)) (node (lf 103366241173652) (lf 1826911) (lf 3326259) (lf 14227783764)))) (node (node (node (node (lf 9463472261) (lf 138553498501216) (lf 9463472261) (lf 9463472261)) (lf 9224227824150620029082) (lf 1585320401457250336) (lf 3547567)) (node (lf 1777825) (lf 581699) (lf 1958123) (lf 3391859)) (node (lf 99517145063557) (lf 14832738445) (lf 811059) (lf 12885426206)) (node (lf 12819226791) (lf 1540295950055694406) (lf 141304224751809) (lf 12080472116))) (node (node (lf 11342520453) (lf 95509714830349899919622172) (lf 55531981545509) (lf 3359055)) (node (lf 51131384602653) (lf 117111747289221) (lf 132507057823917) (lf 3473789)) (node (lf 3288670245) (lf 16040714439) (lf 8389566517) (lf 12885426211)) (node (lf 97318524493969) (lf 68725718605909) (lf 3391749) (lf 138551351017536))) (node (node (lf 44533509398543) (lf 139100905906333) (lf 130857454813382) (lf 3277149)) (node (lf 53328528793617) (lf 57729796874309) (lf 1080995317913600174) (lf 105562780467216)) (node (lf 1532077) (lf 132506252353743) (lf 8389615707) (lf 876579)) (node (lf 1466419) (lf 121510733455517) (lf 3359007) (lf 16644595832))) (node (node (lf 46732801122309) (lf 11806208975238779502624) (lf 16175145189) (lf 3539301)) (node (lf 1335331) (lf 5436448837) (lf 9445818464107210014928) (lf 105563585773596)) (node (lf 11879686285) (lf 12544200348022960848916) (lf 141304224653501) (lf 11274993704)) (node (lf 1466535) (lf 6510338135) (lf 3473717) (lf 15772319828)))) (node (node (node (node (lf 11074117765) (lf 136354743648356) (lf 11074117765) (lf 11074117765)) (lf 68723570860085) (lf 141302345474209) (lf 3375433)) (node (lf 118757994430600) (lf 1630403) (lf 68727060930661) (lf 3408249)) (node (lf 125906229502117) (lf 7449747535) (lf 2056403) (lf 14227767326)) (node (lf 16040583343) (lf 16711950553) (lf 141303956250849) (lf 138550545711156))) (node (node (lf 24740957921293) (lf 103916399665309) (lf 107598678076773038304034852) (lf 3424597)) (node (lf 8117288054694580748428) (lf 1026932878448541828) (lf 139104127590573) (lf 3383707)) (node (lf 128104447402149) (lf 1712209) (lf 991351) (lf 1335363)) (node (lf 106114751766697) (lf 53332555767837) (lf 3547567) (lf 14228676692))) (node (node (lf 7674566190327676371080) (lf 1564735) (lf 130857051930790) (lf 3440993)) (node (lf 53330676293661) (lf 12101532530700077006856) (lf 62129856913489) (lf 116557896908816)) (node (lf 1925295) (lf 1080987069898670284) (lf 16980599003) (lf 16107044899)) (node (lf 1532083) (lf 139103322218701) (lf 3424553) (lf 704584))) (node (node (lf 12147990677) (lf 106115691323553) (lf 16175145129) (lf 3309933)) (node (lf 1351843) (lf 7315497029) (lf 9445818464106941382832) (lf 116558702215196)) (node (lf 15906218149) (lf 12544308438262509764628) (lf 1153060609606910140) (lf 15771959336)) (node (lf 8120705077) (lf 6376087639) (lf 3227961) (lf 15033172054))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7d241ac0350015 0x163241bc089022e 0xd941c948398aaa 0x15a428883749077) (w 0x16f435a8641107b 0x10fc33886730b76 0x16f624f82ab08ca 0x20fe28585110b19)) (q (w 0x1a34420c6b30cdd 0x119c0d884eb087e 0x142c1c84843821a 0x91c0f74391872e) (w 0x211635f8646872f 0x1acc35848478c3e 0x15a4425c65d1093 0x1162427c413109b))) (q (q (w 0x9415f48518a4a 0x15f41c283870966 0x2ba429c36d0abe 0x83e05f80c5041e) (w 0x215628685190725 0x215e2be851f070d 0x2a42cc36506f1 0x1afc35e485b8106)) (q (w 0x163442fc6af10bb 0x15542a184050ada 0x218e424868c90c3 0x21962cb85950f55) (w 0x219440b85a30f6d 0x21a61ce87dc90cf 0xe7c3f0486b8fd6 0x1afc34e486d8fd6)))) (q (q (q (w 0x21c1c3486f8d7a 0x191c35f863a90e3 0x21d6359860e90e7 0x19f243bc6ad0c55) (w 0x3c4391467d8d0a 0x1dd41cd877890f3 0x21f635f865a90f7 0x21cc1bd487f8d7a)) (q (w 0x22061b2852f071e 0x1a562e086950a35 0x220e3f0839b0fb9 0x10f22fac6a30be9) (w 0x1acc31e48858a2a 0xddc444c65d110f 0x191a445c3650822 0x2236208887d90fa))) (q (q (w 0x184c447c6650cc5 0x1622448c277082e 0x1a8c31f48938aaa 0x225628885888c7f) (w 0x197420c4897871e 0x226e44484109133 0x1bfa440c5411101 0x58a44ec6f5010e)) (q (w 0x724148489f837e 0x1dd4043876a9143 0x229635f868a9147 0x229e3ce80870ff5) (w 0x1a32454c4b30b09 0x21c3fc48ab8d66 0x196c20b48ad8f36 0x17a432c8630915f))))) (q (q (q (q (w 0x22ce0a882e11163 0xc9e1938329112d 0x160244bc1c90511 0x141c1bf48b58492) (w 0x16d42f5437786ee 0x17ae319837f82a2 0xd9420b888906f5 0x22e62b08162916f)) (q (w 0x227403f80810f1d 0x22ee1f38386913b 0x58a45ec1db03dd 0x1acc2f948bf82e6) (w 0x1d943eb800a8be7 0x19cc34986409183 0x231621e837b1187 0x7ba463c13108b9))) (q (q (w 0x14641be48c984aa 0x1994321437d83d6 0x1e4c07887868a33 0x1fc407887a69197) (w 0x1ffc07887a8919b 0x39c07287aa919f 0x3fc080814691a3 0x235635186a091a7)) (q (w 0x163246bc8870d3d 0x144c2c648d98ab6 0x236e2f481508a27 0x151a452c8a50d79) (w 0x72414748dd91ae 0x238641f839291bf 0x196c2e086470d7a 0x1fc04f48e3882e)))) (q (q (q (w 0x1c6c00548e581ca 0xfe445b48e78e22 0x23260ed88c891d3 0xa42471c3f711c5) (w 0x1ad2475c0e5049e 0x1a8c35a45f58bea 0x23be1e1856c91db 0x1052478c5550ad9)) (q (w 0x15542b548f381ba 0x23de1d7856c91eb 0x15aa47cc5090ad9 0x1f4005485f90be) (w 0x21d643a86b091f7 0xe3a47ec07d013d 0x21dc34048ff87ee 0x192a43bc4cd05c2))) (q (q (w 0x240e36189018d46 0x197c482c6a30c45 0x99c1348150920f 0x242e34d85ae9213) (w 0xe42486c0050bca 0x24462e0890f8c8e 0x111c225817f0985 0x24562b185289227)) (q (w 0x245e120825302c5 0x242c316491983de 0x103a485c2e1000a 0x1ac42b6484d909a) (w 0x212c2b6491b8b72 0x7c248fc419123b 0xaec489411d823a 0x248e34d862c9243)))))) (q (q (q (q (q (w 0x7c2492c50f0875 0x150c47f492783b6 0x24ae2e086471253 0x24b631e86b30c41) (w 0x58a25ec4bd0891 0x95c0b1492f8266 0x43421e42438486 0x24c643f858c84af)) (q (w 0x24ce13283fd082e 0x10e22d9c5b50b65 0x19bc1ba85b58a2a 0x16aa49ac5b90c7a) (w 0x103a49bc40d04e2 0x21143574939911e 0x15a426e85889277 0x196c35786c3081e))) (q (q (w 0x191c32585c10b76 0x1994327493d871e 0x97c2a9858c927f 0x22604488c89283) (w 0x104c2b682731071 0x16ec32d86af0d86 0xe3c323864b0b82 0x14d42aa83650a86)) (q (w 0x15542b44273877a 0xefc03a83788b77 0x114c2a545c18a7a 0x434236843c9287) (w 0x251e135828a928b 0x25263d682ab0f49 0x104a4a5c8890825 0x5e427b494d923a)))) (q (q (q (w 0x21f4209494f89fe 0x13dc4a784c492a3 0x21d643a856a929f 0x105a313c6650c4d) (w 0xaac1ba495386a6 0x18fe31f86b492ab 0x1274152856906ee 0x255e29a84490896)) (q (w 0x16be2d885af0009 0x127424f84471001 0xde443988fe8b63 0x131247fc3650a86) (w 0x256627c84ff0616 0x1fa22d8c5b1100d 0x1c824adc7e3093e 0x257e1fb895d87fa))) (q (q (w 0x15a24b0c37f0d11 0x9c160496385fe 0x259e0ed81ec92cb 0x162a4b4c12f02c5) (w 0x11cc16e496b84be 0x16fc2fd496d869a 0x17ee48681508b7f 0xb62486c9070831)) (q (w 0x17940a8496f869a 0x15a431f83788bcb 0x25ce098877292e3 0x20724bac50f0871) (w 0x18b4170497788da 0x25e611c81628c5b 0x7d24bdc2471179 0x25fe21e897d820e))))) (q (q (q (q (w 0x8fe128823f02c5 0x1ac41ba85110ad9 0x1a42128c5b90c7a 0x2606330863d8d26) (w 0x261620c898389d6 0x7ba4c3c02303dd 0x164c2a5498982f6 0x26362cb854a9317)) (q (w 0xdea312c6930c49 0xd4c36e498f925a 0x1140624991869a 0x26561af80669327) (w 0x242a4cbc4bf0891 0xd94494490b8762 0x266e1df84129333 0x9ca4cec92b0cb5))) (q (q (w 0xa942d8427387ee 0x16e435888f08b63 0x1ac429a88f08b73 0x2686044800a933f) (w 0x25461fb89511251 0x9844b049a3877e 0x16242c6818b099a 0x243e1fb890e934b)) (q (w 0x24624d3c34d100d 0x4cc48cc10103b6 0x196c35f890e9353 0xaec225490f882e) (w 0x26b6013800a9357 0x1dda4d3c9a70fbd 0x1b1c4d249af87ee 0x198c4a686650456)))) (q (q (q (w 0x15544a884130a0e 0x14a24a8c54307ee 0x58c10889a586de 0x4cc49381ef02f6) (w 0x36438a49b183b6 0x191c35f865b082e 0x1e1c1a683f71332 0x1e442c985970f36)) (q (w 0xb0c3c6878f0f3e 0x114c2a7839d0a96 0x26cc42d89b09367 0xe7416682ef05da) (w 0x114c14f81010a9e 0xefc47f49b188aa 0x14f438680751367 0x1ff440583e90182))) (q (q (w 0x10342b08211042a 0xd34069890e842b 0x1c5c3d986f707ee 0x268a4dac7a90f4a) (w 0x1c4c379836501b2 0x26d40fe87750eee 0x268c2ba80c09347 0x158c2c985970ae6)) (q (w 0xdbc2948215015e 0x8562a581f7012e 0x1c342b9c53d1365 0x1ea22bac7fd1016) (w 0x1dd24d1c77703fa 0x1bca4d9c7a703fa 0x26cc2b986f703fa 0x23ec2ba85971346))))))) (q (q (q (q (q (q (w 0x4042a5821500d6 0xb3417182ed0a9e 0x1c3210ac29f0586 0xd402f4575877e) (w 0x15ce03a8572936b 0x11544d881310429 0xe742a7421588a6 0x24de26c89369363)) (q (w 0x26c410a82ef0599 0xd7a10ac453053e 0xc36032805d061a 0x13fa1afc2651121) (w 0x3644a649b78b26 0x25124dcc537044e 0xd5407e87470556 0x19ec31c8151095e))) (q (q (w 0x1a1c35686590bc6 0xc7c26e84cd0d02 0x5c410f80d704d2 0x16342c4848d05f6) (w 0x15a42b68413081e 0x1abc32d866d0d86 0x191c32586bf0d46 0x155429b85430722)) (q (w 0x5c062435587fa 0x8c4069894c8c73 0x127c2b4467b8a6e 0x133407e89608d0f) (w 0x79418f818b0a36 0x12340b884dd043e 0x15b420785891072 0x196c36186990ad2)))) (q (q (q (w 0x1afc35186650d5e 0x23fc323864b0c9e 0x14dc2a183651332 0x26c2327c3bd0aaa) (w 0xebc2b4496188a6 0xfdc32749bb871a 0x258438f8721137b 0x15aa4b0c2150586)) (q (w 0x13344dfc4a7045e 0x99c34085e902a2 0x20e4356865904d2 0x1b0c31586310b12) (w 0x1afc35182e10d5e 0x191c32583c10766 0x155429b839106aa 0x1d1c3de87f50a86))) (q (q (w 0x103a1aac3fd0c9e 0xd543ba45e9868e 0xff410a82c30c9e 0xc6c4d8813112c2) (w 0xd5614f8453059a 0x188c2b485b105b1 0x197c33286a30d72 0x269c239840f0cc6)) (q (w 0x26e43d485a1100e 0x1fbc3ef8777077a 0xb0c09889b106aa 0x155429b845508a6) (w 0xd564b083fd042a 0x26d222ac19900b9 0x8c437b45b1808a 0x85416182728c9f))))) (q (q (q (q (w 0x1e4422989b10f1e 0x150c49e466386aa 0x16843cd855507ee 0x14d41b286630f0e) (w 0xb0c3c8878f077a 0x114c4d88355042a 0x15b410c88bc86ab 0x24a432386bf0d5e)) (q (w 0x216c16183650aaa 0x14d41de829f0202 0x24f612289788cc7 0x76c099896183de) (w 0x40442d86630f52 0xa7c1aa82cd05de 0x5ec12d4663842a 0x40442d88bc934f))) (q (q (w 0x8e449749b9853e 0x198c3d389b9048a 0xb3417789b10202 0x198e14f845306aa) (w 0x198c10a8565126d 0x1bfc1e180df12a2 0xb0c0808133047e 0xb3418d82ef042a)) (q (w 0x1fd43f78663053e 0x114c1aa89b10e8e 0x19744ae841288a7 0x267c38086b301be) (w 0x4cc11f8273077a 0x198c45e821908a6 0xd5442d82cd05de 0x85414f82c30202)))) (q (q (q (w 0x15541e1884c842b 0x1bfc1fb834d093e 0x1fbc3ee87f30ff2 0x162445284e686ab) (w 0x250a229c4cb034a 0xe7c2a74215842a 0x24be152838c8cc7 0x24de28783af0872)) (q (w 0x250e20282650b19 0x21644a8c63f0ad9 0x14dc11880750792 0x267e0cc805492bb) (w 0x4760f7811d12f1 0xbcc24c87cf1349 0xf2442c49798936 0x14840b981ec934b))) (q (q (w 0xde24dcc1790afe 0xde24a8c3c912a2 0x29c45949c18792 0x229427449c3814a) (w 0x24224e3c589138b 0xfc458c2e11162 0xe642a6403f8082 0x152a484c5a30083)) (q (w 0x9ba4e4c47d0b3e 0x116a4e5c15302ae 0x273e23c89cd8862 0x19c2496c92d05bd) (w 0x10fc2b589d191da 0x261e4c3896693a7 0x114428049d583b6 0x143c2b4445189fa)))))) (q (q (q (q (q (w 0x1a8c361883893af 0xde24ecc83b0c96 0x24f24edc83b10e6 0x58a4eec249105a) (w 0xdea11dc23b0496 0x1eb44a489df8a72 0x77409281ec93c3 0xcdc26b49e382ae)) (q (w 0x279e0be80c493cb 0x11624f4c0270249 0x1a8c34749eb8862 0x27b634584e88d1f) (w 0x20c04f801b03e1 0x8c41e4837c93df 0x9b411d437d80ea 0x251a4f8c28f0522))) (q (q (w 0x7140de81630476 0x29c1d349f393e2 0x19c6351867093eb 0x15fa4fbc8c30871) (w 0x15544e349f9893a 0x27ee02789c2938f 0x28c026804f0bf5 0x33c06480cb014a)) (q (w 0x13e24f856a809b 0x131c051c2c308bd 0xaac24f89d2814b 0x202c202872c8bf7) (w 0x22ae45584ea93a7 0x27f60b181c313e1 0x27fe21f89d10add 0xdf632085f706f9)))) (q (q (q (w 0x1b0c351864b0725 0x280645284ea8bef 0x1532501c50f0b19 0x281e1cf8a058b46) (w 0x1b5a504c39f0a99 0x27c41a87a506a2 0x1bda505c7390f46 0x1a4c3394a0d92ba)) (q (w 0x23ec50687a6941f 0x283639c87a3010a 0xaac35b89bb1365 0x1b5c34888430d26) (w 0x282c41a801d09d6 0x1ce43d18135013e 0x26ca348c49f0a6e 0x25741a88843125e))) (q (q (w 0x3bc20f86f70dae 0x2c506869101ce 0x14dc39c87a3026a 0x1eb43d287a9093e) (w 0x21943db8555073e 0x1a46503840d1412 0x1542421c4790a9d 0x269a497c59f08fa)) (q (w 0x269e0f881ef0416 0x1b5c35883511155 0x27bc10c80ef0ad6 0x15543d2800b13aa) (w 0x1edc0ed8533093e 0x282434888650f0e 0x119c39c87a3081a 0x210c3d6892f0f66))))) (q (q (q (q (w 0x7d2348ca07073e 0x1a3c31148ab80fe 0xcc1a882df09d6 0x864035897c8c47) (w 0x25f60c7828e8d1f 0x7ba4d9c4050725 0x1ac2c089bb8a42 0x282e1ba837b075e)) (q (w 0x41c29089f9087d 0x58a4fcc1f503de 0xa44135826d038a 0x17e40f54a118516) (w 0x190c4a286650a2e 0x1d434983750ce6 0x434155837d0792 0x27c40de823a86fb))) (q (q (w 0x199609981fa8c87 0x151c2b688ed0d41 0x1a4e29585550ce7 0x1a4a476c8450d39) (w 0xf243494a13875e 0x14fc3494a158a7e 0x26b64d6838c8d27 0x151a50bc3af0d25)) (q (w 0x23b41c9486f90de 0x286e1b28a198a8e 0x58a50ec26d0cc9 0x1a742a34a1f84d6) (w 0x14fc43788389443 0x7ea512c4051447 0x1a7c2a34a2783b6 0x10f2514c6b10d66)))) (q (q (q (w 0x6c0fa4a2b854a 0x235c1bc4a2d8032 0x14fc238852b0a8e 0x1bec1e488c106ca) (w 0x1f4c3ed87bf0f86 0x1fc041808710b6 0x16940ed81ef00d6 0x235e078828b0b3a)) (q (w 0xa8415182f11229 0x27ba517c7cf122b 0x1f3c4bc800b0736 0x76c0788133127a) (w 0x237442c48d791ae 0x28ce259857e9463 0x126c24a857f1059 0x259c148817302c6))) (q (q (w 0x7e446b4a3593ba 0x2c049811c91af 0x28de0ed81fb04da 0x9b4049897912c1) (w 0xe6c46b81db03f6 0x28e623b881e92c3 0x77445fc191117d 0x28ee14881ef03ea)) (q (w 0x28d23e1c7c30015 0x9b413585650b3a 0x28d4517800a946b 0x3c40ed89ef04d6) (w 0x23b64768546945f 0xe2250dc5411435 0x14bc50d4a35810e 0x76c51781fa947b)))))))) (q (q (q (q (q (q (q (w 0x15a443184ea945f 0xdd431f8568947f 0x290e2028a1a9483 0xb7a522c52503d9) (w 0x14940f84a4786a2 0x292e0ca828e9493 0x28fa002c5b30009 0xcc16f45b38aaa)) (q (w 0x293e12f828a949b 0x7ea528c1bd1279 0x28ba529c26d12fa 0x235e138869111ae) (w 0x28be3938a431009 0x2956238846b1039 0x1f0c38d8a430f7d 0x258446b4a578016))) (q (q (w 0x202a46bc2710d22 0x20a24b0c9d31436 0x91413681630a9a 0x2966148828f0472) (w 0x216c52dc835013d 0x20bc0d886e914bb 0x29642d185a50fae 0x24f252cc1a301e2)) (q (w 0x297e148828f04da 0x13241a1868d09c9 0xedc33782e10d66 0x127c2de843f078a) (w 0x19a337c5350556 0x26400581f1003e 0x1ba43eb81db0126 0x1694210882f0362)))) (q (q (q (w 0x29641cf882914be 0x108646b81a301e2 0x2a52cca150fed 0x297c3e78a6193de) (w 0xe22531c1db01e2 0x2c04382a1053a 0x3c429589ef14ae 0x235c09d842103b6)) (q (w 0x6c452e86ea94cb 0x169453287db1062 0x68c0788a630b3a 0x29644164a6391ae) (w 0x86412482470e0e 0x47252cc29114be 0x244bc8a370266 0x14ac0ed809314ae))) (q (q (w 0x235c09d84210736 0x14bc4b0411d94c6 0x167408e87fd12c3 0x1084531839b14b2) (w 0x235c09d81a301e2 0x10862a18942823b 0x183435f86bd1012 0x1ed42aa826504ee)) (q (w 0x8b406686bd8e56 0x4743da80e70e16 0x25e6132886091af 0x73c51bc15d04b5) (w 0x4840f841cf82ea 0x1ba406a86bc94af 0x1cac42d809f106a 0x1af610c87d70f6a))))) (q (q (q (q (w 0x2c42d8a2d013d 0x4743eb88d70d7a 0x2ce05980c88d7b 0x18ec2ec837b06ea) (w 0x191c32586bf0d46 0x14e41b282ab0726 0x235e40487eb106b 0x235a52cc3db1359)) (q (w 0x20241328543080a 0x298e0cd81fa91af 0x296440f88d70ff5 0x23c00581f114ae) (w 0x1cac06681db0fae 0x4743da80e70e16 0x7ba35ec6bd1066 0x1af453048d7811e))) (q (q (w 0x297235ec1db0fae 0x1af40d686e901de 0x1af608e87b50fae 0x28543d38a131359) (w 0x86437b85410f46 0x296450d87a694bb 0x1e8c0f88a5d0f6e 0x295c3d6852d08d6)) (q (w 0x7bc3d4840503b6 0x2c38b80e703b6 0x80c08e87a310b6 0x1e8c00589ef0d7a) (w 0x47435e820303b6 0xd9446e89c08d7b 0x11d43d24a1b8a5e 0x26264c481f094b3)))) (q (q (q (w 0x26b252ec54d0d79 0x26b64f781f1083e 0x26b250dc5411435 0x3bc36b49ad90b6) (w 0x1ecc00581b113de 0x76c08e87a30d22 0x298652e86bd0b3e 0x6b60d781ad0dcd)) (q (w 0x1fb43fe82651069 0x1c344e9872d1042 0x16f439249d38a86 0x14d44bc871d0e52) (w 0x10142fb842094cb 0x29941e486ed14cf 0x2802532c5550a86 0x1f7424f842106a2))) (q (q (w 0x1fcc38f87f90dbe 0x6b44e9855514ca 0x14a400489ad06c6 0x7ec23c844f024a) (w 0x3bc12d82110416 0x165409a80cd01ce 0x26242a784610b3e 0x7bc10c8927020e)) (q (w 0x844294444f83b6 0xa841518915135b 0x113c4f7800b0f9e 0x113e2ca81db03de) (w 0x8b41e4853512f1 0x1bec3df871b0fb6 0x113c03f808710b6 0x297408e8a610b2a)))))) (q (q (q (q (q (w 0x127c43a444f8d7a 0x200406682770a66 0x9942aa81af0432 0x20c4ea8a5713de) (w 0x2984390880b100e 0x167c2ca81db0f86 0x113e2278a5d0d7a 0x1af61e4822d12f1)) (q (w 0x9dc30ac6170c29 0x290c38b471b8d92 0x1e9c3d484750a5e 0xe7c3da87a50736) (w 0x13aa08ec11d089e 0x34441a485b86a2 0x1014132870b103e 0x2c39589a114ae))) (q (q (w 0x150c3eb81db0126 0x1fec206886d1066 0x21d61cf88090736 0x24562a1855514cd) (w 0x1caa4d0c17303a1 0x28061b289d3922a 0x80c3fd88751012 0x113c1cd839f023a)) (q (w 0x113e2958a24823b 0x21d636f81b10ff1 0x28963f481b10db9 0x17da2fdc5350bf5) (w 0x255c3aa4a5d86ca 0x286c1e4846108d6 0x7c403580870e92 0x155408280ff0206)))) (q (q (q (w 0x92412387690de2 0x255e07f89670e9a 0x1ce44ab8a070ec9 0x165412d4957823a) (w 0x7b40f8854d00fe 0x9c41018765073e 0x40c07f816112ae 0xe1a08ec11d02aa)) (q (w 0xe6c042815587b6 0x149c2028a3d0f1e 0x11c4005871503f6 0xa3c0de818f0f36) (w 0x93411e816304da 0x103446587870b3a 0x8043cc878b0406 0x290c38a4957823a))) (q (q (w 0x11d43c64a618a56 0x298408e820114cb 0x80408e89570f3e 0x74509838c94cf) (w 0x1e2c0058085013e 0x8643c7839b0a82 0x10344658a6714ca 0x4744ab879f0406)) (q (w 0x8f40b149578402 0x255c3c84a13849a 0x15fa4abc11d0402 0x1a8c361858d0aa6) (w 0x151c51186a10f3e 0x288a350c5410a5e 0xf6c3cf8a238a56 0x21404f801d071a))))) (q (q (q (q (w 0x1a843c7800b0736 0x58c238840502f2 0x9ac136879b0e2a 0xa441458a1104be) (w 0x80c20688cb0f0e 0x47410087990f16 0x29843cf46a192ae 0x16943cd84710b3a)) (q (w 0x80410187870d42 0x10c42264957823a 0x127424f879514c3 0xd440d883af0b66) (w 0x743c686d5071a 0x21404f801b006a 0x11c4295878b0016 0x1e6c4ab878f0736))) (q (q (w 0x1a842ce85a50f3e 0x80c20688cb0f0e 0x8043c8811d0402 0x28c16e46a1823a) (w 0x191c35f861f0147 0xb43f5883b06a2 0x127419f84ea9197 0xde41d7857d0856)) (q (w 0x191c35f863b0d16 0x150c1b2853d1076 0x1c2c0788075080a 0x7f43da8833049e) (w 0x1cac417811d0f3a 0x41c152802892af 0x16c0f582df007a 0x1afc2e285f10c3e)))) (q (q (q (w 0x20ec01983510c8e 0x232c4ab886d0126 0x6ec41786e9019e 0x7dc0d181bd032a) (w 0xa3c0eb85210a4a 0x1c2c1368a5300ea 0x1034419824f1426 0x7f43da80f11052)) (q (w 0x1e7429e87d70016 0x1cac2028543023a 0x2702014c2190d42 0x9724abc53d00ea) (w 0x255a532c15302ba 0x21ce1b2883b10e6 0x3c441486430e16 0x299e39584050a86))) (q (q (w 0x27c37485251195 0x6540c781bb14a6 0x20a44f8823b11f6 0x1cac20285430fae) (w 0x232c4ae870a9197 0x1e740788a67105e 0xcc05148cb8aaa 0x20bc374852506a2)) (q (w 0x6540c781bb14a6 0x27c411d86430c3e 0x21cc323870b0d7e 0xa4465886d1076) (w 0x1ed40788829081a 0x150c08e879d03fa 0xa6350872b080a 0x14940fb819508b1))))))) (q (q (q (q (q (q (w 0x11841368a53051e 0x1c2c43988328147 0xa4051823b1426 0x7f43da80f11052) (w 0x10142a1811d0f3a 0x2162014c6a10e56 0x175c051c6bf0c76 0xf843858075009a)) (q (w 0x1f544138585075e 0x20ca439c53d0ec6 0x5e4374887313b2 0x9b40b181650386) (w 0xa44145825f04d6 0x20a42a184050052 0x1e740fe87b501e2 0x2c006872b023a))) (q (q (w 0x22c2014c6a10fae 0xf141db84a70992 0x23c42b588390b12 0x1afc35186af0d86) (w 0x1f5441386470c96 0x15542d2882f0ec6 0x14f441d859d1066 0x21ce39584050a86)) (q (w 0x31432383af0145 0x2c04f80171076 0x16a051c7d711f6 0xcc02c8839018e) (w 0x171436181b106a2 0x11435f86a30dd2 0x314323864b007a 0x28c436841b1076)))) (q (q (q (w 0x8c40f3870b11f6 0x150c20288730432 0x16742d28833105e 0x3c4206853d0052) (w 0x4743ce81fd0f6a 0x1a8439587d70016 0x9ac0c081628053 0x13da02cc28f09fa)) (q (w 0x4f424e810d1472 0x14dc35785dd0ade 0x31e21884568147 0xda44fa441b929e) (w 0x9a44e180bb007e 0x15bc25684ab009a 0x177c35186b50baa 0x4342eb8653027a))) (q (q (w 0x11dc051881f0d7e 0x7ec095841b08c2 0x5d413c825d03be 0xcd419d80590346) (w 0x20a441383570852 0x7f43da87630faa 0x33c3ce82310a6e 0x1554202831b0e16)) (q (w 0xfe08e8a651066 0x127424f8a61103d 0x11cc0d883510b66 0x20a401f8a1080b3) (w 0x4743ce81fd0f6a 0x1ed402c882f0b4a 0x1e74419853703fa 0xf641e982f5023a))))) (q (q (q (q (w 0xe341d783db07ba 0xd400e87eb0dd2 0x21404f802d0036 0x3401487fb0736) (w 0x1f5c414800b0e56 0x1e740fe87b501e2 0x276a014c6a1023a 0x741c4403f86ca)) (q (w 0x28e2aa895c80b3 0xa635080291011 0x6c43d940bb9412 0x4ae0fe86910dae) (w 0x9942aa871b1285 0x6b4116813d8a86 0x1e1c38a86f50f3e 0x2ec2ca859f0256))) (q (q (w 0x33407380ef01e2 0x1c52095c029023a 0x15542fd41ad922a 0x9e630b85da84bb) (w 0x1e7a20dc85f1071 0x168c08e8787035a 0xd9401480bb0b2a 0x19bc10f85ea89ef)) (q (w 0x1eb22b7c5550bf6 0x69c3d2856f1086 0x1ecc09b813b034a 0x1cdc3d087af0f6e) (w 0xe7c27b81fd0d22 0x2ec2cf85950b46 0x108438a413b8052 0x5c00544f78d82)))) (q (q (q (w 0x1bd444e809f018a 0x15a410c822d075e 0x13dc35986b10ad6 0x15543c58533093e) (w 0x13dc421879489ef 0x4743c3879f0f36 0x16542d1812b073e 0x4ec01480bb0b3e)) (q (w 0x2c5068a5a8277 0x15540d886d70f46 0x7f434887b70f66 0x168c2ca859f0276) (w 0xa41cf812b0176 0x2ec08e87908177 0x281405d81351346 0x1ce2014c029073e))) (q (q (w 0x8040fe8765140e 0xa608e80290e6a 0x186205dc5551285 0x47615a82e11246) (w 0x12ec25989e903e1 0x21c41c688570a4e 0x4ae043839b07b6 0x7c44c484450981)) (q (w 0xe3442b85270622 0x21c1cd83db10e2 0x4ec24a88568277 0x4ac043839b07b6) (w 0x11d423887e88257 0x297c5288a108277 0x148424a857e89ef 0x92414581ef1476)))))) (q (q (q (q (q (w 0x1fb415588208adf 0x175620288388b8b 0x3fc00f817d0249 0x158e24d856282fb) (w 0xdba166c29f0599 0xa7415e436f8542 0xafe14e82be857b 0x135a160c29d0581)) (q (w 0x125426044d7892e 0x130e24a84c28983 0x492262c4950989 0x3fc091412581fe) (w 0x49e07f81268247 0x2592094c0ff0251 0x3fc45f45db853a 0x177e24b89e48bbb))) (q (q (w 0x12c21cbc07f072d 0x123425744b1891a 0x76607d81d8895f 0xb2a15ac2950569) (w 0x123c26642cb852e 0x10be248842e899b 0x25122d8c0e30b61 0x14d44e045eb8a76)) (q (w 0x2ee2a180ba8bf7 0x1752323c2531371 0x5844f145d58a86 0x976232825c8c97) (w 0x214a337c52f1485 0x14cc2de469185e2 0xc9e20183268b7b 0x19ea350c54111c5)))) (q (q (q (w 0x14d44b8467b8786 0x1ac629989fe8d47 0x28ba311c1b10c45 0x14dc1be47d78a5e) (w 0x214e07489fc86fb 0x54200ac5b70029 0x178c0a845b78bc2 0x5462f381508bc3)) (q (w 0x7622f1c5ed03b1 0x18a417041d98bde 0x17b631582e08bcf 0xb822f7c62f05c1) (w 0x18cc17046298c62 0xc1631a830485c3 0xe9a195c6370655 0x19ac21743a78ca6))) (q (q (w 0x10be334842e8c57 0x146a317c6970a35 0x1afc2eb451b8d32 0xcae35f832a8baf) (w 0x521d3c6bf074d 0x1acc18240158d66 0x18be359862e860b 0x16da2e3c6170b8d)) (q (w 0x1aac2f345b78d56 0x178635685e08bcf 0x17fa2f6c6ad0bd9 0x1a6c30c45ff8d36) (w 0x1866342861a8c2f 0x17ba0a8c68502a1 0x19642e845ef8d0a 0x186e32c86288ba3))))) (q (q (q (q (w 0x17322e9c60b0ba5 0x182c30445cd8c16 0x180e30586028c13 0x2a0ecc60b03b1) (w 0xbac005460b8f9e 0xa86150800a85d7 0x2a14ec29d0015 0x1f3400546298e7a)) (q (w 0xa4e149800a8c63 0x2a14fc29f0015 0xb9400542a38546 0xbc6178800a85cb) (w 0x2a319c7710015 0x1eec00546358f96 0x194e3df800a8c6f 0x2a32cc7a30015))) (q (q (w 0x1f4c00546698fb6 0x1a163e3800a8cd7 0x2a34bc78b0015 0x1bec00546998db6) (w 0x1a6e3a082f48017 0x1a6a004c00905e9 0x1d7430542f58eba 0x18a607b86288c17)) (q (w 0xa4a318c75b0c61 0x41415142938e7e 0x18ae07e862a8547 0x18ca217c0fd085d) (w 0x1d5431a46338e62 0x1a6e3a286368c6b 0x1962329c7490ca5 0x1da433446598e72)))) (q (q (q (w 0x19ae3b0866a8cd3 0x1a12355c74d0f85 0x1cd434b46858ea2 0x1a6636886988d2f) (w 0x1a42005c6f10015 0x150c193469185ce 0x1ab606c8932864f 0xdf2311c4730c45)) (q (w 0x43421f437d8462 0x11d423587e28d67 0x262400d81248d7f 0x2446046d183e2) (w 0x210421d46db9052 0x13e299804e8df7 0x96239ec13108b5 0x15f428085610382))) (q (q (w 0x96624284b30b0a 0x16023a0c9a703f5 0x147c3aec4c10302 0x215c1c3838d0622) (w 0x6440ea477187b6 0x1e2e042863283ab 0x1e8e0d9849f10b5 0xe441b582c70b5d)) (q (w 0x45c0f847bb8726 0x1e523e3c1db0f7f 0x1f8a3e5c79b08c6 0x1f723e6c46308de) (w 0x20ea3e7c7f308d2 0x8b437a47d38a82 0x1d742be47db844e 0x14b429887948ebb))))))))) (q (q (q (q (q (q (q (q (w 0x1e34234879490b7 0x15c449b804e90bf 0x127c34688411092 0x32a3d1c5330f46) (w 0x32c02880c913f6 0x1fa40d986dc80a3 0x22c6098845890e7 0x287a45fca0f0875)) (q (w 0xa4414581bb0386 0x238e136828e9197 0x23ee4658a130376 0x172491c2a50715) (w 0x7b2499c191033a 0x192e32581dd0046 0xa2c323819102c6 0x31249bc56f0522))) (q (q (w 0x10ea4a1c1f502fa 0x14cc420884913ae 0x253e1a682de928b 0x25fa486c90d05bd) (w 0xddc1ba806b0a2a 0x5fc26043778a72 0x221c420837692cb 0x259618a896486ef)) (q (w 0x16142c081791171 0x24de12489369173 0x7bc011817f0249 0x16142c0852103da) (w 0x77432581ee92e3 0x70c0dd81628c97 0x26e612f828692ff 0xb824e0c3f311b1)))) (q (q (q (w 0x1ba24e1c3450696 0x275e3b2882912fe 0x12c630d867f0961 0x105c1dd83fb05c1) (w 0x104a20cc9c30832 0xfcc4e089c390fe 0x119c40f49d98762 0xfcc20949db88e2)) (q (w 0xde24f2c3b113c7 0x196c443885d107e 0x1a524f4c4130cba 0x279420c49f5886a) (w 0x278e1da89e28833 0xafa4f2c1730249 0x2432c49fb804e 0x27fe022806693fb))) (q (q (w 0x13242ae83bb1165 0x27042c8858d081e 0x2836133858c9413 0x3e407e843b0ea5) (w 0x30e05780c2943f 0x28be36482790191 0x1f243ec849f0871 0x13a51cc2950536)) (q (w 0x1ff43f98a3b8aaa 0x8d630282349487 0x181624f83bd1289 0x29461898021057d) (w 0x884529c5590ad9 0x14cc24f85ba94b7 0x61c0c4858a94bf 0xa6414a8374830f))))) (q (q (q (q (w 0x2996248843a94c3 0x40424b819b122d 0x87610e8a5294cf 0x22f2529ca0f0d49) (w 0xd043164a698492 0x29b6124896694d7 0x29be17e8301087d 0x29c60f985210b01)) (q (w 0x29ce249848f0b11 0x299253ac3010871 0x5a42b54a65891a 0x25d42b54a77895a) (w 0x29e61a082dc92eb 0x29da53dc0270539 0x18d253bc4ad124a 0x1da44ee4a7d8012))) (q (q (w 0xfbc51149dd8492 0x29ee07f8a7a94ff 0x10fa4fec7b113f9 0x8643494a81820e) (w 0x2a1634184cc9507 0x2a1e24684910871 0x13324b5c4c712d5 0x4cc22c46898d12)) (q (w 0x243554a8989a2 0x9b41444a8b900a 0x105c48382de951b 0x2a3e266858e920f) (w 0x2a3a548c21911e1 0x22cc34082610aba 0xd9c1ba4a8f8bda 0x1644284858e86cf)))) (q (q (q (w 0x163e2b085828a13 0x1646123808b1179 0x15fa108c2110c95 0x270c41c4a938ac2) (w 0x95409289669387 0x27540924a958112 0x134422e4a9792ce 0x2a6e2aa894c9533)) (q (w 0xfcc30d4a9d87fa 0x11cc4bb43f387f6 0x2a7e155890692ef 0x58a550c3bd0825) (w 0x7b2551c1c5037a 0x15fa552c10301fe 0x10424b2c52112ca 0x8641284aa78cba))) (q (q (w 0x127c49a437786ee 0x2822554c539077a 0x91c5524a098996 0x260420a4aab8de2) (w 0x155c2b4498189d6 0x2abe4448378955b 0x21fc2c44ab18826 0x8fc0f7487f8826)) (q (w 0xe0c0f94ab38116 0x2ad619884d68707 0x1ef255bc3bd0b79 0xc4415f4ab994c2) (w 0x12ac158883c9577 0x12ae42488870a66 0x18a1bbc53306ed 0x7ea00bc065002e)))))) (q (q (q (q (q (w 0x14bc01f483d825a 0x142c2888672957b 0xf4c004829e8ce7 0xb3255fc38507b2) (w 0xfe43894ac1866a 0x2b1644786a69587 0x21c0f74ac78826 0x2b2e03f88c89593)) (q (w 0x105a566c5a10aa1 0x37c4cd4acf869e 0x2b4e2ca854c95a3 0x2b562ca86bd0f09) (w 0x235a56bc59d0add 0x10144704ad983b6 0x1834422885d0eee 0x14fc13281b304ee))) (q (q (w 0x16542cc87830f02 0x3bc3698713019a 0x2b6410c80f10eda 0x10142a1883495b3) (w 0x295c3bb877b15b7 0x3340ed808f0c66 0x2b64095877504ca 0x3c438986f30eda)) (q (w 0x20d2095c73101ce 0x150c0688265080a 0x21ec379877b0eda 0x22452b877714d2) (w 0x18cc389808313de 0x1dcc20681db0256 0x4ae1cf8ad28113 0x15f256cc3db0719)))) (q (q (q (w 0x157c1b08add8966 0xaac205877b05ce 0x10ac212837b065e 0xfc32483af110e) (w 0x10141b287731076 0x1dac03a87770e26 0x9b40bc81d295bf 0xf841458a110b0a)) (q (w 0x167447d88eb049e 0x2b863bf873101e2 0x1bcc3b5853115bd 0x2b7e09587830a7e) (w 0x102c173869106c1 0xf6c2158425065e 0x19ba56fcadf0eea 0x238a571c78108de))) (q (q (w 0x284411e8a131546 0x21ec3bb8ae315cb 0x23ec570871315be 0x7fc3b680f10b3a) (w 0x2243b5812b0f06 0x1dcc20687310efe 0x14d435e87768113 0x1bcc38980890f0a)) (q (w 0x1af6078876d01ce 0x14642a386b911f1 0x18ca47cc8870d3e 0x2b860ed8adf94ae) (w 0x10741ec84c508a1 0x9c3d1838d0f02 0x7ec3bd812508d2 0x7bc0f881cf15c2))))) (q (q (q (q (w 0x228c0ed8989134e 0x1b4c3b981ff0ed6 0x3c43b6822d01de 0x2243c280e70de6) (w 0x103435e887b0eea 0x73c0208782839f 0x1dea0e7c6bd0eea 0x183c424804f1086)) (q (w 0x155413281b304ee 0x49220ec59f0f02 0x26240f88451804e 0x11a450a8775071a) (w 0x76c0478ae10ef6 0x10743c181ff0ed6 0x8b40e7841f0846 0x1c4c37986d30eda))) (q (q (w 0x33407380ef01e2 0x73e04487850ee6 0x1a7442e80bb0e25 0x11a43bb85410a8e) (w 0x107e29587730ef6 0x1dac0ed807f15bd 0x2b8404186328847 0x1e140ff876b083e)) (q (w 0x27bc319441f8112 0x1af63b581db098b 0x10742a647a3873e 0xe7c01a86d301aa) (w 0x1dd456a854c883b 0x27c03e80850de6 0x18cc3bb8713083a 0xe7c3d18537044e)))) (q (q (q (w 0x2243c2841f0f06 0x168c2a8441d839e 0x1e2c04f441f873e 0x73c206877510f6) (w 0x1074503876c8f47 0x1ddc337871295ab 0x1e8c337cad50f06 0x11bc20f87828f47)) (q (w 0x1dcc3c087a308c2 0x1bca3d1c41d0eda 0x13dc3b5895d0c86 0x16940e787310efe) (w 0x1e142aa841d0eda 0x1cc43bf8a110112 0x10743b685a5039e 0x27c43d86438eee))) (q (q (w 0x2b563d181cf081a 0x2b543c586430ee9 0x190c3c047a38f46 0x118420f878308de) (w 0x10743b687730cde 0x19be43d86bc8c87 0x99c349822f0bc9 0x17541d787bb04d2)) (q (w 0x74389838d080a 0x1cbc0488633001a 0x2174422877d0ede 0x14ac29f85470d3a) (w 0x2b5600d89aa8d7b 0x11a43bd84310c66 0x1ddc33786bd08c2 0x73c04487850ee6))))))) (q (q (q (q (q (q (w 0x190c43d87750f46 0x1dd44848783081a 0x22620e876d0c86 0x21140e7c5430725) (w 0xebc207841d8cb6 0xe341fc834f06c6 0x1c4c3b986d30712 0x18cc3bb8035003a)) (q (w 0x1de43c58643813e 0x212c20a466f8112 0x155411883530ada 0x1b4c3c287810a6e) (w 0x3b42cb85a10de6 0x1e1235ec0cd01ca 0x165c35e86f30786 0x26bc3bc478b81ca))) (q (q (w 0x14441c947a38112 0x21742a1842110f7 0x104c3b6865b108a 0x334389854d0d7a) (w 0x2243bc8387075e 0x105a35ec7a30cde 0x1e12484c34d083a 0x24243c08593122a)) (q (w 0x104a484c7730e26 0x21f41c9441d883a 0x1db2571c41315bf 0x3341b1854d1212) (w 0x1e8c33780890ef2 0x1de42a6878b0d7a 0x1ddc3d1866f0112 0x1e2e1a7890e8d7b)))) (q (q (q (w 0x1af635e808f0cdd 0x242620b834f0ee5 0xebc573c08f070d 0x2bae29f854695d3) (w 0x14c4209865f11aa 0x2bbe1fc877695db 0x2bbc574cae915d9 0x2bc638980cd08c2)) (q (w 0x2862579c8450725 0xd8c3bb854107f2 0x14c4389846115e2 0x151c562841695e3) (w 0x1dec231878095eb 0x211432d890895ef 0x3b436980cd0726 0x1ddc1fc854106c6))) (q (q (w 0x155433d49098e26 0x71427c4af987fa 0x162415d8123098e 0x12cc42e84470892) (w 0x105c3bd865b0862 0x3343b9834f08d2 0xff429f80ed0da6 0xff40f08ae90e26)) (q (w 0x2bc44848af90f0a 0x3943798713019a 0x2ba61268122838b 0x111c224857f0576) (w 0x11a43bd84310966 0x2b9c1d78aed0ee6 0x2be43c281c50aa6 0x2bc448483fd03c2))))) (q (q (q (q (w 0x1c4c06680e50de6 0x242657c8784838b 0x2bac573c46f0ee5 0x33420b865f11aa) (w 0x7143c083530a62 0x1c4c07686d315de 0x155448d86c0838b 0x246e1e182311072)) (q (w 0x1e0c0ff81c50ed9 0x2243bc866f0d7a 0x2bae5628546838b 0x2bb61a98ae715e9) (w 0x3342cd87810a7e 0x1c4c57780ed0da6 0x1bcc38981c51212 0x7fc298876d01ca))) (q (q (w 0x1de433786bd0f06 0xb442a341c58112 0xd942a0838f06ea 0x211446a87730eee) (w 0x197432d865f110e 0x26bc1de853d0826 0x1dd404487790cdf 0x2b9c3c046bd838a)) (q (w 0x17041b287769213 0x1bcc4cd865d110e 0x2b9e3bc89af01ca 0x2bb2577c46f0a8d) (w 0x2b92576c5410a7a 0x2bb43c08af18b36 0x1e144d78ae70eee 0x1de4398877f0d7a)))) (q (q (q (w 0x1af60e287750112 0x2b9e237834d15e9 0x23ec2cd87810ee6 0x1504398877f135e) (w 0x1e12576c0ed0eee 0x1af43698aed0cde 0x1dd429e80890ef2 0xd404f466f838a)) (q (w 0x1bcc369807d0d7b 0x18cc38980d301ae 0x1de43378aed819a 0xd9420e466f8112) (w 0x2bb41de8777135e 0x2bee2cb854c95eb 0x1e0c57a8afd8f0a 0x1dd404487790cde))) (q (q (w 0xeec485466f838a 0xaac45b837500de 0xb1c44388430ef6 0x105c487865d058a) (w 0x14f43be876f0e5e 0xab447448b786ca 0x22de29e88b700ee 0x2114474c5431075)) (q (w 0x120c2a7490b8c76 0xd941bd82ab0ef6 0x2bfe01a863295eb 0x2bd40358b01813e) (w 0x242c2e086f301c6 0xd3c1a686d30f02 0x22de1b2853d116e 0x1e04485c47d0a9d)))))) (q (q (q (q (q (w 0x1dda57ac417069a 0x1e0c0e28775116e 0x2243bc80d903fe 0xff43b9866f0eda) (w 0x71638980890ef2 0x23941238a2d0c65 0x15041fc8ae28cdf 0x2bb43bb871306ca)) (q (w 0x1fc4648784916f 0xddc44c48e58ed6 0xef43b982ab069e 0x38c580489988c2) (w 0x22642a74a2d80fe 0x2394337876d01c2 0x1e1244cc76b0eea 0x1e0c46488b7077a))) (q (q (w 0x1dec51686d31132 0x1fc3ba80890ef2 0x108a44cc1c50ed6 0x2a72211c899038a) (w 0xff457a4899877a 0x1e041a686ac91cb 0xdd428585111216 0xaac472865d110e)) (q (w 0x1dec3ba85390ee6 0x1dd41df87131086 0x1bcc044877901be 0xefc45b48e58846) (w 0x1e0c3bc86f3116f 0x108c044877511ca 0x242e575899a91cb 0x1e12516c0d30e25)))) (q (q (q (w 0x2bae10c824911e2 0x108c37988b70ee9 0x21fa45bc0890ef2 0x12942f283f30996) (w 0x296c2b685690466 0xefc20c865d1092 0x1ac45e43f38aaa 0x21241bc8aeb15db)) (q (w 0xfcc32e850b110e 0x1df43b7872f0832 0x15321f9c535077e 0xfcc3c084198b42) (w 0x2bf43b68775145a 0x81c30086030bfe 0x23943b688b70f06 0x2243bc84230de6))) (q (q (w 0x2b8a103c1c50ed6 0xe341f9c363075e 0x9c3bb89af146a 0x76c0f886330a7e) (w 0x9543b686f301be 0x21c04487790492 0x1dac103854d0f06 0x11142284423838a)) (q (w 0x149c2bf8a3502fe 0x108c0f781f50a42 0x7143b58207010e 0x111604388bc8847) (w 0x11460e2876b040e 0x149c0f880270c65 0x15e42ffc871071a 0x81c043842308a2))))) (q (q (q (q (w 0x492211c1c50ed6 0x2682300c0270886 0x3d44cf806108fa 0xc5c0ae86d103f6) (w 0x2b844d382e30612 0xdb405e83ed04b6 0x190c3008a35071a 0x7c40f787791362)) (q (w 0x16a404381db1312 0x7143b582070112 0xa1426246038846 0x1316043852703de) (w 0x262429484410249 0x7d2220c1db03e2 0x74013809f050a 0xc3c1f683ab0882))) (q (q (w 0x19bc2628a3510e2 0x81c04380890c06 0xeae21181c50ed6 0x34c3b6866f0de5) (w 0x15541fe894d01b2 0x1e1429582190e26 0xeac2a687830846 0x2243bc81c50ed6)) (q (w 0x21c1d785fe8757 0x7160e2876b040e 0x7160e283ab08a1 0x492103ca490895) (w 0x108e0f883ab9312 0xc94265855d1165 0x21741c785090b1a 0x28242844441908a)))) (q (q (q (w 0x1a74353885d111e 0x114629f852f0a8e 0x14c436980d715cd 0x22f4062876b0092) (w 0x14fc22887750102 0x1df43b7872f08de 0x97c12780e5069a 0x1dfc135816302ca)) (q (w 0x1c4c1fe873104da 0x165c45c89f0898b 0x1dfc13684c50f06 0x131612780e50e62) (w 0x5dc0e980450c65 0x93c1438093018a 0xdb41c545ff81ca 0x841d080af0c07))) (q (q (w 0x24c31980c50182 0xa2c2cb85ff02ba 0x1de426280e5049e 0xe82262c4d90ee6) (w 0x93c072828b0b2e 0x11422ffc4c507ce 0x1632228c34d08de 0x1ddc2f085430aba)) (q (w 0x132c22882050bfa 0x103c32d885d0a12 0x1c4c0b183fd02ca 0x17fc12f826d04d6) (w 0x13141d783e70eea 0x1df43b7872f0efe 0xd3413881c50e62 0x81604487790ee6)))))))) (q (q (q (q (q (q (q (w 0x11463b588a314d1 0x26bc2a08a2d15cd 0x1e0c3bb84510a62 0x29a2262c371073a) (w 0x26bc20745e18126 0x1dac2e088870cba 0xefc3bb83650bc2 0x81437984c50eea)) (q (w 0x1de43b9834d038a 0x2b1420742058112 0x1c4c2a083f90a8e 0x2243bc834d0eee) (w 0x11bc10287850a56 0x18b2262c7730f06 0xe4400682c50f76 0x1df43b7872f0c66))) (q (q (w 0x1a744228ac30a82 0xf043bb85410a8e 0x2243bc84c50766 0x11bc10287850a56) (w 0x16ea262c7730f06 0x11e42188447093a 0xdd415282ab0ef6 0x103c32e88871092)) (q (w 0x17861b28535077a 0xe743bb8775135e 0xd341028785098a 0x1dcc0e280890ef2) (w 0x1bcc12f891a840b 0x13dc4f8828f0ed6 0xd3c36980ed039a 0x1dfc29a85e1098b)))) (q (q (q (w 0x17862a185a10e62 0xd3c3bd82ab1115 0x120c3b583bf00ea 0x152c53486f30da6) (w 0x33404d80e501da 0x26bc2f0878515e2 0xe742d087770eea 0x16122f0c7310efe)) (q (w 0x11241c082bb15d2 0x1dec2598431088e 0x23542a3846108d2 0x1b4c1a784170cbe) (w 0x33407681e10a62 0x1cc43bf8af108a2 0xe061b885e10f06 0xf0c20785b90cb9))) (q (q (w 0x284410c89f30de6 0x14ac398877f012e 0x17843c183810f0a 0xe043c2852b098a) (w 0x15041d087310efe 0x1e042f087830eee 0x1de40e28773040a 0x228c45e43818112)) (q (w 0x9f448d84518ed6 0x2532262c37104be 0x13141438219145a 0x1e142aa852b0786) (w 0x1b4c0e680ed0b36 0x27fc31944c5869e 0x131437985b98132 0xd3c36980ed039a))))) (q (q (q (q (w 0x13162f08783067e 0x103c22483af13cd 0x1dec4478431096e 0x58c23084690d8e) (w 0x9ac13e8a231072 0x1cc43bf825f04da 0x16222fec59b0f0a 0x211442e87bb150a)) (q (w 0x1a8432d82c504d2 0x17fe2a08417121e 0x664321c85103f5 0x17411d84f509e2) (w 0x73402282870b72 0x1c4c2ff80d70da6 0x1dfc04c8633001a 0x1e0c398876f0e5e))) (q (q (w 0x166c3c285550bc2 0x2042fe878101ca 0x1e0c2a084c501ca 0x11420ccc7810bc2) (w 0x21242b682190462 0x1bcc1e1840f0cba 0x14ac2aa84c50332 0x15041c0859b0f0a)) (q (w 0xe841b887830eee 0x1dcc10287810bc2 0x26bc0448779038a 0x11220ccc0890ef2) (w 0x103a102c4b7023e 0x29742c643818cb6 0x24d2228c5530a86 0x11e43bd85390556)))) (q (q (q (w 0x131632e854b08c2 0x1e042dcc47d0a95 0xebc262840f069a 0x13162bf8581093a) (w 0x131422882650e25 0x1de41ce87770eea 0x1db43b981c50112 0x261c31944518332)) (q (w 0x1e0c0ff876b03b6 0x6643b68451098b 0x11460448779135e 0x13160cc84c50ed9) (w 0x7a61bd81e90879 0x1c4c42280d9115d 0x85422c45e18726 0x21040f4421588ae))) (q (q (w 0x17820f4c539110e 0x1e041b28543069a 0x164c3bb8775135e 0x1de422884c5073a) (w 0x1db43b981c50112 0xfe420b44518332 0x14e44aa44c581b2 0x1db42a185e08bfb)) (q (w 0x1de43b9834d0332 0x2243bc89af0112 0x17fe2c985b88bc3 0xdc41d085e10f02) (w 0x28822f0c1c50112 0x1dec422852d08d2 0x228c4d78ae10726 0x1e0c0ff85410ed6)))))) (q (q (q (q (q (w 0x1de42f08775073a 0x1db43b981c50112 0x2b1c2a345e18332 0x1dec1c58469075e) (w 0x7c43198ae1004e 0x1bcc06f866f83b6 0x1dac4518255135e 0x1dd41ce878303fe)) (q (w 0x142c283836306ca 0x71404487790bc2 0x11440cc876d0ee6 0x10c422444518eee) (w 0x1a741b18af28bc3 0x36423485470cde 0x26bc389877b0a82 0x24c57087770742))) (q (q (w 0x1dac3c187730ef2 0x7143c1852b03fe 0x6643b684510f0a 0x120c2a5466f8112) (w 0x11e421884468907 0xa943bd849d0d43 0x212412885fd0ae2 0x22f2128c535110e)) (q (w 0x86411686f300fe 0x6643b684510f0a 0x1cc62a188388ae3 0x1974360841304ea) (w 0xd942b8825184a2 0x1ddc1ce8775077a 0x11443c2866f038a 0x1de43b981990eda)))) (q (q (q (w 0x94213ac7a30112 0x1e8c13a876b044e 0x1ddc3ba8365077a 0x11443c2866f073a) (w 0x7143b981990eda 0x298a0ccc0890ef2 0x2a440f741c5833e 0x164c241425183b6)) (q (w 0x196c2888af284eb 0x11462a184170d5a 0x154c2b8c9310825 0x852337c57f075e) (w 0x131c3d1c4790862 0x22de23c854a9147 0x132416283270655 0x1622193c85d108a))) (q (q (w 0x2294272432b9146 0x22962a1803e9147 0x17764b3826b0bb9 0x322472c61f05b9) (w 0x27dc1bd40b5816a 0x3ce07988fa926b 0x109247dca530a8d 0x941c349558b46)) (q (w 0xdc47e49a1870a 0xef429a8a60934f 0xe2c53d81f4935f 0x282614b857293cf) (w 0x254a516c3f715a1 0x34c5714a5381ae 0x21c2530c3f914bb 0x4640fa4a638736))))) (q (q (q (q (w 0x24ae495861e9523 0x2ae2056c0e50159 0x1f1437c8ab9877e 0x2b0e3de80f101ca) (w 0x2662562c3e70b05 0xdd43e0863b108a 0x2b1e14a8299052e 0x95e14d829504ad)) (q (w 0xe22568c39d15f5 0x104a570c387061e 0xa43b74ae981b2 0x1f242998a3895d7) (w 0xa5414b896e9473 0x2b1e1de8ac692df 0x2bd614c82971251 0x22ea57ec8810f79))) (q (q (w 0x33420948bb8102 0xfdc3e04b01875e 0x167407884249607 0x1ac0438afc960b) (w 0x2c1e1bd87bc95fb 0x2c260a28197051d 0x112a549c4b31525 0x147c2be4b0b8862)) (q (w 0x2c36183830b070a 0x265a51cca390fb1 0x2141494b0f82e6 0x2c4e01b82929623) (w 0x1ef246ec8dd06e9 0x11a42a34ab99572 0x2c5e2308546962b 0x111a583c087160d)))) (q (q (q (w 0xfe438c4b198a46 0x2bf40f84b1b8f8a 0xfdc101876f0232 0xa5c0ff878903b6) (w 0xfb257ec7c1052a 0x29a41c68447062a 0x28d4043852306da 0x221c55c81db072e)) (q (w 0xfdc37c838f0c92 0xa6414b81db072e 0x1f0218ac7c50f82 0x93c31c4a099412) (w 0x26bc1d787d90526 0x2204035809f06ea 0xa5450486f901ca 0x192444383150f12))) (q (q (w 0x2bf43d08b03071e 0x1f043e282970a82 0x148c56a43158532 0x1ef404883890526) (w 0xd3c3dc4091862a 0x33407686d9082e 0x148c588809e8a47 0x196c18a87bd0122)) (q (w 0x1e84581838f108a 0xa6414b87c515fa 0x51a048c7c10a82 0x148e08d83158262) (w 0x24414980290112 0xa640358b068113 0x2c4c5754639852a 0x1dba044c0910112))))))) (q (q (q (q (q (w 0x2c62048c4750a46 0x7bc51a838d0af6 0x1ef43c481db010e 0x14ac29785310fb2) (w 0x153c3ea40898112 0x14bc2a340898112 0x2140ed8a568a47 0x14bc29887bd0f12)) (q (w 0x211434e85470df3 0x1f042a083950526 0x2242308299052e 0xe52044c8430faa) (w 0x1f042a088ed91da 0x2c6a504c299052e 0x2443dc4ab981de 0x1a742a382930132))) (q (q (w 0x1f0414c8395108a 0x2c5c14986f9052e 0x211434e82930df2 0xa5c3e08299072a) (w 0x10c408d844a8123 0x25bc23084730ede 0x26bc3ec82750fa2 0xe743e287b90f7a)) (q (w 0x189404887d5073e 0xe54324864d110e 0x1f040448299052e 0x2263e085430526) (w 0x25ba37cc53f0fa9 0xa6414b84651256 0x24ae04487b90f92 0x151c56ac4690f71)))) (q (q (q (w 0xfdc1c788450d3a 0x14b42a08299052e 0x2bf61ce854c95d7 0x14e44c58ac70fb1) (w 0x1f5423e89b10f7a 0x1f2449587d115d6 0x1a7a495c7c10112 0x2ec38c4ac783d2)) (q (w 0x1e8451c866d10ba 0x167c2d184610fa2 0xe7c044854d0a9e 0x24ac3e2812b0fb2) (w 0x2b543e447198f82 0x24ae38c87d50112 0x1c643ea852d1411 0x22649580890f92))) (q (q (w 0x7c238cc3db0709 0x12244d8492b810e 0x2b560438a689413 0x1504296846911d9) (w 0x1f243e08299052e 0x1cfc14e87b90576 0x12044d848ed8112 0x2c0e47687d515d7)) (q (w 0xb6c55c80330db1 0x19d442286270722 0x2c0c3b782570cda 0x27c3c484610a76) (w 0x1f541ce89271362 0x743e487b911da 0x1f0453d8b110576 0xa5439f8297053a))))) (q (w 0x150c1ca42578112 0x1f4236cc299052e 0x26bc4b787d90bfe 0x28e43e848ed8f8a) (w 0x4ac1cf8843125e 0x221c12b87bd11da 0x193431286491082 0x1b663e087b90db2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(4,1053962173398220933),(5,10470064156),(10,126033025614159698469126149),(11,7674638256168252850309),(20,1843241),(31,35667591746645609616678932),(32,140754200305877),(38,389300641935207681905832887037490209366020),(39,14020088513050473963580),(40,3189150858733424164177580376735061221398781969),(44,7969952822021810364549),(68,1605699),(72,1031443619800596547),(81,562997787881807901),(82,124255954919495),(86,119859720757403),(89,708130115659372099509044879381),(90,708130115659372115452030607389),(93,1720443782971269151),(97,66498963705999737239085196),(99,130857454837958),(121,77380587561803585030471825),(142,2150183033198643116711202311913476),(145,810742502202318980),(146,1026915284316102788),(147,1026919682362613892),(148,1026919682631049348),(149,16980582625),(157,131949516365865),(158,37782141889192951520952351),(168,14794766160564486242338),(170,9335065929974743187604),(190,125355601207437),(195,1720442135784071215),(204,1376296),(214,6641390864323119161396),(226,16040476847),(231,188022797295698),(234,8855301951524280041616),(236,1842004136921817106),(244,1032473428562000832011971362869),(258,8892375604550803300525),(259,8560320682280187363476),(263,8117549265122437005452),(264,1130528863346401448),(266,1121527164670066785),(270,14020088509750529499195),(282,117268165960611931365933084),(285,8633945525139679756445),(287,8633927506343123763357),(289,9335106447525364908189),(296,14020340728924063301724),(299,1744963),(300,42540427911503349861769561325069213852),(302,37783101282028116576272420),(313,4612122915425703477313),(314,139104932995301),(316,3547423),(329,1081411),(334,13221773444),(335,13355991172),(336,14161297540),(337,1859716),(346,11953940561512800755716),(350,116561924366468),(351,125358017388676),(352,125358554259588),(357,1468216364308684806),(358,1687751),(368,15053020595190753755202),(370,13758644356),(373,13892862084),(376,14698168452),(378,119860593524899),(386,126034501605920164077404172),(390,594278926303732231058777817224),(394,127554691563656),(403,124825760262757319745069129),(405,115461603283137186337923166),(426,594280135450822683336519721044),(431,240188780329896535873913356319),(435,12544308438262912557124),(439,14631469267),(443,1032496701269499159556171407428),(446,309515538334606165947242061853),(447,15089914065743839068194),(448,1855536379099578448),(449,66801010733996155004666020),(456,188022797295686),(459,106115020243101),(467,124826092304153396034289690),(469,68915450241121649538793604),(505,66800936591185455985909792),(524,136905372664001),(525,309521886412797393246775394364),(526,3579091739247999860768),(527,136904768757953),(528,1720442133703827487),(529,8412530547011919970436),(535,222108060508226),(544,37726326911395888908875659220119012957561662308386),(546,14295728309),(551,4612231011162743357471),(552,29319919505397767291011103),(553,302093037066762025235068084265),(554,53199193175658590463164552),(577,140754200436965),(597,15385147562958699274317),(599,13429734148748914294828),(600,2515288693821595319438654726225964),(606,9335097462319832735908),(608,1080994217999302828),(609,1135039063399170220),(610,12986944724889504325663),(614,1648379043718479918),(619,131957436039342),(635,77380144839928223009882272),(644,210014103650366),(649,1720439935150309427),(652,3514709),(653,129359564235807841105625138),(657,1693419988264484949),(689,138555311210682),(695,77380587377131808972079252),(696,36876591366748432358686752),(697,3579060210201176481821),(698,9297861642867715055701),(711,1139540462862303419),(712,117110941851805),(727,14647012050793696116740),(728,936835043887792261),(729,309520072839564499569741529136),(730,107598678076773038304157764),(731,14352044302795457003554),(732,17181909233),(733,1711436585663037532),(734,37783101282031965672382500),(735,3547445),(736,12544222866021097578525),(738,1135032458745126981),(739,3547409),(742,3350805),(744,3318043),(745,3350811),(746,1720443782971244575),(747,3383583),(749,125358554259621),(750,8633945526240131063985),(751,131957435981998),(752,129757943210148),(753,1819486138784964626),(754,14610298719827390726178),(755,14352044320389790793794),(756,12986944728738600427593),(757,107598124629397786098835497),(758,14499618272979467206722),(759,14794766178158820032578),(761,3416373),(762,3121461),(763,1724943534777884754),(765,12544348966810663755796),(766,12544240884268099321929),(767,16980582641),(768,1049447026616762533),(769,990912328840544404),(770,1032479775865302696979031826468),(772,3350845),(773,1925252),(778,3547457),(779,3252549),(780,3285317),(781,14942340130748496445506),(785,4169450589554852831249),(786,3481929),(787,3514697),(788,1081379),(789,224307083763778),(790,14610298737421724516418),(791,126035018231867610875183154),(792,1081451),(793,11275370536),(794,15301902436),(795,10872717384),(796,1531323389108453443),(798,3481969),(799,3121493),(801,130857454518438),(803,1153060604975915181),(805,1026924081684324520),(807,7084252354570109820981),(809,14228160596),(812,12885983296),(817,16712007905),(818,12752142511),(820,16912515196),(821,16107208816),(823,42540427899121530436279532401279352864),(824,3449189),(825,37783396497497736975376444),(829,37783433305411991298629661),(830,3285357),(834,15033466976),(835,114852565098911132782731356),(836,1837530228068040750),(839,99509896257557),(840,77380587593326035388268757),(841,563016480854868028),(842,124826092412252981700476978),(843,12080676916),(844,9664757776),(845,1081416),(848,136905037226180),(849,37783433354950489835978772),(853,1081430),(854,4501537032072843501599),(856,2535603290470878943056945564057636),(857,881448370804924729786653646889),(862,972865490375549061),(863,125352446599209),(872,8412530547011919970441),(876,16710959171),(877,1117012568181407864),(892,16643973187),(893,126034796825896133218549796),(908,9335065929974743187652),(909,14130498728526183006240),(920,1720443783441211454),(926,127558517047465),(928,76169411000695342704590996),(942,77380587633869427754893516),(952,633901773527669425848832401556),(965,29319919505393919335858193),(977,136905171443809),(989,8052963399303364416785811996164100),(991,815249400431542405),(993,10872717398),(995,99517144924293),(997,8855464075059792781364),(998,125352446664809),(999,1026937271394050132),(1001,1540297599323136085),(1003,129200737288277),(1005,810733703222796349),(1050,19608161693956502602547372067530203165),(1051,846776247090651269),(1052,1720443785051881534),(1053,1540295950055694421),(1054,104465551450281),(1055,210013029818430),(1056,3416421),(1057,16711983320),(1058,3383639),(1059,2810185),(1060,3416445),(1061,3121505),(1062,309521886338974382107604516944),(1063,309521886338974382107604516896),(1064,130857454428326),(1065,633896029395843134206034288785),(1066,188022797295667),(1067,77380587570808037050065044),(1068,12544308438262644121620),(1069,125356406153333),(1070,3383679),(1071,1026919679208005684),(1072,37783211921961260960677919),(1073,3121521),(1074,1157564209166024768),(1075,1157562001754161216),(1076,136903760969800),(1077,119305065365576),(1078,119305065463880),(1079,1724945185656176744),(1080,990910679573217461),(1081,1080943080238489649),(1082,8855391997672062066729),(1083,277332120402534598015944507438),(1084,106113677393950),(1085,1540298700445433943),(1086,2892119),(1087,36876591425296876916408352),(1088,36573474423088291454156820),(1089,119303454752840),(1090,107598678058756989319151652),(1091,3416405),(1092,2892117),(1093,1967626492090101650069814245589012),(1094,12654903335411828523040),(1095,3514721),(1096,240188780329896536974230421536),(1097,1720443785052012638),(1098,1720439936224313427),(1099,9445818439365111021737),(1100,37783211944478159451455519),(1101,12581116359116990316576),(1102,81919253839900),(1103,70729281728435107755532450),(1104,9445818439364976648352),(1105,14130714927699797540944),(1106,4280068014048962846740),(1107,1116974629257904180),(1108,9445872508951536042172),(1109,103366241058973),(1110,1080945831702069300),(1111,1855536379099480096),(1112,130857454813353),(1113,2150158270771006118241827568320546),(1114,9445872513898734166197),(1115,17181909221),(1116,633901773306272447823716139170),(1117,1139529467276443805),(1118,12617949332),(1119,128452648465125391567962148),(1120,16644079736),(1121,2924885),(1122,2353017036080758018233946767392788),(1123,130857454583977),(1124,139100368904340),(1125,77379886400860856299815057),(1126,954851638131720256),(1127,88517129191488),(1128,88521222914112),(1129,127554691555464),(1130,3449209),(1131,103366241173665),(1132,1720439935150547006),(1133,14905446625006743552034),(1134,299617157098853708131344203844),(1135,9445818439365110866080),(1136,14094852768264153129022),(1137,1153027619291521184),(1138,15200585535083281694728),(1139,1081374),(1140,188022797295701),(1141,1153060605781213341),(1143,114852565098911131708653597),(1144,1711436585662906428),(1145,106389051217826614903808017),(1146,1711436585663037500),(1147,14020520860264573075516),(1148,103065538353164898097922108),(1149,1607851595344543848),(1150,972865490979455109),(1151,35062427851553545898213396),(1152,3449175),(1153,3137879),(1154,3449161),(1155,257520848090832965900827885576),(1156,1080956277666684968),(1157,2454463750953809599534917858099229),(1158,257520848017045989605989679112),(1159,3579091736498750930976),(1160,227055460081734),(1161,623994323983129723818510745796),(1162,562997787680579615),(1163,9335106447525834768546),(1164,9335106443127318438036),(1165,309520677413105226231113490461),(1166,13023964333070359429180),(1167,309521886338924839761984585760),(1168,5111761502069798697521240633606277),(1169,990909030103941189),(1170,107598936367221066481573924),(1171,12148048020),(1172,1540284404713799750),(1173,117110136520868),(1174,12581147876616525348872),(1176,1589837746590695486),(1177,7047444454062500708488),(1178,2353026940507877405000005461770260),(1179,5192923326925279062997258722361504),(1180,1932097572764876880),(1181,3121495),(1182,8633945525140149616802),(1183,3514711),(1184,1720513059183575134),(1185,564567155771003225575670390932),(1186,126035128867289459990429732),(1187,1153027620096925856),(1188,1026926273861558336),(1189,1535780805556273184),(1190,309521886338924840862301519904),(1191,99136086640987943144554504),(1192,309521886338870791067555569684),(1193,12987016787982039646225),(1194,75263934305763913476087968),(1195,12544348966810663952413),(1196,5192920853161189796119410466226348),(1197,1080989263283986504),(1198,4612235505416387600413),(1199,794719),(1200,1134975283939311701),(1201,114852565098911131373248581),(1202,633901773527669423647929819301),(1203,12617949348),(1204,8633913990596103823522),(1205,1720506462113841270),(1206,99136086609449551411879944),(1207,12101573076292473528387),(1208,77380587534779238151790760),(1209,11207770152),(1210,7708197100478817945883887129886780),(1211,1080989261941514281),(1212,37783211921961261162004511),(1213,106115020071060),(1214,9445602264932722991264),(1215,8633945523490613641361),(1216,2292179711696774801765023678332960),(1217,13023910282177444184112),(1218,279807093712985204193264795680),(1219,103366241173637),(1220,99517749108884),(1221,139104932995304),(1222,139104932921537),(1223,12138480064792407605268),(1224,79172421296209),(1225,66497856775238581375606917),(1226,4868332964281207526567476190085256),(1227,9335097462319832473764),(1228,1540284404713824326),(1229,12986944728738130296861),(1230,1589824000614875206),(1231,13825794191),(1232,990910679573217413),(1233,105564391260213),(1234,102763306875727298473205780),(1235,972870438983278725),(1236,1139539360733257876),(1237,8560320698775009263749),(1238,1017928977191755954),(1240,16712007893),(1241,1540295949585891359),(1242,7674566190327676371077),(1243,76473745654672370307825840),(1244,869298093987987519),(1245,138001327235220),(1246,4612122915425703477301),(1247,114852565098911132782338093),(1248,1720439935351873598),(1249,37783285731459404239716384),(1250,14130714927699528908848),(1251,309520677302483314083717840944),(1252,16712081633),(1253,12886466733),(1254,127558718374054),(1255,136904567210150),(1256,3121509),(1257,9150148076489895723073),(1258,12617949317),(1259,9150454357554480742416),(1260,4353868500592792944672),(1261,1117018059497611305),(1262,869298644079460476),(1263,12544240880419607183380),(1264,102767107247278954608328724),(1265,1585320401255530525),(1266,1026918033095172228),(1267,8117526774614171492500),(1268,287231409033736142290602426388),(1269,130857454837926),(1270,15200626083974682902576),(1271,972877037261029509),(1272,77379886400854259230048413),(1273,77380144839928221734797469),(1274,8376937259345317332081841661321266),(1275,103065206253218178899132484),(1276,59155838735741777242160202555335680068),(1277,125358017388709),(1278,981897982156210240),(1279,62870636594536924620849285),(1280,9150148076489895747649),(1281,1720439935486115902),(1282,136904298922177),(1283,16711950529),(1284,136905372639401),(1285,6896653167013176940455133813817412),(1286,14093861976346131390495),(1287,3481957),(1288,77380144839928223479644320),(1289,9335106449725394895010),(1290,4612231011162609123357),(1291,995364245246640188),(1292,36574359997418665677611090),(1293,37783396443445195127889940),(1294,12953469103),(1295,13135108664975164244003),(1296,1855549574849921128),(1297,563016480854884414),(1298,1080943080238358569),(1299,12752167078),(1300,1715937986401435752),(1301,107601666485341776270606372),(1302,12986944724889839869981),(1303,14130629332913497563162),(1304,299617157098853708131478446100),(1305,9445872513900143747260),(1306,972894631594852533),(1307,9298023808193663434908),(1309,1711436585461653564),(1310,544992735825420373),(1311,2535603292889062655211326757535792),(1312,309521886338974379358221385796),(1313,114857251049340192068108348),(1314,124807187701924),(1315,99136086640974748669059080),(1316,124806717800596),(1317,9445809432165856174240),(1318,99135754491495030840434705),(1319,1153027620096704575),(1320,15302434957),(1321,12987016787982039638033),(1322,1080989263015518249),(1323,1031423832416747653),(1324,864757655955570729),(1325,14020088509750529450013),(1326,292183169190877664491052720157),(1327,1711436585461653596),(1328,35666890761360860283920413),(1329,1013430876733325493),(1330,13134604256868827963428),(1331,1139542110049312935),(1332,139101174407316),(1333,980480551227314684194674253890),(1334,139101174407332),(1335,107598678058756989990314020),(1336,77380587498732848476881044),(1337,210014640627806),(1338,881448370657337264750505599044),(1339,7708197100478817927867835863113764),(1340,99135754568059523376398344),(1341,1613989),(1342,8634103167071704154212),(1343,1004371444501381182),(1344,107600485893723258083909700),(1345,851249057170784348),(1346,1783487032539594798),(1347,13134604256868827963460),(1348,132506722255023),(1349,119860593524822),(1350,1153027620096835759),(1351,4259594797033907313970616283948568337359142946),(1352,1031427680908943508),(1353,9445872508951535780027),(1354,9335079421529420005533),(1355,1026924081281597608),(1356,1085495066834100390),(1357,37783211944483109401493536),(1358,37783211944482007742152735),(1359,2109620691987628867296612329979912),(1360,12987070831177568526368),(1361,8892384591956164354210),(1362,12617949347),(1363,15348127970173423058976),(1364,1032479775865302696979031826500),(1365,106115020120092),(1366,14020088509751603462235),(1367,13023923784178958221332),(1368,287231409033736142291944603668),(1369,70730019575680607756501149),(1370,131957436063918),(1371,37783101282034714451451940),(1373,130307430326404),(1374,36574359898332876335915028),(1375,4746640985562022818361921911685282),(1376,1827015),(1377,12544740839357175201859),(1378,9335178530960543547549),(1379,933438225419170410020041424949),(1380,117110606307506),(1381,16980025501),(1382,1121528813937426625),(1383,12986944728737324990481),(1384,139104932765889),(1385,139104932864216),(1386,139102516682933),(1387,76472859994752709356159124),(1388,9335065929974743072916),(1389,250090185208498723104602972189),(1390,9445872513900143747292),(1391,1589835545956769874),(1392,972894631594926228),(1393,35666890770370808653692960),(1394,77380587593333730224390304),(1395,299617157098894243277373513760),(1396,12986944728738600329247),(1397,16711852201),(1398,12617949205),(1399,13872496543863466238025),(1400,9335137997463043195040),(1401,1860051523598999634),(1402,188022998622275),(1403,8855464068462723014696),(1404,563003283292282909),(1405,139104932790465),(1406,17181909205),(1407,92368708640808),(1408,1585388575674605662),(1410,9335065933273747882177),(1412,633895424932888291445398864032),(1413,127558718357668),(1414,77380587498748243787522253),(1415,9335097462319832506541),(1418,13872496543863466139721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695758,get4 s2695758 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695758 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b636c84610a9d 0x74497c3150edd 0x1f2416085db08da 0x1b643dc84610112) (w 0x11cc49749af84ae 0x9c22484ed0fa2 0xa742188461003a 0x1ee44d787a30a96)) (q (w 0x1184476839f0f8a 0x1b66044873f0db2 0x27c4438ac30f41 0xe5404886490406) (w 0xc543b787c10a82 0xa4c00e8025004e 0x14bc0448299052e 0x95c3de86d90faa))) (q (q (w 0x95c29187bc8123 0x23b623d80908527 0x221c0ed863903e1 0x25bc10086210f12) (w 0x1ee43e880290f8a 0x110c476876f08ee 0x14bc044809108c2 0x95c3de86d90faa)) (q (w 0x188636c86f88123 0xb0401285db124d 0x22604482570122 0x1ee423486210525) (w 0x2443e486d90faa 0xa640448789158e 0x11a43de829b052a 0x1f2436c87d50f72)))) (q (q (q (w 0x249a044c2570122 0x2432940918232 0x20c32942578fee 0xa5603e86528527) (w 0x7b608c81dd03d9 0x13e2160c1b5113d 0x161412184d10372 0x4bc0dc81488bb7)) (q (w 0x1704069894a8c43 0x15544274639877e 0x48a36cc535077a 0x95437b46f9804e) (w 0x1f26218873c8edf 0x1f461de855510fd 0x213e07080d90d99 0x227e127859b0b09))) (q (q (w 0x90e0b182430b1d 0x163e03780770009 0x6601180190285 0x23b62aa823111dd) (w 0x105a477c22f0ad9 0x2622497c34f01ae 0x11ec3e4494b8106 0xef434a83808f93)) (q (w 0xd942a183f70a6a 0x1d0c3a58747069a 0x155407e80fb073a 0x146c49f883a8703) (w 0x3ec1b2854307ee 0xc0c021451b81fa 0x1d2c1a684508087 0xc0e06c83fd0e86))))) (q (q (q (q (w 0x25be1e1822d1299 0x26be22e82c30721 0x245c51cc9d50c51 0x18a400c87c69573) (w 0x2b0e0418a568033 0x1d0a563c1db0c52 0xe643a3874b15b6 0xd3c3a14adb95a6)) (q (w 0x1b4400f80610d9e 0x1144041833f124e 0x1d3c1fe874b0c52 0x2a5437780d115b6) (w 0x1c3c00c8ac70ea6 0x65c0ce81910e6e 0x97c0ed815304da 0x6607b87591572))) (q (q (w 0x1cdc3af83030e1d 0x16542cb85930e9e 0x76c4d481fa8607 0x153404980190eb2) (w 0xd9448a40198606 0x26a609881fa8607 0x1cba54ac26d1079 0x2ae633184810052)) (q (w 0x146a563c39d1469 0x26c43a3874b0a6a 0x1d3c00c87670aaa 0xf0c2b4451b9572) (w 0x283c1cb86b70dde 0x127c2a68a1f0b56 0x1d7c3a983810a66 0x146c230847d08f2)))) (q (q (q (w 0x1d9c2aa8ab90e9e 0x15a200cc1db0032 0x1d4c24f8a1f13a2 0x86450b838a8703) (w 0x1efa28dc08703de 0xaac21e47bf811a 0x1cda4e8c0fd01f2 0x20c3e34ab98406)) (q (w 0x2ae2581c62915b7 0x2c0c397866504da 0x2ae60ed80190ec6 0x28e24f5c13313d5) (w 0x1d8c1018737127a 0x1d64581872f0032 0x27a200cc0f71572 0x28e61df83fd01a6))) (q (q (w 0x15fa44ac8950725 0x103a1efc3df0982 0x51255cc583075e 0xc4415e4b038226) (w 0x1d4c2998380960f 0x15541fb85888703 0x21661de88589623 0x11a41bb869f0a45)) (q (w 0x4bc54c43778556 0x1d4c24f8a1e9533 0x2c5e11c81ec9627 0x2040f582310ddd) (w 0x14dc07c80fb00d6 0xe1a58cc0190e66 0x14dc1ce88f791ee 0x2c6442480190e66)))))) (q (q (q (q (q (w 0x14dc47b4b1b8be6 0x2c6442480190e66 0x244434e48f78be6 0x11a425749118a8e) (w 0xfd4162891108de 0x17242e585e70cfa 0xe6c3a783c300f6 0x15ac2b6830111ee)) (q (w 0x40f58b1b0ec6 0x1cec0a680f90006 0x21242f987470eae 0x18bc1b1874306d2) (w 0x3f400c87330a6e 0xcdc166400381f6 0x10c419bc45900f7 0x172e23087c90262))) (q (q (w 0x1b3c06b83f90f15 0xcb431485b10e1e 0x19f616182cd0672 0x1d7c0e4847f0291) (w 0x1d4c234843b093e 0x18a401b87c90262 0x1ccc29b80fd01f2 0xe6c3a7867d0032)) (q (w 0x1cbc3148037013e 0x210400c87330402 0x1b3e07285f31632 0xe2404f801d0c51) (w 0x3943678763073a 0x89c11887370dde 0x1d1c2f98b190006 0x14dc31783630e86)))) (q (q (q (w 0x3ec07e80190e66 0x1ccc29b8b128007 0x155400146298032 0x97c2ea870e8007) (w 0x1c3c57c86ee8d9f 0x3c4072874f0e77 0x4a23abc0190e66 0x5240a285cb006e)) (q (w 0x3dc11d824b025a 0x80439784610eb2 0x6439981ff0e6e 0xa1c2d2874f0e76) (w 0x1cbc0e48757051e 0x1ccc0ff87370402 0xc36086cf0032 0x1ccc29b85468497))) (q (q (w 0x92c001869f0032 0x1d7c23787428497 0x1ccc29b824b0a8e 0xe001869f0032) (w 0x1a541d78363070d 0x16fc58c85550702 0x11e431486770cda 0x14dc07e80fb1362)) (q (w 0x1d8c1ce80190e66 0x26c2125c7470006 0x92c3af838188fa 0x92e3a380030ec6) (w 0x1d8c12584611361 0x7ea001c7470006 0x1014387424b83be 0x155431786491076))))) (q (q (q (q (w 0xd9429b80fd01f6 0xe00c87330006 0x18a624081fd0e5d 0xb0c3e446778a96) (w 0x1cee4a382c08d9f 0x1d6407b88eb01ca 0x1cee39d82908eaf 0x1bbc1df874f01e2)) (q (w 0x8640f3875706f2 0x1ccc29e875901ee 0x23ec4e8478b8032 0x64399853d08d2) (w 0x23ee0ff873691ef 0x2b743a988f70e85 0x1d437749118b32 0x14f41d783e106f2))) (q (q (w 0x7aa4a3c0190e66 0x1aa42df85810432 0x3e407d846f0a8e 0x1d0c00c87330a7a) (w 0x1d9c2a989110ebe 0x6439980750006 0x23ee2ce88fa8d53 0x3f407d86950d52)) (q (w 0x251c00c87330a7a 0x1aa6001876706ca 0x1cbc39b824f0ead 0x64399820103fe) (w 0xc640c184c08eaf 0x1bbc47d87568307 0x1ccc00187670d52 0x1f243a943198032)))) (q (q (q (w 0x1d0c47b867d0d53 0x23de3a787630cfb 0x1ccc47b82010e5d 0x170437787630032) (w 0x1ccc3b183190e9e 0x181a18cc3650032 0x118c11b82b50c32 0x1d3c3af85c108de)) (q (w 0xbf43c5859d0b36 0x3ec1bc837b03d6 0x53c0a680f90002 0x1cbc39b853d0ece) (w 0x600c87330402 0x1d5c2ce867d0e9d 0x1cbc00080750dde 0x151c0ff82010e6e))) (q (q (w 0x14f41b280030ece 0x17c434e80190e66 0x266a000c7630632 0x3c43a7870f07f2) (w 0x1d5c377873b019a 0x804397875901ee 0x1aa20a6c0190e66 0x1d7c4cc84630586)) (q (w 0x53e2ce859b0e9e 0x1bbc10c807503d5 0x1cbc0a78757029a 0x151c0ff82010e6e) (w 0x16fc422865d0d3e 0x4322863b110e 0x1d9c07c80fb0ec6 0x64399853d0006))))))) (q (q (q (q (q (q (w 0x1704095874e8003 0x1d40f585f90a32 0x3ec10c824f0dde 0x1ccc29e836501f2) (w 0xfdc20740f98032 0x1d3c3a1814d869a 0x1d7c2c083af0256 0x53e2a580f908fa)) (q (w 0x11e43a189d10ea5 0x3ec2a986950cda 0x64399853d01fa 0x11e450f40fb88c2) (w 0x12740a7865d1082 0x118407c80fb0afe 0x1ccc29e83650a96 0xc3b380010032))) (q (q (w 0x3ee240854a81f3 0x1ccc07c86770e6d 0x20ea07cc0010032 0x131438740fd87ee) (w 0xd3407e88450cb6 0x1d3c39b875f0e86 0x3e42ca85970b26 0x600187670002)) (q (w 0x1d1a07cc51f0715 0x1cca0a7c0011362 0x1cdc0a780190c52 0x43a3839d15f6) (w 0xa3a0a7c0030ece 0xcbc215431981da 0x2c3419783608be3 0x3cc582842b15ca)))) (q (q (q (w 0xe6c3ac80f701e2 0xbe41e840f387b6 0x1d4c2318a1e865f 0xd8600c87330a62) (w 0x10c4098847b066d 0x80439783d18f92 0x64399814f0ec6 0x3ce2ce80f28c0f)) (q (w 0x14941c880a51129 0x2ae2052c3f703f6 0x1424509855309ba 0x29412f826d0b1a) (w 0xd8424e813107ee 0x2104422885d111e 0x151c34f869d0d4e 0x3dc303875308c6))) (q (q (w 0x80439785310eb2 0x7fc39b80f30e9e 0x43a380190e66 0x53c3b180030ece) (w 0x4c404a81488003 0xd860e4847f01e7 0x1cdc000875f15e2 0x1d8c10081ff0e5e)) (q (w 0x3dc0018767029e 0x150c00c87330eb2 0xe244854a8003 0xdc04f40198b42) (w 0x53e01382bc81ef 0x10ba000c0010e95 0xa6c315442f8536 0xa4e04382928537))))) (q (q (q (q (w 0x1882303c3091619 0x11fc54c461988fe 0x18a61ea86908c43 0x12aa315c53b0d65) (w 0x14dc47644ab878a 0x12c624684b08cef 0x23e233ec5411461 0x141c33946918a56)) (q (w 0x1aa62a08abc8ce7 0x25d2359c1b51611 0x59c53b46ef8a66 0xc9e201832682cf) (w 0x1142387c5431129 0x11fc2ed445187ee 0x2962a080a48bb7 0x101e20382ed0811))) (q (q (w 0x2c42204c2030331 0x14bc33e472f8a86 0x59e29981668cfb 0xc9a399c5371235) (w 0xeec17043278686 0x60c06247378762 0xdd239dc5850307 0xd941558743925a)) (q (w 0x145421b8a408e8f 0x262a21bc5350a1e 0xc442c2474b8912 0x53e187814e8623) (w 0x17f41bd858f0e6d 0x19623a7c0010a7a 0x110c15f47538106 0xe4a221cae1004e)))) (q (q (q (w 0x206c53e475787ee 0xaa425084388eb3 0xdd23afc5150a0e 0x212444383c512c6) (w 0x1af604186bc8ec7 0xeae04383ab1255 0x27a3b3c1db0f7d 0x2a723c5c39b01e2)) (q (w 0xfb41c548958786 0x23b617282f1053a 0x9240f881030a4e 0x34c57348f7848e) (w 0x207423487e891f3 0x92447648fb8f9a 0x1d9c47b80ff048e 0x23dc07f82a1010e))) (q (q (w 0x21c45e8767010e 0x23de492804e91db 0x244636680dd0dd9 0x244406980d70d95) (w 0xd4c1a787e89223 0x17c62f884249237 0xef4207887d1075 0x13a40b684b090fb)) (q (w 0x8ac2b6492589ca 0x1fbc44c87fe925b 0x105244cc39d073e 0x223c13b80cb00ae) (w 0x1aec35c861504f2 0x15e06a826511e2 0x282435dc5ab15f9 0xff402b83bd0fde)))))) (q (q (q (q (q (w 0x226404f80e70ffe 0x1c842b2827101aa 0x1d343e1803700fa 0x226406c87fe80af) (w 0x1b84071809f073e 0x1c8403e803700ae 0x142202bc74d0f86 0x128c4594899938a)) (q (w 0x421e843b05fe 0x251e202870e85ff 0xb2a200c4010725 0xbe420942cb8c3a) (w 0x4026461d882e 0x160008004809b 0x236a2d7c0010b5d 0x402848db8002))) (q (q (w 0xdfe000837e80a3 0x16da2f2c0010bc9 0x40a845b78002 0x1eee00087ba82a3) (w 0x22ca4b1c001151d 0x422048b38002 0x6000858e8883 0x26da286c50d0a25)) (q (w 0xe7440445138912 0x138418f88768b1f 0x22424784170c3a 0x1cdc20a49758312) (w 0x6ac27084c906fe 0x9da4cdc189091e 0x17cc447860f12ea 0x270428480d90bf2)))) (q (q (q (w 0x6622f9c26507fa 0x25d60fe85f98262 0x26de3fe85930ff1 0x7f40cc89750289) (w 0x7ac08384810346 0x14340fe81990be6 0x9941fe858d0a0a 0x7f4240819892eb)) (q (w 0x21ac1a68890938b 0xe743fc49d18a9e 0xe744db854a9413 0x27144e889b78a9e) (w 0x3641fe81ff1072 0x26624e8c97504ca 0x1fb44058a1f859e 0x287c4034a3186f6))) (q (q (w 0xdec518898b0fd2 0x221c30688451122 0x20e441f82770c1e 0xad250fc58d0a0a) (w 0x22cc0098617021e 0x18741bd834d0c5a 0x287c26584c91122 0x2704284848f107e)) (q (w 0x163428280890aba 0x184c447860f110e 0x25d44e8848104ee 0x7f40cc85f303d6) (w 0x1634282850d01b2 0x22ca009c26507fa 0x43c20a84eb0602 0x11ec3f5881f069a))))) (q (q (q (q (w 0x118424784cb0992 0x184c44786110c7a 0x11fc41742b584ee 0x50a15ac2b5082b) (w 0x6cc37480390262 0x142415a81a3082a 0x41c044855d1382 0x7f40cc85f303d6)) (q (w 0x163428281ff0026 0x99406c83fd0a1a 0xad601b88c08367 0x41c00981b3062a) (w 0x7f40cc85f303d6 0x1634282850d03fe 0x322009c26507fa 0xcbc03781b38152))) (q (q (w 0x179c2e986550166 0x105c30e831f05c2 0x175c24780b38826 0xcbe309888f0c1a) (w 0x24040ff83931011 0x143613283fd107e 0x14342ec865f0165 0x142424780d90112)) (q (w 0x16342ae89c11072 0x2ce009826507fa 0x6ca286c1fd0331 0x153a2ecc2e10ba6) (w 0xb0c46345f38902 0xc7c2ec46119252 0x9e432d84170c3a 0x1d42478651108a)))) (q (q (q (w 0x184440345d980de 0x13342d786828c23 0x184e4948325058e 0x105c33382790195) (w 0xca61fe8329063e 0xd1c15383050cb9 0x1cdc0b6816b0c3a 0x173c2e981510bde)) (q (w 0xcfc289880a82a3 0x3242eb865b082e 0x184c19481510152 0x68c24784c7107e) (w 0x1dc03780750312 0xff428480890bb2 0x2a41c987de8153 0x131c41f84810c22))) (q (q (w 0x157404485d91072 0x36428489c10b1a 0x6ca054c26507fa 0x199c46d82790ba2) (w 0x1bc054899b0356 0x270424780d900ea 0x624044858d0aba 0x2a61fe82650a12)) (q (w 0x5462a2858f0fdd 0x196c42285f30726 0x20fc06c84e1082e 0x5ae1fe82650a12) (w 0x2a40b58481136d 0x224286832f04ee 0x270441c850901b2 0x9941fe858d0aba)))))))) (q (q (q (q (q (q (q (w 0x17ca009c0b30026 0x150c286880902a2 0x752054c0130a7e 0x262c19683390b62) (w 0x1f0c40582cd0292 0x1c0413880570132 0x4140fd854f1396 0x120410a845d10a2)) (q (w 0x142426382710262 0x2a441f86390a86 0x9941fe80130a06 0x11ec22c40578a1a) (w 0x2022054c4310262 0x4c29f854300ae 0x15e01c81428027 0x2714059c1310291))) (q (q (w 0x185413b81a30a1a 0x36413280130d92 0x1fb41a786ea82d7 0x21cc1a686e682db) (w 0xe40b6898b1236 0x1b1c447841702d6 0x9dc28689c507fa 0x99400986c90c2a)) (q (w 0xcf44cf416b81b2 0xe4071814900ca 0xd3c3fc86df09f6 0x1bfc3ee849d09c6) (w 0x155433d83bd0ad6 0x105c19f816b0a6e 0x9dc0d1850d0826 0x1b0442486c7111e)))) (q (q (q (w 0x18544e289b107fa 0x36413280130d92 0x1ba401c80b282d7 0x223c1fe87eb125e) (w 0x143413b81a30d8e 0x1b2430a81ff02d6 0x2ce06c82650026 0x105c3f5834d0829)) (q (w 0x7fc286816b0166 0xff400986c7111e 0xec4558401381b2 0xfdc28440b387e2) (w 0x6264d388c082d7 0x6ce40880090d09 0xb62182c00505c1 0xcbe1a08329858a))) (q (q (w 0x512188c30f0621 0x25a220ac1490036 0x138e22e84e18202 0xf362f386550799) (w 0xd44bf804700b9 0x162418e84e48a27 0x18f434e885d0992 0xfc431645cf8d4a)) (q (w 0xef457443f187ea 0x174e046838a8ba3 0x26ca2ebc10d156d 0xa440845d98a86) (w 0x184e098845e8c23 0x185e24c84971161 0x1c1a308c6110efd 0x1956035807f1436))))) (q (q (q (q (w 0x19ee24a849b0afd 0x195604386550fed 0x19ea341c88706e9 0x57e0af882d13ba) (w 0x27a3e1c0850f15 0x141654873810a 0xb2e01282bc800b 0x22c624a849b0af9)) (q (w 0xe3404f801d057d 0x1fdc383839d0102 0x21341d783bd0786 0x1d64299849f0aaa) (w 0x246e17782e905e6 0x25a622486f9088d 0x160a4bac0290331 0x20b40af859d07d6))) (q (q (w 0x125417982e90936 0x262e0ed83aa82bf 0x184e24c84970c25 0x10ea4cdca2b0715) (w 0x20b20b7c16f02e2 0x45c0a348b19162 0xef445849b3806e 0xedc2b448b1875e)) (q (w 0x185c3bf49b78aae 0x126424b82148c2f 0x125c3318810892f 0x2bf41cf83ea892f) (w 0x24e2174c2f305d2 0x27da179c3f7069a 0x2adc15585fd086e 0x20143fb88b106ca)))) (q (q (q (w 0x127c299846115fa 0x125c3f3847d104a 0xf0c072870687d7 0x10cc1fb884d1236) (w 0x1f9c1a6849f0a66 0x86412e44378aaa 0x93c1748afa8933 0x126c416867b0afa)) (q (w 0xfac40d42e9892a 0x12044ba881108f2 0x1c1a174c2e9092e 0x10dc40243eb8786) (w 0x20b424089751022 0x11e440d82e90b2e 0xba624b847d104a 0x10de24b84810efd))) (q (q (w 0x125624b847d1049 0xba43d882650e4d 0x1f9c1a681af1122 0x1e6454b8219092a) (w 0x1ec424b847903fa 0x10dc09a815905d2 0x5641fb880482b3 0x128c25088b282b3)) (q (w 0x56406c8726892b 0x17f20acc2e90f62 0x1842174c5690c7e 0x56621b813502b2) (w 0x29fa21bc3af0b65 0x8c091449784be 0x126e1de83768247 0x86412383eb0d25)))))) (q (q (q (q (q (w 0xd9a1f5c1591052 0x19e21b3c2ab076e 0x132427443b78b6e 0x87c2b5431d863a) (w 0x132c2f244a18ab2 0xbbc16686128ab3 0x184617c84ea85df 0x986131826111b5)) (q (w 0x20a2131c3650ec5 0xe32309c1590caa 0x1efc3fb4655803a 0x56441487d70c16) (w 0xbbc4ba460b83b6 0xe5c0af46799022 0x76c2b2824915aa 0x184c1f588bc82bf))) (q (q (w 0x57e33c815f105a 0x57c3d8860b0811 0x1dfa0afc1591052 0x57c3cc820105de) (w 0xaf20afc1591052 0x5c427542ef803a 0x182e1a6840e87d7 0x22120afc15f1009)) (q (w 0x11d43f346138556 0x185c0af81591052 0xdd20acc15f08c2 0xf3a0afc2b114ea) (w 0x15aa1e7c5ef0cae 0xac41ba45ef895a 0x185e124876e8563 0x195e124859d12e1)))) (q (q (q (w 0x924148859d0e45 0x19ee27288228cf3 0xb82383ca691041 0xffc201855504c6) (w 0x17ba3b1c52f0e4f 0x91c4a1422b8456 0xb1418245ef80fe 0x167414842ad855a)) (q (w 0x2b2c37b476f8492 0x2b2c376477f8f6e 0x17be07285ee8f33 0x1ec62c089410515) (w 0x1614538849d1501 0xee41e383048faf 0x124434a407380e6 0x3c43b743058926))) (q (q (w 0xf1e2ae8a0c8773 0x56440e87551421 0x1d54578881c8fcf 0x1dfc3c347f782b2) (w 0x1574104858c8eff 0x69c0d285e4900b 0x1fde3fb87ac9023 0xab615382c70559)) (q (w 0x206e2cc859b0f55 0xe8c1e783010c21 0x4040fd4301863a 0xc8c1ca431d8206) (w 0x2241b2800105c2 0xb1c01782da8647 0x1eac5368792805f 0xfdc51e42db902e))))) (q (q (q (q (w 0x2b0c01486850747 0xa4100880d0f26 0x18440ed87928c23 0x28f41fb82010052) (w 0x1ce03680728c23 0x12412c477088d 0x2092002c011055a 0x5640b148258862)) (q (w 0x20a60ac892082c7 0x8fa416c15912b1 0x564489423f82b2 0x22c60ac893c910b) (w 0x246211dc1590475 0x5644f8491382b2 0x214e0ac88529233 0x284227bc15909ed))) (q (q (w 0x564509491b82b2 0x245e0ac89169243 0x24da004c1590011 0x564465493782b2) (w 0x22e60ac88b89197 0x2aca49cc15912fd 0x564551493d82b2 0x25660ac8abe9283)) (q (w 0x27ca4bfc15915e1 0x5642ee49c582b2 0xb060ac82c08bbb 0x90a2edc1590bb5) (w 0x564271424382b2 0x144e0ac851289c7 0x1c0a0acc15909c1 0x13da270c0e501e2)))) (q (q (q (w 0x27c638489d18b4a 0x22ca4f9c9750f55 0x212410e892d04c6 0x7644fa4a0d8a5e) (w 0x296c2aa87270b76 0x1a74443884906ea 0x14bc1b285470d3e 0x2241008a3d0a82)) (q (w 0x1a520ecc06d0c22 0x173421a807900d2 0xacc2aa87270b76 0x1a74443884906ea) (w 0x14bc1b285470d3e 0x2241008a3d0a82 0x76633e81d90c22 0x1e4c3d585ef0e05))) (q (q (w 0x8d62db82348567 0xef41e489750565 0x4d410081d9075e 0x203a0ecc6110866) (w 0x28f40ec83f712ea 0x76609a8409026a 0xace40b8a690f25 0x1eac159806b0cf9)) (q (w 0x76410080290746 0xe8e55289368567 0x8c4f245b78492 0x29a432b82db0cf2) (w 0x27cc38a88790e5a 0x28f410083f7080a 0x7643088433026a 0x4d420482b3075e))))))) (q (q (q (q (q (q (w 0x464242820683b3 0xace09688b0840f 0xb6e08180ff03e1 0x184608c86b31161) (w 0x22e458b856107bd 0x22840da86470582 0xb021efc2490ede 0x191e148828b04d6)) (q (w 0x8f449082c111c5 0x11ec58546578c8e 0x19f600486688cf3 0x207438482551521) (w 0x1dbe01c809e8d67 0x19e221fc49f087d 0x1f434246798232 0x6e40e0816291c7))) (q (q (w 0x3c407386f68383 0x27ce08c896693cb 0x38c20b83530dad 0x2400549f5819a) (w 0xe401b86989423 0x292423d844a9427 0x287e15285c50232 0x662515c26b02c5)) (q (w 0x14940fd4a3183b2 0xf7e2ce83de9483 0x1cb2524ca69102d 0x296e0fa80ff15ae) (w 0x2774136812d144d 0x1da2524ca4914b6 0x22d252dc0ff14da 0x239a4ddc2491376)))) (q (q (q (w 0x27c2536c1f5022e 0x1c0c382849f0de2 0x8641238a150ad6 0x101443c809114da) (w 0x1a7c424855507ee 0x15ae2a0852f0a8e 0x101443c806b1492 0x20c00549f187ee)) (q (w 0x27c450d856b00fe 0x296c1ef872c8ad7 0x28c443c856b0e46 0x1c5a2b5c40507ee) (w 0x15ae2b58879880a 0x15ac4f8c4050e29 0x28561368a2a8ad7 0xf7a2b5c56b1479))) (q (q (w 0x1a42f14a1b954a 0x8742dd84350d2a 0x14bc0088373023a 0x1c1208ec61b0aaa) (w 0x162a10ec8211192 0xaac13084af0996 0x4744968a0d0b76 0x21242a0836506e6)) (q (w 0x98c30d867f10ba 0x117a08ec5550a5e 0x10b409881fb12d6 0x9860ed80690c5e) (w 0x98403c800d11cd 0x217442283950586 0xdd41e484050aaa 0x221c34e8365023a))))) (q (q (q (q (w 0x173420183ff1462 0x151c34f80890e4e 0x47629785410ad6 0x98615580910e49) (w 0x1c7221ac0370d35 0x474130c37b04c2 0x151c34f888706ca 0x28c420285410a5e)) (q (w 0x15ae3cc8960823b 0x17363f68acb0df9 0x1a7442282c70729 0x19fe3e3869a8bc7) (w 0xd942b580730bc6 0x10142a0852f0a8e 0x4740448a310806 0x1acc103821c80e7))) (q (q (w 0x287c1678587124a 0x1e403483950d2a 0x186c2f3842f0b92 0x1a7442282a70556) (w 0x100c1ff86a50c7a 0xa9408e80891462 0x221c03983750022 0xd942a085470d3e)) (q (w 0x4608e85cd0a5e 0x1a7442282ad0729 0x1cc1ba808907fe 0x15042a3869f110e) (w 0x44036852f06ca 0xd941308a310cfe 0x14bc2a3869f110e 0x4651884050a82)))) (q (q (q (w 0x1014008808311cd 0x177c0544011947a 0x444f840698f92 0xc043944011947a) (w 0x51c0a1847f0346 0x1f243928a6f020e 0xb7c161802d0262 0xc8c3b182f9072a)) (q (w 0x18f41bd80750002 0x221c42088450c4e 0x1a7435386a50bc6 0x14bc1b285470d3e) (w 0x10141fb80110a82 0xd9446e808907fe 0x1c72008c5410a5e 0x7640cc8011080a))) (q (q (w 0x1b62d289c48023 0xaac39286cf0729 0x1a74422840506ca 0x1c742a0852f0a8e) (w 0x139a008c011080a 0x248414540738996 0x764008819880f3 0xa6c3174011947a)) (q (w 0x162c12f89a8823b 0x15042a3869d10ba 0x18bc0eb848f0926 0x12441b284930d3e) (w 0x7643be852f0a8e 0x8ea008c5410022 0x75e3238919036a 0x50404f41d981ca)))))) (q (q (q (q (q (w 0x1c541cf8663124e 0x1d020a0c0e70e56 0x249c09f820783b6 0x9c439587150cc6) (w 0x249c39a421d8aca 0x50410e426181fe 0xcdc22d41418e46 0x116214dc481043b)) (q (w 0x272439442cf8bbe 0x1c9410c871d04ba 0x76c04881ef020e 0xc063958715124e) (w 0xfdc008806b0281 0x165407d4141880a 0x1cb219bc79f0647 0x504391872b0256))) (q (q (w 0x50600883f7080a 0x39c1cf89a70d2d 0x100e56d88c0872b 0x171421e442f8022) (w 0x1cc42c688210a1e 0x8fc09681fb04be 0x2442a182611192 0x249c08381db03de)) (q (w 0x2454180449380d6 0x4ac334430186ca 0x4449381170602 0x28b439144e780d6) (w 0x28b4005456b8dda 0x1b1c24984e70d0a 0x211449f88410cb6 0x249c08b883b0c92)))) (q (q (q (w 0x150c0a0806b085e 0x1ac00883008927 0x44249879d066e 0x6b61b281ac8603) (w 0x1e3438a834d0989 0x150c41d88450cb6 0x6b43cf874b0f36 0x1e740a083010f26)) (q (w 0x1c5a0a0c0110926 0xc060ed81ef048e 0xe7c09f8a05040d 0x4fe493812b0cc6) (w 0x101439583010e46 0x1a1a103c06b07ee 0x1fac41785fd0c7e 0x24440f80f113a2))) (q (q (w 0x1caa249ca691066 0x205457184e781a6 0x25ec38583c90926 0x1ed453488330aaa) (w 0x81c2a1806b06ca 0x24fc363858c8927 0x15540fd883b04be 0x91c11f87b7025a)) (q (w 0x76c0f785431192 0x162e0698a9c8b0f 0x239c334800b077e 0x4fc32c8a690d0a) (w 0x7bc10c8927022e 0x81c249858703b6 0x1052103c06b04c2 0x19c1998549133e))))) (q (q (q (q (w 0x71c022805d1232 0x211432d892f0daa 0x20ec01b89a70e2a 0xe543c980e50d2e) (w 0xe564f885430f1a 0x75e07585a303ad 0x8d60c581710469 0x224c2b685690412)) (q (w 0x124e2aa83bd1072 0x1a5a1cac3950f0d 0x17161cf80f101ee 0x150c1df8a5d0e29) (w 0x27c42e2879306ca 0x1e743c383950dea 0x5040358261040e 0xefc55741418022))) (q (q (w 0x2542103c365145a 0x239a1cac555045a 0x249c08b8669122a 0xd942e2c07f1596) (w 0x1a141328a388b93 0x45c09f88e70016 0x50421785c9124e 0x6cc2ca867c827f)) (q (w 0xbac2a68207072a 0x24c00582f105ca 0x50409f83650106 0xc7209fc5c9085e) (w 0x5860ad816104de 0xa09fc271027e 0xaac3f540038b3e 0x10142c3426f86f6)))) (q (q (q (w 0x2782180c2610602 0x101441d8649110e 0x1fc180442f8e2e 0x1ae41284301827e) (w 0x20cc1e485fb0a32 0x20c460425194d2 0x443da870b04a2 0x150c217425186ca)) (q (w 0x10be3a983650122 0x26244588a151079 0x17ca2c3c1db03de 0x94421785870126) (w 0x9f4049854c885f 0x1ce416d831d154a 0x4fc1808251085e 0xd34228413f8282))) (q (q (w 0x6ac13b425181b2 0x22cc3ca80d902de 0x143c1d280a9079e 0xbf426384c90996) (w 0xdec284858d078e 0x185444388410d8e 0x20ec3288649127e 0x1e241b28405114a)) (q (w 0x1e7c3a5879b0a86 0x6b438a80110f3a 0x2c409f814104be 0x7ec292829a8357) (w 0x4fc3ce81ab035b 0x153a0d5c1310022 0xcdc3c942fd8126 0x1bd41b28207072a))))))))) (q (q (q (q (q (q (q (q (w 0x4fc3ce81410356 0x1ae424941ab8022 0xde431d851910ba 0x165c0ec4301877a) (w 0x27c43c983010f3e 0xd9405881d70a86 0xfa0ebc7870e6a 0x1e4c1fb8301877e)) (q (w 0x150c240854b0b46 0x1bd43c380110f3a 0x4fc3ce81ab03ae 0x208209fc0110282) (w 0x121c33141418646 0x37c57141418282 0x20341fb81ab877e 0x14e428183650e0a))) (q (q (w 0x121c17e809083af 0x100c0a081d70123 0x171400885350a72 0x2b6c151414186ca) (w 0x27cc2a585770892 0x24c57d41d78232 0x24441087ad0e0e 0x14d429c84030282)) (q (w 0x4544cb40918022 0x2404367838e822b 0x1e4c1fb832b0d86 0x1e54243854b0b2a) (w 0x14e4048879d0f3e 0x4fc28185050a6a 0x2b8a048c01106ca 0x10aa09fc3f901b2)))) (q (q (q (w 0xad430c414186ba 0x13f215ac765122e 0x2bb401f42fd89a6 0xc9c16288e4866f) (w 0x12cc242844886bb 0xe9612a88aa872b 0xf7a201c99702c5 0x291420143df81e2)) (q (w 0x52c0c7891703da 0x3a4143418f828e 0x100e583844883db 0x10be03f823f03e9) (w 0x14e44fc88c31415 0x161e44485fc8927 0x1ecc2e2c3bf145a 0x5322e4c3650e12))) (q (q (w 0x178e2fe85cd9112 0x63a2f3c99d0299 0x24d20c7c11911a6 0x61c03945fb8a72) (w 0x61e12a849280e7 0x112c2248025160d 0x7740898162804b 0x8fc0eec1ef03ea)) (q (w 0x18be4fb83748c2b 0xcba31fc50f05fd 0x1e1a33ec3270c3e 0x152a33fc6f5049e) (w 0xad45054695890e 0x101441d8649110e 0xad629c83650e56 0x63c1ca80370545))))) (q (q (q (q (w 0x61a359c119090a 0xaac317418780fe 0x32605080c88c5f 0x4441980111401) (w 0x1c9e03585fa8d9f 0x1d06367839f0be5 0xa6a3a9c9150e49 0x1d8e218829b8262)) (q (w 0x20ea3ccc9150e45 0x257c2a188f11276 0xd943cc883d877a 0x1d0404882270a7a) (w 0x22ae0c688b2914b 0x11440658509063e 0x88c10d83bb0762 0x36413282790d8e))) (q (q (w 0x194449f8013027e 0x1f641b2883b0e5a 0x1d4103421b87ee 0x86c04848c98a7a) (w 0x86e4528741102e 0xfc419788471075 0x1dc00085af0e6e 0x86a197c3bb00de)) (q (w 0x1a0c360421b8a86 0x21b41b3881e87e3 0x13244d380a91166 0xf1c3858269098e) (w 0x255c4df85d51126 0x221c42482630d8e 0x101441d8649127e 0x14f41b288c10e56)))) (q (q (q (w 0x20bc2a185550112 0x20543da85a501e2 0x1bda341c0110122 0x221c4ab89e5134e) (w 0x10142a1883b0c92 0x168c1cf86590e2e 0x4c4321474186ca 0x224c12f84c70902)) (q (w 0x20ec49f86c70baa 0x1d043918543080a 0x190e10d80910d06 0x1a0e08d847b0629) (w 0xa0c11d812d0829 0x190c43388328e83 0x26e2321c21b0022 0x1b1c2b688390432))) (q (q (w 0x334324893f1092 0x169c571883b0392 0xd942a1855507ee 0xef43da840d0a7a) (w 0x4410d80911066 0xedc25748478c86 0x1e94155821f0316 0x15a4477872f1072)) (q (w 0x98c36383750ada 0x192449f88871092 0xef429e83651076 0x136404883f70aaa) (w 0x86c3db840d0b56 0x71c4ff421b8c86 0xcfc01b87090dce 0x19ac03a80cd01ae)))))) (q (q (q (q (q (w 0xfc571887d0e52 0xfdc1de853d06ca 0x15a2131c5a10122 0x1b1c2aa872f09ba) (w 0x21f4324893f1092 0xef429e895f1076 0x211c10d809104c6 0x264c37542638c86)) (q (w 0x1fb40a6892f075e 0x269c03e85490e82 0x20c43b486690e5a 0x1c3407283f70b42) (w 0x2114443865b0b82 0x2441b2883b0c92 0x98c1fb88470436 0x1ed210dc5430c86))) (q (q (w 0x1c2a131c0110d9e 0x1d942aa895d03b2 0x17041a7889a876f 0x394076870b0dd2) (w 0x441db44af819a 0xde4444840e876f 0x1b3e0ce828e8c87 0x20cc10d83b70121)) (q (w 0x10aa131c2630022 0x86c07d43b786b6 0x8ec148421b84c6 0x4040a2426381ca) (w 0x57c1e7474181fe 0x1424287855b0992 0x210436385fd0842 0x20ec324893f110e)))) (q (q (q (w 0x1d4395840504ca 0x1594048853d06ca 0x57e00887d50436 0x211439584051075) (w 0xd940af837b0c76 0x1fac15580910a7a 0x20bc2ce87b50a86 0x4410d88150b32)) (q (w 0x10f4287842082bf 0x24fc08388410d8e 0x26441d83150c92 0x6221e7c4050556) (w 0x1ba221ec5ad01ca 0x62422880e3069e 0x1fac2cd87b501b2 0x1cac31c870b087a))) (q (q (w 0xe84008836507ee 0x2440af8371081a 0x263c4a7415f8436 0xdc341443d80d6) (w 0x207c00888c10d07 0x57e008815f108f 0x1424190818d12c5 0x24fc13c86c70196)) (q (w 0x4fc41d82f90ca2 0x27641fb836508a2 0x6362a1826501b2 0x205217cc63d09d5) (w 0xc863da859d07ee 0x4443ec4050e55 0x231428b81ea9113 0x280c0f4489b8a7a))))) (q (q (q (q (w 0x24fc363864906ca 0x1172452c2ab1076 0x2304560841509de 0x13be3b2847f0bb6) (w 0x1fac39582651149 0x222400880910a86 0x93c0e4873a914b 0x1d438588eb07c2)) (q (w 0x221c13780f100d6 0x1ed42a1883b0c92 0x24429e8365114a 0x2224219815f0436) (w 0x632137c011102a 0xe840c4418d8446 0x2324385840d06e2 0x4a452c0110122))) (q (q (w 0x1cac1a9818d831a 0x33407184170dd2 0x196c464870b0faa 0x22942a1883b108a) (w 0xb62452c0910022 0xae19782df0056 0x1ba44178a530e55 0x1c2c47581c70392)) (q (w 0x2114443865b0b82 0xd942a1883b0c92 0x86c04888a50f6a 0x9bc444801102be) (w 0x9be0f3801282bf 0x1c2c1df84af0fd5 0x440af8846865f 0x93c0da88b882bf)))) (q (q (q (w 0x2dc05a484791d6 0x22261d78ab0816b 0x2032452ca150511 0x12042f983cf0ec6) (w 0x150c29e87230fc2 0x16542b288670122 0xfdc1e7c15f0436 0x1c9421681e89193)) (q (w 0x5343b183730536 0x196c32483650e3a 0x232441d8729108a 0x164c1e780910a86) (w 0x79c009815f0436 0xb620f4c091079e 0xdcc01542d9858e 0x1ecc3d2834d029a))) (q (q (w 0x2114312865b03d2 0x164c2cb883b0c9a 0x23241e7821b02be 0xae04885430112) (w 0x164c0f4c18d0e51 0xf3c044821b02be 0x1d8c39243738122 0x22aa46ec71d0556)) (q (w 0x88c0658509068a 0x4c1328451078e 0xdcc46e854301b2 0xec41dd808902be) (w 0x194413c83cf007e 0x221c1bd893f0d8e 0x150c464883b0c92 0xac048853d06ca))))))) (q (q (q (q (q (q (w 0x32c3b189e08197 0xd9441d8649110e 0x232410d815f0b2e 0x1e8a015c02b0a86) (w 0x1a2c27240cb8bbe 0x3ec0af421b864e 0xb643a743458056 0x192432688870c4a)) (q (w 0x3ea16cc2ab06ca 0x64445c43738056 0x1a2e0958778879f 0x1c12455c8b71019) (w 0x201411b48c9916e 0x35c571423782e2 0x22e446583af0dba 0xa2c0c887450e3a))) (q (q (w 0x1bf412788eb01ca 0x103a46ec3f70a86 0x19740a648e58b0e 0x1d3c00088870e6e) (w 0x19f416c8929058e 0x1d3e1558365069a 0x1b9c1a780330e8d 0x39439d88cb075e)) (q (w 0x1d3c3848761049e 0x152c29e843308fa 0xd9403a88dd00d6 0x1d0c4ec800491df) (w 0xcc06b84c9058e 0xebc37288990bce 0x1fdc39d88cb069a 0x2241b287550e4a)))) (q (q (q (w 0x97c1fb806b0a86 0x11f423c824f0516 0x232447580e50346 0x23742a5853d11de) (w 0xd94044807500de 0x1dec3a78780800b 0x2374002847908fa 0xdcc2a5808906ca)) (q (w 0xd443a3400580ea 0x232c1d786e30066 0x93c3f0873b1026 0x1d44455847908fa) (w 0x1434584e10e06 0x14f403580750256 0x2222002c3730a96 0x1b7445c871d01ae))) (q (q (w 0x39414588cb0322 0x179e3a2824f11d6 0xd942f383010df9 0x179e1fb85430a7a) (w 0x29323a1c033148d 0x2bcc31d4747869e 0xd94155837b0fef 0x179c1fb85430a7a)) (q (w 0x1f9e23c87e69113 0x17361b285cd06f1 0x1614362849d05f1 0xd342e683af0f62) (w 0x23ac07281a30fce 0xfdc2a188c9049e 0x11e440e42f98a96 0xbe41df85cd08fa))))) (q (q (q (q (w 0x152c29e85e71112 0x1b8c07688ca85f3 0x18940f582190e86 0x191432085170b7e) (w 0xaac086837b118a 0x1f8440688130ea2 0x1a2c23c847d0256 0xd942a5800505f2)) (q (w 0xe9a002c3730a7a 0x1d3c3d940a7814e 0xbe623c847d0f5a 0x226c3158609046d) (w 0x283c19383bf0e6e 0x19042e685bf10ba 0x1ecc08686450c76 0xbe43d6894913c2))) (q (q (w 0xfdc3d2847908fa 0x1db409587ab0a96 0x15941b28543000a 0x1629e808906e6) (w 0x18aa11bc03312d9 0x29a43c642f99186 0xe9e014879286f7 0x92414585dd0521)) (q (w 0x2bec1bd878d0136 0xd942f1437b800a 0x1bd4072873a8bbb 0x1e6c2ee83af077e) (w 0x7ba2f1c7930f2a 0x178c4dd81f512ca 0x124e15584928bc7 0x4ac2a5847d0bc5)))) (q (q (q (w 0x1e6a2f1c54b08f2 0x1e4c3ca85dd08fa 0x1e4c1df84790bcf 0x182612782490dea) (w 0x178e2a5812b0bc6 0x1cd42f383af1171 0xa4414581910746 0x26c304854b08f2)) (q (w 0x178c57d854b0256 0x26e002837306f6 0x17740c383bf0ded 0xd9423c87ad1292) (w 0x152c3d285ff0f66 0x26c3c3812b0f56 0xb641c94005800a 0x1eb44a4809b8cfa))) (q (q (w 0x150c1fb808906ca 0x273a0c3c7a5069a 0xb6626b82cd0336 0x14f403a83bf0b99) (w 0x16c449786d686f7 0x211419e83310cb6 0x1e9432c883b05b2 0x1bdc2a187170f46)) (q (w 0xfdc3d2818706f6 0x165c3c387b310ca 0x1b5a0c3c0050b26 0x33407189070066) (w 0x185c37b807f1286 0x25242ee83af077e 0xd341fb876d0f5a 0x2b0c32c42d98f4a)))))) (q (q (q (q (q (w 0x1ecc16c833183b6 0x61c43285970b26 0x1e2002c00506e6 0xaac2fd4079863a) (w 0x1c9a16cc819030f 0x11e440c84930556 0xdce248848d06ca 0x2a1c0f183050cd9)) (q (w 0x150c40c82ab030e 0xd9429e87e508f2 0x165c2a58491091a 0x1f920f1c0050f5e) (w 0x9242cb854b06e6 0x143d781e30f2e 0x14230898c800b 0x14230854a83c7))) (q (q (w 0x1db423987a4860b 0xdce2c987b3000a 0x1e9423287630f59 0x164c3d9800506e6) (w 0xc42002c1e3060a 0x9c37c82bd049a 0x12cc23b84470892 0xac422041e38862)) (q (w 0x197432d83af110e 0x5e44ec84170b0a 0x285406b835302ca 0xa2c41786e904be) (w 0x394475897f1196 0xfdc29c876506ca 0x1c2a0bcc72b0a86 0xd940bc872b0c72)))) (q (q (q (w 0x1d4180417987ee 0x150c0bc824f0e16 0x4404483f70a72 0x23c5344179800a) (w 0x57c0bc879d126e 0x10cc00280110eca 0x3941df870a82f3 0xa440a42b1895e)) (q (w 0x57c3c181790603 0x28520bcc0050022 0x1fc2b74305961e 0x143f5437381ca) (w 0x103a257c0110927 0x64445c83af15be 0x1c2c12788eb0516 0x78c417837b069a))) (q (q (w 0x1d941b281e10562 0x15be1b883f70a86 0x16c60ed8ac31181 0x57c257856f0f3a) (w 0x140088179103e 0xa2c182829082f3 0x285452589ea860b 0x10c4182824d1242)) (q (w 0x1e0c0bc8300860b 0x5e6002801102be 0x163426584c90c7d 0xcba180c3c70a12) (w 0x17bc385432f81ca 0x26a2e6c3af077e 0xd342a183650556 0xd9456f814c8137))))) (q (q (q (q (w 0x4439545e38a86 0xa9421e45e7800a 0x275c22680c50066 0x55c25f817302ee) (w 0x6ec1214177849e 0x13ac497849d0dd2 0x1934422863d0cb6 0xe4c0d1834d0eca)) (q (w 0x57c3c181770bce 0x10c41bd870b0a86 0xebc044809b103e 0x14f41b282b10bc6) (w 0x20bc2ce8815095e 0x440bc83210b36 0x1240614177800a 0x196c2af892f0dd2))) (q (q (w 0x12fc39584410b06 0x97c50a826b02ca 0xeec1d88177050e 0x26c40f85e3075e) (w 0xac41bd870b049e 0xc843b2808906ca 0x150c40a859b105e 0x5e42ce84af0022)) (q (w 0x17342ee409b800a 0x48446040c38866 0x178c1df870b074a 0x1e74061881f0022) (w 0x20bc40a84af0136 0x5e42cd859d0642 0x26e002801102be 0xfa061c6570f05)))) (q (q (q (w 0xfdc2a1853d00ea 0xd4c553403f877e 0x207a0bbc3f9110e 0x195c3c1856f08da) (w 0x1d941b283f70562 0x3c43b2897e82f3 0x11cc06142b1800a 0x205407882b1105e)) (q (w 0x30e002876502f2 0xdec3c181890e15 0x20541d0832f08e6 0x166c2ce8321105e) (w 0x141b283710186 0x207c232882e8187 0x26c061849282f3 0x29a404783048187))) (q (q (w 0x14e419b41898eca 0xfdc1df8189103e 0xdcc385824908c2 0xaf20c4c5430eca) (w 0xc8609082b18622 0x10c42598449088e 0x11b4239881f105e 0x62440a432f88c2)) (q (w 0xdc4197878307be 0x920c4c2490eca 0x207c2188a910232 0x118423984650f06) (w 0x20bc2cd8188865f 0x1e741248493065e 0x26c00283710186 0x28540da82888187)))))))) (q (q (q (q (q (q (w 0x11ac406418980d2 0x8040cc432f8ef2 0xdee52a8af6866f 0x1c221d8c13b0ee5) (w 0x30a21ec6f308e2 0x3cc1484493866e 0x12cc09444af8392 0x13440a2841509f2)) (q (w 0x93411e892102b2 0x7840e48741095e 0xb0413f824a897f 0x234c32381310292) (w 0x26c249843508c2 0x234c16081488adf 0x173607883048b07 0x1d1437e803f0fc2))) (q (q (w 0x12fc2b7824f11f6 0x30c04d84610926 0x204c231880c8927 0x1e54235876a897f) (w 0xd941fb8ae28adf 0x3c43f045dd8a82 0x25c406683af0bba 0x1e321d1c56f0746)) (q (w 0x12cc22484470642 0x11841b883a30862 0xe8e24980c30136 0x17763cd84710ed5) (w 0x2ac42f1c06b14d1 0xd9418280cd0bcf 0x11c40cc430587ee 0x11841df83048bf7)))) (q (q (q (w 0xdcc21e837b0a5e 0x17ec2e68812860b 0x2a941bd8461060a 0x30c04d83a30bba) (w 0x134427c43058926 0x177449084b31282 0x8f412487350ade 0x30c04d8461060a)) (q (w 0x3cc45043058926 0xc140e4809b08c2 0x10c408a81888747 0x10f623087cb0313) (w 0x45416081590289 0x17362188b170232 0x1c241df80d30bcd 0x1c1a2eec3650e52))) (q (q (w 0xefc0698ab100d6 0x177423187250e0a 0x14bc2b2836507ee 0x17341ef8373097e) (w 0x30c1d18461087a 0x26c18287450926 0xc14124878c860b 0x92419043058926)) (q (w 0x12cc0f18449088e 0x11843c0877b0862 0x46c158844683c7 0xac621883950966) (w 0x622190c461095d 0x118419088fb0ec2 0x11d4237846903c6 0xcb4166418986e2))))) (q (q (q (q (w 0x248426884ff09c6 0x8f412681c90e82 0xb0420a866a8643 0x9340ac83210ec2) (w 0x78c0c48321847a 0xc1423a846f08d2 0x30c04d846106e2 0x26c2cd83b08313)) (q (w 0x1a6a0f1c1890186 0xfc37e80e5134e 0x141b883a10fc2 0x23ea01fc78d0b3a) (w 0x166c061803f0b9a 0x11840f187450312 0x269c335403f8136 0x103a0f1c59b01ca))) (q (q (w 0x221c16983058cba 0xd942e08573077e 0x78c384437387ee 0x204c2e6879b06e6) (w 0x23ec1d087810ec2 0x167401f847508de 0x118406181890b36 0xfe00283710136)) (q (w 0xc84158409b8fca 0x1df441188190b36 0x26c23a846f08d2 0xfc413801108c2) (w 0x27aa01fc00506e2 0xb3c22d409b832a 0x62650a81fa8187 0x24820cac1c90e81)))) (q (q (q (w 0xb320f1c4f909a2 0x1a405482b189aa 0x2502167c4310e7a 0x133c4fe43219526) (w 0xc4451984f90abe 0x25a4223817b02e6 0x1ecc25984310892 0x4d423584710f5a)) (q (w 0x82c0fd417388c2 0x1e920e0c1c1041a 0x176c12c420d807e 0x46c15e8307061e) (w 0x12cc2188395088e 0x11bc23487b30f5a 0x5cc3b684610e72 0x1ed40088371041a))) (q (q (w 0x1e920b9c005007e 0x1ed4008825988d2 0x1782188c03f000a 0x12cc52c876d0232) (w 0x4423083110f5a 0x5cc002803f0f6a 0x4bc04d81448747 0x1eb408c89f3122e)) (q (w 0x1ecc23884630eda 0x118439c81730746 0x1401f87b50022 0x1410087b48137) (w 0x13ea097c03f0f0e 0xc1c12184d10372 0x111c08d82bd061e 0x1bdc2188115072a)))))) (q (q (q (q (q (w 0x4bc3b6820d06e6 0x1ce41b8881b0966 0x143da801108c2 0xc443d687870136) (w 0x11bc3d24115807e 0x4543da80110f66 0x4208ac005007e 0x1401f87b514b2)) (q (w 0x11a435987ac825f 0x143da8011041a 0xfc097876d022a 0x11242bb89f282e7) (w 0x118c3d681190862 0x4bc3b681730f66 0x44230809b022a 0x16002803f0f6a))) (q (q (w 0x161401fc4bb02c5 0x160428e85611512 0x4560fe80048137 0x1e4a097c1990f1a) (w 0x4543c1417392ea 0x178208ac5ff0f3a 0x143400241b988ee 0x15f4185875c841b)) (q (w 0xc9c26489ec8487 0x36422843078686 0xc3e1a687150617 0x8340b980050f36) (w 0x264a08ac115025e 0x20414a412f80fa 0x8360ed8ac282e7 0x224a14ac4650ebd)))) (q (q (q (w 0x14ac2dd43118a7e 0xe561b4840086e7 0x26fa1d1c52b15dd 0x14e41b343b18a6e) (w 0xf7e299843e86cf 0x1a1a036c0eb00d9 0xb6c30a44018a66 0x10fe1fe8a52887b)) (q (w 0x144a0eecaa503b9 0xa5c1564451800e 0x11c62468494855b 0x2312249c5411431) (w 0xda405944958a72 0xd761a1835c8167 0x142257c9f511a1 0x299417f4051819e))) (q (q (w 0xbfe2a18440819f 0xf9c0f7852713cd 0x102045c2550116 0x92450d40418b2a) (w 0x114607684508883 0x277a257c0e5095d 0x14e410345138556 0x15ce56587e30dfa)) (q (w 0x40453389d505d5 0x7142ef84d7139e 0x76c00285730f46 0x2b4c3f045738bfe) (w 0x15ce08a857310da 0x244a2bbc5c91025 0x7142ef845b0126 0x10c423c81db0f46))))) (q (q (q (w 0x15dc40e457d9086 0x156c23881868aef 0x14242c684cb0a1e 0x16ee289863b10ba) (w 0x22444c282290961 0xc1c06f83bf13b2 0x203440e8705069a 0x159415582a71596)) (q (w 0x15da114c0050a86 0x12542dd8107074a 0x1634162850f0aba 0x18ec422885d071e) (w 0x150c13883650a26 0xefc44542a7800a 0x2b2c1a6870501be 0x8a4153880d103a))) (q (q (w 0x10143914229800a 0x1fdc28942a787ee 0x1c94183c54306ca 0x144ba82a704ca) (w 0x6bc5658576874b 0x9c415383a50452 0x25d42ff89770112 0x8343424229800a)) (w 0x8a44ba85ff0afa 0x8a608a85730332 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089819494550180372486),(1,136905372737705),(2,139094060081216),(4,119860593524869),(5,10470064156),(8,66527433515093),(9,436884902009806879),(10,126033025614159698469126149),(11,7674638256168252850309),(12,136905372475561),(18,8560320698774942154901),(20,1843241),(21,9482387620504831451221),(23,99135754523020228232028167),(31,9335137999111840972962),(32,139104932864213),(33,9887945740058838016004),(38,47522051017481406482645614444041871364),(39,14020088513050473963580),(40,47522051017484428944849675546907615249),(43,792726454291169425),(44,7969952822021810364549),(52,131956764688553),(54,1085491218207752349),(57,945897415690972116777819766831),(60,9445872482560639352992),(61,1958087),(68,67),(69,139102516584605),(72,6235476935654773530676),(77,77380587593332632524914850),(81,562997787881807901),(82,115465034201918700304212055),(83,1022575348155624620312901181469),(84,15973785769),(86,119859720757403),(89,35062427847049946270531604),(90,86441664509200697687007261),(93,1720443782971269151),(97,1080991469085769894),(99,130857454837958),(100,10552235719785313468447),(101,9187559538525363093601),(103,3969690555134157295794631275832246199942234148),(121,127555161366689),(123,972870438983204997),(124,1130524467044843668),(125,17181909161),(126,1540295950257021013),(138,9334863241596990316629),(142,1032565307699144883961235914802),(145,810742502202318997),(146,1026915284316102788),(147,1026919682362613892),(148,1026919682631049348),(149,16980582625),(151,8117414157133615865989),(157,131949516365865),(158,37782141889192951520952351),(159,35666890761360860284198943),(160,77380144799410672119316625),(166,12987016787981905879113),(167,121510263562405),(168,136903760986196),(170,9335065929974743187604),(172,102266125492391),(175,9150346227178059522133),(176,1573027),(177,102266259734690),(179,114861087508177387602190381),(181,1720435537305329726),(182,1134986279256858705),(183,107598678058756990325727277),(185,10537312340),(187,844309262526116190051662815249),(188,9150666049822886010953),(190,125355601207437),(193,594282856124500891624589729940),(195,267426484283635822124312633364),(196,869292596161462434),(198,2271892348216976830066210279694367),(199,9335097462316812542088),(202,1085495066498506915),(204,1376296),(213,292183169190855145393404518429),(214,136901949726886),(217,1008926177124515936),(220,132506990715044),(224,8892181921175698718882),(226,16040476847),(231,188022797295698),(234,8855301951524280041616),(235,9335174025162966605993),(236,1153027618821652637),(238,846776247426293908),(241,5192923329041194570875023077540002),(244,4868055635485314106926791750328373),(246,7121298999746992775313),(258,8892375604550803300525),(259,35062427829034446907219988),(262,15369412741),(263,8117549265122437005452),(264,1130528863346401448),(266,1121527164670066785),(269,279807698323500486546141339721),(270,15571108006),(276,76473745325844716591947796),(277,114852565098911131977130029),(282,2251617368972795316747496375877660),(283,99136086609449551411879953),(285,869298643609600157),(287,851279847053607069),(289,77380587633869427754893521),(293,12752216230),(296,4169401057655868891167),(299,981901280825409620),(300,864757655955873856),(302,37783101282028116576272420),(304,10939957300),(305,9445602257236074447005),(311,436884901539864597),(313,4612122915425703477313),(314,139104932995301),(316,3547423),(329,12147925076),(330,13134590742770001485897),(333,16711958697),(334,13221773444),(335,13355991172),(336,14161297540),(337,1859716),(342,262470492369558262365773406226),(344,16040648879),(345,7121294492298605027490),(346,2854839792378200130073844751528336952058880068),(350,116561924366468),(351,125358017388676),(352,869296994543542434),(357,116561924366485),(358,1687751),(359,131956966465705),(364,4624656817023669537657511744184340),(365,12148039828),(368,15053020595190753755202),(370,13758644356),(372,2535603292888878156238794730913865),(373,13892862084),(375,116561924366473),(376,14698168452),(377,15827815375333176827977),(378,119860593524899),(380,103064911087296949554421801),(382,77380144848943670346776751),(383,562165247648998981496703378317034425663532),(384,285878855963059805452933240509144617846500736966623263),(385,562997787881906207),(386,1873550777609060432),(387,3726665689088762912788),(389,436896997979987999),(390,594278926303732231058777817224),(391,54405831283715968730669108),(392,1720443785253339230),(394,127554691563656),(396,1153027620231053457),(398,1556643),(400,633901773564567400001813487778),(401,139104932864169),(403,1860048774350102601),(404,99135754523024077261185092),(405,115461603283137186337923166),(407,8412724196295184293984),(408,125906967765056),(411,11275280437),(418,761166618121920597),(426,594280135450822683336519721044),(430,4169432582853663203336),(431,240188780329896535873913356319),(432,132504104542369),(435,12544348975607361216585),(439,14631469267),(441,1711436585998581852),(443,448172077617814162800445661257),(445,1080989266169765993),(446,309515538334606165947242061853),(447,1842030525603495980),(448,16712081621),(449,66801010733996155004666020),(456,188022797295686),(458,1540295949854367775),(459,106115020243101),(465,13872514559911377379401),(467,98962489376809),(469,8412674663849934520452),(472,14020088513050473570349),(475,77380144799410672119685280),(476,1139534413736353968),(483,1720439935150284831),(486,2150173130585465956269840052797468),(487,77380587498734498214191266),(488,1876137),(495,107599010140684363212816420),(501,111225344837124888237309997),(504,14130728428601531318340),(505,66800936591185455985909792),(512,14020088513050473963612),(513,70126147164364328347664516),(515,1835231),(516,11275280449),(522,1044931881915957381),(524,136905372664001),(525,309521886412797393246775394364),(526,3579091739247999860768),(527,136904768757953),(528,1720442133703827487),(529,8412530547011919970436),(535,815247201072857245),(538,11342520392),(539,547207280576154629906239193136),(542,815247201408360596),(543,1585329197751197713),(544,9335065917328211648672),(545,70427898945374174525563028),(546,14295728309),(551,4612231011162743357471),(552,7121280977100065587333),(553,302093037066762025235068084265),(554,53199193175658590463164552),(568,279807395833728110513388732462),(577,140754200436965),(585,4464634540575400058962),(587,1004407728653672552),(588,57126357171771944827691044),(589,448172077617814162800781205577),(592,14020088509751603191861),(597,1878069770868924493),(599,12987232993750777839680),(606,9335097462319832735908),(607,8855464099249048592480),(608,1080994217999302828),(609,1135039063399170220),(610,12986944724889504325663),(614,1648379043718479918),(619,131957436039342),(624,106113677393948),(625,8781695123063431332009),(627,1116958684795379741),(631,42540427928838137299958224053643485304),(635,9445818439364506828960),(644,210014103650366),(646,11274821685),(649,12544240880419607224340),(652,3514709),(653,527425932573040691430321758312),(657,1693419988264484949),(684,14610330274165867102252),(689,138555311210682),(693,106393736970041765583659038),(695,8412526037911579992116),(696,36876591366748432358686752),(698,9297861642867715055701),(705,8560158547195238596744),(707,13023856230184547663945),(709,37783211944482007742144541),(711,119311306784854),(712,117110941851805),(727,1787965337157812228),(728,136354811256952),(729,309520072839564499569741529136),(730,107598678076773038304157764),(731,77380587534764394274947232),(732,17181909233),(734,37783101282031965672382500),(735,3547445),(736,12544222866021097578525),(738,250093207596888790165774409757),(739,3547409),(741,15369314409),(743,113945760035719670531948623),(744,106390084249006641368277023),(745,8117526774614708363397),(746,1720443782971244575),(747,309519165702428380786294431785),(748,188022327492639),(749,633901773564598940041336864925),(751,131957435981998),(753,139101174407189),(754,1783483730447679532),(756,12986944728738600427593),(757,107598124629397786098835497),(758,14499618272979467206722),(759,8412706195644597207197),(760,9445746396616225054880),(761,16711876777),(762,3121461),(763,1724943534777884754),(764,1368104),(766,12544240884268099321929),(767,16980582641),(768,1049447026616762533),(769,990912328840544404),(770,1032479775865302696979031826468),(771,9445872495206566863053),(773,12987016787982040137801),(776,5192871331931180512407868379775136),(777,881448370657337257603008897060),(779,1139514621720789020),(780,132502896582792),(781,14942340130748496445506),(782,1585320401457225760),(784,132504440135849),(785,4169450589554852831249),(786,3481929),(787,3514697),(788,9445872508950864920789),(790,14610298737421724516418),(791,2353026940507877405003853953908809),(792,1081451),(793,11275370536),(794,15301902436),(795,10872717384),(796,29319919496391666742583325),(798,3481969),(801,287231409033736142291944996884),(803,9445602263832808669344),(805,1026924081684324520),(807,7084252354570109820981),(809,14228160596),(810,8117540287059636330629),(811,9445872482559229968544),(812,12885983296),(817,16712007905),(818,12752142511),(820,16912515196),(821,16107208816),(823,42540427899121530436279532401279352864),(824,3449189),(825,4612231011163079073852),(827,1711436584387518493),(828,125907236200617),(829,111230030337156604477898832),(831,9334903780586948034588),(833,15369314437),(834,15033466976),(836,1837530228068040750),(839,99509896257557),(840,12581242474750769070140),(841,563016480854868028),(842,140754200338601),(843,12080676916),(844,9664757776),(845,1081416),(848,136905037226180),(849,37783433354950489835978772),(852,4464535454786058362900),(853,1081430),(854,4501537032072843501599),(856,2535603290470878943056945564057636),(857,1139543212245295273),(861,9298280541413258731712),(862,972877036052947077),(863,125352446599209),(871,9445602257236141539471),(872,8412530547011919970441),(876,4612172460519766794272),(877,1117012568181407864),(887,940942028867007175288410374204),(893,126034796825896133218549796),(899,8412584591855373484132),(903,1720563081526624343),(908,9335065929974743187652),(909,14130498728526183006240),(919,1720443784515035223),(920,1720443783441211454),(921,37783285731459402226376733),(926,127558517047465),(931,99135754568056224505733137),(933,139104932995241),(937,8412278302546397380673),(939,1540295950257021010),(940,1026940575633997924),(945,16711983273),(947,117110136447109),(951,972870438983205009),(952,633901773527669425848832401556),(959,864759302471450652),(965,1013427027099943048),(972,8264704347757697712193),(977,136905171443809),(984,7748514370367727743964418759639134),(989,983027758704023976658424315908),(991,959366238378991749),(993,1013427027099844741),(995,99517144924293),(996,15369552041),(998,125352446664809),(999,1026937271394050132),(1000,37783285790007848797380640),(1001,1540297599323136085),(1003,484604630923275869447128457227154668429380),(1005,810733703222796349),(1026,1720439935150301243),(1032,14610330271413866733609),(1037,1157564208629153856),(1042,132506990715076),(1044,623994323909329235074650570885),(1046,633901471333153050184327233708),(1050,19608161693956502602547372067530203165),(1051,846776247090651269),(1052,1720443785051881534),(1053,1540295950055694421),(1054,4612208489316315996220),(1055,210013029818430),(1056,3416421),(1057,16711983320),(1058,3383639),(1059,77380587498735596450627741),(1060,3416445),(1061,3121505),(1062,309521886338974382107604516944),(1063,79171347292193),(1064,130857454428326),(1065,77378373736313918143570065),(1066,188022797295667),(1067,77380587570808037050065044),(1068,102763306875732796166021140),(1069,125356406153333),(1070,3383679),(1071,1026919679208005684),(1072,37783211921961260960677919),(1073,3121521),(1075,1157562001754161216),(1076,136903760969800),(1077,119305065365576),(1078,119305065463880),(1079,1724945185656176744),(1080,990910679573217461),(1081,972894628238917765),(1082,8855391997672062066729),(1083,277332120402534598015944507438),(1084,105559492321344),(1085,1540298700445433943),(1086,136347495686231),(1087,36876591425296876916408352),(1088,36573474423088291454156820),(1089,119303454752840),(1090,76171182117838041390874820),(1091,3416405),(1094,12654903335411828523040),(1095,3514721),(1097,1720443785052012638),(1098,37783211944464413677051933),(1099,9445818439365111021737),(1102,81919253839900),(1103,9335137998564367016093),(1104,9445818439364976648352),(1105,14130714927699797540944),(1106,9445602263833278513314),(1107,1116974629257904180),(1108,9445872508951536042172),(1110,1080945831702069300),(1111,1855536379099480096),(1112,869298644079460514),(1113,262470492037476332793191841836),(1114,9445872513898734166197),(1115,17181909221),(1116,77380587498732848208527522),(1117,1139529467276443805),(1118,12617949332),(1119,128452648465125391567962148),(1120,16644079736),(1123,130857454583977),(1125,9445602263832338890897),(1126,954851638131720256),(1127,88517129191488),(1128,88521222914112),(1130,3449209),(1131,103366241173665),(1132,1720439935150547006),(1133,1819512527466643500),(1135,9445818439365110866080),(1136,14094852768264153129022),(1137,123155839623264),(1138,250093207855174734044971270217),(1139,1081374),(1140,188022797295701),(1141,1153060605781213341),(1142,1008923427472842921),(1145,106389051217826614903808017),(1146,1711436585663037500),(1147,63145550647122476797166260155119534116),(1148,2454463750954141640928243824713757),(1149,131956697145449),(1150,972865490979455109),(1151,35062427851553545898213396),(1152,3449175),(1153,3137879),(1154,3449161),(1155,257520848090832965900827885576),(1156,1080956277666684968),(1157,2454463750953809599534917858099229),(1158,257520848017045989605989679112),(1159,3579091736498750930976),(1160,85771571437601),(1162,562997787680579615),(1163,1139514621721690274),(1164,9445602257235269124253),(1165,9445818439364976591008),(1166,13023964333070359429180),(1167,309521886338924839761984585760),(1168,1139516821281816738),(1169,990909030103941189),(1171,12148048020),(1173,117110136520868),(1175,12986944728737324982289),(1176,1589837746590695486),(1177,7047444454062500708488),(1180,869296994543485073),(1182,7859128224801036189853),(1183,3514711),(1184,1085473625552068770),(1186,126035128867289459990429732),(1187,1720563081526566943),(1189,99517749108869),(1190,309521886338924840862301519904),(1191,99136086640987943144554504),(1193,12987016787982039646225),(1194,75263934305763913476087968),(1196,557138307531939158265110757538),(1197,1080989263283986504),(1198,4612235505416387600413),(1199,794719),(1203,12617949348),(1204,71335183677961894102401192),(1207,309521886338924840860489351197),(1208,77380587534779238151790760),(1209,11207770152),(1210,1843368),(1211,1080989261941514281),(1212,37783211921961261162004511),(1214,9445602264932722991264),(1215,1139543209829220512),(1216,2292179711696774801765023678332960),(1217,13023910282177444184112),(1219,103366241173637),(1220,99517749108884),(1221,1026937825176912004),(1222,139104932921537),(1224,79172421296209),(1226,4868332964281207526567476190085256),(1228,1540284404713824326),(1229,59155108469967490513573168272642949156),(1231,13825794191),(1232,990910679573217413),(1233,105564391260213),(1234,102763306875727298473205780),(1235,972870438983278725),(1237,8560320698775009263749),(1238,1017928977191755954),(1239,12618644930683137146967),(1240,16712007893),(1241,1044934630695026821),(1242,7674566190327676371077),(1243,14020088509751603454037),(1246,4612122915425703477301),(1248,1720439935351873598),(1249,37783285731459404239716384),(1250,9445818439363231744157),(1251,309520677302483314083717840944),(1252,16712081633),(1253,12886466733),(1254,127558718374054),(1255,136904567210150),(1256,8892344059559182352544),(1257,9150148076489895723073),(1258,12617949317),(1261,1117018059497611305),(1262,869298644079460476),(1265,1585320401255530525),(1268,287231409033736142290602426388),(1269,130857454837935),(1271,972877037261029509),(1273,125906699329705),(1277,125358017388709),(1278,981897982156210240),(1280,9150148076489895747649),(1283,16711950529),(1284,1121528263174127700),(1288,981897982155915292),(1289,11342520336),(1290,106115691282594),(1291,995364245246640188),(1294,12953469103),(1296,1855549574849921128),(1297,563016480854884414),(1298,1080943080238358569),(1299,12752167078),(1300,1715937986401435752),(1302,12986944724889839869981),(1303,14130629332913497563162),(1305,9445872513900143747260),(1306,972894631594852533),(1307,9298023808193663434908),(1309,1711436585461653564),(1311,2535603292889062655211326757535792),(1312,15235268774),(1313,114857251049340192068108348),(1319,1153027620096704575),(1320,15302434957),(1323,1031423832416747653),(1327,1711436585461653596),(1328,35666890761360860283920413),(1329,1013430876733325493),(1330,13134604256868827963428),(1333,980480551227314684194674253890),(1337,210014640627806),(1340,99135754568059523376398344),(1341,1613989),(1345,851249057170784348),(1346,1783487032539594798),(1348,132506722255023),(1349,119860593524822),(1350,1153027620096835759),(1353,9445872508951535780027),(1354,106114818891945),(1357,37783211944483109401493536),(1359,2109620691987628867296612329979912),(1360,12987070831177568526368),(1362,12617949347),(1364,1032479775865302696979031826500),(1365,106115020120092),(1366,14020088509751603462235),(1368,287231409033736142291944603668),(1370,131957436063918),(1371,37783101282034714451451940),(1373,130307430326404),(1378,9335178530960543547549),(1379,1121513419298078901),(1380,117110606307506),(1381,16980025501),(1382,1121528813937426625),(1383,12986944728737324990481),(1384,139104932765889),(1386,139102516682933),(1388,9335065929974743072916),(1389,12148088965),(1390,9445872513900143747292),(1391,1589835545956769874),(1392,972894631594926228),(1393,35666890770370808653692960),(1395,299617157098894243277373513760),(1397,16711852201),(1401,1860051523598999634),(1402,188022998622275),(1404,563003283292282909),(1405,139104932790465),(1406,17181909205),(1407,92368708640808),(1408,1585388575674605662),(1409,8560104498502420471974),(1410,9335065933273747882177),(1418,13872496543863466139721),(1419,1031430430090764457)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695758 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9e23087e50689 0x16042c28561007d 0xe962ca854a807f 0x131426f85f70a11) (w 0x2ac41dd82ff0cb6 0x36413282230166 0x1fa41a2871d0026 0x150c1b2874b0fca)) (q (w 0x141fb853d0112 0x88e436854e8167 0xa9c11180b30f19 0x2b6c34d40b38452) (w 0xb62059c2290166 0x121c1a2848d0922 0x204a111c36508c2 0x21142c9859501fa))) (q (q (w 0x144c232863b0a96 0x3f62a1822306ca 0x20741a6830b0e49 0x1d8c153c80d0e96) (w 0x88c1d2800501fa 0x61c3b1881881fb 0x3f41a2848d0922 0x17fc3cd40fd86ca)) (q (w 0x8a407e80b2830f 0x101418387ea8167 0x45207ec0b30e56 0x2cc07e881f07a2) (w 0x1f24158806881fb 0x6ac38542238152 0x207a0d5c3651596 0x192444385130b62)))) (q (q (q (w 0x1fac07e8365039e 0x2ce059887d0166 0x3f612a88371181 0x19e40c784bd05dd) (w 0x207c2188119031f 0x1c220e7c46108ca 0x15ac26286fd069a 0xe4c422865b145a)) (q (w 0xd944af85ff0a86 0x2032114c0051596 0x8342028265106a 0x1a14391854301a2) (w 0x2b2c11487e10e06 0x6aa12ac005022a 0x150c08a800507ee 0x192a08ac255102a))) (q (q (w 0x1d43c641ab8482 0x25d408a42558dfa 0x1c7216cc0fb022b 0x2cc00287e104de) (w 0x2240f4881285df 0xa9c3b1811483d3 0x1408a81e908ca 0x7a617782d90b26)) (q (w 0x208c3b18465054d 0x164c002811503d2 0x29ca0f4c2ef05b2 0x208c1fb834d1146) (w 0xd14246848f101e 0xbbc0f483078a86 0x7a616c8593022a 0x1e6c23287630f29))))) (q (q (q (q (w 0x1e5c048878d0e96 0x7a6095811503d2 0xb660f482290fc1 0xc1c23282291025) (w 0x14153854b0b26 0x4540f482d903ae 0x45419181150902 0x77648b81dc83af)) (q (w 0x1caa0f4c1d70fd5 0x20543ea8827031a 0x63626c81d7000a 0x207c07e85c50e15) (w 0x45400283650d66 0x6343ce81e9102a 0x9bc39540fd83ae 0x14059879d102a))) (q (q (w 0x3f441781cf03ae 0x4540af837103d2 0x109a07ec1d7104e 0x2304277841509e6) (w 0x39c3b285db0262 0x57c230859907c2 0x3f403a870b104e 0x2ce0eb80b3022a)) (q (w 0x11940c6c223103d 0x57c05987eb105e 0x75c3ce8115104e 0x16642a182b48167) (w 0x207c07e87eb0556 0x75c05981150d66 0x20bc0e787ea81fb 0xdc40af80b301fa)))) (q (q (q (w 0x2ce0eb8827022a 0x1c9207ec6bf0ee5 0x1dea08ac71308d6 0x3f635f80fd08d2) (w 0x25a209dc13b1211 0x73e21881b902f6 0x75e05984090009 0x420f4c3f715e5)) (q (w 0x140ff80b310be 0xf440eb40058166 0x2b6c3424005800a 0x18d4234869a8453) (w 0x75c059801115b6 0xb34271426f800a 0x1d12153c15d09a2 0x1a215ac75508d2))) (q (q (w 0x10c40c742d9833e 0x2cc008846106e2 0x75c13780050232 0x2ce4c687a6800b) (w 0x22e2011c0230719 0x58a0c7c28d0376 0xf3c14841d78266 0x5fc094426f8516)) (q (w 0x1b6a094c145082a 0x58a0bfc3d507c6 0x131c387428d8322 0x196c22e884510ba) (w 0xfdc48784170586 0x10c408d89aa85df 0x162426389ae860f 0x21141fb81e90a22)))))) (q (q (q (q (q (w 0xa7c39e41e990ba 0xb6405443238546 0xda414a862c8153 0xc9c16cc3930f76) (w 0x117a1d2c84507ee 0xb0c263825f1482 0xe4c1c8870f107e 0x117a1ddc84510ba)) (q (w 0x157c205833b066a 0x4c40f443358a3a 0xcee23f81e98a86 0x1c3c3dd83251509) (w 0x116a1e7c5430722 0x62c41f42b18562 0x150c1e7870f0726 0x1fa423387e2879f))) (q (q (w 0x150c47043e192ee 0x211442e83ce884f 0xffc1b48392879f 0x13a4254855887ff) (w 0x18b4408834909d6 0x11761b184928693 0x187420b89e314d5 0x156c1da80a6890f)) (q (w 0x8410740a786d2 0xfbc58288788923 0x1256042868487df 0x50c0eac9cb03a9) (w 0x27c01381fb01de 0x268401b8ad90a4e 0x9c40ff88c1010a 0x25d4098839b07b6)))) (q (q (q (w 0x90c0ad80688953 0x2c142158657066a 0x21404786590b3a 0x90e098839b07b6) (w 0x1ecc28287cd0a8d 0x1b1c2ce858d0f6a 0x211449f87710d3a 0x7ec1c9825f0152)) (q (w 0x90c0aa852706c6 0x25d409884a907de 0x2a62a183db0736 0x151c2308307097d) (w 0x1c8c20283bb0d3a 0x14c419b81310d0a 0x2a62a180a9102a 0x11bc1dd885b1441))) (q (q (w 0x2b643c684050576 0x4c434b80850e2a 0x1e743cd839b12ea 0x2a62a180a90f26) (w 0xd6c17a80090645 0xf6c21585f10c52 0x90e23f85990736 0x90c04d81c101e5)) (q (w 0x16641ed847f0262 0xa8414e87188137 0x18a41ad800905ea 0xe6c1ed842b0be2) (w 0x1ce404d41c18b32 0x25d40e080f103fe 0x7043b2809a8383 0x1a220e0c0a912ea))))) (q (q (q (q (w 0x3cc4bf424386fe 0xcdc3d5847f0392 0x70440a875103fe 0x26c4ba40f38152) (w 0x2a407987350f26 0x1eac2f9850c8137 0xe7457d80410f26 0x7fc3c7409b8136)) (q (w 0x3ce002809b0ff6 0x167400287490cad 0x1fc407987a7066e 0x1404d878f0ff6) (w 0x3cc0ff88cc81e7 0x1404d878f0ff6 0x1404d87f10256 0x15ec14082fc81e7))) (q (q (w 0xdb41c241c19242 0x2ac1d6428187aa 0x2aea055c55f06da 0x22a428f83851342) (w 0xbf61f3889f0b02 0x1494029833908bd 0x25fc0fd81a101da 0x25041268a150266)) (q (w 0x1d9449084d1047a 0x12cc23b81ce80a7 0x7241b08290839f 0x1321adc053066b) (w 0x9e44828747055e 0x104440f86670cbe 0x1fac19f846108ee 0x5fc26784fd09f2)))) (q (q (q (w 0x59425d8585075e 0x1d94144825f142a 0x1f5441383f701a6 0xf54056821682ff) (w 0x9fc45c856103be 0x1ba40bf81bd1282 0xd6c3c1897f01da 0x1d9439582fd0e16)) (q (w 0x149c0fd405380a6 0x13e42598128815b 0x195a094c47f02b2 0x25c4bf417f812e) (w 0x14544cd42178eca 0xe0c226427f86c6 0x1e4c19b881485fb 0x1134091838a86b7))) (q (q (w 0x28cc2908ac88247 0x248c3eb437f8492 0xe0e45a851f0492 0x4a20bfc75102fd) (w 0x2ac25c81b309a6 0x211c0e4817f10ae 0x1d44203815d02a6 0xfe490803e8157)) (q (w 0x1d4401f84950155 0xccc0e040ab91da 0x4b450a88970342 0x134c0a981c90cae) (w 0x1d441f183d50366 0x4a449083348253 0x1efc15f41298ea2 0x298c0438ad90a4e))))))) (q (q (q (q (q (q (w 0x17c20bfc3db0736 0xa720d0c39b01e2 0x1b6c1b682811342 0x3c40d0842b0c0e) (w 0x6863b283db0736 0x5220e0c2f50541 0x6f449042818396 0xbd6076897e857f)) (q (w 0x21c1c18b010b6d 0x24bc17a86d4866b 0xe0e39a87870e2a 0x262c243800d0f75) (w 0xcd43bf871701a6 0x2bd444783f70aca 0x1e3419a87a4875b 0xcd41d68382866b))) (q (q (w 0x223c422869f1082 0x1a7442e8a730d4e 0xfdc0cc846b0a8e 0xcd62a083370a5a) (w 0xe0e20980cd0b6d 0xf563c98ad50f55 0xcd62048337066a 0x1eb21f7cad50f29)) (q (w 0xcdc19a83ef0812 0xcdc56a8792866b 0x101e20487aa87df 0x48c39a82bb0539) (w 0x1e1a091c24d0492 0x147c091842b8662 0x12cc56e88a90a3a 0x73e12481ce8247)))) (q (q (q (w 0xa24209825f1261 0x1cd44bf8941019a 0x47c4a088a4889b 0xfdc22682fd154a) (w 0x2a4c28e85210aa6 0x12cc2a081cf1466 0x10ac19b8123075e 0x48e2048335066e)) (q (w 0xcd42a2837f06b5 0x48e09184070246 0x10fc36a89390631 0x1a9c50a888f0e2a) (w 0x1cd42a3823d049a 0xdec42d879b0f0e 0xeb43d241cf866e 0x1a743538841108a))) (q (q (w 0x1ebc29685470d3e 0xcdc0e782490f5a 0x73e091837b0a82 0x254c36a80ed031d) (w 0x223c19b879b0e6a 0x21742c6825f0d4e 0xdec42d85470d3a 0x16042a983f70a82)) (q (w 0x63c06687b0831f 0x216c2a3869d10ba 0x25c41fb837b0a82 0x1e6a0c7c123039e) (w 0x10e408682f705fe 0x8f642e883f0876 0x8f440e834b05fd 0x15fc24e84c102ca))))) (q (q (q (q (w 0x270441f85530a1e 0x29cc4228af50b1a 0x33452783f710ba 0x21044478413081e) (w 0x151c34f869d0d4e 0x8f61fb854110b6 0x151c29680870e0d 0x1a9c447838285ef)) (q (w 0xebc1f1823d05ee 0xdec2a08565031e 0x48c0e783f70332 0xcdc4b88786831f) (w 0xebc0a687a4847b 0x151c353888f047a 0x63c3d687b30a5a 0x48c1bd8541039e))) (q (q (w 0xa641c7418f8812 0x185c33f41cf852e 0xa5e0dd8318847b 0x211442e81330149) (w 0xa5c36a89530cb6 0x1e6c39a8a151242 0x92412683f7066e 0x248414b86d48533)) (q (w 0x8f439a8a1501ba 0x9341248299066e 0xd8c1c942998246 0xa6419b842a85ef) (w 0x2b543cd418f831e 0x105c2838ade8533 0xfdc2a0834d15ce 0x2b5414c878d05fb)))) (q (q (q (w 0x2442091c123066e 0x33413788cb07ce 0xa6455287348533 0x48e0c78123066e) (w 0x48c19b84450f0d 0xf52091c409031e 0x48c3bc83370406 0x147c528838a8247)) (q (w 0x3940c180c5158a 0x63e12783e70102 0xc601882af129d 0x60e1f381831589) (w 0xbfe2c4818b0999 0x1e9218cc511107e 0x1eec1a443358b36 0x14b422e434b878e))) (q (q (w 0xeac3d680270ba6 0xfdc19881db1256 0x76c04381ef0af2 0x1034091859b0f0e) (w 0xcd2198c3370812 0x1034091833108ea 0x1e6a198c1990812 0xbf6198833705fa)) (q (w 0x1b5219ac0d30e29 0x1a5c38a804501ae 0x1bd444e83e7018a 0xbf40668335047a) (w 0x1e3400283370812 0x2b542d6423d866e 0x48c1988545047a 0x2143354123881a)))))) (q (q (q (q (q (w 0xb6616282d8847b 0x1eb217ec0850d35 0xcc642d852d11da 0x3fc08080570d31) (w 0xd8432b4057800e 0xd3c2cd81c900ae 0x5416a838e80af 0x444038803d0632)) (q (w 0x1a043dd8067055e 0x18b401c80ed038e 0x1e6c41186e70bda 0x10344768057103a) (w 0xcfc42e88450112 0x1eca00ac34f0682 0xed400a803d8676 0xcc42a3869d0d3e))) (q (q (w 0x562a0840d0246 0xf402b818f0e11 0x48c19885470d3a 0x187400a8541081a) (w 0x1a9c44784170826 0x1504198854715ce 0x48a00ac123081a 0x284c30c403d8676)) (q (w 0x216c04382db03ba 0x150401e869d0a8e 0xf620b834f0246 0x2104422827f0725) (w 0x24ac34f869d020e 0x22b429681db0a8e 0x1504002881d0f36 0x104c1a683af007a)))) (q (q (q (w 0x5600a81ff082e 0x23542a385070725 0x5432d865f108a 0x4c41dd40158a82) (w 0x48c19885470d3a 0x1c5201ec541081a 0x37c0ff86ed0116 0x5600a803d01b2)) (q (w 0x5600a83d10245 0xf63c688ed0f49 0x25cc41f825f0149 0x211409a85410726) (w 0x1a7400a812310ba 0x15e2a085310a8e 0x54091840d0079 0x1d9c34d403d80ae))) (q (q (w 0x5401e81ff0f1a 0x123c33d40158246 0xfdc00a403d891a 0x15e2968546802b) (w 0x22e422885d084d 0x724088c2590f59 0x4c42308323082a 0xf440918015056a)) (q (w 0x7fc42f41dd8246 0xc8a0eec1dd002a 0x7743b38461056a 0x48c1e88123002a) (w 0x160c135824a83bb 0x77447d80148497 0x2aa00ac12307a2 0x543d5881b0252))))) (q (q (q (q (w 0x48e15b82e48157 0x543d5801507dd 0x2ac47680a88253 0x4a400a87ab0a8a) (w 0xe42055c4090153 0x8a43c9412985b2 0x5405480ab03fe 0x5600a809a8153)) (q (w 0x48a04dc9750151 0x21c0bf8ad905b6 0x26c00a80a90736 0x48e0988a268157) (w 0x11ec18382a102a9 0x541cd808705b6 0x5605580a90136 0x26e2c9859b0f69))) (q (q (w 0x14343da821700a5 0x182029c0150f3a 0x7ec3748191033a 0xc2c099833f069e) (w 0x6c0f7872b122e 0x24ac043898b02fa 0x543b287b503b6 0x543f5805315aa)) (q (w 0xc4053834a80a7 0x217419389050c7a 0x196c32f8661108a 0x1f5414c872b082e) (w 0xd342368765104e 0xbba053c01507ee 0x285409982971222 0x150c053824d1242)))) (q (q (q (w 0x207c3b2818f0e16 0x20bc1a6848b0f06 0x543f5881500a6 0x1ed4185872a814f) (w 0x14c417834d014e 0x14e00a87eb102a 0x210448280310749 0x29e32e865b0cbe)) (q (w 0x150c23688270faa 0x2a427384168153 0x63c38583f7069a 0x207c41788150b5a) (w 0x543f58783002a 0x99439540a980a6 0xd3c49986e88157 0xc2c0fd809702ab))) (q (q (w 0x58c2bc8133071a 0x261c013872b02fa 0x229c49586d11296 0x1e740d581db1316) (w 0x14c054809b0a1a 0x1440a87650fd6 0x2a657e8053802a 0x7bc01385790719)) (q (w 0x262c1ce80871256 0x5fe286879303b6 0x27ea0c7c8d90601 0x7bc2938a3515c2) (w 0x646043839d03ea 0xe3429386011255 0x644129857910e2 0x2a20c8c39d010e)))))))) (q (q (q (q (q (q (q (w 0x105a0bfc05302fe 0x22406f80a7814e 0x6ae1a683f70a86 0x6440c3830f0f19) (w 0x2a40bf850d1362 0x34c38b40a980a6 0x124456f84ae82ff 0xe341b1836d0cb2)) (q (w 0x61e1f380811176 0x61c37b817f014d 0x1ebc3d687a1073a 0x1db41f083f70a86) (w 0x165c3d287b3069a 0x14c57e80a900a6 0x29c56887aa814f 0x14e02980a90bfe))) (q (q (w 0x25d402940a78082 0x43c15488b280a7 0x143c23880cf0872 0x14244e0858d0996) (w 0x2aa2054c4650a76 0x50a067c4650556 0x45c21781b708aa 0xe40718007008a)) (q (w 0x208c1a6803c821f 0x5fe0468a56807b 0x2552063c4cf018d 0x17cc4ba40eb81d6) (w 0x6462d085b8830f 0x20c20dbc2311299 0x105a0eec8170b3e 0x133c16641f581c2)))) (q (q (q (w 0x65e0cb897c842f 0x8a63c780050f21 0x93600a80050ca5 0x1d34129c65712e9) (w 0x1fea12cc0f10b3a 0x14095859d0342 0x1d2412941a184b2 0x96400281a1002a)) (q (w 0x75a0d0c59d01e2 0x75e218845f0202 0x1ddc404846b1001 0x2a2c002825684a7) (w 0x4c44d9869a84af 0xea41f6425988c2 0x1ea213fc38d0712 0x22740f742978022))) (q (q (w 0xa660f08219045a 0x198c154c48112e9 0x1bfc0d587dc856b 0x11f43fc85ab1596) (w 0x1fcc3ba82850f4e 0x194c106811713de 0x76c3fa81f103de 0x15343f782b50fe2)) (q (w 0x6ae149854f08c2 0x13da15bc7a30fe5 0x3432942d58b42 0x104c1d9862d0f76) (w 0xd041a38901111e 0x2ec35686c30d8e 0x1e9c3fe855501b2 0x1fd43de82d50bfe))))) (q (q (q (q (w 0x1fc41fb854510d6 0x25c3f78543056a 0xb5638f87490356 0x1e9c50a86651161) (w 0x1d244c481ef0616 0xd3438f87ef03b6 0xad43f882d50ff2 0x24c2a281ab10d6)) (q (w 0x2a415b41ab8356 0xc9c0b583c7098e 0x197432d884110ba 0x17fc3fc834d082e) (w 0x1ef42a18af90ffa 0x2a606983f90fea 0x290a0b5c2250025 0x159411881eb0bea))) (q (q (w 0x10ea15bc7f30a76 0xadc35a85170ce2 0x155424f8231009e 0x1e9a027c7f30a76) (w 0x4ac57d87f102d6 0x1dd4086804f0ffa 0x118423e84810ff2 0x1c7c03581ab0f1e)) (q (w 0x210c3f981730dfe 0x13e049854f0126 0x214c049c43f0dbd 0x2a41dd86ff0cb6) (w 0x97c0fc826b04da 0x1f740d5878f0e92 0xfdc23e87f90a86 0x1c7c0a8839f0fe2)))) (q (q (q (w 0x196c49c80928153 0x1d240fd83bb03be 0x1ff2049c3f70a86 0x4cc03c823b06aa) (w 0x2a4147828b0126 0x5443f880970e3e 0x11f43fc8749073e 0x1e3c23c87f30a76)) (q (w 0x8ec06240798356 0x1e9c03c854c8127 0x21d44c1843e80f3 0x39404f80350dbe) (w 0x127c38f865306aa 0x1f743fc834d0fe6 0x4ae1e185b28153 0x168c3fe80a90fe1))) (q (q (w 0x1e9c03c85490b2e 0x1dd423e8461009e 0x11e43f9853b0902 0x120428681ab0f1e) (w 0x1f7203cc1ab0f1e 0x2a638f87ef04a2 0xbbc143813303a5 0x7c06b8a15062a)) (q (w 0x4bc06286df0096 0xda4316404b8e92 0x211419383930f76 0x534426865b094a) (w 0x5ae1a685550a86 0x7ec29282b110a1 0x12c13e823b0266 0xd3437f816b075e)))))) (q (q (q (q (q (w 0x21ac04b809915f2 0x1fd43de854f0a96 0x136402785450e92 0x344af871f0fde) (w 0x1ff429b87a70ca6 0x1e3c03c80a90166 0x17cc3ba404b8356 0x107c027c7a703fa)) (q (w 0x1e3c02587f1073e 0x13a025c0790356 0x6ac3c78079159a 0x2712027c04b0ff2) (w 0x89c00940798b42 0x2be437f80790f4e 0x1fc402780970e3e 0x1fe42ff87fd1392))) (q (q (w 0x6ac3c787490096 0x12e07280788027 0xc8a027c4890a9d 0x1e60988147006e) (w 0x2a600280150fe1 0x2ce3c880150451 0x56c08080cb139d 0x6ae25981b88197)) (q (w 0x6e608281010439 0x2a0e9c0dd159d 0x19cc1bc41df8462 0x876437831083f3) (w 0x1aaa128c27102c1 0x11bc5118769049a 0xc7447383fd04be 0x2404094426d800e)))) (q (q (q (w 0x14ec086818f0d86 0x34c37885ef0d2e 0xc40a68417075e 0x18d430f865b0cda) (w 0x32c1dd863308c2 0x1d342a1829b0372 0x239c1fe826d0eca 0x1c26c831d04be)) (q (w 0x1d6c39f81050202 0x32e1288739069a 0xd341de80cf0609 0x9461d98aac819f) (w 0x1d12136c50f117d 0xf741c640cb8196 0x40426c80c284fb 0x1d44154815b020a))) (q (q (w 0x14bc0fc40cb8196 0x23042378744820b 0x239a0adc0070196 0x40c0fd825f089e) (w 0x1c12687690202 0x1c06588c102b6 0xc8a065c0070d56 0x135a081c0cb0902)) (q (w 0x56e22d84570336 0xde4351826d0c81 0x9b6065863683f3 0x18ca154c48102b5) (w 0x2b1a158c1030052 0xade065829d0542 0x127424f86a10eb1 0x158c23c821085ab))))) (q (q (q (q (w 0x13640ed852902b6 0x40c150829f0546 0xb9417882b704ae 0xba2108c0cb05d6) (w 0xd1431942578a6a 0xbac545863103fa 0x119406582f105ca 0xaa431942b784da)) (q (w 0x136423c88848553 0x2a2c002829d0546 0x32c17882e505d6 0xebc20580ea85b3) (w 0x6cc2de8a11073e 0x27f42eb810d06fa 0x19a416c8635056e 0xbac5458365000a))) (q (q (w 0x1a5c06582f105ca 0x1364154826d0422 0x32c175829f0546 0xebc1ce838481d7) (w 0x19a42aa82d5109a 0x11e431a80530a76 0xa8c26c83f702b6 0x1a5c150829f053a)) (q (w 0x40c07586530422 0xac40d9834d1516 0x32c17882e505d6 0x4c424540eb84da) (w 0x1a9a081c45f08ae 0x93433483a305e6 0xb941758a8b0a82 0x3ac46080cb05e2)))) (q (q (q (w 0x5cc1c5421184da 0x8441d783c31422 0x4432982a1053a 0x2a2c126866908de) (w 0x32c17882e505d6 0x84613680eb1182 0x8440d9839b0709 0x11bc00886530542)) (q (w 0x2a2c07588c104da 0xa7417882e505d6 0x77c2b642a98196 0x1a5c15483af07ba) (w 0x8440d9839b146a 0x194c29582a1053a 0x1a7c424846f0022 0x150412686690746))) (q (q (w 0xbc417282eb1516 0x9b407588c10196 0x77e1cd827c8367 0x93433485550365) (w 0xb9454580eb1182 0x3ae06582f105d6 0x6ce00285351065 0x18ba108c473105d)) (q (w 0x936288850f0a0a 0x1aaa136c0830d55 0x10240ff879115b6 0xaa61e4837684fb) (w 0x151a158c0370d55 0x184c1ba42b788d6 0xb5629c88871082 0x8a16cc4430711))))))) (q (q (q (q (q (q (w 0xccc02e4023804e 0x120a02ec0e900ce 0x6ec11d42db8b42 0xfd41a0890e8377) (w 0xf5c02e800885d3 0xf641db42ef87ca 0xc060e4814485e7 0xa720efc08103bd)) (q (w 0x39c0ef809f003a 0xb8c17683ec803b 0xc561fb8a9a861f 0xc663c880530451) (w 0x50218ec24d04ad 0xfdc0b5414181de 0x1a5c006853302d7 0x29c3cf87890f2e))) (q (q (w 0xebc1ce85f30f22 0x1e6c15a87930f1a 0x26c423c879508fa 0x4bc10c86ee864f) (w 0x1bd4420884901c6 0x5ac1c983c30c92 0x1e5c3c483f70a86 0x1b5424f8533001a)) (q (w 0xa943cf849f0c46 0xe3418c83630f22 0x1e6c3c68327070e 0x118423c847d0f2a) (w 0x17cc3b586971362 0x5ae1ce82b50f26 0x26c218cc19f02c5 0xc9e3cf822908f2)))) (q (q (q (w 0x8a41938aeb014d 0x1c52053c7910f3e 0x60418c422987fa 0xc66105850109fe) (w 0x2174200832b0f29 0x53432e865b1092 0xc9e2a180a70aaa 0x2adc1268137147d)) (q (w 0x14cc1a68473077a 0x142c2c3424d893e 0xef457e878e8657 0xfdc2dc879b064e) (w 0x29c50387930f22 0x1e3c44e816a8663 0x29c19383bd0786 0x16843cd8a070f26))) (q (q (w 0x1e4c11487910662 0x2ac20b5c79d140e 0xc9e1de853506ca 0x103a0b5c16b0f19) (w 0x14d41de8331923a 0x11cc0d384ea866b 0x24640dd88ca834f 0x6f449083208377)) (q (w 0xc8638d8838837b 0x1e3a19dc4b51049 0xd1e1cd87910022 0x23ca082c6910209) (w 0x166c0de434b86a6 0xbfe17f858c837b 0x159405380b30f39 0x17f4285852286a7))))) (q (q (q (q (w 0x197432f888711aa 0x103a1aac4690826 0xc421adc3fb0682 0x212442e8569046a) (w 0x1a4c34f869d0412 0x14fc2aa85471446 0xfe2cd803e846b 0x195202cc08500b1)) (q (w 0x7340334361810a 0x80c3c3436981da 0x14fc1fe88f886ef 0x32613c80c886ff) (w 0x6da1c1c52b11e9 0x6de2aa83c30a6e 0xe1642088490ddd 0xaf21c7c19f09ad))) (q (q (w 0x144a15ec0210626 0x221c155849f0b6a 0x5d414643139082 0x15042a341758416) (w 0xe4e06f896e851b 0x942140c0390501 0x6040f942518a66 0x295a08fc11f0892)) (q (w 0x56a0c0c121004a 0x10c40c0829f05d6 0x9cc34243a383b6 0x194c35586590cd2) (w 0x58c1b789ac84e7 0x9425b82ed03e6 0xe960908449059a 0x76c218818104e5)))) (q (q (q (w 0x32c0d5876084e7 0xa7422343a981fe 0xea40c083a30966 0x9cc1d4c1db0862) (w 0x18cc10188c084e7 0xb0c3e481810cb2 0x9ce0ed843104e6 0x10c40ed81810cd1)) (q (w 0x10141de86a88757 0x230434288e700d6 0x22c445e86530d56 0x76c0c083a31512) (w 0xe8e1d483ab0862 0x1d4420280d30fa1 0x1d94555853f0e92 0xeac1d187110e9a))) (q (q (w 0x58a139c3a904e6 0x47c0f984c30482 0x112c22480250572 0x40414f8121074a) (w 0x10c422c845713d6 0x25d4139402583b6 0x56c22384ed0a96 0xc8c14f82eb053a)) (q (w 0x60401284c70862 0x960dc81db0862 0x47e22589ab0539 0x19a446084750a35) (w 0x29ec25984ed0a96 0xa843e486330d36 0x76c10b811f0242 0x111c01281b90862)))))) (q (q (q (q (q (w 0x6e4218811f14f6 0x48408f4181804a 0x6e42188457053e 0x3ac33541f3804a) (w 0x10c408f8121042f 0x7cc0c080250372 0x32e0658760804b 0x11dc065820d053d)) (q (w 0x11ec204411f804a 0x7140eb4121804a 0x158c17684d68303 0x76c0bf82168373) (w 0x6020bfc02508ee 0x261c11c88b1048a 0x11dc06581db042e 0x1e9a08fc11f004a))) (q (q (w 0x11840bf8181852e 0x47e090811f004a 0x47c01284790b61 0x1b8c06a8722804b) (w 0x1e0c10887ea823f 0xd1c3ce41218276 0x1e7400887908277 0x14404417f8f1e)) (q (w 0x53c0d541d78ff6 0x224a0a7c4b3104a 0x6ca0d5c7310316 0x11ec18341b38a5e) (w 0x6560ca80ca83e7 0x4ba108c15708a1 0x14dc250412f81c6 0x31e23b80c68483)))) (q (q (q (w 0x4ea139c4890501 0x14d44db413b856a 0x15e23180568503 0xada0bac1750631) (w 0x123c12142978a5a 0xc623680308487 0xb5215bc2c505d1 0x73c3dd42d58556)) (q (w 0xa9e0a982a685d3 0x7e2183c5430775 0x73c09441f98a6a 0x73e23983488253) (w 0x1520c7ca65031d 0x64e033805f0326 0x18d212cc2590f19 0x118442f8079022e))) (q (q (w 0x7fc1e8825908d2 0x25d4008827102c2 0x28541608b0284b3 0x654098812304d6) (w 0x175448187d28247 0xc66230812284d7 0x1962135c40504d5 0x44439c80790236)) (q (w 0x9644ba801108c2 0x58c0bd807884b3 0x5d41058357054e 0x16940e4828f0522) (w 0x11840ca80f111f6 0x172c4ba417592ea 0x5d6008825902ea 0xc020cac4c91125))))) (q (q (q (q (w 0x81408c8b1702b2 0x11ac3c241598862 0x188421e42059042 0x1fb423788308417) (w 0x1c74237872884b3 0x19e408c8402854f 0x943c643478862 0x11d4012876a8693)) (q (w 0x54c51b43498692 0xe9600287f28747 0x5d43d443a99002 0x90a1d6c7b50f4e) (w 0x103c0c584dd063e 0x90a188ca230622 0x5740e842098412 0xd94289415d82ae))) (q (q (w 0xc7e1cc85f283a3 0x1e121dac0fb0f09 0x1d8c410431f863e 0xc7c3fe802b08ca) (w 0x10340ee87851056 0xc7e3f6880b076a 0xc7a1dac0ef0edd 0xb340ad431f8052)) (q (w 0x2c5c160814482b7 0x99439642c18232 0x214403d873c876f 0x1fb21ddc1310a4a) (w 0x2a54034882108ca 0x6423088310776 0xc7c0ba883280d3 0xc6618c879e8777)))) (q (q (q (w 0x96641982590021 0x26cc03f829f0415 0x28b40ff870d0f3e 0x1da40f481310cb6) (w 0x205c419801108c2 0x7a641984090776 0x1c3439686390631 0x1e7a0ecc76903b2)) (q (w 0x814105c3ab066e 0x9640f487b703b2 0x44230836506e2 0xeec40b883307ee) (w 0x11841b8820a83b3 0x7a64198011040a 0x118433481310829 0x7a42d381c90022))) (q (q (w 0xeec41981d90b52 0x7a61a688e483b3 0x37c102c5050ae1 0x1ac03f870d040e) (w 0x1fc2ba83bb102e 0xefc0bb85c0840f 0x3b4386872d0dd6 0x205c1b280cd01ca)) (q (w 0xb9c4ca41778776 0x314107828305da 0x6ec3f6814d075e 0x1f43758035008a) (w 0x18e432d870d087e 0x19a441d872d108a 0xfdc2a183650ed2 0x1f61dd88171062))))))))) (q (q (q (q (q (q (q (q (w 0x1c341df8a610e59 0xd9405381db072e 0xeec40b854303b2 0x82c0bb807c8417) (w 0x7640c887b71062 0x11f40ec407d8f6e 0x194406c80c882ef 0x7c41d872d017e)) (q (w 0x1fc4938669012e 0x205c1d783bf0e1a 0x1cb205fc07d0776 0x153c1db80bf027e) (w 0x29c03e836502ee 0x205c0ec83f70a86 0x1e1403e81fd0776 0x1e140fe807c8193))) (q (q (w 0x7a41db80be827f 0xd9401288210fda 0x205c1fb85431062 0x9c42d580a70a9a) (w 0x7641dd80c900fa 0x20ac1a2407d827e 0x22dc41040bf80fa 0x762064c7ed08ca)) (q (w 0x16ac03e813f80d2 0x2fc06484d90776 0xf3c457417783b2 0x3400f8067067e) (w 0xeec40b83f70fb2 0x122401c81cb0296 0x76403e88310fda 0xc2a0c8c1770cd2)))) (q (q (q (w 0x6440b6c72d02da 0xeec40b85a10f6e 0x5de0bb883103b2 0x3ee0ec80fb00f9) (w 0x19744cc82d30821 0xfdc31d8887108a 0xb5c44689988323 0xd940c8837505a2)) (q (w 0x5dc07d419187ee 0x38c0b687b681f7 0x6441df870d01ca 0x14f41dd88170fda) (w 0x1cb205fc0fb017e 0xeec40b80bf01a6 0x20ac034802a81f7 0x98a015c07d03b2))) (q (q (w 0x71c0a4802b032e 0x1bac01c807d0ed2 0x1f4066872d01ae 0x322015c3bb102e) (w 0x20c401583450b56 0xeec0ec807d1056 0x9cc098807c8057 0x76403e80e10dd6)) (q (w 0x1c3401583bb102e 0x1baa034c0bf01f6 0x1cb40cb80d704e6 0x1edc2d081c904c6) (w 0x205c3b4802b00d2 0x3340ec807d0776 0x120407d870d017e 0x242015c07d03b2))))) (q (q (q (q (w 0x20ac03e802b027e 0x2fe3e3866880d3 0x1a43db83b7040e 0x1f405383f70a86) (w 0xeec40b81d90056 0x16429389ee8057 0x1da450a866480d3 0x76c4c481ef13ba)) (q (w 0x21c05f897480fb 0x1a433440c9902e 0x20ca07dc087013e 0x1840ae83810812) (w 0x9fc3db80550612 0x1f407a83a304b6 0x5f401180bd061e 0x261c495898914f6))) (q (q (w 0x2fc33481db041a 0x254064840d010e 0x2fc204406181f6 0xe7441987b7010e) (w 0x186043807d00c2 0x1f63fe802b1015 0x140c3ab406180c2 0x4c412540bd8a0e)) (q (w 0xcc236890c817f 0x20043ef834f0556 0xa5c3b540c981c2 0x104c069823481c3) (w 0x12b40b7838281eb 0x6aa07dc8491082 0x9343c6413f87ee 0x25d43c98afd0f1e)))) (q (q (q (w 0x13642d58135014e 0x4d44ba80a70aca 0x40a0aec54502d6 0x10ec16e842d0586) (w 0x13ac26381370272 0x2104313863d09ca 0x38434f86a70d4a 0x1e341a687910a82)) (q (w 0x14b423384d90866 0x1e7409a89750f26 0x1e7a070c49f02ba 0x1e7407081038166) (w 0xb1453c40e182ba 0x5761cc8186826f 0x1d8c3ca84650f19 0x1e3c014876b0122))) (q (q (w 0x1e6a048c79702ba 0x1e444ba80910006 0x3641fe85708007 0x15320aec2650123) (w 0x15140b5804f0b56 0x13e00180a70aca 0x1dac07084790f29 0x153c23e879b009e)) (q (w 0xb8c17683e8809f 0x5be1c086ba82db 0x15542a1815d0e29 0xef42a2816b0f0e) (w 0x1e3c0018793014e 0xe0278791073a 0x17b4340822905fd 0x1e5c3c6836706b6)))))) (q (q (q (q (q (w 0x12ac2aa80e10f12 0x1a7442e869f110e 0x1e5414b86a7111e 0xd4c3cf83bd0a7e) (w 0xc3ce83a70f1e 0x13c1a4817e809f 0x13e001879d026a 0xe4439782c90485)) (q (w 0x211442e85e50b5e 0x1a74133826906d6 0x38414b8a230926 0x1e243cb87950ade) (w 0x14ac1fb81350a7e 0x3d2053c0030f3a 0xd8c447838b075e 0x1e5c2a384930d4e))) (q (q (w 0x1e7429583f70a7e 0x1e4415d83490006 0xc3ce80b30f3e 0x145437d40e1810a) (w 0x124c25681090d3e 0x1e542b780a7052e 0x1a5c006871501c2 0xfdc09a853f04e2)) (q (w 0x1e7c29583a70f22 0xc3ce804f0166 0x13e001879d06ee 0xfdc052825f0e61) (w 0x1a74422885d0f22 0x4c429f852b0a8e 0xc3ce804f0ed6 0x296001879d0206)))) (q (q (q (w 0x210442481670099 0x1b24360832104f2 0x2ec13286f50fb6 0x1b543c380cd01ce) (w 0xed43c5809f080a 0x7cc04287150f2a 0x1e7c34b800d006e 0x4ec3c880b302fe)) (q (w 0x1e243cb80a50f26 0x1dac001879d0a7e 0x46c42f404d809e 0x1e4001879d0d2e) (w 0x1dac39a804d08c2 0xd0420b4003809e 0x13e132844e809b 0xf0420782fb0ad1))) (q (q (w 0x29e25381a6814b 0x2ce0de864b1281 0x3c412483b90882 0x72412480b281c3) (w 0x97c2f189e88167 0x1ffc148895f019a 0x924059828901c2 0x1fba07ac74d0b36)) (q (w 0x25c207ac0f515aa 0x140c10241039152 0x257c066825f01ea 0xa2407087ff0522) (w 0x40c1d7874d0166 0x1f7a07ac2490b36 0xefc3a5880906aa 0x23b435987ef1002))))) (q (q (q (q (w 0x1c04066895f01ea 0x2cc3ff88eb0522 0x1d34124859b01c2 0x14fc4af89c28167) (w 0x233c1e180cd04be 0x1c04059806104e2 0x6440440e181ca 0x6644b88a101c2)) (q (w 0x67c2c1809d051d 0x154434a882d0336 0x1c8204ec1c90912 0x9c406688cf112a) (w 0x14ac12387010432 0x22c4122809d1012 0x18400c82390e9a 0x184441640e18166))) (q (q (w 0x1e2a07ac2450392 0x1fbc04388ed0562 0x3d424288010552 0x384147819f0fbe) (w 0x1c0404e88090a7e 0x91c11c88b1048a 0x2cc030874d0032 0x126c3ef40198392)) (q (w 0x1fbc2d088090a7e 0x1ffc059806111da 0x52a00cc0190b4a 0x200408c84850562) (w 0x25d200cc1c90032 0x22c4001409d91be 0xf4c1ab8a8a81c3 0x3d617984250852)))) (q (q (q (w 0x10a081c0150749 0x3e0b880b9001e 0x10e3f580150fbd 0x1a604c809500d1) (w 0x13da05cc1db1255 0x21a412a8109812e 0x4663a2804b0b42 0xa084c5a10211)) (q (w 0x146435c81090cee 0x12c37e811906f2 0x14d43f483650e8a 0x1f7c002802b077a) (w 0x1064434854510da 0xa1446b404b8fd2 0x106a084c54d03b6 0xfdc19341198aaa))) (q (q (w 0xd941fb841c8277 0x14442b8414b877a 0x1fe20b3c3f715c6 0xb020b5c015000a) (w 0x48c1bd41718566 0x5ac418412388c2 0x1c040ba86fe82d7 0xc040bd8a1482ef)) (q (w 0x11fc3238131051e 0x14436e417b8392 0xebc1e582790282 0x101441c88610d92) (w 0x97c50a81650e3a 0x1fb429587e50f72 0xdc444185410342 0x86403686fd081a))))))) (q (q (q (q (q (q (w 0x2742d287451236 0x1fa42d287df01e2 0x1f740ba87de813b 0xcdc1a44141813a) (w 0x443ef40fd81fa 0x2fa07ec0fd02cb 0x118407e817f886a 0x11fc0bf40fd82ca)) (q (w 0x162a0b2c7e9066e 0x1bf438e82190786 0xc0ed85911592 0x1f740a087e102ca) (w 0x25fc3f6852b01fa 0x1fb20b2c7e90e8a 0x1bf438e804315f2 0x9ec332404381ca))) (q (q (w 0x5fe0ed8ac91162 0x5940bf80430005 0x5043f087450096 0x22ca021c0fd0fba) (w 0x5c44f940fd8482 0x5c613488b282cb 0x5fe1c380230541 0xdca0c3c52f1215)) (q (w 0x212442e888f0622 0x88434f869d0d4e 0x14fc34985470466 0x1bfa0cbc3c30a56) (w 0x1ffa0cdc3bd0786 0x40c40040a98152 0x190c1b288008207 0x7661de834d019e)))) (q (q (q (w 0x127c155846505f1 0x1ffc406877903a2 0x168426b41d18fc2 0x7ce286800283d3) (w 0x25a2102c9b100f9 0x1d8c28642078986 0x1cba105c0250006 0xa943d4836507e2)) (q (w 0x131c45b84ed088e 0x14f42188479042a 0x1edc1de80250006 0x26c416d87a704ea) (w 0x16aa110c20b08f2 0x26c400988b7000a 0x8843d4840d08f2 0x20a4175420b8416))) (q (q (w 0x11e421881e905c6 0x8a645b85970196 0x4cc26a82cd139d 0x11e416742298452) (w 0x6e41b785288467 0xb8c176820702ae 0x8a401281c503d2 0x165c21882150466)) (q (w 0x56a0abc479116e 0x11e4218888505c6 0x177c0fb845a8373 0x9415c820702a6) (w 0x165c23c8431042a 0x6e414e8233116e 0x55c45b85970196 0x24a0abc2210416))))) (q (q (q (q (w 0xbb426a82cb07d2 0x10c40ad82bd05c6 0x165c16d80cb08f2 0x312049c8b70b46) (w 0x8ec47182cd02da 0x138404989eb08ae 0x1ffc15e895d0e06 0x10c44d880130372)) (q (w 0x32c012800308f2 0x168c2aa859705b6 0x24e13888b710ce 0x1ffa0adc31f102d) (w 0x7f43d5416d800a 0x944ba80030ef2 0x24e3b181570126 0x26d20abc1310359))) (q (q (w 0x52419181d5003e 0x1e404b8099017e 0x67c1c78ab5067a 0x12042a781310196) (w 0x17c0ea419f82ae 0xa7c05f8149003e 0x32c03c80970132 0x97438f405f8262)) (q (w 0x1e639487250e3a 0xce4196805f02ad 0x231c240854f059a 0xc7202fc481033e) (w 0x22ca05fc49f08ca 0x17c4ba415788a6 0x7bc0838498833f 0x1e9a0d6c1db124e)))) (q (q (q (w 0x6e63d687a504ba 0x14c0b78109013d 0x201c36880131412 0x4260ed82170106) (w 0x18432483bd05a9 0x4242a180051076 0x41c3c083e1103a 0x201c1fc87e9124e)) (q (w 0x85c04187291026 0x1402987f88213 0x1641f98360838b 0x1c24072809f042e) (w 0xe7411e854315f2 0x1fe20eac72907f2 0x75640981d50296 0xef416a86491075))) (q (q (w 0x85a0f4c54307f2 0x28240b9809f006a 0x35c38486e703d2 0x1ca40ea80cd01a6) (w 0x43440987e908da 0x1e0440e81090006 0x1eca0b9c1c51062 0x42400181730a1a)) (q (w 0x201c049805f033e 0x275450e88b08213 0x289421b417383b6 0x27c01a83611322) (w 0x26d20e2c0e50d36 0x1b74075899f01da 0xc3c1f68309062e 0xe341a5836d015a)))))) (q (q (q (q (q (w 0x97c152865d0712 0xf0c39986b1128a 0x4340e286fd0462 0x1fb42aa849f0a76) (w 0xfdc2a182fd15a2 0x23a20e2c01310d2 0x1f4302864907ee 0x1f7c0e28371000a)) (q (w 0x14c00941c5821a 0x7f43d241d5800a 0x7161f087e3038a 0x5bc00980531345) (w 0x4c049805f033e 0x27c01a80ea83d3 0x2041ce80e303ef 0x81e28687ac81c7))) (q (q (w 0x175c03e80051345 0x7140f48371040e 0x24c02f819f0212 0x186c264821a83d3) (w 0x213446d83c10766 0xd342a1855508a6 0x9a417485e4840f 0x24141e3818f0062)) (q (w 0x197c420884510ba 0x150c1fc865d0cb6 0x16406b83f28063 0x7dc04f86eb06c2) (w 0x150c33483f9010a 0x18f425181a680b3 0x33420b86610062 0x1cb41ce83f900b2)))) (q (q (q (w 0x2241f0807d1056 0x17c0ea8109069a 0x4dc45940318126 0x29c27581a50272) (w 0x299412882410782 0x21244a289050c7a 0x197432f86611082 0x127c29d810d069a)) (q (w 0xe3404280ea80b3 0xd3431282df054a 0x1adc1208206826f 0x29c2758139026e) (w 0xe7424f853b007a 0xd3402c840f075e 0x143c1d88206807b 0x2124532843b0482))) (q (q (w 0x43401e868d1082 0xf841fb849f0a76 0xc412680130112 0x4240e2810d0a76) (w 0xc12018c093033e 0x93c380403d85aa 0xf41d783bf04de 0xd342eb880b0b2e)) (q (w 0x6c421b403d821a 0x27c24f86e106c2 0x2b44042880b03ee 0x257c01e801302a2) (w 0xf629d834d0d56 0x54202cc49f0255 0x1644058afb153e 0x1b8438081b10066))))) (q (q (q (q (w 0x33407680e512be 0x32c29d8031007a 0x67c0e2834d07c2 0xc60f481090126) (w 0xe2201ec0dd036d 0xe74040884505ee 0x241c009865b054a 0x150c1fb814b082e)) (q (w 0x16406b872480b3 0xd34019803d0e0a 0x47432e403d87ee 0xb1c0f2814d0002) (w 0x26f40ec83bd066a 0xfdc29b834d06ca 0x1662aa88010a86 0xe740fb80850c69))) (q (q (w 0x1b9407680590026 0x20844008089007a 0x7a4018880103aa 0x17c04983e1038a) (w 0x17c0cc8109033e 0x85c0b9816e8063 0x5cc075403d8196 0xf6029803c80b3)) (q (w 0x2bf40b7857902fd 0x163c13680b91592 0x262a06ec1db0a8a 0x32c01e80dd02e6) (w 0x5cc1368422807b 0x3641af40dd83b6 0x8641a6872112be 0x6bc13681ef0fbe)))) (q (q (q (w 0x3760ed80dd0f52 0x41c0dc897900f1 0x14d41de8219124e 0x85c01589d50106) (w 0xf406e801303aa 0x76203cc0cb0332 0x14015853507ee 0x256c0fc40eb8026)) (q (w 0xd94002802b077a 0x3ac1f087e30fba 0x22c40358967020e 0x1e40b98a1d0846) (w 0x76c065803d01ba 0x24c01880030332 0xc6084819f00be 0x14cc420884911ed))) (q (q (w 0x20c0d6403d893e 0x1f840b782170026 0x1e62b2880d04e2 0x1e43d580cb00b1) (w 0x1402987f080b3 0x1663ff8059102e 0xf1417083430651 0xbc1ba83670002)) (q (w 0x14643ff81d106ca 0xaac1ef86750c4e 0x434233880f0f8a 0x1f8440687790a76) (w 0x205a000c0590006 0xd82000c00102da 0xd4401d8a3f075e 0x204371809f0362)))))))) (q (q (q (q (q (q (w 0x1de438184e101c6 0xbe2aa839d0fc2 0xabc39184050251 0x192435a867107be) (w 0xbc118803d1476 0x7f424f87ab0a86 0x203c3ff805302b6 0x14ec3bc810d08ce)) (q (w 0x1f8440680590006 0x17c08480010fe2 0x6018819f0126 0x26c400983650f31) (w 0x16843d5847d0ffe 0x136423e854b03ba 0xbe15a80010bfe 0xc635a86710bd5))) (q (q (w 0xee1b283f711c9 0x2018c0310ad9 0x62c121403d8b72 0x166192824280a7) (w 0x1cbc0d582090ad9 0x146442e86b90e62 0x95c2fe84ad0c76 0x150c01d83650682)) (q (w 0xef42aa853307ee 0x4c3d287a90077 0x24c3d687b70702 0x16842c9802f09b2) (w 0x174202fc001007a 0x257c39080910656 0xef42aa81fb04be 0x76c14d81f280f3)))) (q (q (q (w 0x64a048c05f0a4a 0x9b4493809702fa 0xc04c80c90dc2 0x24c26784f10a1a) (w 0x1ddc01783bd007a 0x423e854f0262 0x257c1c987008193 0x32e13681ef047e)) (q (w 0x32c00182270061 0x11f40648215085a 0x16840b08535077a 0xaac0178001007a) (w 0x1e409887770266 0x244017855500be 0xc604988010fbe 0x401883810025))) (q (q (w 0x401e85931016 0x164c23e82048063 0x1c7201ec001007a 0x17c43483bd02ba) (w 0x15540188543005e 0x423e854f007a 0xd9401d875280f3 0x136404983810026)) (q (w 0xf4017803100be 0x2162000c0790002 0x4e002802b0a6a 0xbe1d985570661) (w 0xe12018c3b101f9 0x70201ec49f0556 0x143d4405f8012 0x1a3c1ef40798f4e))))) (q (q (q (q (w 0x14e4420803d0626 0xdd201ec4650556 0xaa048c365077a 0xa049c005134a) (w 0xafc14540c9848e 0xfd402640cb851e 0x1fe03f8002809b 0xa06ec1130005)) (q (w 0x91400140e383e2 0x21e043800281d7 0xa041c0830005 0x45c001408d811a) (w 0x4260ed800281fb 0xa086c1e1024d 0x28d4001411392ce 0x4764c48002822f))) (q (q (w 0xa093c9170005 0x1f1c001412b93de 0x4de45e80028263 0xa09cc93d0005) (w 0x146c00141518526 0x5be476800282db 0xa0b9c6bd0005 0x126c001417d841a)) (q (w 0x67e56580028327 0xa0d2c5ef0005 0x274400141a793e6 0x6de5648002835b) (w 0xa079c1e101e5 0xa64001410f821e 0x5660ac80028373 0xa0e0c3470005)))) (q (q (q (w 0x1840014025804a 0x2e605c800280c3 0xa0b2c1650005 0x6400140b38166) (w 0x48e09180028033 0xa034c0690005 0x11845414003807a 0x297a01ec165034e)) (q (w 0xf440081231452 0xf6403853f0e9a 0x151c34f80030fbd 0x3240d388010246) (w 0x201c01e83c902ee 0x14bc3a681ad0a7e 0x3c40d0807d0fde 0x1cc018403d92ea))) (q (q (w 0x155424f85cf0502 0x1a7442e869f1092 0x412018c6a50c7a 0x5dc10c83c900ea) (w 0x201c2d2806d1236 0x151c34f84ab0062 0x14bc3e0874d1006 0x3c40d0807d0fde)) (q (w 0x118c0a040318a7e 0x1aaa018c03108d2 0xc440089750d06 0x125c07a4031807a) (w 0x724078839b051e 0x202c2d2803112ea 0x200201ec8070342 0x11d4234877707a2)))))) (q (q (q (q (w 0xf6018809d007a 0x25d2039c0f10359 0xc41cd808501ee 0x1aac3ff8271119e) (w 0x216000880880eb 0x14fc10e407580ea 0x54002871e813b 0x761cd801c8193)) (q (w 0x1e9a07ac52d1629 0x1401540f78406 0x4160bb870a8057 0x2bfa00cc019100d) (w 0x48e04f80398072 0x190c16b82d31101 0xac1de801106ca 0x1a644d386d282cb))) (q (q (w 0x3940918ae301ae 0xf44382412387f2 0x34c0c841778de6 0x64601583bd0022) (w 0xe842a0812302ed 0xef40b2806b0322 0x6cc015836507f2 0x11a423a837102ea)) (q (w 0xf4440641238022 0x11d40ba81230ef2 0x207a091c01108d2 0x136401583d10076) (w 0x20bc067818c82cb 0x3a0b2c02b02ca 0x16c2d7802f0b86 0x6c416382ad1302)))) (q (q (w 0x1ba4016823701ae 0x1c2c07281f7013e 0x18e403b806f0122 0x942e38887120a) (w 0x199c32e865f00d6 0xd3440f840f0c86 0xd944178121019e 0xef43ea88270366)) (w 0xdc420683a10056 0x3e1fc81650f06 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,249),(1,126035128889805807785943092),(2,16979255381),(4,119860593524869),(5,10470064156),(7,5030631851259569699551416186118175),(8,66527433515093),(9,1531277205459083284),(10,139102516093015),(11,7674638256168252850309),(12,869287644331950132),(14,1013427025019642004),(17,990910679572848773),(18,1876020),(20,1843241),(21,8322211925),(23,37783211944483109334548540),(24,1013426477343907926),(28,9731907624),(29,37783064388546567166664777),(30,1013416027151532118),(31,9335137989766461898914),(32,139104932864213),(33,106110993170504),(37,136902150586440),(38,12986944724889437282336),(39,4612231011162743382047),(40,47522051017484428944849675546907615249),(41,4132570614954759503916),(43,1693419988264558693),(44,4132570611106133164076),(46,62569032400989367489888392),(47,119860929085644),(48,16912449588),(52,117107183362100),(54,1085491218207752349),(57,1085491218207752244),(58,12952797270),(60,139102449565760),(61,1958087),(62,16913170556),(63,10537312308),(65,10000310324),(66,983126),(67,14295408692),(68,67),(69,227055460081726),(70,117107988668468),(73,12544308435513730375700),(77,1157564208629350464),(78,4612231017761356972126),(81,562997787881807901),(82,940940819941250617650820399181),(83,111225787599515054718165033),(84,139103254290528),(85,136347495440447),(86,14161526950),(89,1139543209828597812),(90,86441664509200697687007261),(92,14295531572),(93,1720443782971269151),(94,188024340881495),(95,37783101282031965672456265),(97,1080991469085769894),(99,132506520772806),(100,139096341798942),(101,77380587593311190034694304),(110,95119098552372),(112,869298643609600052),(113,97867541938228),(117,106115557072948),(121,139094664077365),(122,1693419988264460361),(123,954868682239672361),(124,1130524467044843668),(125,1032479776160504647003449081901),(126,92919806599220),(129,139103522725988),(130,1117016416874364956),(132,1466420),(134,1026913085091250229),(135,761194658420269108),(136,1026926276277772352),(137,12617809972),(138,1026913082138239006),(139,972894631594852404),(140,37783285817035493875367996),(142,97868145918004),(143,1008885487811174433),(144,136355549347945),(145,74960521804302850091196447),(146,1026915284316102788),(147,1139514621251829812),(148,59157582688701210552422921164468854788),(149,972875386785407028),(151,990895282651799685),(152,92918665748532),(155,12617678900),(156,7859114711802325475380),(157,4612122915425703165972),(158,37782141889192951520952351),(159,14093875487145215057967),(160,1013416027151532104),(165,563003285574426656),(166,12987016787981905879113),(167,1139543212245622996),(168,9999908916),(170,41209942242894065477437570340572766281),(171,91302018108951958605567321988261629688841340283355177),(172,8892375604548588609588),(173,138555176222816),(174,4501537032073648807967),(175,9150346227178059522133),(176,1573027),(177,102266259734690),(179,4353868501142682976288),(181,1080932088410931287),(182,527425932573027151494112935988),(183,1008923427472744500),(184,2150158270771006118244577152696351),(185,972865490174124084),(186,123703179010133),(188,9150666049822886010953),(189,9445818439363701522592),(190,15369019444),(191,8117540287060777386132),(192,954868682239836224),(193,5132068672287477158941551637012628),(195,299617156656100326264434589725),(196,869292596161462434),(199,4259926914618310413552711431088751933951082527),(201,309521584181274929547153317940),(202,14093875487146288857167),(203,4612231011163414708253),(204,1376296),(205,954848891298914397),(207,16979828788),(208,16980385985),(210,8412706195643724701748),(213,14093875487145013731375),(214,8892344059557907267636),(219,117110606282804),(220,6567603886377872629812),(221,9445602249538553487505),(222,9335137994714264248482),(224,8560320691075474817076),(231,65804249997893968256935446047940362281),(233,12986944728737324965905),(235,139104865648760),(239,123709353918621),(241,5192923329041194570875023077540002),(246,7121298999746992775313),(250,12986944728737795022865),(263,8117549265122437005452),(264,869289845570257029),(267,1966212),(273,16108003497),(277,114852565098911131977130029),(285,869298643609600157),(296,14020088505353087230043),(297,1117018063188598870),(304,10939957300),(309,4612231001816760303647),(316,3547423),(318,8120877121),(326,1693419988130267223),(330,13134590742770001485897),(331,1693419988264460329),(334,13221773444),(335,13355991172),(337,1859716),(339,131949516365854),(347,436896997912944672),(358,1687751),(364,8597155632980245651604),(370,13758644356),(372,119998505701174801838186500),(373,13892862084),(375,4482939943200919493154118489407621),(376,14698168452),(378,1139543209829220497),(385,562997787881906207),(387,227060291977303),(389,436896997979987999),(390,594278926303732231058777817224),(394,37783211944482009554321440),(407,8412724196295184293984),(410,37783433305411993446514748),(413,132506520756420),(430,4169432582853663203336),(436,8892267498363100954760),(446,309515538334606165947242061853),(447,36574286196927722256850973),(456,188022797295686),(457,37783433390982036237852701),(458,1540295949854367775),(468,139103523471460),(470,1117016416874659904),(472,14020088513050473570349),(483,1720439935150284831),(486,2150173130585465956269840052797468),(487,124825723369269171856097284),(501,111225344837124888237309997),(505,66800936591185455985909792),(511,188024407941207),(528,1720442133703827487),(543,1585329197751197713),(585,4464634540575400058962),(607,8855464099249048592480),(610,12986944724889504325663),(627,1116958684795379741),(696,36876591366748432358686752),(735,3547445),(743,113945760035719670531948623),(746,1720443782971244575),(748,188022327492639),(756,12986944728738600427593),(764,1368104),(769,990912328840544404),(773,12987016787982040137801),(794,15301902436),(798,3481969),(807,7084252354570109820981),(809,14228160596),(812,12885983296),(818,12752142511),(823,42540427899121530436279532401279352864),(824,3449189),(827,1711436584387518493),(834,15033466976),(841,563016480854868028),(853,1081430),(871,9445602257236141539471),(876,4612172460519766794272),(877,1117012568181407864),(903,1720563081526624343),(919,1720443784515035223),(920,1720443783441211454),(993,1013427027099844741),(999,1026937271394050132),(1000,37783285790007848797380640),(1001,1540297599323136085),(1026,1720439935150301243),(1054,4612208489316315996220),(1056,3416421),(1058,3383639),(1060,3416445),(1061,3121505),(1063,79171347292193),(1064,130857454428326),(1066,188022797295667),(1070,3383679),(1073,3121521),(1081,972894628238917765),(1083,277332120402534598015944507438),(1085,1540298700445433943),(1087,36876591425296876916408352),(1091,3416405),(1095,3514721),(1107,1116974629257904180),(1108,9445872508951536042172),(1113,262470492037476332793191841836),(1120,16644079736),(1125,9445602263832338890897),(1128,88521222914112),(1139,1081374),(1141,1153060605781213341),(1149,131956697145449),(1150,972865490979455109),(1151,35062427851553545898213396),(1152,3449175),(1162,562997787680579615),(1164,9445602257235269124253),(1167,309521886338924839761984585760),(1168,1139516821281816738),(1175,12986944728737324982289),(1187,1720563081526566943),(1196,557138307531939158265110757538),(1199,794719),(1209,11207770152),(1210,1843368),(1212,37783211921961261162004511),(1215,1139543209829220512),(1231,13825794191),(1237,8560320698775009263749),(1246,4612122915425703477301),(1249,37783285731459404239716384),(1250,9445818439363231744157),(1251,309520677302483314083717840944),(1252,16712081633),(1254,127558718374054),(1257,9150148076489895723073),(1261,1117018059497611305),(1269,130857454837935),(1280,9150148076489895747649),(1290,106115691282594),(1291,995364245246640188),(1294,12953469103),(1297,563016480854884414),(1303,14130629332913497563162),(1309,1711436585461653564),(1327,1711436585461653596),(1341,1613989),(1348,132506722255023),(1350,1153027620096835759),(1360,12987070831177568526368),(1395,299617157098894243277373513760),(1404,563003283292282909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695758 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x73427880171181 0x8ec374899f1196 0x35c06389cd08ae 0x52c161870b019a) (w 0x9454489bd15f2 0x1d94015843108ee 0xac26c803a802f 0x3e0078017103e)) (q (w 0x1d94036822312e9 0xaa00bc00f102a 0x9400b870b0146 0xf240d2870a802f) (w 0x11940af80bf075e 0xac1b281ad105e 0x207c0788765104e 0xdf40bd8782805b))) (q (q (w 0x1d9403685a50e16 0xee1b2802b01e2 0x20bc232815f12e9 0x5c40f802d0076) (w 0x48c0078815104e 0x166c065400f9012 0xef401887fe802f 0x1d43d4402d86e2)) (q (w 0xee13e80848063 0x17a02dc1ff0f51 0x86409b405f86da 0x21141fb870e80db) (w 0xfdc0cb406f90ba 0x2461a781f480ef 0x2022051c3fd078d 0x21c0bf403d807a)))) (q (q (q (w 0xc0c3fd40bf8172 0x1b82063c39b1012 0x28bc2c640cb81ae 0x118c00c8252819f) (w 0x9440080850a8a 0x212452f80428033 0x151c34f8193005a 0x2004042852d0032)) (q (w 0x1b4349402d804a 0xb43f780870032 0x1c0200cc0850a7e 0x941d783c3034a) (w 0x14fc01687ef02de 0x6600c840d010a 0x14b4390837f0fbd 0x201c04280251002))) (q (q (w 0xb600c880b0166 0x202c016819f0e01 0x18d200cc0750032 0x11d4234819902b2) (w 0x1ba2016c21708c2 0x2874070406d82e6 0x1d6084813704c2 0x229c03084e70275)) (q (w 0x10c40a81d70e16 0x21c03f806b0032 0x23fa021c04b00ea 0x12e01585350336) (w 0xb603a80830059 0x2ce03a8083042d 0xb405984d90085 0x482016c01902ea))))) (q (q (q (q (w 0x1fac23081790382 0x10c3b280728087 0x1d40418087005a 0xfdc169840e8087) (w 0x197402188150096 0xf243f58093110e 0x1fc035802d0e16 0xac29a8075010e)) (q (w 0x44460402d8032 0x1d40418019005a 0x66000807502a2 0x844033833300a9) (w 0xd407681530386 0x10e1fb8084805b 0x66200ec0810039 0x43c473404b828e))) (q (q (w 0x5d439540558dda 0x2302033c7210e3e 0x77c329406b80da 0x239a036c00b053a) (w 0x1ce041800b01a2 0x1d638f81750e41 0xe7c08280d100cd 0xd436640678736)) (q (w 0x21e37688e701b6 0x35400580350d95 0x33404f808701a2 0x1b7a005c06700e6) (w 0x19e37086e902ea 0xbc40ba89c90db5 0x1b4172821705d6 0x9c40b0817d0076)))) (q (q (q (w 0x1cac06a806a8077 0x4ac10b406b819a 0x1b2039c1091392 0x1d2036c6ab02ea) (w 0xd4034806701aa 0x264039806b00da 0x2c41388161019a 0x1f3c02740678016)) (q (w 0x18413e81750e3e 0xe6c058803b033e 0x1fc0668067013e 0x31c395403b8016) (w 0x19c04f839f0076 0x2c0cf807f00c2 0xd943f8400b819a 0x67c0ad839d122a))) (q (q (w 0x34406c8703102a 0x4395403b8016 0x239a01dc0850076 0x47a027c68501b2) (w 0x288c0304067909e 0x2a42028265065e 0x20c06c87ff0262 0x19c0b9803b02fa)) (q (w 0x1a6066800b009e 0xd8c05c8a7b02d9 0x45400884930e3e 0x324296805500c2) (w 0x1c8439280df12be 0x5cc01d80690e46 0x424027817d00ce 0x3d2005c00b019a)))))) (q (q (q (q (q (w 0x2a84015403b8a82 0x15607481ba809f 0x8aa033c5430355 0x4240c440698a66) (w 0x1b62a1813e80d7 0x2aa039c52b0139 0x89c0dc40758002 0x20e135802a80ff)) (q (w 0x21da042c52d01f5 0x1141774087891e 0x2762a181668127 0x66204fc4890331) (w 0x3740cc40ab837e 0x2ce0da81988163 0x662063c1c70331 0x11ec0cc40c98392))) (q (q (w 0x35623f819881a3 0x66206cc1cb0331 0x3f40cc4037806e 0x376096819881b7) (w 0x66206fc11b0331 0x50c0cc40f1828a 0x3f60a4819881f7 0x432082c1350249)) (q (w 0x32407e410d826a 0x4562fc845a821f 0x6432c411b8546 0x3c208fc2010406) (w 0x32407f810101aa 0x4240db40f182c2 0x85c06a811a81ff 0x85c08f80f1053e)))) (q (q (q (w 0x40600088c081e3 0xb3408a40f181e2 0x46e01b87c2822b 0x23ec4e6807b13d5) (w 0xc1a08fc13308c2 0x48e34e81218bf2 0x14c42378125851a 0x30a095c4050402)) (q (w 0x118447d811f0862 0x10140958973024a 0x47e10084d90a62 0x1c8c08dc11b01e1) (w 0x4438f812512be 0x80408f82a70e2e 0x47e26c853103fe 0x2e2018c1ff0061))) (q (q (w 0x37c4d5412b81b6 0x43a096c0d10862 0x118423584bf0bf2 0x21cc0784131901a) (w 0x4c406f804a826b 0x1c8c202812508c2 0x2a440b852b0d0a 0x37e2fc8001102a)) (q (w 0x1c8c041812b0fe1 0x4240fd825f0d0a 0x20e2fc8001102a 0x20c0ff80df0f55) (w 0x3c2041c001102a 0x20e04180df806e 0xa5c40682010049 0x1eac05d8722824b))))) (q (q (q (q (w 0x49434e885d0032 0x150405488170106 0x20c1008001102a 0x3f2041c001102a) (w 0xb2092c5f901aa 0xb6407d402d808e 0x17e406889cc808f 0x4c606488ea81f7)) (q (w 0x3ac07080dd00d5 0x78c0a788a880d7 0x3860de84770966 0x3c2075c1a10f4d) (w 0x2c450a40098012 0x32403582890226 0x2c60b483ea80d7 0x7b2009c1e70025))) (q (q (w 0x643d64113818e 0x1e00380f0826f 0x193a074c0e90619 0x166c098413b844e) (w 0x36606c81248263 0x22ca09fc0e5050d 0x28e1fe80a3032a 0x1e9c3d583bd0f6d)) (q (w 0x2ce0598a8c8287 0x1c48c80ab1429 0xf941eb80088157 0x51600381628013) (w 0x24620a3c0070475 0x1c4904149800e 0x49e00381268297 0x4e20a7c0070539)))) (q (q (q (w 0x1c4ac4139800e 0x566003897e82a7 0xfa0afc0071429 0x1c17a403f800e) (w 0x156003805482c3 0x7200bc007002d 0x1c05f401d800e 0x58e00389c4817f)) (q (w 0x1aa070c00701c1 0x135408a4007800e 0x3442fc80c308b2 0xf040ab406b8862) (w 0x30e2aa83f70766 0x1ad442286710251 0x34422c41158d5e 0x2872068c4310bf2))) (q (q (w 0x51c268813310a2 0x105c090865a8253 0x2024417834d07ee 0x3446041338fd6) (w 0x1cac1e381cf05d2 0x209c3ea854307fe 0x217442287eb105e 0x105c32d86610c7a)) (q (w 0x202415b81330086 0x10e41787eb069a 0x93c1f3812f1181 0x34c06b870b0dd2) (w 0x75c3da80430e56 0x1b3c03240439066 0x1ba419f803901da 0xebc4978417007e))))))) (q (q (q (q (q (q (w 0x324045809d0cb6 0x4c438580d307ee 0x3f2032c7eb0e56 0x25404780ad008e) (w 0xa240a580dd012e 0x26c032825f002e 0x75c40487b50192 0x42c03881ea802f)) (q (w 0x21141e780bd10aa 0x24bc333865b0b7e 0x1cac07286e90e16 0x1f543f5815902c2) (w 0x5c40483f709b2 0x5e3da88330086 0x4b440f81151475 0x11e2a18827001a))) (q (q (w 0xf0c33b884b0c15 0x1fec02388c080cb 0x20241fb8555066a 0x5c41787eb069a) (w 0x211443d856c808f 0x182c32e865b1092 0xc942f4808680e3 0x223c1c883ff00ce)) (q (w 0x1ae4422885d00de 0x1f541e186770d5e 0x20241fb85430fd6 0x23e06481248117) (w 0x21740378067010d 0x247c15b865b0782 0xd3c06b892f005e 0x23a037c55507f2)))) (q (q (q (w 0x1cac03786e90072 0x14dc40487d50fd6 0x5c3da804709b2 0xec443180a6808f) (w 0x196c42e80a2811f 0x1ba44e3843f0996 0x52402a872b0346 0x23c38583c101ca)) (q (w 0x15540328071005e 0x1f542a185a707ee 0x202429b8565104e 0x1fac239834d081a) (w 0x11c00b87b5105e 0x31427a8128805f 0x2304022809306d2 0x3940408163039a))) (q (q (w 0x1bc38587fb0dd2 0x14dc3ea808b107a 0x202439587eb09b2 0x1ba401a88c0808b) (w 0x1fac29b87d500de 0x11426c872b1012 0x5e3da8017005e 0x60a017c5670185)) (q (w 0x314096802101f2 0x67417680e88043 0x1241098145015e 0xe601c80c70226) (w 0x75c04080211181 0x169c055828a8043 0x33405b870b0042 0x196c0a68417075e))))) (q (q (q (q (w 0x864417834d0242 0x20241fb840d0fd6 0xfc25d866e8043 0x2cc066825f02be) (w 0x20cc04d81590512 0xfe3da80c907ee 0x24bc374802d1181 0x1cc439586c7111e)) (q (w 0x1c2c09f825f02be 0x84064803f0462 0x1fac00b82190f6a 0x8640483f70a86) (w 0x97c1ae802f0ae1 0x1cac145803301ae 0x1c2c02a80e50dd2 0x8c410f822f0b4e))) (q (q (w 0x11cc02185650aaa 0x1ed441387d5105e 0x10343f580170432 0x8440483f70a86) (w 0x74c1e7865a805b 0x394374800d0e16 0x20cc0ac81611182 0xfdc3f587b50faa)) (q (w 0x57c143400d89b2 0x33a017c1cd0092 0x35c1fb82b702e2 0x284395802f0dd2) (w 0x1fec04080c1018a 0xebc1de83b30782 0x15543f588270faa 0x14c067403381ca)))) (q (q (q (w 0x35c43f83f7056e 0x314050802f0dd2 0x3c3fd80810182 0x13641fb87eb0e56) (w 0x1c2c01980e50aaa 0x3410f822f0462 0x5c10c8543005a 0x270a01fc8090f6a)) (q (w 0xfdc06b887f00a6 0x11dc08640438aaa 0x15a424e818509f6 0xcf439886c11092) (w 0x18c12f815f006a 0xbc1ac828700ba 0xc6c02186e9039a 0x1cac00787fb0012))) (q (q (w 0x1c2c0728033007e 0x1554118821f045e 0xb426c800d0a6e 0x1ed42a183f70042) (w 0x20243f580170432 0x196c262872a8013 0x20241a683f70242 0x2441781fd0fd6)) (q (w 0xdc06c86e8801b 0x48432d88c10122 0x20243f583f70012 0x2600481fd001a) (w 0x1caa006c80901e6 0x205408d87fb001e 0x9e4028400f8012 0x4f436483cb0352)))))) (q (q (q (q (q (w 0x99405d840512f2 0x89400688330a6e 0x3bc07386e90e16 0x209c3ea8135019a) (w 0x1fac00787b51012 0x2440a872b0736 0x274c3da400d81be 0x1fec0158365001e)) (q (w 0xa440487eb001a 0x260008009102a 0x3638680150e01 0x1ff2007c1a10f51) (w 0x3c405401781d6 0x860ff8008801f 0x1fca007c00f0ffd 0xac3ee402d81f6))) (q (q (w 0x5400b402f8fbe 0x3e054800f02ea 0x5e3ff803d0f51 0x2002019c1410f49) (w 0x2201ac7df08d2 0xdc47e40318062 0x4ec50b403d8d56 0x12c08888d10046)) (q (w 0x19643db8037026a 0x2400a85f90236 0x8e06a80830736 0x20c011811b0f65) (w 0x17e406f810e8047 0x1fe41d6803f81aa 0x5d42a280210046 0x8e00480310106)))) (q (q (q (w 0xc4011811f0011 0xcec02f81528047 0x34407d814f099e 0x20c011839b025a) (w 0x10e011806b0062 0x10cc016807b01a1 0x20c0ba80230086 0x1962011c0090062)) (q (w 0x840048111025a 0x14c4090869d0a8e 0x8c1fb80090a7e 0x23ec2a3402d807e) (w 0xb4090806b0d3a 0xfdc004853f0a62 0x264087402d8046 0x32a018c5f901aa))) (q (q (w 0x201c2d38ae700aa 0x1c04072803d0062 0x1f7c390895f15f2 0x8c20685310a8a) (w 0xb43d480090a7e 0x1aaa018c5650042 0x1ea406a810f006e 0xfe2fc8021005a)) (q (w 0x1b8406280390181 0x35c04083e7049e 0xdfc573800d019a 0x1c844af803f100e) (w 0x103429887df1016 0x1ea4004853f0046 0x360188021005a 0x15b2010c1ff00f1))))) (q (q (q (q (w 0x1abc31d80138026 0x7fc3d381430242 0x8c206853107ee 0x3403e85550012) (w 0x34010800900b6 0xdc32940218012 0x47c3fc80d5021e 0x8400680090bf2)) (q (w 0x221c4248012805b 0x4e1de80090a62 0x155400986490fa5 0x8c1fb800d00fa) (w 0xb40028009005a 0x4e072803c800b 0x201c01a859b01c1 0xdfc069818700fa))) (q (q (w 0x1f7c009870115f2 0x1fbc390895f0742 0x151429f8021000a 0x34011840d0a62) (w 0x1600482010012 0xecc0434009804a 0x294209804d00da 0x212429583f70e5e)) (q (w 0x223c34e885d0d3e 0x38a006c5550d4e 0x140464013800a 0x8e00281088043) (w 0x45a012c005114d 0x1408e402d800a 0xd600281268063 0x2e201cc0050271)))) (q (q (q (w 0x14030403d800a 0x10e0028150807f 0x62001c0050005 0x1406d4019800a) (w 0x2e002800a808b 0x3fa023c005017d 0x140034049800a 0x136002812a800f)) (q (w 0x20ca002c005026d 0x114009405182b6 0x2022010c02100a7 0x400c87a904fa) (w 0x4c022865280ab 0xac00a80230086 0x1340804013807e 0x15401580130ff6))) (q (q (w 0x13602680f08027 0x362a1800d01e9 0x484005865b009d 0x16e00483f70fe6) (w 0x48432d804f0fb9 0x16c1fb800b001a 0x1e92006c089009a 0x1eb4090869d0076)) (q (w 0x3600483f7001a 0x230402280370095 0x3441785f901aa 0x3600080550026) (w 0x4e1c683f30059 0x1cac04b81550615 0x6c3f580130cca 0xd40828027003e)))))))) (q (q (q (q (q (w 0x2c024803d0062 0x543da80250046 0x341fb8543007e 0x4e00480550056) (w 0x6e3da80150f6d 0xac00980f70ff5 0x83a009c055001a 0xebc1c68603012e)) (q (w 0x41418a8027003e 0x2c01e803100fe 0x941c9870b0046 0xfdc101881f0a66) (w 0x241b8855500aa 0x8c3328038803f 0x288c03b825f0dee 0x7c3d687b508d6))) (q (q (w 0x4c02a800d07ee 0x574395401f8012 0x150c10187fb077a 0x602012c55500aa) (w 0x243d687b508d6 0x34009801f004a 0x5ac417400d8002 0x3600c800c8027)) (q (w 0x8401f80150201 0x208200fc0550046 0x86004881f0206 0x21042c68505031d) (w 0x1cac306860f10ba 0x864083807504ee 0xfc024803d002a 0x841fb85430112)))) (q (q (q (w 0x240d789db0016 0x154006801b003e 0x1a741018120802b 0x543d387fb00ae) (w 0xfdc2a1802b0042 0x1e9200ac00d00aa 0x22cc03480b1069a 0x28ec1288805014a)) (q (w 0x223c31e818b091e 0x288c039884910ba 0x1a7435386a50b9e 0x150c02b84630d3e) (w 0x14cc044855507ee 0x80c3d6401f893e 0x462012c009103e 0x1ed4011807500fe))) (q (q (w 0x14cc24f801f06e2 0x1341fb8543004a 0x7e00a800d00aa 0x96004805b0f59) (w 0xfdc2a1812300ad 0x1fec00586d8804f 0x127c013802d8f6a 0x1b62012c3f7004a)) (q (w 0x2c00887d109b6 0x150c40f87ad0fe6 0x92005c00907ee 0xb423181810406) (w 0x5400f800b093e 0x4006805507ee 0x2e02a80830032 0xea2006c0091001))))) (q (q (q (q (w 0x2c41080210082 0x25e439240118012 0x1c14023822d075e 0x14ac002839b003a) (w 0x2c0ba87f30022 0x1a002c009001a 0x27c2a540078b4a 0x144e4881e801b)) (q (w 0x16004800b103a 0x46404827d002d 0x42006c59f0019 0x46005840d0002) (w 0xac00c8a010f69 0x3c01f40158022 0x19c02c400f881a 0x10144a38391078e))) (q (q (w 0x21200bc0110a86 0x142ec80170a2a 0xa402640178022 0x1014091401d8016) (w 0xbc3fd871f0076 0xa400880050056 0x108438f401f8016 0x1f3c2a3869d10ba)) (q (w 0x2c008854302ea 0x2400285330aaa 0x8400a87fa8043 0xa4006801d003e) (w 0x68402840158016 0x3e206800f0036 0x1a7c23480170e2d 0xec34e885d108a)))) (q (q (q (w 0x4400a800b0066 0x11a400b401b800a 0x1a7442e88450d3e 0x1600280110076) (w 0x2c01480070035 0x5c00387b4802f 0x2c0148011001e 0x641d64007802a)) (q (w 0x3400a800b000e 0x1ca2003c00b0052 0x20bc00987e9000a 0x1600080070022) (w 0xa4021805301e1 0x15400581750046 0x2c1cd8046800f 0x2c206805107b6))) (q (q (w 0x154003802b0ff6 0xb1414a83cc801b 0xe442ec8395016a 0x21244808a3b14be) (w 0x1b0436182791082 0x1cac2ea84050d92 0x1fac2fc81fb04be 0x150c005840d06e2)) (q (w 0x1f54413802300aa 0x140068007103e 0x1754395400f8012 0x1b042fc81fb04be) (w 0x3c3fd87eb0006 0x1c40f802300aa 0xa40048005001a 0x10016)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h63 h64 h75 h76 h91 h100 h115 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u91 (R u76 (R u75 Z541 75) 76) 91)
  have u79 := (R u91 (R u76 (R u75 Z544 75) 76) 91)
  have u67 := (R u91 (R u76 (R u75 Z546 75) 76) 91)
  have u107 := (R u91 (R u76 (R u75 Z548 75) 76) 91)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695758 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4125 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u28 Z1409 28),Z2395,Z3586⟩,⟨(R u76 Z498 76),Z1646,(R u115 Z2682 115),Z3820⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1913 37),Z2911,(R Z3951 u107 107)⟩,⟨(R u85 Z1111 85),Z2154,(R Z3207 u122 122),Z4030⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4146,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1510,Z2478,Z3653⟩,⟨Z618,(R u101 (R u65 Z1703 65) 101),Z2765,Z3860⟩,⟨Z929,(R u37 Z1962 37),(R u121 Z2941 121),(R (R Z3971 u79 79) u107 107)⟩,⟨Z1180,(R (R Z2270 u100 100) u107 107),Z3308,Z4065⟩⟩,⟨⟨Z262,Z1533,Z2577,Z3712⟩,⟨Z720,(R Z1762 u100 100),Z2802,Z3882⟩,⟨Z1031,Z2016,(R u57 Z3002 57),Z3992⟩,⟨Z1221,Z2343,Z3341,(R Z4083 u107 107)⟩⟩,⟨⟨Z402,(R u63 Z1557 63),Z2647,Z3761⟩,⟨Z797,(R u37 (R Z1888 u5 5) 37),Z2869,(R Z3908 u107 107)⟩,⟨(R u85 Z1069 85),(R Z2060 u100 100),(R u121 Z3138 121),Z4010⟩,⟨Z1288,Z2371,Z3517,(R Z4105 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4130 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1449 21),(R (R (R Z2433 u79 79) u107 107) u127 127),Z3604⟩,⟨Z502,(R Z1654 u92 92),Z2691,Z3825⟩,⟨Z896,(R u101 Z1933 101),(R u57 Z2919 57),Z3957⟩,⟨(R u21 Z1133 21),(R Z2167 u122 122),(R (R u63 Z3232 63) u64 64),Z4036⟩⟩,⟨⟨⟨Z87,Z4157,Z87,Z87⟩,Z1514,Z2486,Z3661⟩,⟨(R Z643 u5 5),Z1724,Z2769,Z3864⟩,⟨Z934,(R u37 Z1974 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3977 u79 79)⟩,⟨Z1196,(R u101 Z2307 101),(R Z3313 u127 127),(R Z4069 u107 107)⟩⟩,⟨⟨Z287,Z1539,(R Z2589 u122 122),Z3718⟩,⟨(R Z747 u11 11),Z1783,(R u63 Z2814 63),Z3886⟩,⟨(R Z1040 u92 92),Z2023,Z3095,Z3996⟩,⟨Z1226,Z2348,Z3412,Z4087⟩⟩,⟨⟨(R u1 Z414 1),(R u63 Z1573 63),Z2661,Z3773⟩,⟨Z817,(R u101 Z1892 101),(R Z2884 u64 64),Z3915⟩,⟨(R u21 Z1078 21),(R u57 Z2076 57),(R Z3179 u64 64),Z4014⟩,⟨(R u28 Z1302 28),Z2376,Z3524,(R Z4110 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4136,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1482 85),(R Z2457 u44 44),Z3617⟩,⟨(R u76 (R u75 Z593 75) 76),(R Z1658 u92 92),(R u37 (R u21 Z2719 21) 37),Z3829⟩,⟨Z903,(R u101 Z1937 101),(R u57 Z2924 57),(R Z3962 u79 79)⟩,⟨(R u85 Z1157 85),(R (R Z2192 u11 11) u44 44),(R (R u63 Z3236 63) u64 64),(R Z4040 u107 107)⟩⟩,⟨⟨⟨Z157,Z4163,Z157,Z157⟩,Z1519,(R u121 (R u115 Z2516 115) 121),Z3668⟩,⟨Z671,Z1729,Z2778,Z3874⟩,⟨(R u115 (R u91 Z971 91) 115),(R u101 Z1987 101),(R u57 Z2950 57),Z3982⟩,⟨Z1201,Z2330,Z3322,Z4074⟩⟩,⟨⟨Z309,Z1543,(R u115 Z2627 115),Z3724⟩,⟨Z780,Z1821,(R u115 Z2839 115),Z3899⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2030,(R (R Z3103 u92 92) u123 123),Z4000⟩,⟨Z1230,Z2354,Z3447,Z4095⟩⟩,⟨⟨Z476,Z1606,Z2665,Z3778⟩,⟨(R u76 Z822 76),(R u101 Z1898 101),Z2893,Z3942⟩,⟨(R u21 Z1085 21),Z2117,(R Z3184 u64 64),Z4021⟩,⟨(R (R Z1338 u92 92) u122 122),Z2383,Z3563,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4142,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1500,(R (R Z2461 u44 44) u64 64),Z3635⟩,⟨(R u76 (R u75 Z600 75) 76),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2745 85) 101),Z3840⟩,⟨Z924,(R u101 Z1941 101),(R u57 Z2928 57),(R Z3967 u79 79)⟩,⟨(R u85 Z1167 85),Z2261,Z3304,Z4045⟩⟩,⟨⟨(R u76 Z184 76),Z1527,Z2562,Z3694⟩,⟨Z688,Z1757,Z2793,Z3878⟩,⟨(R u28 Z1006 28),(R u101 Z1997 101),(R u57 Z2954 57),Z3988⟩,⟨Z1215,Z2336,Z3331,(R Z4079 u100 100)⟩⟩,⟨⟨Z376,Z1547,(R (R u115 Z2642 115) u123 123),Z3756⟩,⟨Z787,(R Z1839 u44 44),Z2859,Z3904⟩,⟨(R u85 Z1064 85),Z2047,(R u57 Z3112 57),Z4006⟩,⟨(R Z1256 u27 27),Z2366,Z3463,Z4099⟩⟩,⟨⟨(R Z480 u12 12),Z1634,(R u115 Z2675 115),Z3810⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1907 37),Z2907,Z3947⟩,⟨(R u85 Z1106 85),(R Z2140 u44 44),Z3200,Z4025⟩,⟨(R u91 (R u75 Z1384 75) 91),Z2389,Z3569,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4127 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u28 Z1412 28),(R u63 Z2399 63),Z3587⟩,⟨(R u76 Z499 76),Z1647,Z2684,Z3821⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1915 37),(R u57 Z2914 57),Z3952⟩,⟨(R u85 Z1112 85),Z2161,(R Z3209 u122 122),Z4031⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4154,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1511,Z2480,Z3654⟩,⟨Z619,(R u101 (R u65 Z1704 65) 101),Z2766,Z3861⟩,⟨Z930,(R u37 Z1969 37),(R u121 Z2942 121),(R Z3972 u79 79)⟩,⟨Z1182,(R u37 Z2278 37),Z3309,Z4066⟩⟩,⟨⟨(R Z272 u5 5),Z1536,Z2583,Z3713⟩,⟨Z721,Z1765,Z2803,Z3883⟩,⟨(R Z1036 u92 92),Z2017,(R u63 (R u57 Z3011 57) 63),(R Z3993 u100 100)⟩,⟨Z1222,Z2345,Z3375,(R Z4084 u107 107)⟩⟩,⟨⟨Z403,(R u63 Z1562 63),Z2658,Z3762⟩,⟨(R u76 Z814 76),(R u101 Z1889 101),Z2875,Z3909⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2064,(R Z3155 u127 127),Z4011⟩,⟨(R u28 Z1291 28),Z2372,Z3519,(R Z4106 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R Z4131 u107 107),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u85 Z1475 85),(R (R (R Z2434 u79 79) u107 107) u127 127),Z3613⟩,⟨Z504,(R Z1655 u92 92),(R Z2699 u100 100),Z3826⟩,⟨Z897,(R u101 Z1934 101),(R u57 Z2921 57),Z3958⟩,⟨(R u21 Z1144 21),(R Z2168 u122 122),(R (R u63 Z3233 63) u64 64),Z4037⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4158,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1515,Z2487,Z3663⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z1726,Z2770,Z3866⟩,⟨Z936,Z1983,(R u57 Z2947 57),(R Z3978 u79 79)⟩,⟨Z1197,(R u101 Z2310 101),(R Z3314 u127 127),Z4070⟩⟩,⟨⟨Z290,Z1540,(R Z2591 u122 122),Z3719⟩,⟨(R Z749 u11 11),(R Z1788 u51 51),(R u63 Z2815 63),Z3896⟩,⟨(R Z1041 u92 92),Z2025,(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z3997 u107 107)⟩,⟨Z1227,Z2349,Z3417,Z4088⟩⟩,⟨⟨Z459,(R u91 Z1580 91),Z2662,Z3774⟩,⟨Z819,(R u101 Z1894 101),(R Z2885 u64 64),Z3916⟩,⟨(R u21 Z1079 21),(R u57 Z2080 57),(R Z3180 u64 64),Z4017⟩,⟨Z1313,Z2377,Z3525,(R Z4111 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4137,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1487 85),(R (R Z2458 u44 44) u64 64),Z3618⟩,⟨(R u76 (R u75 Z595 75) 76),Z1659,(R u37 (R u21 Z2720 21) 37),Z3830⟩,⟨Z920,(R u101 Z1938 101),(R u57 Z2925 57),(R Z3963 u79 79)⟩,⟨(R u85 Z1158 85),(R (R Z2193 u11 11) u44 44),Z3301,Z4041⟩⟩,⟨⟨⟨Z160,Z4165,Z160,Z160⟩,Z1520,Z2541,Z3670⟩,⟨Z678,Z1732,Z2790,Z3875⟩,⟨(R u115 (R u91 Z980 91) 115),(R u101 Z1988 101),(R u57 Z2951 57),Z3983⟩,⟨Z1202,Z2332,Z3327,Z4075⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),Z1544,(R u115 Z2630 115),Z3733⟩,⟨Z781,Z1824,Z2842,Z3900⟩,⟨(R u85 Z1060 85),Z2031,Z3105,Z4001⟩,⟨Z1231,Z2356,Z3449,Z4096⟩⟩,⟨⟨Z477,Z1609,Z2666,Z3780⟩,⟨Z823,(R u101 Z1901 101),Z2901,Z3943⟩,⟨(R u85 Z1103 85),Z2135,Z3187,(R Z4022 u100 100)⟩,⟨(R Z1339 u122 122),(R u63 Z2385 63),Z3564,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4143,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1501,Z2473,Z3637⟩,⟨(R u76 Z604 76),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2746 85) 101),Z3854⟩,⟨Z925,Z1958,(R u57 Z2929 57),(R Z3968 u79 79)⟩,⟨(R u85 Z1168 85),(R u76 Z2262 76),Z3305,Z4046⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),Z1529,Z2563,Z3707⟩,⟨Z695,Z1758,Z2794,Z3879⟩,⟨(R u28 Z1007 28),(R u101 Z1998 101),(R u57 Z2955 57),Z3989⟩,⟨Z1216,Z2340,Z3333,(R Z4080 u100 100)⟩⟩,⟨⟨Z379,Z1550,(R (R u115 Z2644 115) u123 123),Z3758⟩,⟨Z791,(R Z1842 u44 44),Z2860,Z3905⟩,⟨(R u85 Z1065 85),Z2051,(R u63 (R u57 Z3117 57) 63),Z4007⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2367,Z3467,Z4100⟩⟩,⟨⟨(R Z481 u12 12),Z1635,(R u115 Z2677 115),Z3811⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1908 37),Z2908,Z3948⟩,⟨(R u85 Z1107 85),(R Z2141 u44 44),Z3204,Z4026⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R u63 Z2390 63),Z3570,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4128 u107 107),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u63 Z2401 63),Z3598⟩,⟨(R u76 Z500 76),Z1648,Z2686,Z3823⟩,⟨(R u85 (R u65 Z875 65) 85),Z1931,(R u57 Z2915 57),Z3953⟩,⟨Z1128,(R Z2164 u122 122),(R Z3210 u122 122),Z4032⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4155,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1512,Z2484,Z3656⟩,⟨Z621,Z1712,Z2767,Z3862⟩,⟨Z932,(R u37 Z1970 37),(R u121 Z2943 121),(R Z3973 u79 79)⟩,⟨Z1189,(R u37 Z2284 37),Z3310,(R Z4067 u100 100)⟩⟩,⟨⟨Z284,Z1537,Z2586,Z3715⟩,⟨Z723,Z1770,Z2804,Z3884⟩,⟨(R Z1037 u92 92),Z2019,Z3052,(R Z3994 u100 100)⟩,⟨Z1223,Z2346,Z3392,Z4085⟩⟩,⟨⟨Z404,(R u63 Z1563 63),Z2659,Z3763⟩,⟨(R u76 Z815 76),(R u101 Z1890 101),(R Z2880 u64 64),Z3910⟩,⟨Z1076,(R u57 Z2067 57),Z3158,Z4012⟩,⟨Z1294,Z2373,Z3521,(R Z4108 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4133,Z35,Z35⟩,(R u85 Z1478 85),Z2435,Z3614⟩,⟨Z505,Z1656,(R u37 (R u21 Z2710 21) 37),Z3827⟩,⟨Z898,(R u101 Z1935 101),(R u57 Z2922 57),Z3959⟩,⟨(R u21 Z1145 21),(R Z2169 u122 122),(R (R u63 Z3234 63) u64 64),(R Z4038 u100 100)⟩⟩,⟨⟨⟨Z141,Z4159,Z141,Z141⟩,Z1516,Z2488,Z3665⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z1727,Z2771,Z3868⟩,⟨(R u91 Z967 91),(R u101 Z1985 101),(R u57 Z2948 57),(R Z3979 u79 79)⟩,⟨Z1199,Z2325,(R Z3315 u127 127),Z4071⟩⟩,⟨⟨Z305,Z1541,(R Z2592 u122 122),Z3721⟩,⟨Z777,(R (R (R Z1813 u67 67) u100 100) u107 107),(R Z2829 u51 51),(R Z3897 u79 79)⟩,⟨(R u21 Z1045 21),Z2028,(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z3998 u107 107)⟩,⟨Z1228,Z2351,Z3420,Z4093⟩⟩,⟨⟨Z466,(R u91 Z1584 91),Z2663,Z3775⟩,⟨(R u76 Z820 76),(R u101 Z1895 101),Z2887,(R Z3940 u79 79)⟩,⟨(R u21 Z1080 21),(R u121 Z2096 121),(R Z3181 u64 64),Z4019⟩,⟨(R (R Z1336 u92 92) u122 122),Z2379,Z3560,(R Z4112 u100 100)⟩⟩⟩,⟨⟨⟨⟨Z61,Z4138,Z61,Z61⟩,(R u85 Z1493 85),(R Z2459 u64 64),Z3619⟩,⟨(R u76 (R u75 Z596 75) 76),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z3833⟩,⟨Z922,(R u101 Z1939 101),(R u57 Z2926 57),(R Z3964 u79 79)⟩,⟨(R u85 Z1159 85),(R (R Z2194 u11 11) u44 44),Z3302,Z4042⟩⟩,⟨⟨(R u76 Z178 76),Z1521,Z2547,Z3672⟩,⟨Z681,Z1735,Z2791,Z3876⟩,⟨Z989,(R u101 Z1995 101),(R u57 Z2952 57),Z3984⟩,⟨Z1213,Z2333,Z3328,Z4076⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z1545,(R u115 Z2636 115),Z3742⟩,⟨Z785,Z1825,(R u115 Z2851 115),Z3901⟩,⟨(R u85 Z1061 85),Z2034,(R u63 (R u57 Z3106 57) 63),Z4002⟩,⟨Z1232,Z2361,Z3454,Z4097⟩⟩,⟨⟨Z478,(R u28 Z1612 28),Z2667,Z3782⟩,⟨(R Z827 u79 79),(R u101 (R Z1904 u69 69) 101),Z2902,Z3944⟩,⟨(R u85 Z1104 85),(R Z2138 u44 44),Z3188,Z4023⟩,⟨(R (R Z1340 u92 92) u122 122),Z2387,Z3566,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4144,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1504,Z2476,Z3651⟩,⟨(R u76 Z609 76),(R u101 (R u65 Z1692 65) 101),Z2753,Z3858⟩,⟨Z926,(R u37 Z1960 37),(R u121 Z2939 121),(R (R Z3969 u79 79) u100 100)⟩,⟨(R u85 Z1169 85),(R u76 Z2265 76),Z3306,Z4047⟩⟩,⟨⟨Z247,Z1530,Z2565,Z3708⟩,⟨Z713,(R Z1760 u100 100),Z2796,Z3880⟩,⟨Z1012,(R u101 Z2000 101),(R u57 Z2956 57),Z3990⟩,⟨Z1217,Z2341,Z3335,Z4081⟩⟩,⟨⟨Z400,Z1551,(R (R u115 Z2645 115) u123 123),Z3759⟩,⟨Z792,(R Z1843 u44 44),Z2862,(R Z3906 u100 100)⟩,⟨(R u85 Z1066 85),Z2057,(R u63 (R u57 Z3118 57) 63),Z4008⟩,⟨(R u121 Z1268 121),Z2368,Z3508,(R Z4103 u100 100)⟩⟩,⟨⟨(R u76 Z496 76),Z1636,(R u115 Z2678 115),Z3814⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1910 37),Z2909,(R Z3949 u100 100)⟩,⟨(R u85 Z1108 85),Z2142,(R Z3205 u122 122),Z4028⟩,⟨(R u28 Z1405 28),(R u63 Z2392 63),Z3582,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4129 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u28 (R Z1420 u12 12) 28),(R (R (R Z2431 u79 79) u107 107) u127 127),Z3602⟩,⟨(R u76 Z501 76),(R Z1653 u92 92),Z2688,Z3824⟩,⟨Z883,(R u101 Z1932 101),(R u57 Z2917 57),Z3956⟩,⟨(R u21 Z1131 21),(R Z2166 u122 122),(R u63 Z3225 63),Z4035⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4156,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1513,Z2485,Z3658⟩,⟨Z622,Z1723,Z2768,Z3863⟩,⟨Z933,(R u37 Z1971 37),(R u121 Z2944 121),(R Z3976 u79 79)⟩,⟨Z1195,Z2299,(R Z3311 u127 127),Z4068⟩⟩,⟨⟨Z285,Z1538,(R Z2588 u122 122),Z3716⟩,⟨Z732,Z1774,Z2806,Z3885⟩,⟨(R Z1039 u92 92),Z2022,(R (R Z3073 u44 44) u64 64),Z3995⟩,⟨Z1225,Z2347,Z3399,Z4086⟩⟩,⟨⟨Z405,(R u63 Z1569 63),Z2660,Z3764⟩,⟨(R u76 Z816 76),(R u101 Z1891 101),(R Z2881 u64 64),Z3914⟩,⟨(R u21 Z1077 21),(R u57 Z2070 57),Z3178,Z4013⟩,⟨(R u28 Z1300 28),Z2374,Z3522,(R Z4109 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4135,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1481 85),(R (R Z2456 u44 44) u64 64),Z3615⟩,⟨(R u76 (R u75 Z592 75) 76),(R Z1657 u92 92),(R u37 (R u21 Z2716 21) 37),Z3828⟩,⟨Z901,(R u101 Z1936 101),(R u57 Z2923 57),(R Z3961 u79 79)⟩,⟨(R u85 Z1156 85),(R Z2191 u44 44),(R (R u63 Z3235 63) u64 64),Z4039⟩⟩,⟨⟨⟨Z151,Z4162,Z151,Z151⟩,Z1518,(R Z2511 u51 51),Z3666⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z1728,Z2776,Z3873⟩,⟨(R u115 Z969 115),(R u101 Z1986 101),(R u57 Z2949 57),Z3981⟩,⟨Z1200,Z2329,Z3321,Z4073⟩⟩,⟨⟨Z308,Z1542,(R u115 Z2624 115),Z3722⟩,⟨Z779,Z1819,(R u115 Z2838 115),Z3898⟩,⟨(R u21 Z1053 21),Z2029,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3999⟩,⟨Z1229,Z2353,Z3446,Z4094⟩⟩,⟨⟨Z469,(R (R Z1603 u79 79) u127 127),Z2664,Z3776⟩,⟨(R u76 Z821 76),(R u101 Z1896 101),Z2889,Z3941⟩,⟨(R u21 Z1081 21),(R (R Z2112 u73 73) u107 107),Z3183,Z4020⟩,⟨(R (R Z1337 u92 92) u122 122),Z2382,Z3561,(R Z4114 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4139,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1496,(R (R Z2460 u44 44) u64 64),Z3620⟩,⟨(R u76 (R u75 Z598 75) 76),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z3835⟩,⟨Z923,(R u101 Z1940 101),(R u57 Z2927 57),(R Z3966 u79 79)⟩,⟨(R u85 Z1166 85),(R (R Z2195 u11 11) u44 44),Z3303,Z4044⟩⟩,⟨⟨(R u76 Z181 76),Z1524,Z2551,Z3680⟩,⟨Z687,Z1756,Z2792,Z3877⟩,⟨(R u28 Z1000 28),(R u101 Z1996 101),(R u57 Z2953 57),Z3987⟩,⟨Z1214,Z2335,Z3330,Z4077⟩⟩,⟨⟨Z363,Z1546,(R (R u115 Z2641 115) u123 123),Z3746⟩,⟨Z786,Z1830,(R Z2856 u127 127),Z3903⟩,⟨(R u85 Z1062 85),Z2045,(R u57 Z3111 57),Z4005⟩,⟨Z1235,Z2362,Z3460,Z4098⟩⟩,⟨⟨Z479,(R Z1630 u64 64),(R u115 Z2674 115),Z3783⟩,⟨Z830,(R u37 Z1906 37),Z2906,Z3946⟩,⟨(R u85 Z1105 85),(R Z2139 u44 44),Z3199,(R Z4024 u107 107)⟩,⟨(R u91 (R u75 Z1381 75) 91),(R u63 Z2388 63),Z3568,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4145,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1507,Z2477,Z3652⟩,⟨(R (R u76 Z617 76) u92 92),(R u101 (R u65 Z1698 65) 101),Z2764,Z3859⟩,⟨Z927,(R u37 Z1961 37),(R u121 Z2940 121),(R Z3970 u79 79)⟩,⟨(R u85 Z1170 85),(R u76 Z2268 76),Z3307,Z4048⟩⟩,⟨⟨Z261,Z1532,Z2567,Z3710⟩,⟨Z719,(R Z1761 u100 100),Z2797,Z3881⟩,⟨Z1019,Z2011,(R u63 (R u57 Z3000 57) 63),Z3991⟩,⟨Z1219,Z2342,Z3339,Z4082⟩⟩,⟨⟨Z401,Z1553,(R (R u115 Z2646 115) u123 123),Z3760⟩,⟨Z793,(R Z1844 u44 44),Z2865,Z3907⟩,⟨(R u85 Z1068 85),(R Z2058 u100 100),(R u121 Z3137 121),Z4009⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2369,Z3510,(R (R Z4104 u100 100) u107 107)⟩⟩,⟨⟨(R u76 Z497 76),Z1640,(R u115 Z2680 115),Z3816⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1911 37),Z2910,Z3950⟩,⟨(R u85 Z1109 85),(R Z2143 u44 44),(R Z3206 u122 122),Z4029⟩,⟨(R u28 Z1407 28),(R u63 Z2394 63),Z3583,(R Z4124 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
