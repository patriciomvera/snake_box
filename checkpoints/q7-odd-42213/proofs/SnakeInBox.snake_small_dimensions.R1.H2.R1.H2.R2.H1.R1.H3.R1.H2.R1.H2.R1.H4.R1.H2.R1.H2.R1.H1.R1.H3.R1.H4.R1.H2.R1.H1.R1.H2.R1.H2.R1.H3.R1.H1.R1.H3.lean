import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2695339 : Store4 := (node (node (node (node (node (lf 57349) (lf 12685025453) (lf 53332555767885) (lf 3514795)) (node (lf 113810124972175) (lf 4362510377) (lf 1876069) (lf 113810124972175)) (node (lf 87971199090824) (lf 106115691323553) (lf 9445818463007429755056) (lf 87971199090824)) (node (lf 106113677910161) (lf 14027448519) (lf 3522835) (lf 106113677910161))) (node (node (lf 10000375941) (lf 4228243471) (lf 139103053766813) (lf 3457393)) (node (lf 10335977619) (lf 35738221977645) (lf 7047258153) (lf 10335977619)) (node (lf 1286173) (lf 15369609413) (lf 1024123) (lf 1286173)) (node (lf 55528894308389) (lf 132506252353743) (lf 3375401) (lf 55528894308389))) (node (node (lf 13745036271623) (lf 35737416572945) (lf 6510338079) (lf 3383707)) (node (lf 99516071190675) (lf 106115557138589) (lf 139104396091621) (lf 99516071190675)) (node (lf 122608365609119) (lf 114362498449544) (lf 140754468700348) (lf 122608365609119)) (node (lf 1368103) (lf 102762089264516544363790356) (lf 3408193) (lf 1368103))) (node (node (lf 92919001391241) (lf 132504104607889) (lf 12986944728738600452128) (lf 123155906297886)) (node (lf 7822122132367603810436) (lf 4228243487) (lf 1974385) (lf 7822122132367603810436)) (node (lf 35736342732825) (lf 14027432133) (lf 3162371) (lf 35736342732825)) (node (lf 128104984289447) (lf 6510288981) (lf 3359063) (lf 128104984289447)))) (node (node (node (lf 1106053) (lf 11611185293) (lf 53332555702301) (lf 3424613)) (node (lf 927837191354310790) (lf 171528109326376) (lf 130307766132901) (lf 927837191354310790)) (node (lf 87971199090824) (lf 141300197728417) (lf 1007699) (lf 87971199090824)) (node (lf 123705863938201) (lf 16040714439) (lf 3375385) (lf 123705863938201))) (node (node (lf 1105927) (lf 12819243183) (lf 139103322218701) (lf 3506547)) (node (lf 46731190509587) (lf 68723839311901) (lf 132506789388457) (lf 46731190509587)) (node (lf 85837127663781805736280084) (lf 125908377247941) (lf 1007675) (lf 85837127663781805736280084)) (node (lf 99517413531813) (lf 14027432081) (lf 3326251) (lf 99517413531813))) (node (node (lf 9740061023700435124228) (lf 132503030849705) (lf 778319) (lf 3506559)) (node (lf 117110136283283) (lf 139101174472861) (lf 1080994217999302828) (lf 117110136283283)) (node (lf 8191210140627843104910) (lf 127557309071496) (lf 210014909087806) (lf 8191210140627843104910)) (node (lf 96218610196615) (lf 121510330671253) (lf 3227973) (lf 96218610196615))) (node (node (lf 6198790635083801870468) (lf 1482805) (lf 123710025212065) (lf 116561118134336)) (node (lf 1677910023) (lf 12953575599) (lf 13577312605488510992464) (lf 1677910023)) (node (lf 53330676293661) (lf 15906480325) (lf 3252619) (lf 53330676293661)) (node (lf 1044931881915957412) (lf 6241869907) (lf 3490135) (lf 1044931881915957412)))) (node (node (node (lf 4630585349) (lf 15906218125) (lf 68725718556701) (lf 3408231)) (node (lf 7674566190327676371080) (lf 12819341499) (lf 127558718357668) (lf 7674566190327676371080)) (node (lf 50029859676187) (lf 1153027620231053472) (lf 679987) (lf 50029859676187)) (node (lf 106113677861009) (lf 8781650092566125265038) (lf 3375389) (lf 106113677861009))) (node (node (lf 9597689991) (lf 12819226767) (lf 139103053717661) (lf 3219847)) (node (lf 29138736029701) (lf 68723570745373) (lf 1941613) (lf 29138736029701)) (node (lf 8117414157133615890572) (lf 581639) (lf 14020088513050675216444) (lf 8117414157133615890572)) (node (lf 125905424130181) (lf 16174948497) (lf 3506485) (lf 125905424130181))) (node (node (lf 92919001325703) (lf 97318390276241) (lf 123160269373646) (lf 105562780467216)) (node (lf 99516071190661) (lf 139100905906333) (lf 925807) (lf 99516071190661)) (node (lf 35736342749213) (lf 1794255) (lf 141304224686305) (lf 35736342749213)) (node (lf 1384489) (lf 120960574849172) (lf 3293515) (lf 1384489))) (node (node (lf 112710479126669) (lf 93091568025196665124454420) (lf 141302345474209) (lf 1736788)) (node (lf 1253401) (lf 12819226783) (lf 141303419347153) (lf 1253401)) (node (lf 53330676293649) (lf 8707854109071898083468) (lf 3350935) (lf 53330676293649)) (node (lf 163831125229612) (lf 14832853147) (lf 3490139) (lf 163831125229612)))) (node (node (node (lf 9463472261) (lf 4228259887) (lf 139103322218715) (lf 3285391)) (node (lf 7674638256168252833928) (lf 35738222026805) (lf 1612349146718289958) (lf 7674638256168252833928)) (node (lf 120407194837147) (lf 55531042021381) (lf 8389566517) (lf 120407194837147)) (node (lf 8264866511433774596240) (lf 62128917192721) (lf 3440927) (lf 8264866511433774596240))) (node (node (lf 13355835527) (lf 35737416622121) (lf 6510338139) (lf 3441021)) (node (lf 46732801187861) (lf 103916399665309) (lf 68727060930637) (lf 46732801187861)) (node (lf 86441664234464075638292494) (lf 15637995657) (lf 141304224653501) (lf 86441664234464075638292494)) (node (lf 810742502202318980) (lf 679955) (lf 3244351) (lf 810742502202318980))) (node (node (lf 9731907717) (lf 132503030833297) (lf 1843297) (lf 86871887822876)) (node (lf 117108525670533) (lf 4362592315) (lf 909391) (lf 117108525670533)) (node (lf 35736342749201) (lf 6241755205) (lf 141304157569248) (lf 35736342749201)) (node (lf 7046832169) (lf 1540282755513466902) (lf 3424597) (lf 7046832169))) (node (node (lf 43432789811215) (lf 12617949332) (lf 1153045214564941984) (lf 2064508)) (node (lf 5972893705) (lf 4362592305) (lf 9445818464107210014896) (lf 5972893705)) (node (lf 123705863954589) (lf 5436465167) (lf 3547567) (lf 123705863954589)) (node (lf 12483674284) (lf 68725987057755) (lf 3375457) (lf 12483674284))))) (node (node (node (node (lf 155653) (lf 11879686285) (lf 68725987057749) (lf 3539297)) (node (lf 113810124955783) (lf 4362510361) (lf 107598678076773038304280644) (lf 113810124955783)) (node (lf 10738671764) (lf 141300197744817) (lf 1007733) (lf 10738671764)) (node (lf 123705863954577) (lf 14966989007) (lf 3178773) (lf 123705863954577))) (node (node (lf 11074183301) (lf 7449600047) (lf 123709890928845) (lf 3482023)) (node (lf 1220629) (lf 35738221977629) (lf 7584161833) (lf 1220629)) (node (lf 51131384569883) (lf 15369674949) (lf 8389615707) (lf 51131384569883)) (node (lf 55528088969221) (lf 123709085573265) (lf 3195179) (lf 55528088969221))) (node (node (lf 13745036271621) (lf 62125695639569) (lf 6510338079) (lf 3408255)) (node (lf 117108257235091) (lf 139101174472885) (lf 139104396091565) (lf 117108257235091)) (node (lf 855771900802187406) (lf 1044949476048404616) (lf 139104060407996) (lf 855771900802187406)) (node (lf 3154452519) (lf 102762974726248130400632852) (lf 3522881) (lf 3154452519))) (node (node (lf 10268844169) (lf 8855234388183685070992) (lf 12986944728738332016672) (lf 1294366)) (node (lf 7822230220957683957892) (lf 11732417495893935505438) (lf 62129856946257) (lf 7822230220957683957892)) (node (lf 53328528777241) (lf 14832771277) (lf 3187075) (lf 53328528777241)) (node (lf 97318121808009) (lf 5973385241) (lf 3408215) (lf 97318121808009)))) (node (node (node (lf 1204359) (lf 15906218149) (lf 68725987057693) (lf 3457381)) (node (lf 1187857) (lf 4228358203) (lf 129757943210180) (lf 1187857)) (node (lf 1269787) (lf 869299194305052832) (lf 1007667) (lf 1269787)) (node (lf 106113677893777) (lf 13893165199) (lf 3408153) (lf 106113677893777))) (node (node (lf 1006706695) (lf 16040468655) (lf 139103322218653) (lf 3252619)) (node (lf 46732801122323) (lf 33538661785629) (lf 15638241449) (lf 46732801122323)) (node (lf 85837127663781805736230924) (lf 1026937276964839556) (lf 2072701) (lf 85837127663781805736230924)) (node (lf 125905692598437) (lf 123709085556881) (lf 3227955) (lf 125905692598437))) (node (node (lf 84122371432583) (lf 106114751783057) (lf 778271) (lf 3539327)) (node (lf 86321931657349) (lf 103915996946589) (lf 1135039063399170220) (lf 86321931657349)) (node (lf 999903581619609742) (lf 181425459019852) (lf 210014908956734) (lf 999903581619609742)) (node (lf 11342766215) (lf 14765695172) (lf 3162443) (lf 11342766215))) (node (node (lf 42333143965709) (lf 4094074931) (lf 141302345490641) (lf 1572928)) (node (lf 2080563219) (lf 12953575583) (lf 13577312605488510992432) (lf 2080563219)) (node (lf 35736342700049) (lf 15906611405) (lf 3260675) (lf 35736342700049)) (node (lf 1044928033423917192) (lf 8255135771) (lf 3539287) (lf 1044928033423917192)))) (node (node (node (lf 2483134469) (lf 8707709976289488437388) (lf 105180088500219139439820828) (lf 3424615)) (node (lf 7674638247921714299016) (lf 12685107355) (lf 129757741613220) (lf 7674638247921714299016)) (node (lf 10404369013426501148690) (lf 1153027620096835744) (lf 13651140117477859147826) (lf 10404369013426501148690)) (node (lf 123705863905425) (lf 1712209) (lf 3391773) (lf 123705863905425))) (node (node (lf 11208302727) (lf 16040583343) (lf 139103053652125) (lf 3375485)) (node (lf 46730922074117) (lf 106115557187765) (lf 68727060930661) (lf 46730922074117)) (node (lf 1302559) (lf 13893165191) (lf 14020088513050138345532) (lf 1302559)) (node (lf 99517413499013) (lf 8855446076609906966672) (lf 3522869) (lf 99517413499013))) (node (node (lf 10268778631) (lf 132503030833321) (lf 123160269373598) (lf 123154966773776)) (node (lf 117108257235077) (lf 9298023808194401632412) (lf 7584211023) (lf 117108257235077)) (node (lf 53328528793629) (lf 14631420108) (lf 141304224686273) (lf 53328528793629)) (node (lf 2751782949) (lf 120960574849172) (lf 3342667) (lf 2751782949))) (node (node (lf 918820095555379332) (lf 103915996881045) (lf 141302345375905) (lf 1835104)) (node (lf 18143619768341) (lf 864796144299262110) (lf 141303419347121) (lf 18143619768341)) (node (lf 88521357631641) (lf 1695823) (lf 3416479) (lf 88521357631641)) (node (lf 1433773) (lf 122060556427418) (lf 3178845) (lf 1433773)))) (node (node (node (lf 10000343173) (lf 7449485359) (lf 123709890977949) (lf 3375473)) (node (lf 1543675923) (lf 68723839311931) (lf 1612345847780524070) (lf 1543675923)) (node (lf 120409073885339) (lf 1459212463857246212) (lf 7852564565) (lf 120409073885339)) (node (lf 8265006124671624773776) (lf 15101206735) (lf 3522847) (lf 8265006124671624773776))) (node (node (lf 13356032135) (lf 62126769446959) (lf 6510338139) (lf 3473789)) (node (lf 46732801122309) (lf 139100906021045) (lf 68727060930605) (lf 46732801122309)) (node (lf 86441664369572614550798358) (lf 15637979273) (lf 139104127525053) (lf 86441664369572614550798358)) (node (lf 1026915284316102788) (lf 1744981) (lf 3309887) (lf 1026915284316102788))) (node (node (lf 92919001325701) (lf 106114751733905) (lf 12986944728738600517712) (lf 105563585773596)) (node (lf 117110136348821) (lf 4362592303) (lf 909359) (lf 117110136348821)) (node (lf 53328528793617) (lf 7315497029) (lf 141304157569216) (lf 53328528793617)) (node (lf 89464347790445215167578120) (lf 1540279456575832086) (lf 3473749) (lf 89464347790445215167578120))) (node (node (lf 9961593105863934074886) (lf 12148048020) (lf 1153045214564843680) (lf 9961593105863934074886)) (node (lf 84628054144109948558278664) (lf 11806208975238779502624) (lf 8892402629997261095088) (lf 84628054144109948558278664)) (node (lf 88521357598865) (lf 6375989319) (lf 3383707) (lf 88521357598865)) (node (lf 1417261) (lf 53332555816989) (lf 3408225) (lf 1417261))))) (node (node (node (node (lf 155655) (lf 15906250925) (lf 53332555767837) (lf 3375461)) (node (lf 113811198828687) (lf 3557105689) (lf 107598678076773038304280612) (lf 113811198828687)) (node (lf 10268868744) (lf 106115557105825) (lf 958547) (lf 10268868744)) (node (lf 123708011454623) (lf 16040730831) (lf 3211543) (lf 123708011454623))) (node (node (lf 13221666949) (lf 7449468943) (lf 139103322218709) (lf 3359091)) (node (lf 29138736029715) (lf 68723839311925) (lf 62129454227497) (lf 29138736029715)) (node (lf 85835946946058649289785356) (lf 14295801989) (lf 8389615675) (lf 85835946946058649289785356)) (node (lf 55528894341157) (lf 15101206733) (lf 3244331) (lf 55528894341157))) (node (node (lf 22541666164741) (lf 62126769446929) (lf 778331) (lf 3441023)) (node (lf 99516339626131) (lf 106115557073053) (lf 139104127590605) (lf 99516339626131)) (node (lf 999887088878043278) (lf 127556637982856) (lf 1153060608667254972) (lf 999887088878043278)) (node (lf 1324083581899038726) (lf 102762974708232082422267924) (lf 3547567) (lf 1324083581899038726))) (node (node (lf 11342585993) (lf 3557187603) (lf 12986944727638820388896) (lf 1376296)) (node (lf 1677910035) (lf 12953575611) (lf 62129856716849) (lf 1677910035)) (node (lf 35736342732817) (lf 15906513101) (lf 3195139) (lf 35736342732817)) (node (lf 128104447385737) (lf 6510288921) (lf 3424599) (lf 128104447385737)))) (node (node (node (lf 9798992004) (lf 12684992653) (lf 68725718556749) (lf 3539301)) (node (lf 114910844690577) (lf 4228341811) (lf 129757943210148) (lf 114910844690577)) (node (lf 17044376608787) (lf 1153027620231151792) (lf 811091) (lf 17044376608787)) (node (lf 123705863938193) (lf 16040845519) (lf 3522841) (lf 123705863938193))) (node (node (lf 4764917767) (lf 12819226791) (lf 139103053717709) (lf 3449251)) (node (lf 29139004497941) (lf 68723570810925) (lf 16175145129) (lf 29139004497941)) (node (lf 86322065875085) (lf 1630279) (lf 14020088513050675347548) (lf 86322065875085)) (node (lf 99517145063557) (lf 16175079633) (lf 3391797) (lf 99517145063557))) (node (node (lf 92918464454791) (lf 132504104607919) (lf 123710025195679) (lf 85771570872336)) (node (lf 99516339658901) (lf 139100905971885) (lf 1135037413527748780) (lf 99516339658901)) (node (lf 1318945) (lf 1695949) (lf 210014103650366) (lf 1318945)) (node (lf 11745419399) (lf 14765695124) (lf 3244363) (lf 11745419399))) (node (node (lf 86321394720901) (lf 3557187621) (lf 141302345490593) (lf 123159530176596)) (node (lf 2080563207) (lf 106115691307167) (lf 13577312605488510795824) (lf 2080563207)) (node (lf 53328528744465) (lf 14832738445) (lf 3293443) (lf 53328528744465)) (node (lf 1044931881915957384) (lf 104576584825608357357961242) (lf 3359067) (lf 1044931881915957384)))) (node (node (node (lf 2483200005) (lf 1433647) (lf 105181121517887267174711324) (lf 3457383)) (node (lf 7674638256168252850316) (lf 104466222637210) (lf 7449894983) (lf 7674638256168252850316)) (node (lf 87421711769747) (lf 1613893) (lf 8389566565) (lf 87421711769747)) (node (lf 123708011454617) (lf 62128917192783) (lf 3440925) (lf 123708011454617))) (node (node (lf 13355786375) (lf 8781505959783715618958) (lf 9298167940976811278492) (lf 3391869)) (node (lf 46732801155093) (lf 106115557187741) (lf 62129722662989) (lf 46732801155093)) (node (lf 18144022454295) (lf 13826056326) (lf 114852565098911132447113276) (lf 18144022454295)) (node (lf 125906229502117) (lf 696403) (lf 3326265) (lf 125906229502117))) (node (node (lf 11342520455) (lf 106114751766673) (lf 123160269275294) (lf 1179664)) (node (lf 117110136316053) (lf 9298010295745849426076) (lf 7584211023) (lf 117110136316053)) (node (lf 35736342749209) (lf 5436448837) (lf 141304224555201) (lf 35736342749209)) (node (lf 3288670247) (lf 5973270551) (lf 3375445) (lf 3288670247))) (node (node (lf 918828892453707908) (lf 103366241058964) (lf 1153045214564942032) (lf 1867876)) (node (lf 2214797335) (lf 1581121) (lf 132507057660081) (lf 2214797335)) (node (lf 88521357631633) (lf 5436465223) (lf 3449251) (lf 88521357631633)) (node (lf 1532077) (lf 1810525) (lf 3277149) (lf 1532077)))) (node (node (node (lf 11074084997) (lf 4228243495) (lf 139103053766869) (lf 3408241)) (node (lf 82814444134824463330082835) (lf 33539064504349) (lf 1908841) (lf 82814444134824463330082835)) (node (lf 102815008776339) (lf 1459221259950268420) (lf 7852564533) (lf 102815008776339)) (node (lf 1351717) (lf 16174948559) (lf 3227943) (lf 1351717))) (node (node (lf 891803995215036551) (lf 35737416605737) (lf 6510338127) (lf 3506557)) (node (lf 83417800140907063963435012) (lf 139100906021021) (lf 68726792429645) (lf 83417800140907063963435012)) (node (lf 86441664369572614550765582) (lf 15638077577) (lf 140754468831452) (lf 86441664369572614550765582)) (node (lf 1026919682362613892) (lf 51133264076869) (lf 3350935) (lf 1026919682362613892))) (node (node (lf 10268778629) (lf 132504104607913) (lf 106389051217826615441096736) (lf 116558702215196)) (node (lf 117110136283269) (lf 4362592287) (lf 132507191861423) (lf 117110136283269)) (node (lf 53330676293663) (lf 7315628109) (lf 141304157438144) (lf 53330676293663)) (node (lf 92919941079177) (lf 1540282755513368598) (lf 3490133) (lf 92919941079177))) (node (node (lf 87420906365063) (lf 1564839) (lf 1153045214430625952) (lf 87420906365063)) (node (lf 88520954912905) (lf 106115691421857) (lf 9445818464107209818288) (lf 88520954912905)) (node (lf 106113677910169) (lf 7449731143) (lf 3227913) (lf 106113677910169)) (node (lf 7315267629) (lf 68725718605909) (lf 3473761) (lf 7315267629))))) (node (node (node (node (lf 141838207991812) (lf 12684992677) (lf 68725987057741) (lf 3391845)) (node (lf 927837190414786694) (lf 4362412057) (lf 107598678058756990325784612) (lf 927837190414786694)) (node (lf 10738671752) (lf 141300197728433) (lf 1007715) (lf 10738671752)) (node (lf 106113677893785) (lf 14966972615) (lf 3326231) (lf 106113677893785))) (node (node (lf 13221798021) (lf 11879702695) (lf 123709890928797) (lf 3391859)) (node (lf 46730922074131) (lf 68723839311917) (lf 16175145189) (lf 46730922074131)) (node (lf 85837127537679366701088780) (lf 15369543813) (lf 1007707) (lf 85837127537679366701088780)) (node (lf 55528894275589) (lf 16174948557) (lf 3309867) (lf 55528894275589))) (node (node (lf 22541666230281) (lf 106114751783081) (lf 6376087583) (lf 3473791)) (node (lf 117108525670547) (lf 139101174472877) (lf 139104127590573) (lf 117108525670547)) (node (lf 999903581619609754) (lf 127557309087880) (lf 210014909087838) (lf 999903581619609754)) (node (lf 11745435815) (lf 102762974726246480931749908) (lf 3178821) (lf 11745435815))) (node (node (lf 11342651529) (lf 1378133375302656018) (lf 141302345490653) (lf 1474612)) (node (lf 2080579607) (lf 106115691405471) (lf 62129722499121) (lf 2080579607)) (node (lf 53328528777233) (lf 14832738501) (lf 3227907) (lf 53328528777233)) (node (lf 792726454291169416) (lf 53332287332377) (lf 3473751) (lf 792726454291169416)))) (node (node (node (lf 1089541) (lf 15906349229) (lf 51132995575837) (lf 3359079)) (node (lf 6493974569610265067656) (lf 8254873627) (lf 1062977070777794724) (lf 6493974569610265067656)) (node (lf 32437673631771) (lf 1153027620231151776) (lf 811059) (lf 32437673631771)) (node (lf 123708011454621) (lf 14966972559) (lf 3277083) (lf 123708011454621))) (node (node (lf 4765048839) (lf 11745419407) (lf 121510330736797) (lf 3187075)) (node (lf 46731190542357) (lf 68723570810909) (lf 131957033566376) (lf 46731190542357)) (node (lf 121506572181645) (lf 647239) (lf 14020088513050675347516) (lf 121506572181645)) (node (lf 125906229469349) (lf 15101206673) (lf 3424565) (lf 125906229469349))) (node (node (lf 9731907719) (lf 106114751766697) (lf 123710025097375) (lf 86871082516496)) (node (lf 117108525703317) (lf 139100905971869) (lf 1957999) (lf 117108525703317)) (node (lf 18144022470681) (lf 1794253) (lf 1720442135247568958) (lf 18144022470681)) (node (lf 95668787273862) (lf 14295793812) (lf 3260747) (lf 95668787273862))) (node (node (lf 95118293082253) (lf 4094074901) (lf 123709890896033) (lf 125358553464916)) (node (lf 10256524826167014998022) (lf 12819325087) (lf 13577312605488242360368) (lf 10256524826167014998022)) (node (lf 53330676293657) (lf 15906480269) (lf 3326211) (lf 53330676293657)) (node (lf 1044931881915941000) (lf 14967087323) (lf 3391835) (lf 1044931881915941000)))) (node (node (node (lf 4630814725) (lf 3288719399) (lf 123709890978005) (lf 3506535)) (node (lf 7674638256168252850312) (lf 1548349) (lf 1612349146718289990) (lf 7674638256168252850312)) (node (lf 102815008792731) (lf 55531042086981) (lf 8389566549) (lf 102815008792731)) (node (lf 123708011454609) (lf 62128917192781) (lf 3522845) (lf 123708011454609))) (node (node (lf 11208351879) (lf 1450033) (lf 1826911) (lf 3416479)) (node (lf 46731190509573) (lf 139101174472891) (lf 62129722662957) (lf 46731190509573)) (node (lf 34636831121431) (lf 15638077639) (lf 141304224653533) (lf 34636831121431)) (node (lf 125906229436549) (lf 745555) (lf 3211583) (lf 125906229436549))) (node (node (lf 84122371432581) (lf 132504104607917) (lf 122610177917086) (lf 1245208)) (node (lf 99516339626117) (lf 1564735) (lf 7584210991) (lf 99516339626117)) (node (lf 53328528793625) (lf 6241787981) (lf 141303419248833) (lf 53328528793625)) (node (lf 2751782921) (lf 1540282755513466950) (lf 3391829) (lf 2751782921))) (node (node (lf 1171471) (lf 12617949348) (lf 1013431976714698912) (lf 1966192)) (node (lf 1677910025) (lf 35738356260897) (lf 9445818464107210014928) (lf 1677910025)) (node (lf 106113677910173) (lf 7449747535) (lf 3514795) (lf 106113677910173)) (node (lf 1532079) (lf 53332555817045) (lf 3318163) (lf 1532079)))) (node (node (node (lf 13221568645) (lf 3154436111) (lf 121510733455517) (lf 3441009)) (node (lf 10403094675) (lf 68723570860085) (lf 7584161893) (lf 10403094675)) (node (lf 981886983952629915) (lf 14295867589) (lf 7852433461) (lf 981886983952629915)) (node (lf 55528357437477) (lf 14027448465) (lf 3326247) (lf 55528357437477))) (node (node (lf 1122313) (lf 62126769446957) (lf 794719) (lf 3359103)) (node (lf 86321931657363) (lf 106115557138605) (lf 68726792429613) (lf 86321931657363)) (node (lf 105014166282395) (lf 127557309087940) (lf 140754468831420) (lf 105014166282395)) (node (lf 1026919682631049348) (lf 102762974726248130400632900) (lf 3375425) (lf 1026919682631049348))) (node (node (lf 11342520453) (lf 132503030800529) (lf 12986944728738600517664) (lf 1277980)) (node (lf 6641530511650192507012) (lf 4228341791) (lf 16040706222) (lf 6641530511650192507012)) (node (lf 18143888220177) (lf 7315496973) (lf 141303352131776) (lf 18143888220177)) (node (lf 97318121824393) (lf 1540282755110715414) (lf 3539285) (lf 97318121824393))) (node (node (lf 96217938927759) (lf 1556646) (lf 827491) (lf 96217938927759)) (node (lf 87971199090824) (lf 141300197744829) (lf 9445818464106941382832) (lf 87971199090824)) (node (lf 123705863954585) (lf 7449731087) (lf 3293455) (lf 123705863954585)) (node (lf 11879686309) (lf 51133398294557) (lf 3490145) (lf 11879686309))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ee197843d07ad 0x15e02580570019 0x35c0d982cb04e9 0x35c0d682748367) (w 0x19fe290854a8cfb 0x152a340c3b507b1 0x17400646838a12 0x18dc303468580a6)) (q (w 0xf72344c61d0d0f 0x9e2345c44107ca 0x19042f0468d8582 0x1a4631b86348d1f) (w 0x117c29686938bf6 0x1a5e25e84070d2b 0xf6234cc4d10a91 0x344006469b8a22))) (q (q (w 0x190431f469d8182 0x152c350c6330d3f 0x1a8e290844b0a62 0x1a9606e8325079d) (w 0x13a429686910c39 0x1a2e073868a8c3b 0x1a9e2bd863f0a99 0x19e433585550a79)) (q (w 0x5fc08346a98ce6 0xb9c17681f88d57 0x1ab60be810685db 0x164a357c47f092d) (w 0xf322c9c5fb0c6e 0x1a9c2df46b181aa 0x178432085d48d4f 0x198c0c2866a8d67)))) (q (q (q (w 0x19042fc46b58ce6 0x118c35cc63f0d6f 0xf5c35983c48d77 0x15ec31285128d7b) (w 0x185431185e68c4b 0x1b06322854e8d7f 0x175a361c6130aea 0x1b1e2fd86c58c6e)) (q (w 0x122a364c4c10915 0x1adc2f046cb8956 0x17fa366c3d70d6f 0xa3c08945ff8c02) (w 0x170417d411387d6 0xfae2908546851f 0x1654367c62d0bb1 0xa3a095c12b078e))) (q (q (w 0x14242a3428f8ae6 0x165618f83ca878f 0xf061da83e10781 0x3ba368c6410c65) (w 0x5cc0a145858b0a 0x1b5612781f88da7 0x186a36bc3ad08f9 0x35433846d98c82)) (q (w 0x17dc2e846db8cce 0x17460f8834b0b4e 0x3236ec0c904f1 0xb0c2a046df8192) (w 0x7c42b885a88dc3 0x1b8e0e5827e8b53 0xb3c2a046e585d6 0xd141b083468dcf))))) (q (q (q (q (w 0x161e2b8858686c3 0x16b2374c1ff03f1 0x188c2ed45ad8c6e 0x176e24383c50c16) (w 0x9fa375c2cf04f1 0x127c30e46ed838e 0x187629084b309a2 0xd4a377c6010bb9)) (q (w 0x11b42a046f18736 0x1bce320860e88db 0x152a37ac5270a95 0x169c0f846f78a16) (w 0x1b6636c863e8df3 0xd9c1a946fb8a92 0x11ec23e838707de 0x93c0d481ee87df))) (q (q (w 0x1bfe12e83108dfb 0x1c0626182530a01 0x1c0e256825d03d9 0x1c160c382c90625) (w 0x1b7a383c62d0c71 0x102c29846df81ba 0x1c2e03181008e13 0x1182386c5210a61)) (q (w 0x18c083470f82ce 0x8b4113830a8e23 0x1c5606581088e27 0x41c08180bf0d09) (w 0x1c6619184908e2f 0x179238dc43f07ad 0x1c7e322871d8c5a 0x18ac2b3472187ae)))) (q (q (q (w 0x132a391c0070b4a 0x1c9624584910416 0x132c102820b03dd 0xaec16681f88997) (w 0x15cc31a85308e4f 0x18d634985308ae7 0x7e2394c62b0b99 0x152a15ec2bd05a2)) (q (w 0x110c23182d18d72 0x15c42b7472b85ba 0x15c634786328adf 0x9e2396c6010bd1) (w 0xbdc33f472f818a 0x18cc322845f0a62 0x17942bd85750bf2 0x14841da83d70bc2))) (q (q (w 0x14b217bc4030a2e 0x2e41e1457b8a42 0xc3a398c51f080a 0x1b3422f473385ca) (w 0x1cd6363845e8d9b 0x117a39bc3b50785 0x1adc22f46358c6a 0x16362bc858c8e73)) (q (w 0xc4c18882c505d9 0xe64231473b82ee 0x1cfe36786388e7b 0x177429885090785) (w 0x16c42ba85770c72 0x159c00345778b5e 0x145c2bb45678ad2 0x15d42ec83c28ad3)))))) (q (q (q (q (q (w 0xf0c359871a8aeb 0x89c1864577876a 0x45c0a345af845a 0x15e62bc85b28bb3) (w 0x9da2d9c72303e1 0x16940f845dd836a 0x14b439f83c28b4b 0x1d06284852c8e47)) (q (w 0xd2a3a1c5070905 0xacc0fc45cd8b9a 0xb2c15c81f88e8b 0x1d2628485308e8f) (w 0x17f4310c6230c41 0x1d3608c83f28e97 0x9e23a7c02304f1 0x15840034751840e))) (q (q (w 0xbac18545618ac6 0x1d4e1da871a8ac7 0xbda3aac16308bd 0x60418542f7887e) (w 0x1b3621f86cc8eaf 0x118a3acc06f0129 0x2823adc3dd0d6e 0x1d760638115822a)) (q (w 0x15da299c5210a65 0x1d7e05c851f080a 0x5123b0c4310799 0x54c31a4763813e) (w 0x14b23b2c519055e 0xab429747678966 0x8bc04344bb8976 0x1da60338108810f)))) (q (q (q (w 0x1d123b5c50907ad 0x81c1694745857e 0x151c36c84ea840f 0x1dbe32086048edb) (w 0x1dc622582dd0a95 0x13aa3b9c73f0a61 0x143424b46fb8df6 0x92c3a243db87b6)) (q (w 0x14fa286c311061e 0x9c1e74775840a 0xf0a3bbc6df04f6 0x1de620887738ee6) (w 0x1df628b877b8a42 0x2bc14b82c30cf2 0x9fa3bfc2c10cbe 0x178c1ec478185d6))) (q (q (w 0xf0c2eb86370896 0x197c28b8411015e 0x39c16182c10cf2 0x151a2ebc3e3076a) (w 0x19fc354478389a2 0x19d428d83c307ea 0x9e410581b50146 0x10441e146a984ee)) (q (w 0x175432286a88f0b 0x17842f286410c5a 0xba40fc844b07b2 0x175c13f82d705ca) (w 0x39c22c83b507c6 0x175e33587810cc6 0x1dc32a83af0125 0x3ec09e803f008e))))) (q (q (q (q (w 0x190431685890b32 0x13f203bc5e10bca 0xebc1a04599875a 0xfc02383150caa) (w 0x162430280fb090e 0x1414341863f0c82 0x112c073807707b2 0x1662354c4a108fe)) (q (w 0x133c26886770aae 0x43c08885d08b33 0x4ec0e1835b0f0f 0x166c0ed8487090a) (w 0x19042e285a10c0a 0x14542a7863f0c96 0x11d421286790a42 0x11fc26f8373071a))) (q (q (w 0x1dbc31f43738942 0x14542a78487071b 0xf242a286790a42 0x13f4257833f062a) (w 0x128423f81d106e6 0x186c27543738cea 0x18fc259876f8c82 0x155c2a686790cee)) (q (w 0x1b6427747898aaa 0x151433c867f0f17 0xe4c1d6846f0cee 0x16643c4831306e6) (w 0x19d425086a901f2 0x7fc0da82090896 0xba40fc81fb0416 0x67407382d705ca)))) (q (q (q (w 0x197c0a780a304ee 0xa14333827901b6 0xc8c257834681f3 0x155c23884730796) (w 0xdce0e8830d0616 0xd0421184170de1 0x7fc0dd83230796 0x3e413f437386e6)) (q (w 0x6ea354c7810cc6 0x9fa378c3cf064a 0x19c4354874505d2 0xa14333866b0bae) (w 0x1e3631686448d53 0x1de1f180770d01 0xbce0f981f505e5 0x14bc383c7070c11))) (q (q (w 0x1d3e3a782768f1f 0x1d1417580f90cc5 0x3e61428667045a 0x19142aa867f0cf1) (w 0x17940a6862d0626 0x19c41f1868100ee 0x8240ff80a301f2 0x39c225827704f2)) (q (w 0xb943a2866303f2 0x199c16b822d05d6 0x2bc3bd4077850a 0x119c1e640f98a2e) (w 0x47c20b83cc845b 0x8b40a5446783ee 0x28423381850622 0x9e41608777001a))))))) (q (q (q (q (q (q (w 0x73c36f8227045e 0xdcc13b422d83a2 0x2401981cd0e8a 0xd4a116c1d1045a) (w 0x2441b9c3a30756 0x7e414a812d0236 0xc2c2ab81ff04c6 0x9e4070818f061e)) (q (w 0xdc0e6874504ee 0x46e00580090066 0x119e34086b30785 0x39c22585170822) (w 0x63c35a86790cbe 0x16bc38980a30aaa 0xed4335845904f2 0x73c3bf85e587c6))) (q (q (w 0x19c41da83e30236 0x19ac3338077045a 0x1aa414280f103a2 0xad416281f880ef) (w 0x14bc368860e8237 0x145423f84b30932 0x7d40dd8276845b 0xad60c7831283eb)) (q (w 0xb1624d81d30909 0x136626c84db0ba1 0xf3a354c10f0251 0x1b4636f86b38646) (w 0xb0433c877d0cbd 0x73c2f282970586 0x175c1da83e30076 0x1484360477783a2)))) (q (q (q (w 0x14fc30986790c5a 0x11fc2508789092e 0x82c0ff86750b32 0x7e43a28277036a) (w 0xb5c17282e90896 0x1b063c0827f0cc6 0x9e42f286df0ce1 0x1b7c3bb86708bcb)) (q (w 0x1b44378477b8146 0x2bc3bb46d184f6 0x197c3bd86d10ce2 0x73c0f985e50582) (w 0xcb40e886c10076 0x1de142866700ee 0x184c275862d0c3d 0x1de03b866a8bcb))) (q (q (w 0x179625985e50931 0x8b629084d10459 0x179623f84d10bc9 0x187e242868909d5) (w 0x46a360c4d1092d 0x1bc6188831305d2 0x9340fc811b0e65 0x125a399c6f104ae)) (q (w 0xe9423e47778a0e 0x1cfc29a477b8852 0x182631686088a6b 0x145425981d30c3d) (w 0x1796268847f0bca 0x185230fc78d0c25 0x104435146158c46 0x12cc297477f855e))))) (q (q (q (q (w 0x182e311860a8f13 0x188e083801b0205 0x9ec13c8291040d 0x40c0608056840f) (w 0xc4202bc193020e 0xafc3a282ed044e 0xc4c12a82ec8f1b 0x1fc11a4791861e)) (q (w 0x1d143c682ed0496 0x7e211ac791057e 0xc4c17282e904ae 0xc8c0dd478d861e) (w 0x109421580e08f27 0x2400585550a82 0x1e5e17281f88f2b 0x195a3ccc1170529))) (q (q (w 0x654081407780ee 0x1e76260853e8f37 0x41a374c2290dd1 0x1e86060879f8d0a) (w 0x3541e747a38206 0x1e9e1b780748f4b 0x1e822b7c56f000d 0x1e860ca8103032a)) (q (w 0x198a3d4c0570ca9 0x1f404b47ab8d46 0x190431f87708f5b 0x148416e82fb0b7e) (w 0x1ebe331866b0b7f 0x197c154817f029a 0x1ec63d0866b0312 0x14c2351c2dd0d45)))) (q (q (q (w 0x16fc33147b38822 0x9ea3dac66b0552 0x1ec43d147b7836e 0xd401883908f63) (w 0xd4c05084dd001a 0x10642378469023e 0xc6260853d0852 0xe4626886a705f5)) (q (w 0x9ec00e80310375 0x7e40c4817f020a 0x181430b82c48063 0x17842f486410c02) (w 0x181a162c47f0942 0x128416e8485051e 0x1aa2147c51b08fe 0x169c24181f1077a))) (q (q (w 0x19042fb85910c0a 0x126c003860f0ada 0xa3c0e981a3033e 0xb141ef83d701d6) (w 0x112c1d684fd0962 0x128419683b50052 0x19dc33a851b08fe 0x67e16e844b0722)) (q (w 0x130429e846f09f9 0x8cc118803d033e 0x1b6c0e6827f0452 0xc405180fd0d3a) (w 0xb7422583910cee 0xb3415d81f9042a 0x19ac13481d1052e 0x5343d886790f42)))))) (q (q (q (q (q (w 0x62432f817f0cc6 0x67e261853e8063 0x9dc0cf879d0375 0x13ac36c854c83a7) (w 0x12c425184d10896 0xb740e986770a7e 0x344331866b03a2 0x1e840bf803104f2)) (q (w 0xc63d187b10cf2 0x19ac01882410f51 0x11fc24c40318f42 0x8c63a8827a83a7) (w 0xa3e22582dd0721 0xb160e082d704fd 0xa3c33c85510ced 0x53413c82970f5e))) (q (q (w 0xef6081817f0cc6 0x150c31f84b10edd 0x134425182970a9a 0x112c2a88677051e) (w 0x1ed433c43df85ba 0x5fc238866307be 0xef4066865f02ca 0x19ac02b86550482)) (q (w 0x9041de80c10f3e 0x1e8433580570caa 0x145c35140318062 0x170a02bc2a90822) (w 0x8bc0a542418b8a 0x9fa1dec2f104fe 0x1c7c1ec43df844e 0x11be290844b0ee2)))) (q (q (q (w 0x164613d8793079d 0x16662cc86c303a5 0x155c32a82430ced 0x8dc185830d032e) (w 0xf8c1da877c8b4f 0x1b7c36845c3815e 0x9fc0e685c30ce2 0x1d1433c865f05d2)) (q (w 0xa5c16182c1057e 0x16622f0c65703a2 0x1b7c3ca86790a42 0x175c22586750ce2) (w 0x9e413b820b036a 0xba433181f904fa 0x169c16b82eb05ca 0x19ac32b82370bc2))) (q (q (w 0xc403b81d503b2 0xa1c018865680ef 0x18b4309403180ee 0xba41ef831080ef) (w 0x766061868483ab 0x7e21efc0330019 0xf7a2ccc2c7056e 0x1e121efc1070c46)) (q (w 0xb522d3c51f0172 0x197a16ac1f303ee 0xbac3d545d78e2e 0x76433845e185ae) (w 0x119e1da846683b3 0x175e2eb85190efd 0x10440e785e104fd 0x197c07186790016))))) (q (q (q (q (w 0x75414b811b0b32 0x1786333851f0776 0x19d4246833b0925 0x81429f86790bca) (w 0x19dc0fc86e90946 0xc3c3c6823705ca 0x17840ec433b8626 0x188c0e881d50676)) (q (w 0x19ac0ca81070206 0xcee01886670502 0xcc05f82d5039d 0x40c17f827f07be) (w 0xcc0e742d5820e 0x175c0ec42ff8e26 0x9fc16b82eb0cc6 0x155433c82d505fe))) (q (q (w 0x74408181070676 0x199c140866b032a 0x2e43be41d98062 0xbfe2e2859a85ab) (w 0x199c19dc2850cad 0xc601881d907bf 0x17220ecc5210ee1 0x123618e834b0e52)) (q (w 0x19fa2cdc2c304f1 0xdc04345d78896 0x21e066868c806f 0x1e122f0c3e10ea5) (w 0xb343ba45e58a2e 0x15de1f085768bd3 0x1e4217bc3e105ed 0x127c11646078302)))) (q (q (q (w 0x183e28a8696845b 0x1c8a309c40b0ec9 0x60411a46238a2e 0x15b62b68006846b) (w 0x1a2b2c565000d 0x160404e40078ad6 0x7c62d181f0813b 0xd2a133c5ab04cd)) (q (w 0x173c1a5456b8b96 0xd2e2e9834a8b03 0xfb22d1c5ed07d9 0x17c41f645ab8bde) (w 0x172e313851287db 0x168a289c6290a25 0x18dc2d545a38c82 0x172e31b85ca8b57))) (q (q (w 0x165a1f6c60107d9 0x171404e45978b8a 0x15ae317856a813b 0x7c22b2c6310ac9) (w 0x18ac2be41f18c62 0x1676315859c8afb 0x99a2e2c62b0b91 0x186400342678c56)) (q (w 0x160630c8580800f 0x15b22bfc5f70afd 0x16f42cf456d8bee 0x16d62de85b48b3f) (w 0x1caa2dec3e10ebd 0x10941e645c982ba 0x129c19183488b9f 0x740dd45d3875a)))))))) (q (q (q (q (q (q (q (w 0x1e222f6c27b0462 0x83c2a045ef8a2a 0x6bc13d45f18992 0xeb425683468bef) (w 0x7f41ad85d08c03 0x9ea0fec485090e 0x17c429e435b835a 0x92c12a87968be3)) (q (w 0xc4230cc313061e 0x1664125862785d2 0x8c13b46298c32 0x8a40fc81f583ea) (w 0x166c189830f0bd2 0x18b62e3831a8c57 0x9dc1b5820b0991 0x18aa317c53f0a82))) (q (q (w 0x7d413c462b8586 0x95412581f883eb 0x18de16b830a8c63 0xd2a31fc43b0de9) (w 0x13a2320c395072e 0x1ae422f4697896a 0xfdc21d863f0d3b 0x1a9e25286748c7f)) (q (w 0xfdc21dc43b08bd 0x1a7c34183c28d53 0x117c2fd85f90d8a 0x10ee1fd843a8d07) (w 0x196a361c1ff0375 0x74a328c65102ea 0xccc1a0465b89a2 0x165621685948da3)))) (q (q (q (w 0x1b603680590131 0xb8a36cc04f0f59 0x11fc36046df8a52 0x1f4037808e8d83) (w 0x1bd616f854a811f 0x120a38bc69f0b11 0x14842f747238966 0x1cae2ac83128e53)) (q (w 0x1b603686d90019 0x15ee28a84b30af5 0x1b6610c821b0a99 0x99e14682670b49) (w 0x85e10d821703a5 0x120a146c2c304ed 0x9c006475186ba 0x8e411e86f88ea7))) (q (q (w 0x8f6174830c8473 0x1b23afc2eb0619 0xa5c386406d82ea 0x32411885908ecb) (w 0x14a42a545918d4a 0x15323b7c5d105b2 0x36c13c47758c3e 0x120a3c2c2c10eff)) (q (w 0x12f41aa852d0e0e 0xe9c1a943558a2a 0x1a7433f44bd873a 0x7e4393819e8d3b) (w 0x1c1e2908634833f 0x18942ea47898886 0x143411987448c4b 0x8d60c08607046a))))) (q (q (q (q (w 0x1a0a303c40308bd 0x9340fc47918806 0x1d2c230479384ae 0xd8419583448f2b) (w 0xd1c00f833e8f43 0x1ea606483ce8f47 0x117c3d5c6c70785 0x1ebe14b86348f5b)) (q (w 0x1ae622f86b90a8d 0x1ec606d874704f1 0xdde1bb8375092d 0x1ed604b80190129) (w 0x1ee61f284410c69 0x1a523ddc0cd0dd5 0x1d23dec1630816 0x6604a80970032))) (q (q (w 0x1efe227839b08f5 0x1db626885210ed9 0x841b6812f00e9 0x8604880970406) (w 0x1bea097c3870669 0x4221b6c4b30a42 0x119a37dc05d01a2 0x11a423647c18896)) (q (w 0x11b62a8853c88d3 0x189a3e1c4c10a79 0x1e3415b85990f26 0x1f16175830e8f1b) (w 0x11823e3c053020d 0x1adc1ec47c98d26 0xc941e947cb88be 0x1f3e05182708f9b)))) (q (q (q (w 0x184e22185210c25 0x190a3e8c1cd04fd 0xabc33f85210ae6 0x142431a47d38816) (w 0x1b1428f85a7055e 0x1f56201845f0bf6 0x1c423c6c5530f19 0x5ec08347d78322)) (q (w 0x15323ecc04b02f7 0xb7422187db89a2 0x1f7e06a82788fbb 0x1f8631a85090f95) (w 0xc723f1c3930685 0x6ea18ec5610b8e 0xe2c04445c78462 0x1f9636287308113))) (q (q (w 0xdf426b85290ba1 0x1a7c1eb854d0a96 0xe4c04b47e78d1e 0x1a3c1ec47e980fe) (w 0x181e1f386068fd7 0x1f2c28285090f71 0x17e428487ea8f73 0x13f22e4c4630b92)) (q (w 0x117a3f5c4b10726 0x1afc24b42d185a2 0x1c8a35fc3dd092f 0xf2a391c47f0a2a) (w 0x1bcc1ed47ed8646 0x39c3e043db8d1e 0x1fbe11381ce8f83 0x18a23f8c3ad0a01)))))) (q (q (q (q (q (w 0xb2c2ee4629832e 0x1fd606b87b68fe7 0x1fde23f849f0909 0x10e43fcc3b70f95) (w 0x941e643f987f2 0x16c38a47fb8796 0x10140b4845e8e2b 0x1cf23fec3e1087e)) (q (w 0xeb423a47ff82b6 0x36606c87cc9003 0xc423e6c0670209 0x1a24274480385ae) (w 0x5b439e44838906 0x1d8606787608d13 0xf4a402c2ed0615 0x19c1a343d38646))) (q (q (w 0x20260bf8456900f 0x1532360c49f0d81 0x19c2f6480b8d76 0x14041c284f88bdb) (w 0x203e220845e901b 0x1aca408c3ad0691 0x19c35548138186 0x205e06a827a902b)) (q (w 0x7e00f80250209 0x65440cc067020d 0x17b62f681049037 0xd0240ec11d0529) (w 0xda4195481f80b2 0x9da1b4c33f0f46 0xcbc2f047a3835e 0x1b5612386d49043)))) (q (q (q (w 0xd241c480350669 0xf241954823867e 0x54c39a43c9804a 0x1a52412c4050e62) (w 0x1a5628b84030a42 0x100c413c5210d71 0x5c40ae864e9053 0x20b606480a09057)) (q (w 0xe6e1cd83a506a5 0xe9629082af0e11 0x1c2620582a90c69 0x79a417c0d10f6d) (w 0x3441ad48318402 0x7960f2810486b7 0xc3a1e3c3c707b1 0x27c14a483382fa))) (q (q (w 0x1dd63ba8498906b 0x20de290843f0a8d 0x201239bc4030e6d 0xacc3d1480582fa) (w 0x203e0ab880e8567 0x132241cc0cf0205 0x116a1b7c36f0422 0x10ac2a044c9887e)) (q (w 0x20f61ab84149077 0x13e4280838509bd 0x137e0ca8106870b 0xf2241fc61f0f05) (w 0x14641d2436786ce 0xd561ab8354874b 0x17221e4c5550c51 0xd4422a45c9887e))))) (q (q (q (q (w 0x14643e9445388a6 0xd1401287a088ab 0x19940328654804b 0x199402a800c8c53) (w 0x1f4e0d4828c8f43 0x21061fb84010695 0x11fc0d0851d090d 0x211621886e69087)) (q (w 0xdbe2a2836f0261 0x211e26182590a01 0x1792424c3af08f9 0x142c28885310e7e) (w 0x3941ec473f8a2e 0x1440e581ea9097 0x2c00480e2909b 0x15842c180bc81c7))) (q (q (w 0x3542e38816817b 0x160e0ca81088ac3 0x171e18281e30211 0x3542e3806703d9) (w 0x205c0ee81048b8f 0x7942e341dd81aa 0x35440b81dd0fbe 0x193c0b3865883bb)) (q (w 0x54c0ad864c83cb 0x1aec3c141e583ca 0x1aee3c5854c8b8f 0x151a3c5c325103d) (w 0x51240fc527088a 0x112c1e341458306 0x111c1ec484f81ce 0x2064332444781ce)))) (q (q (q (w 0x118c1ab845e90a3 0x21561c9850090a7 0x13042618027037d 0x12b427d81ef0692) (w 0x16a44208460804f 0x86c11f84e509aa 0x139605f800c8437 0xec40e580230336)) (q (w 0x12b401381ed03de 0x414083821b0cee 0x133c22c82f500ce 0x30c006421b846e) (w 0x72c20e83cd0ff6 0x12b401381ed097a 0x7b2013c67700ce 0x1fee02885a98396))) (q (q (w 0x86c33887dd004d 0x57409986570cf2 0x152c294867f099e 0x110c16e854d046e) (w 0x86e17981be804f 0x17fc2e0802705f5 0xb740ae85b10b5a 0x1f742568676804f)) (q (w 0x322d8c2810cca 0x66c2e0c0bf0196 0x19c3eec105020e 0x195c42684590266) (w 0x7ba045c08b033a 0x19dc32a806104be 0x195c2d884d10116 0x19940138271033a))))))) (q (q (q (q (q (q (w 0x9a417a82830502 0x152c281854d0dee 0x17d2013c2dd0886 0x97e41e808b8b02) (w 0x195c08280670cad 0xa0c01380a30b03 0x16c61408664804f 0x3b41ec4027804e)) (q (w 0x19c406787cc8beb 0xe94386865f0806 0x1f3237bc6570a32 0xf843a986710186) (w 0x20f603383810692 0x20f41a3839f0fb9 0xfca3eec06708b2 0xfd40828453013e))) (q (q (w 0xe4c3a9835308c2 0x11641a3834506c2 0x19c0f787dd066a 0x8dc32b87fb05ea) (w 0x1f76403865686c3 0x144428287cf0209 0x6743ee832d0e36 0xe4c32b806703de)) (q (w 0x110c099836108c6 0x17fc322871d0af2 0x16c417d82370c92 0x9c32582410506) (w 0x1fda099c15d05ba 0x1a1c256867709ce 0x12ac33a851d0c86 0x19dc0e0865a86c3)))) (q (q (q (w 0x127403384ad03ce 0x19d41b0819d09cf 0x8dc32280770956 0x1214258853c86c3) (w 0x1474273847f033a 0x12ac25686750abe 0x118437b83f50cf2 0x195c099849d06c2)) (q (w 0xbec11b82830b62 0x1a1c34880770bfe 0x190c32286490482 0xb7417a80270c96) (w 0x9e0ae844308b2 0x4ce10581ff09f5 0x11fc268849f0ee9 0x16942ce81c486c3))) (q (q (w 0x10fc1f0868289cf 0x10e41fb87ac8a0b 0x196e21f854c8b4b 0x1bde0068051020d) (w 0xad23bac56f0695 0x130428042b58236 0x7b400e81e88f9f 0x201e1ef86648fbb)) (q (w 0x104a41ec3e30d01 0x1612209c56b0be6 0x26c05e45658aca 0x112c07383d8817b) (w 0x17ce29086988b0b 0x40a1b6c4d106d9 0x1a942b046998186 0x160e06985828ac3))))) (q (q (q (q (w 0x1742352c0310cc9 0x127c1b648578446 0x104439f862486db 0x14b2312c2a90bca) (w 0x73a291c52307fa 0x117a0efc03303be 0x174239fc40307c2 0x1e0a25ac4b7096a)) (q (w 0xfc0f647218e42 0x68c18c848690b3 0x394074856e8347 0x149414f852e90b7) (w 0x217629087828a4b 0xc423aac40b0ea9 0x141c24c485f85d6 0x1262430c4d10f06))) (q (q (w 0x412431c21d0446 0x61c41c486581a6 0x1544167883a9073 0xc5c3a883be9077) (w 0xe2c03e83348ea3 0x14ba1c5c343012e 0xc5c1df452f897e 0x21a6029800c90cf)) (q (w 0x21ae26084a70a01 0x70e19781c30ba1 0x12342c3800301dd 0x3be1fb83591082) (w 0x161e43082c50fb5 0x1bd2436c56f1081 0x149c1a546f58a52 0x21be2a6854b06fa)))) (q (q (q (w 0x123a249c4c70925 0x13da438c4c1094e 0x5fc08148738712 0x21de04d856490eb) (w 0x193205ec0ed0179 0x1946328818102ee 0x27243cc25d10bd 0x12b4408409d821a)) (q (w 0xd9c23a487b80ce 0x21f625683ad1022 0xbb443fc6d50615 0x220e15b86d49103) (w 0x201640281ab03dd 0xc4c18782e50da9 0x166436a8626910b 0x1212313c885056e))) (q (q (w 0x6243b4488788fe 0x222e03386009113 0x1fc2446c47f090d 0x94c0fc488f895a) (w 0xbbc0fc42538492 0xb24442489185e2 0x220c42f4893831e 0x21fe08b887e9107)) (q (w 0x21f6033887d0f99 0x9da43bc0bb10ed 0x12b427f48958352 0x99404e4897875a) (w 0x9962cc830c813b 0x214c42d83750695 0x3cc05984630d52 0x45c44040b3887e)))))) (q (q (q (q (q (w 0xa540e381f886eb 0x225a354c2ed0f02 0x220612e84ad1046 0x71c44cc2f104fd) (w 0x1bb244ec7271137 0x2286393889f9122 0x15540c288831109 0x71c3a282789147)) (q (w 0xa540fc48a584fe 0x71c1248858914f 0x1554449485981f6 0x12ac36a81ee9127) (w 0xbb2159c1af0566 0x20ce4198313049e 0x22823cbc2e90f2d 0x2252450c2790462))) (q (q (w 0xef444ac8910e8e 0x135e26b85489153 0x79a455c89104fd 0x21ba456c7270452) (w 0x11fc3a8486f8ade 0x1cca457c6870d8a 0x17640fc47338aae 0x155c37f45d99122)) (q (w 0x46c43f46ff85d6 0x22c60ca862690ff 0x1f763ee81bf03d1 0x1fec177c2ef0dd1) (w 0xc32374c6e3109a 0x1732459c25d0aa6 0x222245ac1c50b3a 0x91c08d48b7819a)))) (q (q (q (w 0x61c45cc8850de2 0x104415785349177 0x2bc32b45358b4e 0xc541a145a78cbe) (w 0x22fe3a584ee917b 0xc6400a86871119 0x1dc407380bd0c86 0x17dc33a83b508de)) (q (w 0x1bac33c85210242 0x227c3a340158146 0x2f633182790462 0x169a00ac0a3002a) (w 0x28c00a81218f9a 0x1a0405983d6802b 0x2ce1da872d0bfe 0x229200ac0150ccd))) (q (q (w 0x28c335866305d6 0x6543b4488d8896 0x5343d78278913f 0x104444f86730ed2) (w 0x1484346865f0b4e 0x28c335859b0cf2 0x61c3b4468d911a 0x5434686668f5f)) (q (w 0x141416e8662802b 0x1da4201814d02e6 0x1bac33c88890ce6 0x11be073846e8d1b) (w 0x19e43468657017a 0x2f600a83b50dd6 0x198c0bc88a90dc5 0x22520bcc4370896))))) (q (q (q (q (w 0x161c33b468d85e2 0x1cb441d86150c92 0x11bc41e86790bce 0x9fc346866301ce) (w 0x5e60e583b502f2 0x19d40ce8687110d 0x1e8c13b84b10bc6 0x39c1678543107a)) (q (w 0x1414331867907ea 0x9fc16b868d0f22 0x5e4339843f02de 0x35c32b800d0396) (w 0x5405e80cd018a 0x1ff420287aa817b 0x14843124179876a 0x189445086788c4b))) (q (q (w 0x18962fb867508fe 0x15341bf850703f9 0xbec09e87710dea 0x90417f86870c92) (w 0x1cb414b819d042a 0x1c9c1ff85eb0bc6 0x119c41e827904f6 0xb7402b80e70cf2)) (q (w 0x58431286630896 0x17dc33a87cd0cae 0x9da0fec65f076a 0x22b2312c1a91062) (w 0xe343ed468d84e6 0x12c42a88677090a 0xe3623f85430a82 0xc5443d84710c5d)))) (q (q (q (w 0x11fc2ed8819071a 0x1e8c13b8675033a 0x112c02b86790d1a 0xb5c31288910cc6) (w 0x3402886e30396 0x19cc1da80d10182 0xaa43bc462582f2 0x1ac09547718a42)) (q (w 0x229a035c40f062e 0x6a404f88910dda 0x22743a7827701c2 0x1dc433c86250776) (w 0x1dd2095c3b50cbe 0x44086837f0056 0x4ec09e83c50a9a 0xbfc362864901f6))) (q (q (w 0x17ac2f1872d0b1a 0x119c41e840f07fe 0x198c22582dd01ce 0x189432b81610256) (w 0xed405e865f03fa 0x1c9c103402b802a 0x6a43cb40bd84f2 0x340e5827f04ee)) (q (w 0xb0433e8279018a 0x9e2086c02b0cd6 0x1794377863d0eca 0x4ae2cd86790822) (w 0x1d140fec7970dd9 0x27c0064207857e 0x9fc0fc81cb052a 0x9dc0d487970dda))))))))) (q (q (q (q (q (q (q (q (w 0x197c09582070e9e 0xac08683b50cd6 0x100c2334015802a 0x185432488608057) (w 0x199a086c5e70e5a 0x21f43174015802a 0x67433a838d08e2 0x1a3413b87a308d2)) (q (w 0x30400686e30396 0x19e41ad88190f9a 0x19c22582dd00ae 0x22dc32f88150cc6) (w 0x4ac26f866a8257 0xf8432b867300ce 0x5600a866707c6 0x12ac0f4822904fd))) (q (q (w 0x1e8c39381c7035e 0x146c095c6790cea 0x5600a86670a2e 0x1f2a103c25b0ca9) (w 0x7b21bfc44102ba 0xd4a1c6c2490392 0x20ec33c4469889e 0x13f626e84fc88e3)) (q (w 0xfd420286e70cbd 0x18960b686548bcb 0x23a346c0970ca9 0x13443bb404d809a) (w 0x1b9e02b865e811f 0xe1c22bc34f08ad 0x222c1d684750656 0xcaa3b8c55110f6)))) (q (q (q (w 0xcae43d87710852 0x7bc11387270f45 0x19c255877183d6 0x62c1854777835e) (w 0x1d0e3a187668ef3 0xd9423e880908e9 0x17c429e834d069e 0x11f60d7877088eb)) (q (w 0x1323b3c245051d 0xcbc3ad404d84a2 0x1f2a128c43d072a 0x150221ec44102ae) (w 0x63c45c47718aa2 0x39c44e86628f23 0x6541d683ee8f57 0x195a404c87b1116))) (q (q (w 0x62437348318506 0x1b9e40a88190cc6 0xcd243ec3e30cae 0x22361a283490702) (w 0x2256224832f0d7d 0x20c244fc2830029 0x20c633c80150dce 0x12ac0d88327091d)) (q (w 0x2e4444865e9143 0x1572452c0a31113 0x1a022aec83105ea 0x15c621f870d0ae2) (w 0x21dc2ba48318806 0x9c386802d0c72 0xa9428f83b505ee 0x1fda2bac8310806))))) (q (q (q (q (w 0x2e40bc470d833a 0xcb42bb48318a3e 0x206c3354025804a 0x17422bbc55d0ce6) (w 0x151c37a82e109aa 0x1a4432484bb0bae 0x178c396840d07fa 0x147c225883d08ce)) (q (w 0x174226ac521016a 0xda1fec40d07fa 0x51c0a1825b089e 0x103608d887f0616) (w 0x103207cc2af01f1 0x63c17587810dda 0x135607384d4881b 0x197c26a840d0cc5))) (q (q (w 0x195c2ab867701f2 0x157400a83b50cd6 0x103633c85770ce6 0x14c433f82970c6d) (w 0x1754377869f0c7a 0xed43b480a30786 0x1f5432f45478a42 0x9742a3814d030e)) (q (w 0x116428f8559087e 0x5432b86790806 0x151e2ae866b081a 0xb5c14b814d0615) (w 0x19fc12e85310c0e 0x11642ac8521087e 0x17ec2ea869f0cd6 0xf0c377863d0d8a)))) (q (q (q (w 0xed433c8403016a 0x157400a85470a3e 0x138c311440d881a 0x100c1da8521106e) (w 0x1b1434f85fb08b6 0x100c1da83c30baa 0xe642324547887e 0x19242c3457782da)) (q (w 0x175e2f3872d0c2a 0x1cc420281630e69 0xf8c40c86568c0f 0x19ac32b8637832a) (w 0x10341f183e10ce6 0x1b9c33c440d8aba 0x157632b866b0ce6 0x1574152851f0ae9))) (q (q (w 0x227c00a86790cd6 0x22ec32f455d8cd6 0x195c40486728aeb 0x1cd60be885e8dcf) (w 0x1cd433186130ae9 0x15d612e86e70cae 0x221432f829705a9 0xb560ca86790f22)) (q (w 0x1b1e1e186c708b5 0x195c1da82d50ce5 0x2e43d7865e85ab 0x147c2a387358146) (w 0x15d433b82d50cae 0x157433c840d002a 0x116c26787ea85ab 0x148421f88370a5a)))))) (q (q (q (q (q (w 0x1b142fd86ef0c7a 0x2d41e185d50d3e 0x14b63398403076a 0x14d432f818f10f1) (w 0xed428f84b10a42 0x1924401854e8aeb 0x39c225883d0e5a 0x197c0c785750cc6)) (q (w 0x147c1da85210a6a 0x1fc426784b104ba 0x14b4256825d112e 0x103412e851f0cf2) (w 0x14b600a82d50aba 0xed407c88b90cbd 0x19e42068185002a 0x19da07cc2d50aba))) (q (q (w 0x3e4331867909aa 0x3e6296801505aa 0x19dc07c85470ce5 0x147c16a80b50a5a) (w 0x19ca07cc679002a 0x19ac33c83e110fa 0x18dc33942d581f2 0xf8c32b82d507c2)) (q (w 0xfd423340f981f2 0x1cf435b883c85ab 0xcc41978774881b 0x14b63f2865e89ab) (w 0x197c32a82a30ecd 0x5342aec1890326 0x15d640a86631032 0x19ac31bc677002a)))) (q (q (q (w 0x1ade07c85550aa2 0x1c5405f86e90019 0x1dba374c1730ed2 0x4f42a68379044a) (w 0x17ac39682ff0c92 0x17241bf868106ae 0x57431f843f076a 0x86c426422585ba)) (q (w 0x32c05f800d0dc6 0x19c13486e9020a 0x19cc418865f0902 0xbd42af84ad002a) (w 0x1ba429640cb8d6e 0xc2c24c81e10c22 0x7042cc847f09a2 0x5f417587810dda))) (q (q (w 0x78633b8673076a 0x207c198821d1169 0x1b043ed8861112a 0xed423f84d1115e) (w 0x178c00a851f03a2 0x1cb432485e70c2a 0xc64436421b8d02 0x67436285db0786)) (q (w 0xc0c3ed81e70c86 0x3ac37181cb05ae 0x86c00685f50cf6 0x28c05f847f0bae) (w 0x197c0c387150ed2 0xed40f08663104a 0x10fc03380150a3e 0x154c33b86b70ce6))))) (q (q (q (q (w 0x32e07c80cb0cd6 0x1af20f0c39909dd 0x112c0f3c32d062a 0x11cc33183470692) (w 0xed44528819102a 0x87625580670a3e 0x10841df84bd1179 0xcb42fd86c507ea)) (q (w 0x150c1fa845f0d9a 0x198c0ae8027052e 0x19c28f83b50dd2 0x197c260843f0956) (w 0xde62af86731062 0xdfe33a821d0cd6 0xc0e37183030ff5 0x61c3b4871509c9))) (q (q (w 0x1bcc34f8586877f 0x197c39885d50843 0x10fc1da8303077e 0xdfc2a986770ce6) (w 0x32c33a84ab043a 0x32e32b80f9002a 0x19ac2aa843f0ce5 0x32c07c828306ff)) (q (w 0xa0c3354473802a 0x3e4339855509cb 0x32a296c0150196 0x19da2fac0150506) (w 0x17d433585530436 0xa5210dc47301f2 0xc2c37686d510fe 0x198c35bc2eb02ee)))) (q (q (q (w 0x19ac164821b01ce 0x181c32f80f90bea 0x5423980cb0a5a 0x96c2b1421b876a) (w 0x5b40ab86550cc6 0xe5424645f5829a 0x17d407d84630022 0x163436285f9078a)) (q (w 0xfdc2f585e30d1e 0x119c33b883d0802 0xa0c33585530592 0x181c32f80b50a3e) (w 0xb2435b4395876a 0x39c33182830cd6 0x181c32f821b072a 0xed406584730a5a))) (q (q (w 0x198a065c0f9002a 0x9c210dc8150896 0x11ce28f85db0a1e 0x86e339821b0cad) (w 0x11e43df841906a5 0x10fc10d44798ef6 0x19cc4528014891b 0x21ec31b452d8cae)) (q (w 0x1b141e28637862a 0x147c1da86810bc6 0x1dec33946b7802a 0x195c29686b68d7b) (w 0xdba35bc673091a 0x1c1421582c904ba 0x65405180b90cbe 0xfd4373847486df))))))) (q (q (q (q (q (q (w 0x1adc335836f08ce 0x32c07c80150a3e 0x19cc24684810cae 0xf5c0d3886e86df) (w 0x15e4347869f08e6 0xed41e285df0baa 0x1ac31b80150a3e 0x3ac32f86550546)) (q (w 0x6240c982dd01da 0x205440c8663029a 0x1ae00a851f076a 0x11ce3df844d06a5) (w 0x19cc246806b0cad 0x19aa035c52d06de 0x19cc035836f9162 0x1ae32b80cb01f2))) (q (q (w 0x89601382a10449 0x5cc331826f004d 0x28c3b488310cbe 0x1bda23ac01504df) (w 0x197c38a8769017e 0x150205fc0151062 0xb7414b868307ea 0x5340b98663004e)) (q (w 0x20c432f8475017e 0x32c07c80150a3e 0x134c24b867a817f 0x10041fb884109aa) (w 0x133c0e943f7876a 0x1c0c25684ff0382 0xe4c1cc867704ba 0x1bcc2fd845d00ce)))) (q (q (q (w 0x101432a85d50d8a 0x197c0a681910e62 0x11d61da88bb0c4e 0x125e0be88831065) (w 0x1ac05f84750cd5 0x32c07c8015091a 0x5fc23c406b8cae 0x1f6a05fc6730cae)) (q (w 0x1304236447585ba 0xe46122839088db 0x64c32f86550546 0x19dc40c814d0312) (w 0x13dc1c4888a88f3 0x106421483530742 0x11e425484c108da 0x195c40a866305ba))) (q (q (w 0x1af423943a18ce6 0x19cc32b817f017e 0x5410d83a0817f 0x3e403586750196) (w 0x32c07c867306de 0x12ac374421b8cae 0xfd4137850486df 0x9c16e82970a82)) (q (w 0x197c1b7866302ba 0x3e400a851f1062 0x86c03586750196 0x9743e7436f8cae) (w 0xe4c25583990cee 0x1b1422085fb08ba 0x1cc420286630caa 0x197c0a6817d0322))))) (q (q (q (q (w 0xe861da88bb0c4e 0x19d410d836f0cd6 0x3e400a865700d6 0x20c432f406b8196) (w 0x54141806a8437 0x19dc182888e86df 0x121425884b70a8a 0x1be40d282710a1e)) (q (w 0x4e416f82e10246 0x15b41a58079027a 0x3ec02080430ade 0xbfc2bc809d0d0e) (w 0xffc2f585e30b1a 0xed4233883d081e 0x197c00a80b50a3e 0x5341e486551126))) (q (q (w 0x1ac07380cb0c4e 0x19ac45186630896 0xc7203cc0f906de 0x3ec1e280410086) (w 0x178c2c6809d0d8a 0x119c41e840f0bd6 0x39c05a851f076a 0x1ac00a80790083)) (q (w 0xf2432a88930cbe 0x112c0658627029a 0xdbc33588a30cc6 0x39c22582d501f2) (w 0x3e428f88a30cc6 0x19ac00a806b016a 0xcd203cc67306de 0x13042cc836909ba)))) (q (q (q (w 0x12b4280830d09fe 0xe4c1cc867704ba 0x101436285fb08ba 0x5dc32a865f0e62) (w 0xeec37282eb0302 0x10fc313814d076a 0x48e3cb830c813b 0x1514182c25d0986)) (q (w 0x119c20683f50cee 0x534164818b0caa 0x119a18ec43f0c4e 0x39c18e865f080a) (w 0x147c21f809d0cc6 0x19ac03c809d816a 0x54065806b06de 0x1d2c231406b81f2))) (q (q (w 0x1bbc398407989d2 0x149c08885a28197 0x117207cc0eb09aa 0x135218ec311029a) (w 0x1f121b4c71b103e 0x219c3f343ff82fa 0x17ec2fc83f50d8a 0x81431f84630a8a)) (q (w 0x1e5c0ad839903f6 0xc3c33b865505ae 0x61c382878d0c32 0x198c21f851b076a) (w 0x209432f440d87fe 0x19ca20cc663081f 0x5f420c44298062 0x1b9c3524419830e)))))) (q (q (q (q (q (w 0x19ca236c6730aaa 0x65433944738d4a 0x28c07e802488f3 0x6dc24840258b36) (w 0x1b540f641b7864e 0x1236051859a864f 0x198a248c5fb08b5 0xc6418b83ff01f2)) (q (w 0x10142ed85d508ce 0x197c05c87310b7a 0x684236843f081a 0x1ac3328657076a) (w 0x19ca07cc47f0a36 0x15040ca83f5004a 0xeec07c86670c56 0x19d428d806b0cae))) (q (q (w 0x3e433a40258f3a 0x67a07cc025094e 0x199c0fa8793047a 0x1ac01284a701f2) (w 0xed4206840e804b 0x112c03586650852 0x3e632b83ff0cc6 0x186c11b81e10ca9)) (q (w 0x106421083130c32 0x14fa0f0c4d1076a 0x6541878797098e 0x3e433a81e10ce6) (w 0x198c22580250cee 0x98a07cc65707fe 0xc3c13f81910b5e 0x18bc0da8797061a)))) (q (q (q (w 0x9407c8667051a 0x19d2012c65700d6 0x128c25086770f3a 0x1174182885481f3) (w 0xed439886c50bf6 0x53424b86630882 0x1c1432f84050626 0x1bf43cb41e184ba)) (q (w 0x97418681e10cce 0x78632b80670dce 0x199c31383a108f1 0x19dc24f86750eee) (w 0x127407c866503c2 0x13ba012c657004a 0x8dc0ef832d0fc6 0x175c18587130e36))) (q (q (w 0x186c26882eb04fe 0x1bd40e141df8842 0x185432481d3103e 0x1a0435f85e70e5a) (w 0x4d42d541c388fe 0xd2c321845f0a4e 0x15bc1b4882107ee 0x70c07680eb0bae)) (q (w 0xc5425b81df0cc6 0x210c0d18751090a 0x12bc33a847f0342 0x147c035866509a2) (w 0x18142fc85d50832 0x3b61da86770842 0x21dc1e180ef0789 0x208438d83d90662))))) (q (q (q (q (w 0x10842ea851f0bae 0x175c34040ef876a 0x8dc0e081da826b 0x19520d1c30b04fe) (w 0x120407787ff0e22 0x106421085f901da 0x15543398657076a 0x2182076c5530cee)) (q (w 0x150a077c6f30d3e 0x77c03e84890042 0xe4c33a86630caa 0xc540a6815302ce) (w 0x117c22d80530a36 0x3420283c30782 0x30432f85d50bf2 0x1eec21080a301a2))) (q (q (w 0x3b4333859b051a 0x154c33b8657076a 0x2012076c5550ce6 0x1eb43318167040e) (w 0xefc32f8405104a 0x199c28f83030e6a 0x199433a80670eee 0x3b424e84a3093e)) (q (w 0x15541bf86770ce6 0xed432b80250aa6 0x3b60be81d4804b 0x198c225882508e5) (w 0x1ac32b83b501da 0x199c164865f0b32 0xc720e1c0250586 0x1b1411983930bf6)))) (q (q (q (w 0x101439884f90a02 0x1e4c23684c1087e 0x128c25086770cea 0xc9a0e9c49d076a) (w 0x199403381d5838e 0x70c24e865703a6 0xb2432f8599056e 0x70e01282c30cce)) (q (w 0x195422d80630fd1 0x1eb436281670bf6 0x209420287310cc6 0xdfc18383090ce6) (w 0x2e428f81c30aaa 0x195c32f86670b32 0x9416182c9076a 0x70e0ea8598804b))) (q (q (w 0x198a0e9c2eb0cc5 0x17a4233875f01ce 0x15040dd851b07ea 0xf7a0eac28d0cea) (w 0x78601281df81e2 0x5342fc85e508bd 0x19dc3cb830f0842 0x1d3c0ea879d036a)) (q (w 0x1234339828d087e 0x3e40e880250d4a 0x1f4c3cb40f983c2 0x19dc12e830d03ab) (w 0x81e3d18675093e 0x151424f83050ced 0x197c32a82d50082 0x224c1e480e70896)))))))) (q (q (q (q (q (q (q (w 0x189c33986b5029a 0x9428f80b5013a 0x81c333404180d6 0x3e4332806b0082) (w 0x27624f86768083 0x68a07cc4a30269 0x198c202865105d6 0x3d4073845f0e7a)) (q (w 0x16842fc80f901ee 0x7841468421033a 0x19dc1bf80250946 0x3d62aa86730aa6) (w 0x5dc26383750d51 0x39c1fa86630a86 0x17d41ca87ad0cbe 0x199c28f80b50c0e))) (q (q (w 0x1ac24f86750f46 0x19dc33980f50cca 0x1042a9855506fe 0x21aa020c025076a) (w 0xb0c0ef40f5875a 0x1992012c041004a 0x1664163802503fa 0x71c3ee40258082)) (q (w 0x96012866a8083 0x9207bc79903f1 0x128444340f98502 0x199c07c8664826b) (w 0x131c44880f681f3 0x140c35c40f78a86 0xaf42a041a38f5a 0xea4038837083bf)))) (q (q (q (w 0x1c626283210866 0x197c32a842b1091 0x19cc0a6815102b2 0x7f6250884283c3) (w 0x111a07ac55101e9 0x146425d4207876e 0xb560c7873284c7 0x1722181c0b510ed)) (q (w 0xf840bc430582ba 0xc1e28c853482f3 0x10f218ec3b70b49 0xb3c3bf432187ca) (w 0x1360ba804c8697 0xc820bac3e10639 0xaf407b431d81ce 0xaf6141802481ef))) (q (q (w 0x126a190c44b08e9 0x1134234436987aa 0x195c1f182bc86e3 0x1ba410d42bd8cce) (w 0xdbc24e86670ce6 0x205415e80f9004a 0x135210dc0f9057a 0x1c741e2871b0632)) (q (w 0x153432186450d8a 0xb7411280eb09b2 0x9c14c82a102ea 0xed40ae87ad0802) (w 0x199c339851f0896 0x3ae10d8663004a 0xed444581e710f5 0x147c075809d02eb))))) (q (q (q (q (w 0x3e41b782bd0cce 0x9410d86630896 0xfd41bc854081d7 0x5740138683052e) (w 0x112c28f82f50ce6 0x19d407c82bd05ba 0x9410d866301d6 0x147c0ba41e78cce)) (q (w 0x198c07c82bd0896 0x8960f386670436 0x206410e81e10ab9 0x894012867708b2) (w 0x199c075867503ce 0x86c33182bd01f2 0x786143865681d7 0x129c36441e7804a))) (q (q (w 0xf0418a84d10cee 0x68c2fd86750d8a 0x10140b487fd0a36 0xed43dd865f02f2) (w 0x68e012843f01d6 0x150c0f684f303bd 0x1e8400681cb071a 0xfd4167867d0e5e)) (q (w 0x146c0bc87ad0cbe 0x10fc1da852b0256 0x19941b7849d01d6 0x2740954179804a) (w 0x5bc332836f02f2 0x19cc0d1865703ce 0x5e607580250a56 0x20d407041a38d4a)))) (q (q (q (w 0x1bb413c874f033e 0x67e32b87ab01c3 0x1dc42c688590e4d 0x119c1ec83f50bd6) (w 0x79e25680eb076a 0x39c0cf88910cc5 0x12b4238870103ce 0x3ac1dd852b0346)) (q (w 0x146c0bc83ad0aa2 0x20ec32f419f8cae 0x3820f3c65702c2 0x12b43808891113a) (w 0x112c331883b0346 0x941dd81e7033e 0x5e41d6855101d6 0x112c0ba86a481c3))) (q (q (w 0x38407880bf0cc6 0x5e42a884590a36 0x8ac393879c81c3 0x3d426084a709ee) (w 0x3ac1d680e10cea 0xdba070c1790aa2 0x19dc01281a3093e 0x4ac35240e181c2)) (q (w 0x3840bc80eb0a56 0x3841f0847281c3 0x4241b3834081d7 0x195c40c80ea81eb) (w 0xcaa095c0e107c6 0x19da0bac87b003e 0x19ac15181750ece 0x64c0ca865f0caa)))))) (q (q (q (q (q (w 0x198c095814d0312 0xf8433983bb017e 0x3841f1865701d6 0x199a05fc4810cce) (w 0x155433b866b0aea 0xf8c32b80bf0aa2 0x3ac07083e10ce6 0x13044398334817f)) (q (w 0x15442558601075a 0x1f3407183910cee 0x19ac22582dd0546 0x654331865f0caa) (w 0x5340bf81890326 0x199c05f86750256 0x19c1f086730776 0x3841f1865701d6))) (q (q (w 0xd6c195809c817f 0x1ddc40a80150cea 0x195c1dd80bf04d2 0x3841f0867307c6) (w 0x784332401581d6 0x3e204ec3e1004a 0x8e417d40bf87c2 0x15942b682dd0dea)) (q (w 0x1f2c120869f005a 0xa5c30185f90d9a 0x2a43fe8169080a 0x1eec32f8279016e) (w 0x10fc00a80a3076a 0x2fc07883e1004a 0x1a943328673013a 0x2d41378656813b)))) (q (q (q (w 0x199c04e80250ce6 0x1bac2d34025802a 0x7b2054c0150146 0xaec3938253038e) (w 0x28c054806704f2 0x274035849d002a 0x127c33a40a9804a 0x9405486770bee)) (q (w 0x27403580150146 0x2d44448656804b 0x54051809d004a 0x28c37540258cce) (w 0x28c0908025002a 0x1602012c09d002a 0x28c04e802507c6 0x1c9c2a04015802a))) (q (q (w 0x1ae1d18476804b 0x215a04ec8bf08c5 0x2040a540a986fa 0x10b41a940b7889e) (w 0x8a40fc40bf883a 0xa7415586f881c3 0x3ae21287ec81c7 0x115a03dc57f00f5)) (q (w 0xca41a940f9869a 0x4ae218874c8243 0x2420bac4b509d5 0x30c1e6417980fa) (w 0x166417e87d0833f 0x79e20e83ca8347 0x201a10dc3f306a5 0x5f43c6421d84d2))))) (q (q (q (q (w 0x16643c984fc844b 0x16642a04229856e 0x97425680408457 0x1a1c386404183e6) (w 0x25410680188473 0x1f6c36f87828033 0x22e0458414812b 0x118c22f83fb0c81)) (q (w 0x906268881e841b 0xd22129c2e10a99 0x9be19180670956 0xa6625583230685) (w 0x22ca14ec4ab08f9 0xd4a0eac2c303aa 0x79c1a283810b2a 0xa86191806704de))) (q (q (w 0x66a155c0c90799 0xd419f42bb9156 0x75402042bd8692 0xcc41ee40418456) (w 0xee442541d581d2 0x3a419883da859f 0xc6611f84ea85f7 0x1d5a14ac2e50529)) (q (w 0x154c335432984b6 0xd6e143866a8657 0xdbe0b481710c99 0x1eda1bac05d10c9) (w 0xabc31a437981ba 0x1ae227806a86fb 0xb1e26182c70a89 0x1021bfc0150ce1)))) (q (q (q (w 0x17c2020c4250aaa 0x155435280410b2a 0x5433880eb084a 0x3ae25586a48083) (w 0x9661d882590131 0xb4a1c6c2b71039 0xe5c34b411d823a 0xe46151802685a7)) (q (w 0xc3a013c2a5004d 0x1bfa152c18f0236 0x33c15d4185830a 0x4140d58301011a) (w 0x1b8c42687fb0f8e 0x9bc1a2888d0076 0xaee03384ab0646 0x1dca180c37b0ba1))) (q (q (w 0x15a4138850b0a22 0x82c1c2437b8a2e 0x46a0f9c1f303fe 0x142c2f741ff8496) (w 0x182c2bc863b04e2 0x12cc28c87f70c1a 0x41c02886a4870b 0xd341a88434872b)) (q (w 0xe5e21f870686a3 0x1eb206fc00901bd 0xe862018517076a 0x7fe37881ff0c31) (w 0xe8e12685990f39 0x1c3a1d4c2eb0651 0x154c1d143bf8732 0x60403f80188747))))))) (q (q (q (q (q (q (w 0x31c1e840198496 0xed418e424b8646 0x2c06f43c18806 0x102c28c837c8017) (w 0x187c36040df8a42 0x804070437d88ea 0x5a438440e18522 0x46008831a8403)) (q (w 0xa460c684271091 0x51608c844d0289 0xc6e3cb87450bb9 0x35e06280d70019) (w 0x19820dac1b50925 0x122a0acc65302b2 0x34c00641218242 0xd3c22840d38186))) (q (q (w 0x108c1a9434f869a 0x45c0a443c9882e 0x2de0c180b68293 0xe320c1c5190a49) (w 0xba418d42e785ce 0xc6e28b852285d3 0x8a2115c5530455 0xf841d042298aa6)) (q (w 0x97e1ab825e871b 0xf62059c3e10165 0x1ae432280f30e3a 0xf9421f84d10f06) (w 0xe8606383cc81e7 0xf4603180d50211 0x20421eac69f10b9 0x109c06c43db87de)))) (q (q (q (w 0x46420d83f281b3 0xf7e20b87ec8233 0x7ba1f7c0a301fd 0x10fc22f41b18362) (w 0x3d625380f487e7 0x18b2084c0cf0211 0x110c16843f78ad6 0x6c2200c2dd02ba)) (q (w 0x8443d341b180be 0xe8c0fa87928423 0x14fa0fac25d0586 0x1d1433342298452) (w 0x10161d688808747 0x1242206c2c30ccd 0xf0c31186c509c6 0xbb40a4440f8806))) (q (q (w 0x1e0a0a4c63104aa 0xf84309408f811e 0x105620183c284ab 0xe320fec31503f9) (w 0xb42d94417887e 0xb44156829f0446 0x20a43e580ab0176 0x105c3668521072e)) (q (w 0x100c1da851f087e 0x1f2c28482d08157 0x113408c40bb887e 0xa7e199833e8233) (w 0x51e0a3838f0285 0x9fa168c36b0999 0x614352438f8066 0x60e0c185d0830b))))) (q (q (q (q (w 0x1b8220cc7850ccd 0x102c32e441b8aa6 0x16dc171442b8806 0x1a7c41b41f183e2) (w 0x146405a87368867 0x1ce41ee443d87ca 0xb0c3c4867887bb 0x59c06f42c3852e)) (q (w 0x17542078432888f 0x147c1f0843d016a 0x103e290843f076a 0x178a219c5170a8d) (w 0xeb41ed444d8ae6 0x145c28a866e87b7 0xb60168302889f 0x145c1da83e10829))) (q (q (w 0x1332181c0150cf2 0x1a443a1420f841e 0x114625985150d0e 0x19b20c1c2630305) (w 0x2bc3114263802a 0xaa42e140af8822 0x244101807488af 0xfec3fc4075812e)) (q (w 0x1a8439440918872 0xe8222dc85d0873 0x3cc21943a1884e 0x148420183e7076a) (w 0xc96192888c81e7 0x10ca160c2c10ccd 0x127c39144338146 0x119e3a7866688bb)))) (q (q (q (w 0x199a06dc0db0ccd 0x154c16340cd819a 0xb2e1658666858f 0x199a0d4c1a90ccd) (w 0x9ec333427784ee 0x6ce0d9866684f7 0x199a13cc2790ccd 0x35433342bf857e)) (q (w 0x9d613a866681ab 0x199a062c0c50ccd 0x32433340c18182 0x34606886668193) (w 0x199a06ec0dd0ccd 0xae433341ad835a 0x6be0d786668573 0x6f20dcc2690371))) (q (q (w 0x9a40df41bd84d2 0x9ce1398666837f 0x199a166c2cd0ccd 0x1d1c33344698d62) (w 0x11c63d2866688db 0x199a118c2310ccd 0x143433344738e4e 0x11de2cd866688eb)) (q (w 0x199a146c28d0ccd 0x1ec433344798b22 0x8d611a866688fb 0x199a240c6fb0ccd) (w 0x1fd433344898fe6 0x12462f68666891b 0x199a249c82d0ccd 0x211433341dd83ba)))))) (q (q (q (q (w 0x126e4178666892f 0x199a25dc7bb0ccd 0xacc3334087810e 0x2f605e86668567) (w 0x199a263c72f0ccd 0xd2c33344d38f46 0x6de0db86668697 0x199a26ec7df0ccd)) (q (w 0x15843334025804a 0xa7614e866689c7 0x199a155c2ab0ccd 0x1b7433344eb8f52) (w 0xba6174866689ef 0x2a06bc0d70ccd 0xde4333400b84d2 0x6d60da866684d3))) (q (q (w 0x199a1bcc3d10ccd 0x7d433343d1902e 0x106e20d866683eb 0xd1a161c2c30ccd) (w 0xeb42ab86d701ea 0x10bc1a940f5832a 0x1e2c00644f9883e 0xc5c22844fd809e)) (q (w 0x1a4418d83fd0ba2 0x8bc04b43178966 0x25e236818d044e 0xe8a08fc3f1023d) (w 0xe6434640198032 0x10fc077418d8726 0x102c3e483a4844f 0xc6e00a8678845f)))) (q (q (q (w 0xfc628b82af0f65 0x9e432f81530585 0x170407f4087810e 0x12ac0d7848e8587) (w 0x129c25e834887fb 0x10e621c85f288a3 0x13441cc82430d75 0x33c359448f8946)) (q (w 0x89e0e082268a0b 0x13ba286c5b10cd5 0x90c268843f0f2a 0x19dc32a865f02ce) (w 0xd4a287c6650ce6 0xf7c211839b0da2 0x3402987ed0646 0x82288c3751026))) (q (w 0x7b201cc3410072 0xec1d98107011a 0x9bc1a2835106c6 0x144402984ab0542) (w 0x1fb41ba8813001a 0x1c9201dc3230a0a 0xc8c19b8381017e 0x46c7ed06c6))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,702645114753835061),(8,1459212463857246217),(10,2072661),(12,515044718680813020649050218548),(15,13221699717),(16,66800826099900788803485832),(18,1153060607593136180),(19,563003284097769503),(21,309520072249205630019689431060),(22,3136266277243238670357),(24,1843241),(27,113260906021007),(28,547232368738602376980369309831),(29,1080989818945872025),(32,16980385985),(38,6383334645262242160775),(43,562996687027822621),(53,8302025738897511932049),(54,7674638255619302375569),(56,1139536613564719249),(58,515044717463179285298995593348),(59,3449191),(60,2292184664666116030829683314130976),(61,14942214005765513011206),(67,3914883907891329125452066006138911),(68,896311993962717318),(69,37480131907821365579317276),(70,1080989818946199751),(71,14094924823110083133510),(72,3579078226246403072022),(74,115464148411386404693983262),(75,557135888794662531743066685492),(78,2292184663456931943283924251574304),(84,33551012250551835888664620),(85,4612122915975459151904),(87,309521886043736398337828691993),(89,15827743316089401188373),(91,1013423728363823249),(93,3579082729848043733014),(94,7084410007501277397044),(95,139103053717710),(96,84122639949876),(98,86321663205428),(100,117107988783156),(101,129660873218382780596396061),(102,86321931657268),(104,84122639835188),(105,117108257235078),(106,117108257234996),(107,86321663098932),(108,123709353599109),(109,117108525670452),(110,117107988668468),(111,37782510954694208404062237),(112,12819341489),(113,1819487788119474205),(117,15638241505),(118,1153027619224281241),(119,1860048775491076134),(121,563012082338537497),(122,8892344062308766654600),(123,9335083946569658261661),(124,14966956190),(132,959354692097482888),(134,1544796801575141414),(137,1270082716897075218),(138,87421711712403),(140,123709756268701),(141,106115557081245),(142,623979815212817127169307402387),(143,995397782834741403),(144,8707908163813171175630),(145,1153027620096835756),(149,9335052420825128099997),(151,14966907014),(153,8892402627796626940069),(154,13134604257418381959204),(162,8302021208909404053646),(163,932349587209052314),(164,549703714644373313368162967694),(172,8264852992934283845665),(186,61146779990769587233074341389279821870),(188,62870046294216368882516103),(189,87421443252360),(193,63140865403075486146672815893079564334),(194,132506252222623),(198,53198639660733192204984401),(207,120960574496915),(209,1139516821281710215),(212,95119098552372),(214,92919806599220),(215,125905424130100),(216,1044961019443880069),(217,95118292983860),(218,1139536612960870452),(219,127558717841460),(220,774711505958502453),(222,1026913085091250229),(223,1026915284114505781),(225,76473118249174140947079304),(233,12953575454),(234,1540282755512999943),(236,210015110045727),(238,959372834844647476),(239,1153060607593136285),(240,10201079849),(242,711654512695975969),(243,139102919499972),(248,2361467000100271521822),(249,1153054011328667813),(250,1139543209829343284),(254,1603389776017661993),(255,1153027618217631889),(256,309521886338924840862033125405),(259,1540281106245607449),(262,1010265461698397453190225461277),(263,1135037413527748797),(264,130302598029444),(267,1612345847981678639),(269,999920077381402778),(270,11275534389),(274,1139543209829195929),(275,1860078462909087841),(276,77380587593334830743019713),(277,1139543211641413806),(278,563012082606768166),(279,37782510954689810357551133),(280,11611045940),(282,1153027618150424628),(284,15385327715191540777061),(286,1153027620096835759),(288,25636511835),(293,1031445275242373267),(296,4169401058206027087894),(297,1720435537103675423),(298,4612122914324044046365),(300,8892109854234201129096),(303,37480131907821365780660252),(305,139103255036000),(306,9445872482560639369390),(307,2324523968508660645906),(308,125908376657972),(313,103914923008052),(314,103365100077108),(315,12617809972),(316,12617678900),(317,11007066164),(326,139101174267956),(327,4169256927622708068383),(328,1153045213960446097),(330,106115490078874),(332,8449568166842102784136),(334,1139536611148628020),(335,1044949476652384391),(338,9445746381771072979101),(341,120960574447668),(345,1031430428882436148),(346,9445746381770133455005),(348,103916399468596),(349,1031447474265727129),(350,127557309071495),(351,106115557072948),(352,106115556941876),(353,720662262310830214),(354,516135),(355,1139543211641413805),(357,103915459944500),(358,139100905906228),(359,1540282755512999955),(360,1135037413527888044),(361,111225344864159682825822285),(362,132506252222621),(371,1139516821147476115),(372,125907034955828),(374,106115691282591),(375,105015240073375),(377,105565935476894),(379,563003285440086081),(381,15237506058023610818567),(383,3547423),(384,28715308972093318854197292),(385,186923486978068),(386,3579064711051689058326),(387,309521886043736398337828888605),(395,69288544861295081010345010651770241068),(396,111225344864161882050142253),(397,1015893),(398,436899746892996633),(400,210014304739359),(402,1044952220666216581),(403,8560158547195238596744),(404,7121298999746523029649),(405,141304224686144),(413,10200981545),(421,139102516387892),(423,15034212557),(424,1135030266232430748),(426,37783433336941040001228877),(429,12885237785),(432,508962289538809894),(435,125359158239381),(436,13208337185019328249879),(438,563012082606784560),(439,702640713217089569),(440,123710025072799),(441,123709689569425),(442,14295441541),(443,1612345847780614223),(444,959354691828981812),(445,309512818362206001125912772628),(446,4169419075902467743775),(447,2072788),(450,37783101282014371338551316),(453,574467049602952806670441521288),(454,4612122919273993863188),(455,12751806599),(456,436884901539864605),(458,123705796796551),(459,37783211944482009621430304),(461,15101280465),(464,123709353599123),(465,106115557081140),(466,1711436584387518493),(468,869298093518217361),(478,122057536045215),(479,106389641527148872808505361),(480,563003285439766553),(483,14094852763866106626070),(484,123709890928846),(488,117108995465268),(489,125908847075476),(490,227057540669534),(493,77380144830938617149128840),(494,29319919527920163809918998),(495,125909182669013),(501,210015110414430),(502,129661795582611912733114394),(503,87971198992405),(504,14020088513048594522141),(505,1585320401323098144),(507,3320792278522472734724),(508,4612122917624927748118),(510,1062975419295539252),(511,1153027620096696473),(512,4501442453732426522655),(514,9445818456957699760297),(518,139101174472756),(519,4612194978517299404825),(521,29017651170518961356374044),(522,841837009926003066741801500692),(523,563003285439774740),(524,117110941655092),(525,1139543211641413684),(528,227056735289438),(532,786473),(533,954848891298914397),(537,5497692746047784943701),(540,563012082606784572),(541,12986944727089064181789),(542,12544348973407935045657),(547,37782510954694208404037649),(550,12655029451596168396860),(551,125358553669749),(552,1085493418909008008),(553,15034212510),(554,4612122919272450531357),(555,562996687027806233),(557,563012082607046716),(558,1603350194404761668),(563,12617556020),(564,120960574496820),(566,103915527053364),(567,4612082380278935576601),(568,117111142948916),(569,139100905914420),(570,9445602264931716177972),(571,139101174136884),(572,117109263851572),(574,117109666586676),(576,87971198967860),(577,2353039321721917269672125079879748),(580,125905692500020),(582,125904618561588),(583,4169401061503421194257),(584,125354594435124),(585,117108324327476),(587,1153060607123234868),(589,125904350126132),(602,34156176249234388490338350),(605,139098758258740),(606,16175022289),(611,103364630306868),(612,1585320401323098192),(613,76171182140357687318487176),(617,125906699231284),(618,405365752670076932),(619,1720442135448633391),(620,499949041762123820),(622,117110606078004),(623,123708011389064),(625,1026937824304373812),(626,12885336089),(627,2140029502325107515398),(629,117111142899764),(635,117110606028852),(636,121510330744989),(638,7859249832984212283529),(642,125908376854681),(646,12886278197),(647,594278924901689600665459589200),(648,125909182619801),(649,15790962430028167135282),(663,114852565098911131977089069),(665,1711436585126035516),(689,869298093987987615),(691,218254266122244),(694,222652312633348),(695,224851335888900),(696,309520072249196622820435001366),(699,106389641527147773028409361),(700,3547445),(701,1711436585461653596),(702,3252489),(705,8301994206003068993669),(706,1540279456575512601),(707,1720571877821055070),(710,3547417),(713,2892061),(714,16980287693),(715,3547421),(716,139101174472878),(718,3252519),(719,3350823),(723,85772108210197),(724,1044931881915711623),(726,3416373),(728,11274821685),(730,3350841),(735,4611978785391737307167),(737,562996686692261913),(738,3252549),(739,36876406899307694994882592),(741,15385134060406556999730),(742,217709342736460),(743,139103322153108),(744,3320765255823988736044),(745,1085493419378909320),(747,188573828317278),(748,8191138089630942093469),(752,188022998605894),(761,210015110438974),(767,3514721),(772,3449189),(775,309521885785522518650746675232),(777,4612122915973311488029),(782,4612208498113348599888),(784,3481969),(786,79171347030041),(788,9194242064),(794,2535603292888472296343975930331168),(800,1837530776884428881),(813,210014103674942),(829,1540284404780908623),(831,210015110283326),(832,1540282755513491478),(834,10268852361),(835,3416421),(836,106389641527148872540037137),(837,1540284403572531225),(839,3383639),(840,3416445),(841,3121505),(842,37782916796577929780437024),(844,117108727029907),(845,1540282755513212950),(846,37782510954696409776373792),(847,3383679),(848,3137917),(849,4612208486566060326943),(850,1843368),(851,125351909728297),(853,123705729687688),(854,106113543643272),(855,1612349146718314566),(857,15369674900),(858,88517129011230),(860,36876296218843253006073888),(863,33249297403574080326123542),(864,196820165500998),(865,1026918033095172228),(866,3416405),(867,2352999702804366491168061698736148),(869,129757741613225),(871,3449173),(872,936862535100989575),(873,7010478906672380321934),(874,106115355779241),(876,210013029539887),(877,84122639433780),(881,12752068743),(882,106114214781063),(887,3514709),(888,1153027619291398301),(889,3383655),(890,210013029621791),(901,87971199090833),(907,3137817),(908,127558718496932),(910,3449175),(911,3137879),(912,4501514512425976217670),(914,9298240004618901356740),(916,1711436585461653564),(917,76171182081789450612244640),(918,3514711),(920,102762273731957281459183645),(925,1153027619291390109),(927,12987070831177568526368),(928,14020088509751603462227),(932,14020088509750529646652),(937,108312969494662),(938,106390084249006641569308697),(940,62870636653085369849487502),(941,29319919509901367253925910),(942,117108659953811),(943,1153027620096835743),(944,139102516387993),(945,8191075032088595030158),(946,1711471770639171676),(949,1540298698834772038),(950,4612194984565888761904),(956,7121298999746992775313),(958,37782178872765186920652820),(960,12953370783),(961,210014909112414),(963,23576857594774246954082331),(966,139104395731104),(967,13171538285660035973180),(969,132504104681649),(971,12953575596),(973,123708011389076),(975,10738671762),(976,80273543823400),(986,7674638256168252850309),(988,20771155060631400652552926897098661910),(990,2535603292888878138225495933952025),(992,35062243366097307157340180),(993,1153060609002873052),(995,10738671751),(996,14056855885013754445856),(997,29319919527920164615225366),(1003,12953264273),(1004,87421443252359),(1005,210014304976958),(1008,2535588431865492539137346146402326),(1014,15369732309),(1015,97318054715526),(1016,9445818463007429894320),(1019,13134604260167631282212),(1023,106389641527148872540086289),(1024,1153054010859307228),(1029,33249039131139350811099168),(1030,9445818463007429746864),(1031,12986944727638819987481),(1032,1085495068646211720),(1033,125908376821907),(1039,25636487259),(1041,131407210479812),(1043,37782990583554224887103520),(1044,37782990583554224618643488),(1045,711647912471830561),(1051,210015110414433),(1052,117110941655193),(1055,197370525392990),(1059,77380587593332631719485585),(1063,14094852763865703505945),(1064,10738671656),(1065,12986944728738331992096),(1069,224851805790212),(1070,210015110439006),(1073,1612345847780466735),(1074,117108257128581),(1076,84122438541444),(1080,1139543212245418148),(1082,123705729687700),(1094,127556503273606),(1096,12819202207),(1100,11745411231),(1101,11745435807),(1104,129757741392005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695339,get4 s2695339 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695339 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xecc2d887d70cd5 0xe7c287426f86c6 0x2341a2849d04de 0x14c1fa84710726) (w 0xdd4409800d0a22 0xec19185050fda 0x9be02986ac811b 0x197c0a9822f0cf1)) (q (w 0xa8633986630882 0xe6432a81910071 0x16c4335826f0542 0xccc3398677017e) (w 0x144401d808d0682 0x11c4409800d00a6 0x1acc1ba85050646 0x21a41a440398fda))) (q (q (w 0xdd4409800c8077 0x8be220822e811b 0x19cc32a81670cc6 0x1ab428642a18cbe) (w 0x107415d86790542 0x11c4046805306a6 0x1fb41b183930a0a 0xec1ce83b1075a)) (q (w 0xc8c4098375094e 0x130409040398072 0xabc1cb403b886a 0x197c1f281630a32) (w 0xe432b86790ce6 0xe7401d841d075a 0xc8c19f8363075a 0x101201dc3f5094e)))) (q (q (q (w 0x6c034408d8aae 0x23423d81970d66 0xeb401c8323025e 0x1aca046c5570ba6) (w 0x78c0dc41218036 0xd4404684e4825f 0x195c01d808d866a 0x4bc27d41978072)) (q (w 0x8c1c4888d0266 0x1acc26080bf097a 0x129c191819703ce 0x21c404640238076) (w 0xe419186570046 0x2c35940238076 0xc8c1e580390046 0xd4c1ce829e8017))) (q (q (w 0x1acc063800c8047 0x1fb4217841f0046 0xee19184a70016 0x107c01d812108a1) (w 0x2e191800b0fda 0xee00580db0d65 0xc8c00584eb0019 0x8c1d382bc811b)) (q (w 0x2c0db8323011a 0x1d7c3314023894e 0x3ec14380e70cd6 0xf9423286030b1a) (w 0x19940b18657008e 0x197c32b86730caa 0x6bc13984f509e2 0xe4c1d887190916))))) (q (q (q (q (w 0xf2c05183f5057a 0x8c1ef800d0d66 0x2c275803b036e 0x2e25380390646) (w 0x16a2011c40b072d 0xee0e8800d0f42 0x1c42ad40478496 0x109c148806b06a6)) (q (w 0x197c32a866307be 0x5840b581550ce6 0x195c005866b02de 0xaf2035c14d0072) (w 0x3641d0800d01d6 0x19cc1ef839b0646 0x16401086b280e3 0x2041ef839b029a))) (q (q (w 0x195433987ed0792 0x197c0a7866302be 0x8601c865700e2 0x13c00687630d65) (w 0xdc4040802100ea 0x19543f684230792 0x197c0a7815f0cc6 0x19cc1ef839b00e2)) (q (w 0x860a680390cae 0xd0202cc0c70d65 0x1b40a4838709fa 0xf2a036c39f0102) (w 0xc8c02c806d09f2 0x5b432a806b029a 0x58c32f81570cc6 0x8601c86570042)))) (q (q (q (w 0x166347869f078d 0x1a2035c2e904fd 0x6c1748069871e 0x13ac1e7866b09fa) (w 0xce4332821d050e 0xc8c392833d0956 0x6e01c86570016 0x13f43cb826900d1)) (q (w 0xa1c27581b50cd6 0x12ac19c8665043a 0xe432b8323067a 0xcc035866a80d3) (w 0x1e8400682870676 0x48a036c0390cae 0x87429d853703c6 0x1b427583cb09ca))) (q (q (w 0x1c64245801d0416 0xe432b832300d2 0xdac365401b8036 0xc8c27583cb043a) (w 0x48403640698072 0x1ee200dc01b00d2 0x11dc14b86790816 0x110407383e504f2)) (q (w 0x434167856e80d3 0x3ec10681d7008a 0x134402c85890bf2 0x28c064800d0052) (w 0xf94073844100d2 0x16625184190cbe 0x158c0ce823703b5 0x1140c0840d051a)))))) (q (q (q (q (q (w 0x8342b786550cf2 0x75416786890eaa 0x10842eb85a10bf2 0x198c03581c1087e) (w 0x1a9433983e500b2 0x128c13484190cbe 0x195c00586770cca 0x6c15980210072)) (q (w 0x19ac01c81e0808b 0xdac2654045808a 0x199425583fd053a 0x2c19187ed008a) (w 0x134441340458036 0x87202cc3e5087e 0xf7c1cd83490956 0x6c01c83230ce6))) (q (q (w 0x16433b4069808a 0x1a401080390cae 0x16600583f50cf2 0x1ae01c821d0089) (w 0xd341b283350531 0x1b6255800b0996 0xc8c27286e50d96 0x11400d80390cae)) (q (w 0x1d0418e406b80d6 0x122038c4070972 0x173407d87ff0afa 0x1a3c203858d0bf2) (w 0x29416787cb0bd6 0x110400180050772 0xe1f280e707f2 0xf94429869300e1)))) (q (q (q (w 0xf542fc40058882 0x110400586770cf2 0x1c6034806b0cc6 0x195432f825b008d) (w 0x3c03887ff0eaa 0xf9400586770cf2 0x1a403586630882 0x87425584e500b2)) (q (w 0x11e01c8657008a 0x197c450824b0019 0xf74014840b00da 0x110400d84d50ace) (w 0x17341428003043a 0x9440228519000a 0x1ac33180e707f2 0xf9400586770cf2))) (q (q (w 0x16401c865700d2 0xea001c0470042 0x13941cc865504b6 0x161f2800f0eb6) (w 0x1a3c1ec85090b8d 0xa641c984630bf2 0x6c0108005065a 0x2c33b806907ca)) (q (w 0x92c01c8657008a 0x1625580030862 0x226c372855f03bd 0x2c00280e70cc6) (w 0x1a422c80390cae 0xc218824b001a 0xe4022821d001e 0xa8c1d4866a800b))))) (q (q (q (q (w 0xadc0e14029852e 0x71c0d581f8808f 0x16636a832703de 0x1ae22f85930251) (w 0x4c285850304e1 0x165c34f81250f06 0x4e30185f90af2 0x7b404981cb0111)) (q (w 0x96c194829900db 0x1a2423186550726 0xfd42a182110026 0x7dc058800f00d6) (w 0x16414a810b05ca 0x197c10e84ab008e 0x8403483e5000a 0x6c001800b0cee))) (q (q (w 0xe432b804509ca 0xa64108806c8027 0xe4c2a1802904b6 0x1a2423183f50caa) (w 0xf94022802108be 0x19dc03480390cae 0x7dc023865f0016 0xc00d84ab00b2)) (q (w 0x1b8c173800c8053 0x1ec071406b85ca 0x94407d82210086 0x198c07381390276) (w 0x180c2c682ff00d6 0xa5408580130052 0x12ac272804700b2 0x84002865f043a)))) (q (q (q (w 0x2c4000800f0036 0x2c33b806907ca 0xe432b8003008a 0xf1a000c069087e) (w 0x1a3c34f843f09a2 0x195c2728044800b 0x27c1e940138072 0x1640d8803b052a)) (q (w 0x874255825b008e 0x117c34483f50caa 0x11400d8021087e 0xe432b83e50006) (w 0x17e4005867700d2 0x21407b40298026 0x4ac0bb814b06a6 0x150c33182d7098a))) (q (q (w 0xb24268884f0cb6 0x1a3c33b83e50862 0xd7c093403b8d3e 0x18842e684ed0812) (w 0x17f436c867b0b2e 0x190428481130c06 0x207c3c1820d012a 0x16ec2c7843f09a2)) (q (w 0x216c2b680070ace 0xf9407480e501ce 0x197c056800505ea 0xf9400080210076) (w 0x114005867700d2 0x1a3c01c86570006 0x11427280290d3e 0xeca002c0390cae))))))) (q (q (q (q (q (q (w 0xd0c33283830652 0x218c2cc849d0946 0xf5c171832d042a 0x141c284852905ae) (w 0x134442787830cb6 0xf9422c834f08a6 0x1bcc34784370cee 0x16e400982f50d3e)) (q (w 0x1a3c0ea82cf0ace 0xf94000801b0646 0x195c001800b00d2 0x600284370072) (w 0x604255825b0715 0x6c19184e5043a 0xe4c3448655008a 0xf9400085f908c6))) (q (q (w 0x2c33b80390cae 0x1422984370042 0x1bd2000c06908b2 0xbc27340058886) (w 0x4e02b831a800f 0xf200dc4570635 0xa6c18b40218106 0x190c11d823f0053)) (q (w 0xee06a8490805f 0x3201ec83f0d81 0x226c23684c708ce 0x1a840ec40458dc6) (w 0x134c33240478e52 0xe640b3846480af 0x51c01b86d280b3 0x7bc332403782e6)))) (q (q (q (w 0x1ae0d7866480d3 0x1b62ab824d0625 0x9ea038c1950729 0xd3c0a540758182) (w 0xe8c03f82c10032 0x1204006401982fa 0x19c40ee84790f8e 0xf841cb407b82fa)) (q (w 0xa5c0b3807b0a2e 0x19e4160865f0816 0xec42ac407b881a 0x1ec32a84750032) (w 0x116420682bf05da 0xc0c36d401982fa 0x190c362870b0146 0xc2c29082d70a96))) (q (q (w 0x5f42a982610cf2 0xdfa03dc235087e 0x8d403d855906f2 0x1ee00c817d08b2) (w 0x19ca040c3e10ce1 0x433a40198032 0x21c00c86628107 0x103433c86730856)) (q (w 0x145c1f082790582 0x9e4339840d0cf2 0xe427140198ce2 0x663cd801903ba) (w 0x34406080710019 0x1ec33140718032 0x105c0b381530caa 0xdfc32f86db0cf2))))) (q (q (q (q (w 0x35406680a30ce6 0x199200cc0710032 0x102c299405180a2 0xc242a14071855e) (w 0x7ac332407b8a7a 0x21e12b8212810b 0x193a044c0bf0a81 0x1962046c16502a2)) (q (w 0x32049c16902ba 0x40a04ac0d10182 0x23432f409f829a 0x27c04a81070096) (w 0xaa43be404b829a 0x27e0a687c6811b 0x12c04f809510e9 0xe3c11888908097))) (q (q (w 0x12c0668102812b 0x20ac0ac404b829a 0x2960a68480813f 0x25604a81150019) (w 0x32063c04b0ce5 0x304049836f0fb2 0x197a049c0a5019a 0x27a060c0c702d2)) (q (w 0x3fc060870b012a 0x12c0a680c70126 0xeac0bc404b814a 0x2dc0a18353025a) (w 0x1f408c827d0066 0x19cc0b786568067 0xebc3da40938096 0x5ac32a409580fe)))) (q (q (q (w 0x195a04fc04b0cae 0x131c00640a58096 0xbc4448846d0366 0x45404a800c816f) (w 0x9fc02281cf0fde 0x9e2022c0d7016e 0x9fc1c78033012e 0x1d6436182768067)) (q (w 0x22442368489009a 0x5141b9803305e2 0x198c022800900fa 0x24c04f80a502aa) (w 0x58432b4033829a 0xce02580330cbe 0xc6a022c4ad0cc9 0x10f418d404b85ee))) (q (q (w 0x1f620b831a809b 0xc6a049c5c30635 0x62c0ff40958e7e 0x27e1c6831a812f) (w 0xc6a052c3c10635 0x145c20a40b7881e 0x31e12a831a8183 0x2ca01cc0390075)) (q (w 0x2ac18d403b887e 0x2ce2a982288157 0x18f41da83e10195 0x32e18d852107e2) (w 0x1992068c24f0cc9 0x91c33240d98352 0x39612d866481c7 0x1992074c25d0cc9)))))) (q (q (q (q (q (w 0x12ac33240eb8952 0x42e124866481ef 0x1992030c0610cc9 0x19c332406580ca) (w 0x16e02d866480cf 0x199202ac0550cc9 0x71c332410d835a 0x4660e486648227)) (q (w 0x199202fc05f0cc9 0x7a433241218396 0x4960f686648247 0x6ea093c1d1039d) (w 0x7440de412983a2 0x4b60e884ae8257 0x492097c0e90249 0x19c042413380ce))) (q (q (w 0x50e090800c8273 0x23e3248617011d 0xd1a004c0090649 0x9fa0a2c067008a) (w 0x16c2c141478242 0x41c028800c8293 0x54609081248297 0x41408180610335)) (q (w 0x40e02d886480c3 0x556136826b0709 0xc020acc06b04f5 0x152435783eb10c6) (w 0x57e290847f09b2 0x146425f81a50909 0x146415684bf0f1e 0x114090812e82c3)))) (q (q (q (w 0x104334416580aa 0x1a640a4814a82cf 0x16c0064149832a 0x82c034405180a2) (w 0x36413b405b840a 0x624428414b859a 0x1a443a480c082d3 0x1de2060c4030d8a)) (q (w 0x194034416b81ca 0x38c152417981ca 0x3d20c4c18f0622 0x114033819507b6) (w 0xe641f786c681eb 0x16620cac441076a 0x45c01b41978226 0x136412985d0806f))) (q (q (w 0x66e11181f0822f 0x161a041c49f0105 0x23a0d2c6110c86 0x8f2077c0ef000e) (w 0xcac3e141a981c6 0x12dc10c80ee8357 0x202c2fc85ff0a52 0x118c2e38079013a)) (q (w 0x4ba03cc49f09a2 0x1e5a01ac121006a 0x2fa04ec6f101a2 0x6ac07584c1101a) (w 0x3be17a832b01d2 0x65e13f81970619 0x211c089879704c9 0x1141d88065025e))))) (q (q (q (q (w 0x2042032c19901d2 0x3402f80690ea6 0x30c0284199808a 0x54e0a9822e8357) (w 0x5dc06882ed061d 0x2740c441ad8e76 0xd64241409d831e 0x22e045825f06ba)) (q (w 0x23c284872d0cf5 0x62621f832f007a 0x634185807f0b31 0x10433982eb0302) (w 0x1240d3848680ff 0x1afc07d83310022 0x1e403f866301ce 0x58c056857d0b8a))) (q (q (w 0x147418d808b0b9a 0x18142c4818908fe 0x394268861b05a6 0x10842fc86890caa) (w 0x10433983e5087e 0x81c0e940118cf2 0x1914164871d02d6 0x441fd82410cbe)) (q (w 0x17e434486550c52 0xdfc00086750842 0x104339843f07ca 0xdfc041833b0cf2) (w 0x4633586570cf2 0x1bcc17d81c50931 0x17342ce81830c66 0xc2c06885d88093)))) (q (q (q (w 0xef4045c2eb0236 0x34621b844b0cc6 0x5ae1ac83570905 0x148419784490079) (w 0x22c235833e8303 0x198c175827f0226 0x1c741e28585062a 0x190c322832d0d8a)) (q (w 0x274068885d0e42 0x1044339865f031e 0x2d405b83b507c6 0x14ac00180f70ce2) (w 0x85a045c5210a32 0x1243b6864500ee 0x14841f2843f106e 0x11fc24f84b309a2))) (q (q (w 0xb1421c40778302 0x60420982af045a 0x12cc24f847f02d6 0x135a04ec51909a2) (w 0x124308864310c6 0xed41f181550b96 0x148403b809d016a 0x11fc0b581810cae)) (q (w 0x146426884b3093e 0x190c13585ca8093 0x11141f4824108b6 0x22c33a847f0092) (w 0x19ac32b85210a32 0x2172008c6770022 0xed422585850e3e 0xcec008404987c6)))))))) (q (q (q (q (q (q (q (w 0x1fa008c6570506 0x1954314866301ca 0x17e42bb880f0992 0xf9421f833b0842) (w 0x195c33580410ce6 0x19e41bf80830022 0x1cb43b540778cee 0x1da01ec08f007a)) (q (w 0xfda03bc6570506 0x11743fb8355002e 0x19d4259847f0c3a 0x14ac1dd80030106) (w 0xf8c1e140178a42 0x19c405a83b500ff 0x182442e8449002e 0x18cc31c869f0d9e))) (q (q (w 0xcec06840178a32 0x1ad42ea869f10ba 0xed41f180490786 0x197c33880b5016e) (w 0x14c433a82af0006 0x14ac32b80170af6 0x1dc33585210a32 0x1fa00bc6770022)) (q (w 0x19d40018671016a 0x190c36286910af6 0x195c00b83b70482 0x1dc28c852b0022) (w 0xe32b82830cee 0x65a008c1850ce5 0xc2a00bc0e90656 0xc2a03bc1770236)))) (q (q (q (w 0x17c097407f84c2 0xbac00b408b8226 0x8c33c40178cd6 0xbac1868297002e) (w 0x19d428e866b01d2 0x37a00bc65f0016 0x5c2a98679087e 0x19ac001865f02c6)) (q (w 0x3200bc65707ca 0x5c3ae80770116 0x594074804505d6 0x197a00bc66b0006) (w 0xc2a011c6710196 0x18f401181770eca 0xc6c201804d0dde 0x3a400b86710a3e))) (q (q (w 0x19ac17580030cae 0x19ac00180110676 0x10c40d481de8023 0x1e3200bc32b0592) (w 0xdfc195801700ca 0x45a00bc66b0cf2 0x14641388005055a 0x214c26a81a7065e)) (q (w 0x214c26a80b10882 0x1a2c34d8207059e 0x16b4347869f0c06 0x39c2c585890b1a) (w 0x110432b815707ca 0x4422c80170cc6 0x197a011c6750006 0x195c0ab83e501be))))) (q (q (q (q (w 0x116400b86630882 0x962026c0030022 0x19540df818b0412 0x3ec01f804300d2) (w 0x183c26a800f0162 0xb3c1ec8509009a 0xf94073868b040e 0x198c220865702ae)) (q (w 0x5c33580e9008a 0x8c33a801108b2 0x14ba007c0030016 0x20dc00284d9055a) (w 0xfe442985190a42 0x1cb434885f90c92 0x19d400785e30d1e 0x55c1f280e70016))) (q (q (w 0x5c33184410cae 0x16001801108b2 0x1433880b50055 0x39c00180170a32) (w 0x110432b83e508b2 0x1619d80110cc6 0x153a007c3b5060d 0xfc16b80fb0e2e)) (q (w 0x1334107805b061a 0x19c40058823063e 0x39c290844b001e 0x1fc425880410cf2) (w 0xeb402284ff099e 0x53c05680e90aae 0x19ac00182d50cbe 0x4433180050ce6)))) (q (q (q (w 0x48a007c33b0cae 0x83c105830d04fa 0x104411831f099a 0x1fc41f186710016) (w 0x155c1d680e909fe 0x11433580050ce6 0xcec32b800f0006 0x82001c6570506)) (q (w 0x12c403d40058666 0xe641df84e907ea 0x61c0c8865f0caa 0x1084007c61b0bf2) (w 0x19c083843f09a2 0xc33b866b0106 0x9fa008c67906fe 0x13bc16b861b044e))) (q (q (w 0x19541cc8243091e 0x19d425281070322 0x13441bf843f0002 0x1a1c0fe83ce802f) (w 0x14c00681a50186 0x19d4252801700ba 0xdfc21f86770002 0x4400bc0030cf2)) (q (w 0x7cc0df40118cd6 0x19c02280690012 0x3bc00180e90656 0x1b42010c37f0cd6) (w 0x15040448367073a 0x414061800d0346 0xdfc3c6800b06ea 0x49c13f40238006)))))) (q (q (q (q (q (w 0xf3408f81f705ca 0x14c07e800d0142 0x8941bf802300ba 0x84001878d030e) (w 0x19ac33c80110656 0x6b4071811a8043 0xe643e440238e76 0x197c32a840b00e2)) (q (w 0xc0a681870322 0x198c2598441020e 0xc00086ad0cea 0x5e407b86748057) (w 0x16403886550966 0x1bbc2fd819d0c7a 0x2e439880c106f6 0x100c1f083b50a32))) (q (q (w 0xc033802b0ce2 0x11642ac8022807f 0x19dc01f865f0a56 0x1952011c66b0042) (w 0x11642ac8195012e 0x61c33883e10cee 0xfc32f80230cc6 0x19c01586710806)) (q (w 0x1464295866b0cee 0x1a02011c0030042 0x10e1f08403089a 0x51401a80d30209) (w 0x31c0a986710726 0x11400180670cbe 0x4240218670806b 0x11042908035030e)))) (q (q (q (w 0x146403386ad0cc6 0x8433580230006 0xffc076811a8047 0x13635680028087) (w 0x14e20183e10ae1 0x19c402cc8390cbd 0x14c21f844700b7 0x16a032c5190006)) (q (w 0x1952034c4030816 0xc356806300ca 0x14c309805a80cb 0x19433185190006) (w 0x17434c800c80a7 0x16e0be86ad04de 0x57c3c383b707d9 0xb7c379869f06ee))) (q (q (w 0xd54319863d05c2 0x102c0a983a508aa 0x148423f81610882 0x433a84a100b2) (w 0xf84338805b0cc6 0x8c02980598006 0x3fa011c66b0042 0x1a7c007405180a2)) (q (w 0x20c16b84d10fb6 0x4840b2827f0cee 0x41408380c3001a 0x19e41bf843f06ea) (w 0x3fa007c00300ce 0x197c1f081870866 0x19c015803f0ce2 0xb0a015c00f0006))))) (q (q (q (q (w 0x198c0b28035030e 0x3c0158677009a 0x3e335800300ce 0x1e0a015c19f0019) (w 0x1a429886330d3e 0x19dc00b85190a42 0x10fc007866b0006 0x9fc0e6802a802f)) (q (w 0xae163822b0f2e 0x1a1c09a84b10165 0x184201fc5fb006b 0x130c0434035806a) (w 0xfca026c79705fa 0x128401f803506d2 0x13413f81c108fe 0x2fc216839d00e6))) (q (q (w 0x6843c6802b07ea 0x19d409581e50a3a 0xdd43eb883900b6 0xc33c837f0002) (w 0x79402c83968057 0x1a43eb883900b6 0xb201ac5190006 0x2ac18185e1026e)) (q (w 0x19fc01a867107c2 0x18e4347869f0d9e 0x148403485310c66 0x10fc00b802b0a32) (w 0x3c011866b0006 0x1bc3cb830a801f 0xdc3c9401784c2 0xbac13f830b04c2)))) (q (q (q (w 0x16c3354023830e 0xae33c837f0006 0x19ac22c85590085 0xabc32f852b0006) (w 0x4c2015c00f0056 0x118433883f5019e 0x80c32485ff012a 0x1e5c1cc815b0cfe)) (q (w 0x25c187865505ae 0xa5c22c85590e56 0xac331843f0cee 0xabc32f81870a56) (w 0xc335800f0022 0xae34c879e8023 0xec413080170131 0x2ac0ad865500c6))) (q (q (w 0x198c015867107c2 0x61c00882970046 0x3c01082af0cbe 0x142007c0030cd6) (w 0x4606781730eba 0x4fc00bc5950435 0x1405f827f0282 0x111c00686790242)) (q (w 0x41c082865f0186 0x2ac338801106ea 0x19c21f800f02e2 0x5ec32a40118006) (w 0x4600180670022 0x197c33880cf0209 0x198c0ae83910156 0x3c00180670022))))))) (q (q (q (q (q (q (w 0x33c34281008023 0x860b986710eba 0x4600782810021 0x115433c80bf002d) (w 0x9fc16b8141027e 0x30c0068121000a 0x19c0818105020e 0x441f08671087e)) (q (w 0xc00783910cc6 0x19e2002c00f0502 0x8433180270ec2 0xf8433880050cbe) (w 0x1600780030022 0x5fc43a81ab020d 0x5341478662801f 0x41c0c98655048a))) (q (q (w 0x524007866b0546 0x5a432f80670cee 0x3e00180050ce6 0x19c00284df0ce5) (w 0x4c33140118006 0x197c03386ab002f 0xc002867302d2 0x3c33880110cd6)) (q (w 0x462ab80f4801f 0x4e413f82f3037d 0x19c400580d30242 0x198c0b4865f0026) (w 0x414008866b0d56 0xc0338811003e 0x3c02280050ce6 0xe00286730062)))) (q (q (q (w 0x19aa002c42506fd 0x1e82005c6790082 0xf94339400f80be 0x540b382628023) (w 0x21417781248027 0x3841c7401584fe 0x7e0908123010a 0x8600182b904ed)) (q (w 0x125416d82670a25 0x20a4053803b054e 0x1f41cb804b0d3a 0x145c1f38521087e) (w 0x8e00183b502de 0x9ea013c0030595 0xc13c402b8006 0xd600182be805b))) (q (q (w 0x36a01bc00304e9 0xc064403b8006 0x10600180dc807f 0x1032021c0030511) (w 0xc36d404b8006 0x1460018276809b 0xe8a029c00308d9 0xc11840598006)) (q (w 0x176001847280b7 0x11f202fc00304cd 0xc23340638006 0x1a6001848c80cb) (w 0x125a037c0030925 0xc24d40718006 0x1de00184ba80e7 0x9203dc0030179))))) (q (q (q (q (w 0xc1a540258006 0x21e00182aa810b 0xba2044c00309ed 0xc1e8408b8006) (w 0x26600181f4811f 0x106204ec0030835 0xc06240a18006 0x2ae00180cc814f)) (q (w 0xb02056c00301a9 0xc06b40b18006 0x1ae001806a8167 0x43200cc0030031) (w 0xc01940b58006 0x2de00184688067 0x36201cc0030071 0xc03a40b98006))) (q (q (w 0x15e001805680eb 0x137205ec00302b1 0xc0a540bf8006 0x198c03386aa8007) (w 0xdfc33c40c18cae 0x316075801e8187 0x32063c0010185 0x1ce035807300ea)) (q (w 0x1ac32b8677018a 0x4338407580ae 0x1a4053800c818b 0x23432f4069817a) (w 0x3ac00f8069011b 0x15c0358677076a 0xf8c06380bd0146 0x48a034c075018a)))) (q (q (q (w 0x19ac07480590226 0x1a402b806b01d6 0x3dc00f40698cee 0x7e02b806b00e6) (w 0x14c05982f1028d 0x6c024865f0cc6 0x3140348057017a 0x6e00f8657018e)) (q (w 0x197a00fc0f30ce5 0x6405886570126 0x6c02b82970cd6 0xa5c016401b818a) (w 0x1f420186350146 0x15e18d8521087e 0x1a605180ab0119 0x15a035c5a70119))) (q (q (w 0x15e18d851707c2 0x31402b84290035 0x6433540738066 0x23603980758cae) (w 0x198c06183c10ce5 0xc404680010ce2 0x1cc33540938036 0x1954058807e80e7)) (q (w 0x5340b1816d0cbe 0x2340c2867300ae 0x19c4039808b0126 0xc400f40578002) (w 0x30c00d80570cee 0x60008671011a 0x6e04480650019 0x3200fc0650251)))))) (q (q (q (q (q (w 0xaa01fc03f0082 0x6a015c041016a 0x15e089812100ba 0xe001889104fe) (w 0x7e000801f0041 0x3402080b5006d 0xc03040218112 0x19c4026803780ee)) (q (w 0x10633c831b0cae 0x44c08580450265 0x9fc0378142809b 0x7e4031807b0526) (w 0x40c05f805b009a 0x17c2e5404d815a 0x26c2fd84db097e 0x20a434a869d0f96))) (q (q (w 0x100c1f0807d012a 0x11fc0268671076a 0x145432b8521087e 0x433580330cea) (w 0x2262020c0410cee 0x13cc092404d8226 0x94010854300aa 0x8202ec04500ba)) (q (w 0x13ec27f80550a72 0x1740858233024a 0xfd41bf827f008a 0x39c18280bb0726) (w 0xc13f866305ae 0x15c335816f0022 0x21c007405f86fe 0x11402e810b024a)))) (q (q (q (w 0x19dc02f867880bb 0xfd41e6405f8082 0xec0168297072e 0x19c4201802280c3) (w 0x5bc100865f00c2 0x148433a866b0a2a 0x10fc020801100be 0xe432b40238002)) (q (w 0x106011835b0073 0x1a1202fc31b0ce2 0x197c0b980ff022a 0x1a420082010cc6) (w 0x195c1da840307c2 0x113c290843f0ce2 0x10433582870002 0x2ea011c02300be))) (q (q (w 0xc3433182d701ce 0x2643af814d07ea 0x12c2a9878d013a 0x195c00886770cf2) (w 0x2a2020c0230032 0x1ae41ee828b0562 0x2443f0860f0d3a 0x148421f81630816)) (q (w 0x6432b405f8a2a 0xa2c158819a80c3 0xe5c35c869d01ce 0x197c0b1840b00be) (w 0x4433a85150142 0x10fc020852100c2 0x106000802305ea 0x197c2d38163013d))))) (q (q (q (q (w 0x1e4c12b801e80bf 0x2c40bb856301d2 0x19c4052866300be 0x10fc02080610cee) (w 0xda00fc0230032 0x8e32b8679015a 0x75201bc0010ce9 0x1f6c0e286450e3a)) (q (w 0xbe40ba404186c2 0x9410a804105b2 0x10ec22f859f07ea 0x6242fc861b041a) (w 0x10fc24f84d10842 0x19e4038865f0066 0x13842af80230022 0x8e3358037003e))) (q (q (w 0x4270812d0011 0x23c02d8129003a 0xa1c0008657015a 0x19c400f866b0046) (w 0xa5c22d40098636 0x80432f803b005a 0x4401b85150cd6 0x148400f843f0072)) (q (w 0xcc34a401d8012 0xdc259866b0ce2 0x10fc004801d0102 0x127c01e4009803e) (w 0x10c2da8640803b 0x198c073809100f2 0x197c0b180570f02 0xdc33c8011010a)))) (q (q (q (w 0xbd400f843f0cae 0xd1a011c0090032 0x118c32a8393009e 0x4b419685f90d12) (w 0x138421f801d0842 0x197c0b180010d4e 0x28433c804b0036 0x7c32b80370022)) (q (w 0x6e01180090032 0x12cc05087bd0cbd 0x18400880370a2a 0x1484004801f087e) (w 0x76061801b8036 0x197c34a80970c49 0xdc25987bd0ce2 0x14ac270843f0ab2))) (q (q (w 0x184008844f0a42 0x7c004801b003a 0x18a004c6730002 0x1b415a4011809a) (w 0x3a42ab818f0162 0x7601f85ce8037 0x9400e811900b9 0xec32f401d8aa2)) (q (w 0x7e14b82a9005a 0x5609080550029 0x3402d811d00dd 0x360158021007e) (w 0x8e0a380b30059 0x8e011804d00a5 0x224405c802700a1 0x3e440040258046))))))))) (q (q (q (q (w 0x11428082d1099a 0x9e0008009075a 0x59401380350041 0x3a400481850aae) (w 0x16002801c804f 0x5600880150019 0x21c0cc800f02a1 0x1a8c2df83f5046e)) (q (w 0x145400f80150cc6 0xdc02280050cf2 0x2401982f50062 0x1aac00b8670800b) (w 0xc40b480670cbe 0x3e32b80050012 0x1ac23780250cc5 0x19c418d83b507c6))) (q (q (w 0xc4002800f01e2 0x9c33540058012 0x24018800b0a56 0x10443e0400f800a) (w 0x19c433183e30b4e 0x61428a865f00ea 0x19ac33c80190036 0xdc22c800f0026)) (q (w 0x19dc00280090062 0x840268058800b 0x1a007c2eb028e 0x43c10f84b50632) (w 0x188409d813d0222 0x192c323832f05fe 0x1344190837d06c2 0xcc33a80050106)))) (q (q (q (w 0xb7422580850cbe 0x2dc32b80e70016 0x19c40018663084a 0x400486790636) (w 0x10e2001c0090062 0x44006814705ae 0xbd400f80470cc6 0xc2958675000a)) (q (w 0x8e402840078002 0x116c3c182970c86 0xc25985150a42 0x2e0008675000a) (w 0x2c225800f0cc5 0x1d2003c0070cd6 0x116c3c1876d005e 0x12cc290844b0092))) (q (q (w 0x19d424f80030302 0xa2005c001000a 0x19ac0fd86430476 0x22442f9843906da) (w 0x197c01182d705d6 0x198c06083e3015e 0x240c0849f0016 0x1400184b30a42)) (q (w 0x1c33883b50cea 0x480310002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h60 h63 h64 h75 h91 h100 h108 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2695339 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1104 85),Z2340,Z3763⟩,⟨Z335,(R u28 Z1405 28),Z2541,Z335⟩,⟨(R (R Z613 u75 75) u108 108),Z1640,Z2911,(R (R Z613 u75 75) u108 108)⟩,⟨Z811,(R u101 Z1985 101),Z3410,Z811⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1143 21),Z2365,Z3829⟩,⟨(R (R (R Z455 u75 75) u89 89) u105 105),Z1511,(R u51 Z2651 51),(R (R (R Z455 u75 75) u89 89) u105 105)⟩,⟨Z671,(R u100 Z1750 100),(R u63 (R u57 Z3106 57) 63),Z671⟩,⟨Z898,Z2045,Z3508,Z898⟩⟩,⟨⟨Z146,Z1199,(R u43 Z2389 43),Z3881⟩,⟨Z488,Z1538,Z2790,Z488⟩,⟨Z760,(R (R u100 Z1866 100) u108 108),(R (R Z3207 u122 122) u125 125),Z760⟩,⟨Z936,Z2139,Z3615,Z936⟩⟩,⟨⟨Z184,Z1228,(R Z2459 u64 64),Z3972⟩,⟨Z507,(R u63 Z1573 63),Z2859,Z507⟩,⟨Z789,(R u101 Z1932 101),Z3317,Z789⟩,⟨Z1022,(R u43 Z2224 43),Z3716,Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1108 85),Z2344,Z3778⟩,⟨(R Z352 u69 69),(R (R u28 (R Z1416 u27 27) 28) u60 60),Z2580,(R Z352 u69 69)⟩,⟨(R (R Z617 u92 92) u108 108),Z1648,(R u57 Z2924 57),(R (R Z617 u92 92) u108 108)⟩,⟨Z816,(R u101 Z1996 101),Z3432,Z816⟩⟩,⟨⟨Z88,(R u85 Z1157 85),Z2369,Z3840⟩,⟨Z466,Z1516,Z2686,Z466⟩,⟨Z694,Z1755,(R u63 (R u57 Z3118 57) 63),Z694⟩,⟨Z920,(R u100 Z2050 100),Z3525,Z920⟩⟩,⟨⟨(R Z164 u36 36),Z1215,(R u63 (R u43 Z2399 43) 63),Z3885⟩,⟨Z495,Z1542,(R Z2802 u117 117),Z495⟩,⟨Z774,(R (R u100 Z1870 100) u108 108),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z774⟩,⟨Z968,Z2161,Z3635,Z968⟩⟩,⟨⟨Z188,Z1288,Z2465,Z4068⟩,⟨(R u43 Z521 43),(R u91 Z1584 91),(R Z2880 u64 64),(R u43 Z521 43)⟩,⟨Z793,(R u101 Z1937 101),Z3322,Z793⟩,⟨(R Z1037 u92 92),(R u37 Z2281 37),Z3722,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1112 85),Z2348,Z3786⟩,⟨Z401,(R u85 Z1475 85),(R (R Z2591 u113 113) u122 122),Z401⟩,⟨Z622,(R Z1657 u92 92),(R u57 Z2928 57),Z622⟩,⟨Z820,Z2009,Z3451,Z820⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1169 85),Z2374,Z3868⟩,⟨Z473,Z1520,Z2753,Z473⟩,⟨Z723,(R u51 (R u43 Z1785 43) 51),(R Z3181 u64 64),Z723⟩,⟨Z925,(R u100 Z2056 100),Z3569,Z925⟩⟩,⟨⟨Z175,Z1220,(R (R Z2429 u107 107) u127 127),Z3903⟩,⟨Z499,Z1546,(R u63 (R u51 Z2811 51) 63),Z499⟩,⟨Z780,(R u101 Z1895 101),Z3304,Z780⟩,⟨Z989,(R (R Z2168 u105 105) u122 122),Z3668,Z989⟩⟩,⟨⟨Z288,Z1313,Z2477,(R (R Z4121 u60 60) u124 124)⟩,⟨Z565,(R u91 Z1596 91),Z2899,Z565⟩,⟨Z797,Z1957,Z3328,Z797⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2311 101),Z3739,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1131 21),Z2358,Z3823⟩,⟨Z405,Z1501,(R (R u51 Z2616 51) u59 59),Z405⟩,⟨Z648,Z1732,(R u57 Z2953 57),Z648⟩,⟨Z825,Z2031,Z3463,Z825⟩⟩,⟨⟨(R u65 Z127 65),Z1187,(R u43 Z2383 43),Z3876⟩,⟨Z478,Z1532,Z2767,Z478⟩,⟨Z746,(R u100 Z1854 100),Z3199,Z746⟩,⟨(R Z930 u81 81),(R u57 (R u43 Z2080 43) 57),Z3609,(R Z930 u81 81)⟩⟩,⟨⟨(R u100 Z180 100),Z1224,Z2435,Z3940⟩,⟨Z503,(R u63 Z1557 63),(R u63 (R u51 Z2823 51) 63),Z503⟩,⟨Z785,(R u37 Z1910 37),(R (R Z3311 u124 124) u127 127),Z785⟩,⟨(R u28 Z1007 28),(R (R u43 Z2193 43) u59 59),Z3710,(R u28 Z1007 28)⟩⟩,⟨⟨Z309,(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2484 u108 108),(R (R Z4165 u60 60) u124 124)⟩,⟨(R u28 Z585 28),(R u28 Z1611 28),Z2907,(R u28 Z585 28)⟩,⟨Z807,(R u37 Z1962 37),Z3339,Z807⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2332,Z3758,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1105 85),Z2341,Z3764⟩,⟨Z344,(R u28 Z1406 28),Z2562,Z344⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),Z1641,(R u57 Z2915 57),(R (R (R Z614 u75 75) u92 92) u108 108)⟩,⟨Z812,(R u101 Z1986 101),Z3412,Z812⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1144 21),Z2366,Z3830⟩,⟨Z459,Z1512,(R u51 Z2654 51),Z459⟩,⟨Z681,(R u100 Z1752 100),(R u57 Z3111 57),Z681⟩,⟨Z899,Z2046,Z3519,Z899⟩⟩,⟨⟨Z152,Z1201,(R u63 Z2392 63),Z3882⟩,⟨Z489,Z1539,Z2794,Z489⟩,⟨(R Z771 u75 75),(R u100 Z1867 100),(R (R Z3209 u122 122) u125 125),(R Z771 u75 75)⟩,⟨(R u51 Z943 51),Z2140,Z3619,(R u51 Z943 51)⟩⟩,⟨⟨(R u100 Z185 100),Z1231,(R Z2460 u64 64),(R (R Z3978 u60 60) u124 124)⟩,⟨Z510,(R Z1574 u27 27),Z2862,Z510⟩,⟨Z790,(R u101 Z1933 101),Z3318,Z790⟩,⟨Z1027,(R u43 Z2227 43),Z3718,Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1109 85),Z2345,Z3780⟩,⟨Z353,(R u21 Z1449 21),(R (R Z2588 u113 113) u122 122),Z353⟩,⟨Z618,(R Z1653 u92 92),(R u57 Z2925 57),Z618⟩,⟨Z817,(R u101 Z1997 101),Z3433,Z817⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1159 85),Z2371,Z3854⟩,⟨Z469,Z1517,(R u100 Z2689 100),Z469⟩,⟨Z697,(R Z1763 u97 97),Z3158,Z697⟩,⟨Z922,Z2052,Z3557,Z922⟩⟩,⟨⟨Z172,Z1216,(R u63 (R u43 Z2401 43) 63),Z3886⟩,⟨Z496,Z1543,(R Z2803 u117 117),Z496⟩,⟨(R Z775 u75 75),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z775 u75 75)⟩,⟨(R u91 Z970 91),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3661,(R u91 Z970 91)⟩⟩,⟨⟨Z262,(R u28 Z1289 28),Z2469,(R (R Z4076 u60 60) u124 124)⟩,⟨(R u43 Z525 43),(R u91 Z1585 91),(R Z2881 u64 64),(R u43 Z525 43)⟩,⟨Z794,(R u101 Z1939 101),Z3323,Z794⟩,⟨(R Z1039 u92 92),(R u37 Z2296 37),Z3724,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1128,Z2351,Z3787⟩,⟨Z402,(R u85 Z1481 85),(R (R Z2592 u113 113) u122 122),Z402⟩,⟨(R Z644 u5 5),(R Z1658 u92 92),(R (R u57 Z2929 57) u59 59),(R Z644 u5 5)⟩,⟨Z821,Z2011,Z3452,Z821⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1170 85),Z2375,Z3873⟩,⟨Z474,Z1527,Z2764,Z474⟩,⟨Z724,(R u100 Z1798 100),(R Z3182 u64 64),Z724⟩,⟨Z926,Z2061,Z3570,Z926⟩⟩,⟨⟨(R u100 Z176 100),Z1221,(R (R Z2431 u107 107) u127 127),Z3909⟩,⟨Z500,Z1550,(R u51 Z2812 51),Z500⟩,⟨Z781,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3305,Z781⟩,⟨(R u28 Z991 28),(R (R Z2169 u108 108) u122 122),Z3670,(R u28 Z991 28)⟩⟩,⟨⟨(R Z295 u69 69),Z1331,Z2481,(R (R Z4138 u60 60) u124 124)⟩,⟨Z566,(R Z1603 u127 127),Z2900,Z566⟩,⟨Z804,Z1958,Z3331,Z804⟩,⟨(R u85 Z1060 85),(R (R Z2325 u105 105) u125 125),Z3742,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1133 21),Z2359,Z3826⟩,⟨(R u1 Z408 1),Z1504,(R (R u51 Z2618 51) u59 59),(R u1 Z408 1)⟩,⟨Z654,(R (R Z1734 u33 33) u36 36),(R u57 Z2954 57),Z654⟩,⟨Z827,(R u100 Z2042 100),Z3467,Z827⟩⟩,⟨⟨(R u65 Z130 65),Z1191,(R u63 Z2385 63),Z3877⟩,⟨Z479,Z1533,Z2768,Z479⟩,⟨Z747,(R u100 Z1860 100),Z3204,Z747⟩,⟨(R Z932 u81 81),Z2117,Z3611,(R Z932 u81 81)⟩⟩,⟨⟨Z181,Z1225,(R Z2456 u64 64),Z3946⟩,⟨Z504,(R u63 Z1562 63),(R u63 (R u51 Z2824 51) 63),Z504⟩,⟨Z786,(R u37 Z1911 37),(R (R Z3312 u124 124) u127 127),Z786⟩,⟨Z1012,(R (R u43 Z2194 43) u59 59),Z3712,Z1012⟩⟩,⟨⟨(R Z323 u5 5),(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2486 u108 108),(R Z323 u5 5)⟩,⟨Z587,(R Z1630 u64 64),Z2908,Z587⟩,⟨Z808,(R u37 Z1969 37),Z3341,Z808⟩,⟨Z1076,Z2333,Z3759,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1106 85),Z2342,Z3775⟩,⟨Z346,(R u28 Z1408 28),Z2563,Z346⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),Z1646,(R u57 Z2917 57),(R (R (R Z615 u75 75) u92 92) u108 108)⟩,⟨Z813,(R u101 Z1987 101),Z3424,Z813⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1145 21),Z2367,Z3833⟩,⟨Z462,Z1513,Z2660,Z462⟩,⟨Z692,(R u100 Z1753 100),(R u57 Z3112 57),Z692⟩,⟨Z901,(R u100 Z2048 100),Z3521,Z901⟩⟩,⟨⟨Z155,Z1202,(R u63 (R u43 Z2394 43) 63),Z3883⟩,⟨Z491,Z1540,Z2796,Z491⟩,⟨(R Z772 u75 75),(R (R u100 Z1868 100) u108 108),(R Z3210 u122 122),(R Z772 u75 75)⟩,⟨(R (R Z957 u17 17) u27 27),Z2141,Z3620,(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨(R u100 Z186 100),(R u57 Z1245 57),(R Z2461 u64 64),(R (R Z4031 u60 60) u124 124)⟩,⟨(R u43 Z516 43),(R u91 Z1580 91),Z2869,(R u43 Z516 43)⟩,⟨Z791,(R u101 Z1934 101),Z3319,Z791⟩,⟨Z1031,(R u43 Z2230 43),Z3719,Z1031⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1110 85),Z2346,Z3783⟩,⟨Z399,(R u21 Z1458 21),(R (R Z2589 u113 113) u122 122),Z399⟩,⟨Z619,(R Z1654 u92 92),(R u57 Z2926 57),Z619⟩,⟨Z818,(R u101 Z1998 101),Z3439,Z818⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1166 85),Z2372,Z3861⟩,⟨Z471,Z1518,(R u100 Z2692 100),Z471⟩,⟨Z702,Z1765,(R Z3179 u64 64),Z702⟩,⟨Z923,(R u100 Z2054 100),Z3564,Z923⟩⟩,⟨⟨Z173,Z1217,Z2412,Z3896⟩,⟨Z497,Z1544,(R Z2804 u117 117),Z497⟩,⟨Z777,(R u101 Z1889 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z777⟩,⟨(R u91 Z979 91),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3665,(R u91 Z979 91)⟩⟩,⟨⟨Z284,(R u28 Z1290 28),Z2471,Z4115⟩,⟨(R u43 Z530 43),Z1587,(R Z2883 u64 64),(R u43 Z530 43)⟩,⟨Z795,(R u101 Z1940 101),Z3325,Z795⟩,⟨(R Z1040 u92 92),Z2299,Z3733,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1129,Z2354,Z3789⟩,⟨Z403,(R (R Z1496 u89 89) u125 125),(R u51 Z2606 51),Z403⟩,⟨Z645,Z1712,(R u57 Z2951 57),Z645⟩,⟨Z822,Z2019,Z3454,Z822⟩⟩,⟨⟨(R u65 Z118 65),Z1180,Z2379,Z3874⟩,⟨Z475,Z1529,Z2765,Z475⟩,⟨Z725,(R (R (R Z1817 u97 97) u107 107) u115 115),Z3183,Z725⟩,⟨Z927,(R u57 (R u43 Z2067 43) 57),Z3587,Z927⟩⟩,⟨⟨(R u100 Z177 100),Z1222,(R (R Z2433 u107 107) u127 127),(R (R Z3915 u60 60) u124 124)⟩,⟨Z501,Z1551,(R u63 Z2814 63),Z501⟩,⟨Z783,(R u37 Z1906 37),Z3306,Z783⟩,⟨(R u28 Z994 28),(R u43 Z2179 43),Z3707,(R u28 Z994 28)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1335 u89 89) u92 92),(R Z2482 u108 108),(R (R Z4145 u60 60) u124 124)⟩,⟨(R u28 Z571 28),Z1606,Z2901,(R u28 Z571 28)⟩,⟨Z805,(R u37 Z1959 37),Z3333,Z805⟩,⟨(R u85 Z1062 85),Z2329,Z3746,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1140 21),Z2361,Z3827⟩,⟨Z429,Z1506,Z2647,Z429⟩,⟨Z656,(R (R Z1735 u33 33) u36 36),(R u57 Z2955 57),Z656⟩,⟨Z883,(R u100 Z2043 100),Z3501,Z883⟩⟩,⟨⟨(R Z139 u75 75),Z1193,(R u43 Z2387 43),Z3878⟩,⟨Z480,Z1536,Z2770,Z480⟩,⟨Z749,(R u100 Z1863 100),(R (R Z3205 u122 122) u125 125),Z749⟩,⟨(R Z933 u81 81),Z2128,Z3613,(R Z933 u81 81)⟩⟩,⟨⟨(R u100 Z182 100),Z1226,Z2457,Z3950⟩,⟨Z505,(R u63 Z1563 63),Z2842,Z505⟩,⟨Z787,(R u37 Z1913 37),(R (R Z3313 u124 124) u127 127),Z787⟩,⟨Z1018,(R (R u43 Z2195 43) u59 59),Z3713,Z1018⟩⟩,⟨⟨Z331,(R u123 (R u91 Z1385 91) 123),(R Z2487 u108 108),Z331⟩,⟨Z602,Z1635,Z2909,Z602⟩,⟨Z809,(R u37 Z1970 37),Z3353,Z809⟩,⟨(R u21 Z1080 21),Z2335,Z3761,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1107 85),Z2343,Z3776⟩,⟨(R Z349 u69 69),(R u28 Z1411 28),Z2565,(R Z349 u69 69)⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),Z1647,(R u57 Z2923 57),(R (R (R Z616 u75 75) u92 92) u108 108)⟩,⟨Z815,(R u101 Z1995 101),Z3430,Z815⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1156 85),Z2368,Z3835⟩,⟨Z463,Z1515,(R u100 Z2685 100),Z463⟩,⟨Z693,(R u100 Z1754 100),(R u63 (R u57 Z3117 57) 63),Z693⟩,⟨Z903,(R u100 Z2049 100),Z3524,Z903⟩⟩,⟨⟨Z158,Z1213,(R u43 Z2395 43),Z3884⟩,⟨Z492,Z1541,Z2797,Z492⟩,⟨(R Z773 u75 75),(R (R u100 Z1869 100) u108 108),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z773 u75 75)⟩,⟨(R u91 Z967 91),Z2142,Z3632,(R u91 Z967 91)⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z1256 u17 17) u27 27),Z2464,(R (R Z4047 u60 60) u124 124)⟩,⟨(R u43 Z519 43),Z1582,Z2875,(R u43 Z519 43)⟩,⟨Z792,(R u101 Z1936 101),Z3321,Z792⟩,⟨(R Z1036 u92 92),Z2236,Z3721,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1111 85),Z2347,Z3784⟩,⟨Z400,(R u21 Z1467 21),(R Z2590 u113 113),Z400⟩,⟨Z621,(R Z1655 u92 92),(R u57 Z2927 57),Z621⟩,⟨Z819,(R u101 Z1999 101),Z3446,Z819⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1167 85),Z2373,Z3866⟩,⟨Z472,Z1519,(R (R Z2695 u115 115) u124 124),Z472⟩,⟨Z715,(R u51 (R u43 Z1782 43) 51),(R Z3180 u64 64),Z715⟩,⟨Z924,(R u100 Z2055 100),Z3566,Z924⟩⟩,⟨⟨(R u100 Z174 100),Z1219,Z2417,Z3897⟩,⟨Z498,Z1545,Z2806,Z498⟩,⟨Z778,(R u101 Z1891 101),(R u63 (R Z3237 u59 59) 63),Z778⟩,⟨(R (R Z985 u81 81) u115 115),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3666,(R (R Z985 u81 81) u115 115)⟩⟩,⟨⟨Z287,(R u28 Z1300 28),Z2476,Z4116⟩,⟨(R Z533 u27 27),(R u91 Z1591 91),(R Z2884 u64 64),(R Z533 u27 27)⟩,⟨Z796,(R u101 Z1941 101),Z3327,Z796⟩,⟨(R Z1041 u92 92),(R u101 Z2304 101),Z3735,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1130 21),Z2356,Z3791⟩,⟨Z404,Z1500,(R (R u51 Z2615 51) u59 59),Z404⟩,⟨Z647,Z1729,(R u57 Z2952 57),Z647⟩,⟨Z823,Z2025,Z3458,Z823⟩⟩,⟨⟨(R u65 Z126 65),Z1182,Z2382,Z3875⟩,⟨Z477,Z1530,Z2766,Z477⟩,⟨Z730,(R u100 Z1850 100),Z3198,Z730⟩,⟨Z929,(R u57 (R u43 Z2076 43) 57),Z3608,Z929⟩⟩,⟨⟨Z178,Z1223,(R (R Z2434 u107 107) u127 127),(R (R Z3937 u60 60) u124 124)⟩,⟨Z502,Z1553,(R u63 Z2815 63),Z502⟩,⟨Z784,(R u37 Z1907 37),Z3310,Z784⟩,⟨(R u28 Z997 28),(R (R u43 Z2191 43) u59 59),Z3708,(R u28 Z997 28)⟩⟩,⟨⟨Z300,(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2483 u108 108),(R (R Z4162 u60 60) u124 124)⟩,⟨(R u28 Z573 28),Z1609,Z2906,(R u28 Z573 28)⟩,⟨Z806,(R u37 Z1961 37),Z3337,Z806⟩,⟨(R u85 Z1066 85),Z2330,Z3756,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1141 21),Z2362,Z3828⟩,⟨(R u65 Z437 65),Z1507,(R u51 Z2648 51),(R u65 Z437 65)⟩,⟨(R Z668 u69 69),(R u100 Z1749 100),(R u57 Z2956 57),(R Z668 u69 69)⟩,⟨Z896,(R u100 Z2044 100),Z3506,Z896⟩⟩,⟨⟨Z141,Z1197,(R u63 (R u43 Z2388 43) 63),Z3880⟩,⟨Z486,Z1537,Z2771,Z486⟩,⟨Z753,(R (R u100 Z1865 100) u108 108),(R (R Z3206 u122 122) u125 125),Z753⟩,⟨(R Z934 u81 81),Z2138,Z3614,(R Z934 u81 81)⟩⟩,⟨⟨(R u100 Z183 100),Z1227,(R Z2458 u64 64),(R (R Z3958 u60 60) u124 124)⟩,⟨Z506,(R u63 Z1569 63),(R (R (R Z2858 u115 115) u117 117) u127 127),Z506⟩,⟨Z788,(R u37 Z1915 37),(R (R Z3315 u124 124) u127 127),Z788⟩,⟨Z1021,(R (R u43 Z2196 43) u59 59),Z3715,Z1021⟩⟩,⟨⟨Z334,(R (R u91 (R (R Z1388 u75 75) u89 89) 91) u92 92),(R u57 (R u51 Z2490 51) 57),Z334⟩,⟨(R (R Z612 u75 75) u92 92),Z1636,Z2910,(R (R Z612 u75 75) u92 92)⟩,⟨Z810,(R u37 Z1974 37),Z3388,Z810⟩,⟨(R u85 Z1103 85),Z2336,Z3762,(R u85 Z1103 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
