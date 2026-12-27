import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1881065 : Store4 := (node (node (node (node (node (lf 57349) (lf 1777753) (lf 3178845) (lf 57349)) (node (lf 84628054252200188107194376) (lf 56631493189671) (lf 136349911810076) (lf 84628054252200188107194376)) (node (lf 26941055115281) (lf 2039929) (lf 26941055115281) (lf 26941055115281)) (node (lf 1564735) (lf 3195173) (lf 1564735) (lf 1564735))) (node (node (lf 1122313) (lf 16711884953) (lf 3178861) (lf 1122313)) (node (lf 53328528777241) (lf 136904835915945) (lf 2031736) (lf 53328528777241)) (node (lf 1540277) (lf 139104999932092) (lf 1540277) (lf 1540277)) (node (lf 1459212463857246212) (lf 3309875) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 1220629) (lf 139103322218715) (lf 3539321) (lf 1220629)) (node (lf 56628540203047) (lf 974899) (lf 138550545711156) (lf 56628540203047)) (node (lf 135252682399894) (lf 3187075) (lf 135252682399894) (lf 135252682399894)) (node (lf 6241787981) (lf 3309885) (lf 6241787981) (lf 6241787981))) (node (node (lf 47830836387863) (lf 6510321697) (lf 116558433779736) (lf 47830836387863)) (node (lf 163831125229612) (lf 2023543) (lf 126458870415456) (lf 163831125229612)) (node (lf 66524279021593) (lf 3522833) (lf 66524279021593) (lf 66524279021593)) (node (lf 5839167571) (lf 3244363) (lf 5839167571) (lf 5839167571)))) (node (node (node (lf 1409359877) (lf 66526426882073) (lf 3514795) (lf 1409359877)) (node (lf 118757524684936) (lf 108203214782563847118569510) (lf 105563719991326) (lf 118757524684936)) (node (lf 3959857203) (lf 16712122584) (lf 3959857203) (lf 3959857203)) (node (lf 106115691372703) (lf 3227943) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 9739988966106397196292) (lf 8255135771) (lf 3342703) (lf 9739988966106397196292)) (node (lf 29140078370853) (lf 16712016041) (lf 105564391079976) (lf 29140078370853)) (node (lf 12617949332) (lf 778303) (lf 12617949332) (lf 12617949332)) (node (lf 56630687883271) (lf 3473717) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 46731190542357) (lf 1826911) (lf 3359103) (lf 46731190542357)) (node (lf 22542605918217) (lf 811059) (lf 126456051843126) (lf 22542605918217)) (node (lf 35737953558569) (lf 3260675) (lf 35737953558569) (lf 35737953558569)) (node (lf 15906480269) (lf 3547567) (lf 15906480269) (lf 15906480269))) (node (node (lf 47830836371475) (lf 123709823844560) (lf 126454038577176) (lf 47830836371475)) (node (lf 4094009381) (lf 974951) (lf 138553901154406) (lf 4094009381)) (node (lf 3959840795) (lf 3277079) (lf 3959840795) (lf 3959840795)) (node (lf 1744981) (lf 3178833) (lf 1744981) (lf 1744981)))) (node (node (node (lf 4630683653) (lf 136904298930391) (lf 3391845) (lf 4630683653)) (node (lf 1286173) (lf 57731273498665) (lf 1474612) (lf 1286173)) (node (lf 11289668611578937106450) (lf 8389615707) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 96716463925156082222497824) (lf 3408169) (lf 96716463925156082222497824) (lf 96716463925156082222497824))) (node (node (lf 13691388045) (lf 68725718605909) (lf 3506547) (lf 13691388045)) (node (lf 55528088969221) (lf 1639378441399271468) (lf 136350717116456) (lf 55528088969221)) (node (lf 93696104730989123407855638) (lf 14093861976347205419070) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1044953874766020804) (lf 3408183) (lf 1044953874766020804) (lf 1044953874766020804))) (node (node (lf 46731190509573) (lf 6376087639) (lf 105562780467216) (lf 46731190509573)) (node (lf 89464347826474012186542088) (lf 8389599349) (lf 123158187999296) (lf 89464347826474012186542088)) (node (lf 66524279136281) (lf 3547567) (lf 66524279136281) (lf 66524279136281)) (node (lf 5302181903) (lf 3293509) (lf 5302181903) (lf 5302181903))) (node (node (lf 84022336846697872777953286) (lf 55531981545509) (lf 1277980) (lf 84022336846697872777953286)) (node (lf 3288719399) (lf 7986798647) (lf 3288719399) (lf 3288719399)) (node (lf 33539064504349) (lf 3522841) (lf 33539064504349) (lf 33539064504349)) (node (lf 102762974726248130400632852) (lf 3490133) (lf 102762974726248130400632852) (lf 102762974726248130400632852)))) (node (node (node (lf 4764803079) (lf 14564368537) (lf 3359079) (lf 4764803079)) (node (lf 990895282651824268) (lf 136904835916005) (lf 1753174) (lf 990895282651824268)) (node (lf 93091568025198314593337380) (lf 2072701) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12953551024) (lf 3244331) (lf 12953551024) (lf 12953551024))) (node (node (lf 1543675923) (lf 53332555767837) (lf 3408249) (lf 1543675923)) (node (lf 56628003282983) (lf 1648378493358686254) (lf 123157382692916) (lf 56628003282983)) (node (lf 12752183446) (lf 991329) (lf 12752183446) (lf 12752183446)) (node (lf 745551) (lf 3359035) (lf 745551) (lf 745551))) (node (node (lf 116558702772373) (lf 123710025195735) (lf 92369177608216) (lf 116558702772373)) (node (lf 15570641032) (lf 8389566549) (lf 138551351017536) (lf 15570641032)) (node (lf 66524279119913) (lf 3326217) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101206733) (lf 3293511) (lf 15101206733) (lf 15101206733))) (node (node (lf 1253401) (lf 107598678076773038304034852) (lf 105563585773596) (lf 1253401)) (node (lf 1450033) (lf 16712130743) (lf 1450033) (lf 1450033)) (node (lf 139101174472885) (lf 3211553) (lf 139101174472885) (lf 139101174472885)) (node (lf 52232641372183) (lf 3473751) (lf 52232641372183) (lf 52232641372183))))) (node (node (node (node (lf 155653) (lf 53332287348821) (lf 3277149) (lf 155653)) (node (lf 84122707067016) (lf 108203214782563847118798918) (lf 138548935098396) (lf 84122707067016)) (node (lf 12953460905) (lf 113643491687329514818043960) (lf 12953460905) (lf 12953460905)) (node (lf 4362592311) (lf 3227941) (lf 4362592311) (lf 4362592311))) (node (node (lf 22541666164743) (lf 6376104027) (lf 3244397) (lf 22541666164743)) (node (lf 53330676293657) (lf 1908965) (lf 2064508) (lf 53330676293657)) (node (lf 12617949332) (lf 139104060407996) (lf 12617949332) (lf 12617949332)) (node (lf 1459221259950268420) (lf 3375413) (lf 1459221259950268420) (lf 1459221259950268420))) (node (node (lf 46730922074131) (lf 139103322218709) (lf 3187075) (lf 46730922074131)) (node (lf 56628540137479) (lf 1007715) (lf 105565330604086) (lf 56628540137479)) (node (lf 31339772813353) (lf 3195139) (lf 31339772813353) (lf 31339772813353)) (node (lf 6241755205) (lf 3350935) (lf 6241755205) (lf 6241755205))) (node (node (lf 30238247673863) (lf 123709958095064) (lf 117657945423896) (lf 30238247673863)) (node (lf 3288703013) (lf 8121147495) (lf 136354475212896) (lf 3288703013)) (node (lf 4228358203) (lf 3490067) (lf 4228358203) (lf 4228358203)) (node (lf 6107603027) (lf 3260747) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 4630585349) (lf 66526426865689) (lf 3309923) (lf 4630585349)) (node (lf 118757524668552) (lf 135255501365446) (lf 125354929586206) (lf 118757524668552)) (node (lf 3557187603) (lf 16712007896) (lf 3557187603) (lf 3557187603)) (node (lf 12886466718) (lf 3260711) (lf 12886466718) (lf 12886466718))) (node (node (lf 9740061023700435124228) (lf 104576584825608357357961242) (lf 3482023) (lf 9740061023700435124228)) (node (lf 55528357437477) (lf 1908905) (lf 123156577386536) (lf 55528357437477)) (node (lf 30239992635415) (lf 8255299679) (lf 30239992635415) (lf 30239992635415)) (node (lf 1468229558850871302) (lf 3506485) (lf 1468229558850871302) (lf 1468229558850871302))) (node (node (lf 29138736029701) (lf 53332690034775) (lf 3383707) (lf 29138736029701)) (node (lf 57727112241189) (lf 679987) (lf 138550679928886) (lf 57727112241189)) (node (lf 35737953558553) (lf 3293443) (lf 35737953558553) (lf 35737953558553)) (node (lf 5436465223) (lf 3178821) (lf 5436465223) (lf 5436465223))) (node (node (lf 47832446984211) (lf 6913040483) (lf 136349643374616) (lf 47832446984211)) (node (lf 4094009357) (lf 974935) (lf 4094009357) (lf 4094009357)) (node (lf 8254873627) (lf 3375385) (lf 8254873627) (lf 8254873627)) (node (lf 51132995510293) (lf 3375445) (lf 51132995510293) (lf 51132995510293)))) (node (node (node (lf 4630814725) (lf 16711885015) (lf 3457381) (lf 4630814725)) (node (lf 51131384569883) (lf 66527500754985) (lf 1490998) (lf 51131384569883)) (node (lf 1482805) (lf 8389615675) (lf 1482805) (lf 1482805)) (node (lf 106115624304816) (lf 3457321) (lf 106115624304816) (lf 106115624304816))) (node (node (lf 9961593105864873598982) (lf 51133398294557) (lf 3539315) (lf 9961593105864873598982)) (node (lf 10773348923201055662084) (lf 16980484325) (lf 138549740404776) (lf 10773348923201055662084)) (node (lf 93696104703966975552176150) (lf 1024121) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 972891882010476680) (lf 3473719) (lf 972891882010476680) (lf 972891882010476680))) (node (node (lf 46732801187861) (lf 6376054863) (lf 138548129792016) (lf 46732801187861)) (node (lf 89464347826477860678582280) (lf 8121131109) (lf 125357211287616) (lf 89464347826477860678582280)) (node (lf 35737953542185) (lf 3383707) (lf 35737953542185) (lf 35737953542185)) (node (lf 7449862223) (lf 3342661) (lf 7449862223) (lf 7449862223))) (node (node (lf 100615985504407) (lf 107598678076773038304280644) (lf 92369446043676) (lf 100615985504407)) (node (lf 4228259887) (lf 7986667575) (lf 4228259887) (lf 4228259887)) (node (lf 35738221977629) (lf 3277083) (lf 35738221977629) (lf 35738221977629)) (node (lf 102762974708232082422267924) (lf 3539285) (lf 102762974708232082422267924) (lf 102762974708232082422267924)))) (node (node (node (lf 2617434119) (lf 16711950553) (lf 3457383) (lf 2617434119)) (node (lf 999903581552427150) (lf 16712016103) (lf 1835104) (lf 999903581552427150)) (node (lf 93091568025198314593337364) (lf 68726792364093) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1613893) (lf 3260715) (lf 1613893) (lf 1613893))) (node (node (lf 3422724115) (lf 51132995575837) (lf 3449251) (lf 3422724115)) (node (lf 30239321546759) (lf 129757943038128) (lf 125356405981236) (lf 30239321546759)) (node (lf 16510337207) (lf 991297) (lf 16510337207) (lf 16510337207)) (node (lf 181425459019852) (lf 3178813) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 1237015) (lf 123710025162959) (lf 98966247473176) (lf 1237015)) (node (lf 385069) (lf 7852564565) (lf 136353669906516) (lf 385069)) (node (lf 66524279119897) (lf 3211535) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843409) (lf 3342663) (lf 1843409) (lf 1843409))) (node (node (lf 18143619768329) (lf 129757943210180) (lf 123155772080156) (lf 18143619768329)) (node (lf 35737416622121) (lf 16577781975) (lf 35737416622121) (lf 35737416622121)) (node (lf 139101174472861) (lf 3244321) (lf 139101174472861) (lf 139101174472861)) (node (lf 103367511432038939215151174) (lf 3490135) (lf 103367511432038939215151174) (lf 103367511432038939215151174))))) (node (node (node (node (lf 155655) (lf 66526426882133) (lf 3342685) (lf 155655)) (node (lf 972861642219094152) (lf 108203214782563847118798886) (lf 1294366) (lf 972861642219094152)) (node (lf 12953460881) (lf 136905708339416) (lf 12953460881) (lf 12953460881)) (node (lf 4228341815) (lf 3309861) (lf 4228341815) (lf 4228341815))) (node (node (lf 22541666164741) (lf 8255152219) (lf 3342701) (lf 22541666164741)) (node (lf 87046201075363972919820312) (lf 16712016101) (lf 98967321215016) (lf 87046201075363972919820312)) (node (lf 1482900) (lf 1007711) (lf 1482900) (lf 1482900)) (node (lf 1630279) (lf 3391797) (lf 1630279) (lf 1630279))) (node (node (lf 46731190509587) (lf 139103322218701) (lf 3219847) (lf 46731190509587)) (node (lf 10847144912193109417990) (lf 1007667) (lf 123157516910646) (lf 10847144912193109417990)) (node (lf 31339772813337) (lf 3227907) (lf 31339772813337) (lf 31339772813337)) (node (lf 7315497029) (lf 3408193) (lf 7315497029) (lf 7315497029))) (node (node (lf 47830433718279) (lf 123709958095056) (lf 123155503644696) (lf 47830433718279)) (node (lf 4094042157) (lf 8121147479) (lf 138553498501216) (lf 4094042157)) (node (lf 4094124083) (lf 3178773) (lf 4094124083) (lf 4094124083)) (node (lf 5704933395) (lf 3293515) (lf 5704933395) (lf 5704933395)))) (node (node (node (lf 4630618117) (lf 66526963769369) (lf 3342691) (lf 4630618117)) (node (lf 10404368998033204142098) (lf 1908841) (lf 138549069316126) (lf 10404368998033204142098)) (node (lf 3959873587) (lf 2056315) (lf 3959873587) (lf 3959873587)) (node (lf 1581121) (lf 3326247) (lf 1581121) (lf 1581121))) (node (node (lf 10268844169) (lf 1810525) (lf 3359091) (lf 10268844169)) (node (lf 29139809902597) (lf 16712016041) (lf 125355600674856) (lf 29139809902597)) (node (lf 93694038668630720082395158) (lf 8255168575) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 15503909063) (lf 3522869) (lf 15503909063) (lf 15503909063))) (node (node (lf 46730922074117) (lf 53332690001999) (lf 3506559) (lf 46730922074117)) (node (lf 26940786663433) (lf 111830139851395718072385586) (lf 116561118134336) (lf 26940786663433)) (node (lf 31339772715033) (lf 3326211) (lf 31339772715033) (lf 31339772715033)) (node (lf 6375989319) (lf 3227973) (lf 6375989319) (lf 6375989319))) (node (node (lf 47832447049751) (lf 194620404039779) (lf 138548666662936) (lf 47832447049751)) (node (lf 7315365933) (lf 974903) (lf 7315365933) (lf 7315365933)) (node (lf 94905178124558541550665754) (lf 3408153) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 102762974726248130400632900) (lf 3391829) (lf 102762974726248130400632900) (lf 102762974726248130400632900)))) (node (node (node (lf 1543577607) (lf 15101272277) (lf 3506533) (lf 1543577607)) (node (lf 51131384602653) (lf 66527500738601) (lf 1572928) (lf 51131384602653)) (node (lf 33538661720085) (lf 1007675) (lf 33538661720085) (lf 33538661720085)) (node (lf 12953567420) (lf 3522857) (lf 12953567420) (lf 12953567420))) (node (node (lf 113260302041231) (lf 53332555767885) (lf 3252619) (lf 113260302041231)) (node (lf 10773348927599370608644) (lf 139104127590605) (lf 100067638165556) (lf 10773348927599370608644)) (node (lf 93696104730989123407757334) (lf 1024097) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1044953874766004360) (lf 3506487) (lf 1044953874766004360) (lf 1044953874766004360))) (node (node (lf 46732801122309) (lf 52232641437727) (lf 85772107743256) (lf 46732801122309)) (node (lf 89464347826477860678565896) (lf 8121131093) (lf 126456722931776) (lf 89464347826477860678565896)) (node (lf 66524816023605) (lf 3178761) (lf 66524816023605) (lf 66524816023605)) (node (lf 1513262256791076940) (lf 3211591) (lf 1513262256791076940) (lf 1513262256791076940))) (node (node (lf 118209782210711) (lf 107598678076773038304280612) (lf 98966515908636) (lf 118209782210711)) (node (lf 7449485359) (lf 16712130791) (lf 7449485359) (lf 7449485359)) (node (lf 95509714830349899919622172) (lf 3522845) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 102762974726248130400518164) (lf 3359063) (lf 102762974726248130400518164) (lf 102762974726248130400518164)))) (node (node (node (lf 4764917767) (lf 15101272217) (lf 3506535) (lf 4764917767)) (node (lf 18143888220177) (lf 1908967) (lf 1867876) (lf 18143888220177)) (node (lf 93091568007182266614972436) (lf 139105000063196) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 55531042086981) (lf 3309867) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 3422740499) (lf 68725718556701) (lf 3473785) (lf 3422740499)) (node (lf 56628540153895) (lf 958547) (lf 126455917625396) (lf 56628540153895)) (node (lf 135252682399894) (lf 794689) (lf 135252682399894) (lf 135252682399894)) (node (lf 14631420108) (lf 3244349) (lf 14631420108) (lf 14631420108))) (node (node (lf 30238247673875) (lf 6510338141) (lf 100065759117336) (lf 30238247673875)) (node (lf 483373) (lf 7852564533) (lf 138552827412566) (lf 483373)) (node (lf 35737953443865) (lf 3244303) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101206673) (lf 3162443) (lf 15101206673) (lf 15101206673))) (node (node (lf 84628054252200188107210772) (lf 15839592677) (lf 125354795368476) (lf 84628054252200188107210772)) (node (lf 26941189333009) (lf 16577781943) (lf 26941189333009) (lf 26941189333009)) (node (lf 139100905971869) (lf 3326241) (lf 139100905971869) (lf 139100905971869)) (node (lf 103367511432038939215151126) (lf 3539287) (lf 103367511432038939215151126) (lf 103367511432038939215151126))))) (node (node (node (node (lf 141838207991812) (lf 48934106603545) (lf 3318163) (lf 141838207991812)) (node (lf 118757524684948) (lf 108203214755541699262988326) (lf 98966650126366) (lf 118757524684948)) (node (lf 3691421747) (lf 16712122600) (lf 3691421747) (lf 3691421747)) (node (lf 4228309039) (lf 3211559) (lf 4228309039) (lf 4228309039))) (node (node (lf 22541666230281) (lf 6376087635) (lf 3285391) (lf 22541666230281)) (node (lf 87046201075363972919787536) (lf 2040041) (lf 100066832859176) (lf 87046201075363972919787536)) (node (lf 12617949332) (lf 1007679) (lf 12617949332) (lf 12617949332)) (node (lf 56630687948871) (lf 3424565) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 46732801122323) (lf 139103322218653) (lf 3416479) (lf 46732801122323)) (node (lf 1384489) (lf 811091) (lf 125356540198966) (lf 1384489)) (node (lf 66524279136309) (lf 3252619) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315628109) (lf 3440961) (lf 7315628109) (lf 7315628109))) (node (node (lf 47832447000599) (lf 123709958062288) (lf 125354526933016) (lf 47832447000599)) (node (lf 7315267629) (lf 8121147447) (lf 126459138850916) (lf 7315267629)) (node (lf 8254890043) (lf 3211543) (lf 8254890043) (lf 8254890043)) (node (lf 6107586579) (lf 3342667) (lf 6107586579) (lf 6107586579)))) (node (node (node (lf 2483200005) (lf 15101272279) (lf 3375461) (lf 2483200005)) (node (lf 10404369013426501148690) (lf 66527500755045) (lf 1376296) (lf 10404369013426501148690)) (node (lf 3691405331) (lf 1024123) (lf 3691405331) (lf 3691405331)) (node (lf 4362477601) (lf 3375401) (lf 4362477601) (lf 4362477601))) (node (node (lf 11342651529) (lf 53332555817045) (lf 3391859) (lf 11342651529)) (node (lf 55528894308389) (lf 1941613) (lf 126455112319016) (lf 55528894308389)) (node (lf 93696104730989123407855654) (lf 7449862207) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564335813) (lf 3359031) (lf 14564335813) (lf 14564335813))) (node (node (lf 46732801155093) (lf 6510338135) (lf 98965710602256) (lf 46732801155093)) (node (lf 89464347826477860678582308) (lf 2056439) (lf 117660629778496) (lf 89464347826477860678582308)) (node (lf 66524279136297) (lf 3350935) (lf 66524279136297) (lf 66524279136297)) (node (lf 7449731143) (lf 3260741) (lf 7449731143) (lf 7449731143))) (node (node (lf 47832446984199) (lf 1876069) (lf 86871887822876) (lf 47832446984199)) (node (lf 7315234829) (lf 7986798679) (lf 7315234829) (lf 7315234829)) (node (lf 1548349) (lf 3490073) (lf 1548349) (lf 1548349)) (node (lf 102762089264516544363790356) (lf 3473749) (lf 102762089264516544363790356) (lf 102762089264516544363790356)))) (node (node (node (lf 2617319431) (lf 16711885013) (lf 3539301) (lf 2617319431)) (node (lf 85835946946058649289785356) (lf 15638257893) (lf 1736788) (lf 85835946946058649289785356)) (node (lf 93089501971846011145191444) (lf 8255135803) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 106115624304816) (lf 3162411) (lf 106115624304816) (lf 106115624304816))) (node (node (lf 82209907429036952849072140) (lf 68725987057749) (lf 3375481) (lf 82209907429036952849072140)) (node (lf 30239724216359) (lf 7449927759) (lf 105565196386356) (lf 30239724216359)) (node (lf 93696104730988573316399126) (lf 1024065) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 647245) (lf 3522871) (lf 647245) (lf 647245))) (node (node (lf 83417800140907063963435012) (lf 6376054815) (lf 1245208) (lf 83417800140907063963435012)) (node (lf 15570698409) (lf 8121131061) (lf 136352327729216) (lf 15570698409)) (node (lf 31339638497305) (lf 3227913) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101206735) (lf 3227975) (lf 15101206735) (lf 15101206735))) (node (node (lf 117658348617879) (lf 107598678058756990325784612) (lf 100066027552796) (lf 117658348617879)) (node (lf 7449600047) (lf 16712130775) (lf 7449600047) (lf 7449600047)) (node (lf 106115557138589) (lf 3178785) (lf 106115557138589) (lf 106115557138589)) (node (lf 1761367) (lf 3408215) (lf 1761367) (lf 1761367)))) (node (node (node (lf 4765048839) (lf 136904298930329) (lf 3539303) (lf 4765048839)) (node (lf 35736342732825) (lf 16712016103) (lf 1884262) (lf 35736342732825)) (node (lf 93091568025198314593222676) (lf 139105000063164) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 55531042021381) (lf 3326251) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 82814444134824463330082835) (lf 105181121531399715726917660) (lf 3506553) (lf 82814444134824463330082835)) (node (lf 56627600613383) (lf 958515) (lf 136351522422836) (lf 56627600613383)) (node (lf 16510279830) (lf 3162371) (lf 16510279830) (lf 16510279830)) (node (lf 5436448837) (lf 3277117) (lf 5436448837) (lf 5436448837))) (node (node (lf 47830433718291) (lf 53332690051105) (lf 105563317338136) (lf 47830433718291)) (node (lf 483375) (lf 7852433461) (lf 125359358771296) (lf 483375)) (node (lf 66524816023593) (lf 3326223) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101206673) (lf 3195211) (lf 15101206673) (lf 15101206673))) (node (node (lf 84628054252196339615170568) (lf 129757943210180) (lf 126454307012636) (lf 84628054252196339615170568)) (node (lf 35737416605737) (lf 16577650871) (lf 35737416605737) (lf 35737416605737)) (node (lf 105565801316508) (lf 3178789) (lf 105565801316508) (lf 105565801316508)) (node (lf 103367511405016791359471638) (lf 3359067) (lf 103367511405016791359471638) (lf 103367511405016791359471638))))))
set_option maxRecDepth 65536 in
private def p1881065 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1042275c1e103f9 0x13c08d4411888e 0xfd2276c10705be 0x112c1d744ef8896) (w 0x61c05b812e89e3 0xdfc1cc80b301c2 0xcfc1a28341068e 0x1f2059c2ed000e)) (q (w 0xdaa176c067040e 0xb2c0fe437f89de 0x112c22444f38582 0xe2e213838a8893) (w 0x12ea161c2c30661 0xcc227ac4c10566 0x85c26644f7861a 0x86426d44d789ae))) (q (q (w 0x85c23042198442 0x138a10cc21908d6 0x119226dc221043a 0x136e26d846b0436) (w 0xfaa27cc2ad0615 0xa0a1fac3f50896 0x111c1e242c38586 0xd4c21682cc878b)) (q (w 0xe9e21d83a6885b 0xfb221dc4f10745 0xa9423543ed888e 0xacc13d44fb88ce) (w 0x13fe0a3811c89fb 0x45c0c883c50749 0x8a40b5808e878b 0x5ae10e84d0811f)))) (q (q (q (w 0x47a114c36700e1 0x64415f83c7074e 0xa9c1854191878a 0xf1611084be874f) (w 0x4ba1e3c1030331 0x76c1344501875e 0x13fe08384fe8a07 0x45e08f82bf022d)) (q (w 0xf9208fc2b30645 0x3840dd839d080e 0xbde17b8308857f 0xc82282c2f90611) (w 0xaf40fa450782f2 0x5bc19041ef83de 0xe7a15ec22d03eb 0x10e21cfc0e1069e))) (q (q (w 0x9da284c3a5088e 0x5f4190450b8592 0xe9622383a48a1b 0x143e1f884090755) (w 0x10ac1f74511823a 0x144e13b81f30826 0xc8a1f8c40907e1 0xfb421c4515855e)) (q (w 0x106622584188a2f 0x13421cec39d01c1 0x91c28645198676 0x147619d845e8a37) (w 0x21228fc17b0331 0x93c0fd402d805a 0x148621a8344810b 0xf82291c0070732))))) (q (q (q (q (w 0x14860dd80070a42 0xf82292c2f5060d 0xbac0424527886a 0x14a6083812e810b) (w 0xfea1a6c34f0699 0x14ae1da834f8812 0x8e4296c05303e1 0xbcc0fd452f85be)) (q (w 0x7840f8453183c2 0x14d629581328a67 0x11d21b8c35106e1 0xd1400345378092) (w 0xd4c2804345868e 0xd4e1a88394868f 0x4721cac351076d 0xede0278145020e))) (q (q (w 0x3821a8c3510759 0xe6407043ad8a46 0xf861f081ba8733 0x140616f804f0239) (w 0xdb2291c04f0a6d 0xcfc003453787da 0x10ac1c9433f8682 0xbb41bf81fe8683)) (q (w 0xe4e0f082f300ce 0x65229cc53503fd 0x14dc03e453b8312 0x574253453d83e2) (w 0x534254453f8986 0x4b229fc53f0296 0x202096c1350582 0x884185404b8096)))) (q (q (q (w 0xebc225838e826b 0xebe11083048583 0x22a29cc2f30a71 0x14ac0ff4541805e) (w 0x9d209bc2f3026e 0xe4a295c11d0592 0x86c1d34393840e 0xc2410880768a87)) (q (w 0x7c22a2c2f90312 0x151409d423d847a 0xbd414d83068a8b 0x15162a2813e8537) (w 0xfd627583f503e1 0xbe42a3c2a7060d 0x151617c85448a93 0xa1a2a5c21b0615))) (q (q (w 0x76c0da42c7858e 0x153610f83a6836b 0xb24204841d050d 0xbbc0ff813707f6) (w 0x9140ec8268826f 0x916215841a83b3 0x96e0eb825b04cd 0xfee26e82570919)) (q (w 0x48a209c42b0825 0xb1c0ff441b8082 0x1076199846c858f 0x7c2215c4ef086d) (w 0xacc18f454f8a2e 0xd361a680068aa3 0x5bc2a9c1810329 0x155e19984d88aab)))))) (q (q (q (q (q (w 0xa1a142c26b0509 0x136c185455984d6 0x8140f0823c8ab7 0xccc25142d185a2) (w 0x157e09081790abb 0x128410fc21f0a09 0x153425045058abe 0x12542828493029e)) (q (w 0x12842a284928a0b 0x141422b8161029a 0x87c2494505892a 0x52410fc4a108ae) (w 0x576282815f02ba 0xfd2282c3330981 0x62409c43f583c2 0x116c0b084be8a8b))) (q (q (w 0x5640ab846a8a9b 0x50c10f446b8a9a 0x574248815902ae 0x6ec29383cc82bb) (w 0xbe4183421f8346 0x13b60a284ec8a4f 0xeda27fc2d709fd 0xb6411e43b785be)) (q (w 0xb0e17482c2847b 0x1a16cc34b000d 0xd2400343438686 0xfe1b1803e800f) (w 0x3821a4c39701c1 0xe8408840e18736 0x5b61dc816c8223 0x6ea1a5c3dd0375)))) (q (q (q (w 0xf8c0dd436387be 0xe6e1f281ba872f 0x8aa0ddc3e70375 0x1034136422b87fe) (w 0x9b6205826c8743 0xb321dcc42f0599 0x10c416643dd8866 0x5b6225816c859b)) (q (w 0xee2115c44b0455 0x10241b743b9888e 0xfe204803e86df 0xd821bac3c906e9) (w 0x110c1a443618792 0xd2e221834a8693 0xd0a1c0c4450701 0x11141b14343888a))) (q (q (w 0xd5e21a835686c7 0xe221c1c4350705 0x10d41e64389886a 0xf3621a83d68793) (w 0x1a1e7c427079d 0x109c0704007884e 0xe5e213839681c3 0xf621e8c40707a1)) (q (w 0x101c16c43d7880e 0xe6e203839a85b3 0xe321afc3c306bd 0xf0c1ac438d8786) (w 0xdf61e1837c86b3 0x9e21e1c0af0a55 0x142c08c43d9815e 0xb741d28411015e))))) (q (q (q (q (w 0xf8e1ca813087bf 0x9dc07381c5057d 0x81427543e584ea 0xf2c0d043e785ca) (w 0x7940f1852087ff 0x102605e8284880f 0x1452205c10f0261 0x1084158440d845a)) (q (w 0x61409744278696 0x10c607382b0885f 0xf4a217c10d085d 0x10ce00881a1069a) (w 0x10d607980f10259 0xa12221c01d050d 0x49a07ac0f501e2 0x134040412782f2))) (q (q (w 0x104c21e4081804a 0xb8c135830304ea 0x74c141443d85a6 0x5e40bb8482888b) (w 0x110e00d8442888f 0x482225c3710881 0x71c13c448382f2 0x111c09442798386)) (q (w 0x71e0e38272888f 0x342139c2e30ab1 0x5e4251400f801e 0x3ec07f839c8a17) (w 0x3fe178840881f7 0xa1a28ac3390941 0x9ac1488409039e 0x107a204c0bd05e2)))) (q (q (q (w 0xd1c1c7441f872a 0xbde10982f6868f 0xcf4267452b8a2a 0x120c26e454d8a56) (w 0x13762a6852b066a 0xc72295c217074d 0x1b41f3454d8566 0xcfc1e581a28ab3)) (q (w 0x158e17784ea8ac3 0xa6617a8299060d 0x12aa2b2c2eb07e9 0x86c25545678a86) (w 0x99e0ed82668ad3 0x89e111822703e1 0x10da2b5c06703fd 0x28c03e456d89e2))) (q (q (w 0xa3418340a38296 0x15c6287811a8adf 0x13b22b9c21d04c5 0x9920fac35103ea) (w 0xc3c216457583be 0x15de029811a861f 0xc8a2bcc21d010d 0xf8c1fe457b82f6)) (q (w 0x15f61a8841687c7 0x46a2bfc0490725 0x21a2c0c42d0746 0xacc13e45838442) (w 0x16160ed826484fb 0xc0a2c3c179078d 0x1626173814f052a 0x162e16a82050605))))))) (q (q (q (q (q (q (w 0xc0a2b8c57103e5 0x88427c458d8872 0x164601780888b1f 0x10442c64593843a) (w 0x13cc099458d82b2 0xebe17a83ae89e7 0xd322cac17d08f1 0xc0a2cbc04700aa)) (q (w 0xd22ccc15b05ae 0x7fa01ac13900e6 0xe542778133003e 0x4e60378441086e) (w 0xc0a0e5c1cb0355 0x4fa225c07d0896 0x15b4099407580ea 0x8de11b85328adb))) (q (q (w 0x140a181c1470605 0x166e1168533843a 0x15022cec2470a65 0xbc0414541843a) (w 0x168612383208b3f 0x90c0ed821504d1 0x90e0b7840c842b 0x9ca134c17b0aa1)) (q (w 0xb942c54273851e 0x16261698588881b 0xf6214fc29f075d 0xa3c21e43af85ba) (w 0x10f6179856a87b3 0xf0a09cc2f30271 0xbcc27943c385ba 0x57e0af848e89e7)))) (q (q (q (w 0x6ea07fc29101fd 0x9da2b5c22f046a 0x162e13580af05ba 0xa3e171828f0b1a) (w 0x58c01c84430759 0x33c08e811901e6 0xd4c1a885290266 0x2f41788107072a)) (q (w 0x33c072811882c7 0x41c1a9835102c6 0xd1c0674163817a 0xbc414880f501ee) (w 0xb6207ac0ff017a 0x4cc00884430072 0x1044278811d04ee 0xb741c8838f074a))) (q (q (w 0x2bc178826b020e 0x472008c0bd0522 0x41c1a881630012 0xc440f283dc81ef) (w 0x71421882d90342 0x9dc13a83e50016 0x33c00c80f7082e 0xf44210801101a2)) (q (w 0x102416e839d0692 0xbc405e8291050e 0x2bc08380f504d6 0xc5c0f383dc8023) (w 0x68420383dc81eb 0xf8421383c90626 0x78c1ff4163838a 0xc5c07a83dd067e))))) (q (q (q (q (w 0x714073801102c6 0x3dc20b827704ea 0x64067840905ba 0x2f4148828701a2) (w 0x10b207ac26b05e2 0x143c08b40f78742 0xc7c116816f03e2 0x13f42694163863a)) (q (w 0xfd40f782db0336 0x19c27583f707da 0x68626182f308be 0x11e428682cf060d) (w 0x93c0d0822d0472 0x804110821b09a2 0x84c26782a70a4e 0x4820d0c30109ae))) (q (q (w 0x13bc27941e382fa 0x68418541e589e2 0x14ac2668049054e 0x4d422f81e308f2) (w 0xaa429341a1854e 0x4742be827683cf 0xdfc27541ef85ba 0x19c03f407d80fa)) (q (w 0x69c290428782a2 0x158c0fd805f05c7 0x1ac08781328627 0xcfc1b28056862f) (w 0xd1e07180b480af 0x19c2c481e5086d 0x10320f2c14f0412 0x1392104c3e70856)))) (q (q (q (w 0x10441e143658666 0x1664220843906a2 0x82e0ac820b009e 0xafa1bfc3db0355) (w 0xac21cec25104a6 0x9ac2c58275038a 0xd521d6c0af05ba 0x19c03e4355867e)) (q (w 0xf26024807d85e6 0xc0a1eec0af0239 0x11ac24742e785ce 0xffe10384ea8607) (w 0xf82114c3430451 0x15da125c24d0496 0x4c20b9c2df02e6 0x41c179814500ce))) (q (q (w 0x6be0d7827a880f 0x10261f083cd0355 0x152a210c0bd0a51 0x2f40f242a5854a) (w 0x614076801083cb 0xba408384210232 0xe3c20c84f1074a 0x2bc1c8841104ea)) (q (w 0x33c008c29104d6 0xdfe1a6837e871f 0xb2e09982cb0879 0x4b2150c2a10a49) (w 0x9d2213c27303f2 0xc2a215c0e901da 0xb741c744438402 0xe3e14880bd015e)))))) (q (q (q (q (q (w 0xb1a1aac3550051 0x792163c1a900de 0x11041ca80bd084e 0x1fa0f2c4370832) (w 0x9da213c05f0086 0x9ca058c0b1033e 0x6ea05fc0bf0352 0x1941a6427384a6)) (q (w 0x5c165427780be 0x26200bc0670032 0x91c2bd42cb8062 0x8c032807e88d7) (w 0x6400f80d2899b 0x6a40ff44cf8356 0x8aa26bc277069a 0x71c0f6422b82d2))) (q (q (w 0x69c22241c7833a 0x7841a283e10626 0x8fa222c41909de 0x8fa279c3970806) (w 0x7ec13b8227080a 0x70c21b84ef03fe 0xfb40f081f103e6 0x6e411f44fd8872)) (q (w 0x143e13b82728a1b 0x14822bbc19d03d9 0x5c20480bd062e 0xa1c11381c3033e) (w 0xe5416a81f103e6 0x10e41f6844106e2 0x8140f0843d039a 0x10dc277806707fe)))) (q (q (q (w 0xdfa00bc2e5081a 0xa1e021804d039a 0x132c26c85450919 0x78c24184788af7) (w 0x7c411982310af6 0x824030805b0676 0x584206843907da 0x78e16a81e1040a)) (q (w 0x4422bec1790b29 0x106a115c2c50456 0x8ac216441b8afa 0x106c2bd82310622) (w 0xb6422281e30092 0xb5413580b1038e 0x44c10281e105ca 0x10441f684370676))) (q (q (w 0x17c02d840d0872 0x584104806100ca 0x8ae241849483c7 0x8c617e81890279) (w 0x1232115c33b0455 0x13a426584d90462 0xcec11583330463 0x584104806100b6)) (q (w 0x3c406241e383c6 0x4a2062c0d101aa 0x15d426841298afa 0x8b4241831188a2) (w 0x97c199823e8837 0x114c2ba84e488a3 0x100420d8451047a 0x9c0e6825f0696))))) (q (q (q (q (w 0x17c21381ff0896 0x7c4113822d088a 0x11041b8833b05ca 0x2fc0f1824909de) (w 0x71c05884370832 0x10e41f6841104d6 0x7841028161081a 0x944222423d85aa)) (q (w 0x2c40e3823d0086 0xb9416a826b017e 0x10441f6820503c2 0x103421b84190872) (w 0xd2a11ec1e302c2 0x8fc27e8401039a 0x7c40f981c3044e 0x106e21c83ed03c2))) (q (q (w 0x9dc1a6802300fd 0x7fc00281aa884f 0xd8c13b842707aa 0xdc417282530376) (w 0x89c21b84ef0882 0xb540f881f30386 0x10e41f681e1040a 0x7cc0cf8161081a)) (q (w 0x103421c83ed03c2 0x111616a820502c2 0x7fc228c01f01a1 0x155a229c0650046) (w 0x12402084e98252 0x78c11e833b088a 0x104199844689fb 0x13f422284478092)))) (q (q (q (w 0x3fa0f1c1e3047a 0xffc20c81e5065e 0x103421b84ef00ce 0xe7207fc16105ca) (w 0x34c05580f3038e 0x114c09682c9021a 0xa1c05d81390046 0xd4c1ca82d501fe)) (q (w 0x10e420883ed0882 0x8140f0843d002e 0x10dc277806707fe 0x78c1728161081a) (w 0x91c2c24017891e 0x2d406e81108047 0x37602f8560816b 0x352079c1c300ca))) (q (q (w 0x2c0098081031e 0x7c40f9849501e6 0x11041a9837105aa 0x784102843907da) (w 0x3fe0b08209081a 0x104024833b09d1 0x66207fc01701fe 0x35407c81e382f2)) (q (w 0xd4c2b0800b0026 0x824032805f0882 0xb540f881f30386 0x10e41f681e1040a) (w 0x15ea0f2c161081a 0xa1e0c6823d8666 0xa1a1c6c38d0189 0x184033805b03ca)))))))) (q (q (q (q (q (q (q (w 0x8f20f2c1610412 0x6340f28041024e 0x16c033806101fe 0x3fe0b080170412) (w 0x8fc20082530695 0x63c2ab825f0632 0x27c04e831083cb 0x354116824903ca)) (q (w 0x97c00583530026 0x13340e180dd0102 0xdc400b81f3044e 0x81416a81f10882) (w 0x103421c83ed03c2 0xa1a0f2c0ff02c2 0xd4c06a80f903c6 0x4c0f2840d0882))) (q (q (w 0x19c03080dd0016 0xdc4266801700b6 0x7c40f981c30882 0xfb40f0820505aa) (w 0x78e0b0840d0872 0x1fc0e68025043d 0x89c0e181e303fe 0xb9416a81f103e6)) (q (w 0xdc400b820503c2 0x13bc21c83ed0882 0x3fc0b0840d086e 0x3fe19d8494802f) (w 0x586068834701a5 0x5e00b844701fd 0x87a0f1c00b0ac1 0x7fc03f81cd0016)))) (q (q (q (w 0x70c1ff822703cb 0x8f60f081f103e6 0x5d200bc017091d 0x2bc08b81090856) (w 0x9ac216833b096e 0x8fc0dc822506fe 0x6e616c83c105ca 0x82c057831b022d)) (q (w 0xd4419981b8844b 0x7cc0e180650822 0x10e41f682d503e2 0xb940fd8427080a) (w 0x17c21b84ef03c2 0x103422083710412 0x17c2b08091040a 0x7cc0e1820900ca))) (q (q (w 0x78410282d503e2 0x97e206843907da 0xb1409e81810661 0x73c26a850105fa) (w 0x130c0dd8313015e 0xcec0f081fb096e 0x10441a881b90466 0x70c033805b0892)) (q (w 0x109c202806503e2 0x10dc27782e503f6 0x11041b8820900be 0x10e41f681e103e6) (w 0x6e616a8205081a 0x6e4168822508e9 0x7c4220835105ca 0xfb40f0820505aa))))) (q (q (q (q (w 0x158412f840d0872 0x70c104806500be 0x81416a81f103e6 0x103421c83ed03c2) (w 0x5d407083be80bf 0x45c08480e181ca 0x45a0dcc4b70a02 0x12dc0dc8225812a)) (q (w 0x7c42208351031e 0x103421c83ed03c2 0xccc07882d5040a 0x4c04080d101aa) (w 0xb540f9805f0016 0xd4c1b8820503c2 0x103421c83ed0882 0x6e619d84b680bf))) (q (q (w 0x5c181805f009e 0xac202fc30100f2 0x2bc076c11701da 0x11041a884910416) (w 0x8241728277084a 0xb540f881f30386 0x10e41f681e1040a 0x7cc10480f3081a)) (q (w 0x78410282d503e2 0xccc206843907da 0x724082803081e7 0x11ac0bd81970132) (w 0x62425c84c1048e 0x148c1998487096a 0x19c0798041009e 0x382079c20900c2)))) (q (q (q (w 0x140408b8109012a 0x3c4199818d0922 0x7cc00980d101aa 0x134012808103e2) (w 0x78416a805f01e6 0xd441a98371040a 0x103421c83ed0882 0xc0403c80170606)) (q (w 0x42c213827280bf 0x792040c0af0a02 0x89c26684ef01ba 0x7840f881f30386) (w 0x9c2ba844e812b 0x92425c850f00fe 0x7cc0e1822d044e 0x10e41f681e103e2))) (q (q (w 0x814206844106e2 0x89c1a8808105aa 0x7840f881f30386 0xdc421c83ed012a) (w 0x81420684370882 0x5c18182d505ca 0x9e02f830100f2 0x1412040c25104e5)) (q (w 0x12e429182490046 0x7740184095809e 0x5ec1328099056a 0x9a018c24708d6) (w 0x9e02f8017012a 0xe7204ac0170921 0x140408b810901ca 0x34406a80f1012a)))))) (q (q (q (q (q (w 0x7c40f981c30026 0x17c013804d004a 0xd4c10281e105aa 0x10e41f6844106a2) (w 0x1e400b8303081a 0x123c00bc3390602 0x9ac187841a804b 0xd340d5809d0216)) (q (w 0x1fc22580190056 0xd6413b83cd03fe 0xb9412981bb07c2 0x10dc277844106e2) (w 0x67c11381f10386 0xfb40f0804f03e6 0xb54102840d0872 0xcec29984d0804f))) (q (q (w 0x7c4012851d045a 0x784206843907da 0x6c2015c2d5040a 0x11b202fc29d03b6) (w 0x128a04ac45b0906 0x14cc25c40998906 0xccc01280950132 0xfb40f8822d0056)) (q (w 0x8140f0840d0872 0xe341d0402b85aa 0x34204ac0d10502 0x78c05e85610026) (w 0xb610e802c8133 0xafa04ec50b0331 0x10b206ec1a70172 0xce401540e182ce)))) (q (q (q (w 0x3ce19c849a8057 0x1482015c02b02ba 0x41602882330476 0xa2004c009001d) (w 0x15e4236400f806e 0x2f41bf402989ca 0x72619d8556832f 0x15e207ec0fd0731)) (q (w 0xd9410481dd80b6 0x104012822b083a 0xd920f1c1130056 0x5740af84d10906) (w 0x9428e415f83c6 0x6e60af81b883c7 0x79605480e5022d 0xeb401080e701a9))) (q (q (w 0x6cc26a80af0786 0x8740ed805f0346 0x11041a883530676 0x66c18c81a50822) (w 0xb540f881f30386 0x10941e9843907da 0x13bc0fd801d069a 0xb94102840d086e)) (q (w 0x134a073c20903c2 0x2bc0b7833b023e 0x39c085811d0236 0x7c4116844106a2) (w 0xfb40f0820505aa 0x1582073c40d0872 0xd4403584ff015e 0x13bc0fd801d0882))))) (q (q (q (q (w 0x70c10482e5086e 0x81416a81f103e6 0x103421c83ed03c2 0x39e07385188367) (w 0x45c269816f023d 0x39c056819f0676 0xb540f881f3045a 0x10e41f6844106a2)) (q (w 0x39e20681e1040a 0xcec029859d08f1 0x5ac04340e781ce 0x16c19d80410417) (w 0x39c28c422b8412 0x116a073c1e30372 0x6e6104804103ba 0xcc405e81cf0571))) (q (q (w 0x6140868315025e 0x6e425c40df81be 0xa8c0d8402b8056 0xaa097c21d03b6) (w 0xf0a015c02502be 0x6ca076c0af01da 0x115a0d8c4ff015a 0x3b42b041b3804a)) (q (w 0x70c208844106a2 0xfb416a81f103e6 0x741a684250872 0x103421b84ef03f6) (w 0x8240f082e5040a 0x76e08f849c8373 0x46c05781dd82de 0xd440dc810b023a)))) (q (q (q (w 0x7c411683190882 0xfb40f0820505aa 0x45a0f1c40d0872 0x78c056819f03ba) (w 0x8b40f9844106a2 0x78410282d503e2 0x776206843907da 0x31406a843107b1)) (q (w 0x8140ce80830042 0x1094206844106a6 0xebc12183de83c7 0xb5405781e303da) (w 0x10441f6820503c2 0x78e18c840d0872 0x6940cd812f0939 0x1534167813e8477))) (q (q (w 0x12740ed817b08ee 0x8ec0f6822d03b7 0x14c21c83ed05aa 0x1541a1838703c6) (w 0x740208597008e 0x103421b84ef03f6 0x16c0f082e5040a 0xd520f1c1dd0412)) (q (w 0x39407580d5006e 0x61418a8330806f 0x73c0e8803702ea 0xd141de81cb06fe) (w 0x2bc07a811901d7 0x72e083831905aa 0xcc05480370231 0x10840c381850732))))))) (q (q (q (q (q (q (w 0x68c0db81bf06fe 0xd141ae859707a6 0x746083804700aa 0x8ee08380a90165) (w 0xe84216830d0641 0x5d407280cf017a 0x37c11d811902de 0x72c0e881ed045a)) (q (w 0x78c2ac8107014a 0xf6c214837b077a 0x1540238597068a 0xb540d981dd00a6) (w 0xd441a98395004a 0x10e41f6844106c2 0x7ec00e84490832 0x814206843709de))) (q (q (w 0xc6410481e105ca 0x39e01580e7031a 0x3aa0e5c0af0475 0x5d407280cf017a) (w 0x39e073849a81d7 0x12320dcc3330371 0x5bc19984cb0a76 0x1a608580690236)) (q (w 0x374199823302e9 0xd241c483bb018a 0x42407881e50732 0x47408b80d101aa) (w 0xd441a980ad0016 0x13bc0fd801d0882 0x70c10482e5086e 0x81416a81f103e6)))) (q (q (q (w 0x103421c83ed03c2 0x3c403481b881e3 0x82416a81c9031a 0x1a6206844106a2) (w 0x16c19980410051 0x6c2014c20900d2 0x1a6206844106a2 0xa4034822b08d9)) (q (w 0x3c6012802b01ce 0x3c40c680a501d5 0x37c0e581190666 0xf6c214837b077a) (w 0x14c02a8597068a 0x1564083806b00d2 0x74073802b0052 0xd84277844903f6))) (q (q (w 0x10dc1ca835306a2 0xb5420682090882 0x9410281e105ca 0x5740ac84b8803b) (w 0x7619c815f003a 0x8fc20183cf0345 0x14cc23340298386 0x5ec261402b89be)) (q (w 0x40407e406988ee 0x137c123847c81bf 0xacc151827e81cf 0x117c09784d281d7) (w 0x5ac02f40f189a2 0x17e268845f09aa 0x158207ec1b70a19 0x57e0f881f30386))))) (q (q (q (q (w 0x13fa0d8c17b0329 0x11d20dbc055015a 0x5e42a841b984d2 0x77610e82668393) (w 0x3420f1c01908a1 0x78c0ff801b002a 0x77407584de83c7 0x1194011845483cb)) (q (w 0x15da011c19b03ca 0x12720f2c1bb04f2 0xd404d422b81d6 0x62403981df03ae) (w 0x132c272848d04ca 0x66c11584d908da 0xd60f881f3045a 0x11bc04dc17b023d))) (q (q (w 0x76a0ebc4890916 0x47c034849500e6 0x26c23d4069893a 0x119a04dc4df09a2) (w 0x1a422f84550062 0x7b2018c1d70136 0x784018822d0046 0x1512011c0530082)) (q (w 0x11b4265848d00e6 0xd4011803189b2 0x9240f0824f04ae 0x3b41a284228047) (w 0x47413c819f0216 0xd605781f103e6 0x165c128825303c9 0x8c05781e3006a)))) (q (q (q (w 0x78417282d50676 0xd4c00e8025040a 0x10441f6844106a2 0x103421b84ef0872) (w 0x1ac01f402382b2 0x5c404981cb006b 0x4e40db8395087e 0xb540f881070236)) (q (w 0x10e41f681e1040a 0x1034220835109fe 0x93c014403f82b2 0x7c40f98227007e) (w 0xd440db843907da 0x81420682d50882 0x4ca014c15903c2 0x1b412a81ff032e))) (q (q (w 0xfe023810703c2 0x2cc0c2831502d9 0x1a608380a9022a 0x2f4210832f0511) (w 0x36c019803680db 0xe84216816702ea 0x1a408c803780da 0x94c04681bb037e)) (q (w 0xfc05281d104a2 0x784083841909de 0xeec1bb859700a6 0xd6c0038373067e) (w 0x3da01fc0470686 0x4cc09880bd065a 0x1b40fc803680db 0x29404680690232)))))) (q (q (q (q (q (w 0x8fc07e81c104ae 0xcec01f81ed0446 0xfb41b08353072a 0xb9421b84190872) (w 0x165c202805305aa 0xdcc19f83bb06ee 0x11c1a1835b000e 0xd440db801d0052)) (q (w 0x103408381390882 0x8c0ac81e1040a 0x3ac2694007804a 0x7412780068053) (w 0x9e4111823e800f 0x7b40ce8080806f 0x14c05781e1006e 0x15da01fc597080a))) (q (q (w 0xfc126824b0ad6 0x13fc0238597068a 0x6dc09c8007015e 0x78416a8023020e) (w 0x11041a8801d040a 0x103421c841107da 0x774268400782b2 0xccc003402388be)) (q (w 0xfe03881fe800f 0x69404e812f0971 0x2062c2846480d3 0x694078849d00d2) (w 0x95c01f80d501f2 0xb9411f8097031e 0xd9c11684ef0492 0x3541cb840306c6)))) (q (q (q (w 0x4440b4816504ba 0xc009800b001a 0xe6c1a583cb0346 0x89c220837506a6) (w 0x7c40f981c30336 0xb54206843907da 0x31201fc1e1040a 0xda4009800b0716)) (q (w 0xa0c01e80710452 0x7340e9825503fe 0x13bc16482e5007e 0x7cc22083530832) (w 0x784206843907da 0x2d201ec2d5040a 0xf440d1403f870a 0x1400081e3007e))) (q (q (w 0x7c40f981c3007a 0x110421c835307da 0x78417282d5081a 0x12e201ec4ef040a) (w 0xfe27284d10906 0x126c034c24f0039 0x9401e808d82ba 0x103201ec007003a)) (q (w 0xf601e8437011a 0x5840d183d10709 0x7340ff80150036 0x6000821f0002) (w 0x62403982cf0279 0x13d424384b7063a 0x87a00ac45b096a 0x89c0f8801b8386))))) (q (q (q (q (w 0x81421c83ed03e6 0x26e0f0840d05aa 0x54216830d0a0d 0x7fc0d2809501e2) (w 0xc009800b00e2 0x95c1b3819b0136 0x13bc0e1800106c6 0x7c411682e5086e)) (q (w 0x10e41f681f3044e 0x11041a982d5040a 0x95c01881e1081a 0x74003803d0676) (w 0x23400e8253004a 0x41200ac01d049e 0x1cc2bc4031808a 0x116c25a8487007b))) (q (q (w 0x25602084b900e3 0x117c24480730415 0x10404a84830986 0x123204ac2570676) (w 0x11b426584e5007a 0x940208257012a 0x93c00a8007003a 0xcb42164015803a)) (q (w 0x12e42b9845a804b 0x25614b827a807b 0x9404dc06b0815 0x4ac0ff4025821e) (w 0x4c00580d10356 0x9b4012842d069a 0x27612984ef03c2 0xd34009800b01a1)))) (q (q (q (w 0x29c04b40b5862e 0x3406a80e50202 0xd341ce80130016 0x9418a808f0676) (w 0x2dc05e826d013a 0xde41ea8373016a 0xe6c1b183970376 0x95c000825309e6)) (q (w 0x7c40f982270386 0x8140f082e505aa 0x11041ba8353072a 0x10dc277843907da) (w 0x582000c14f081a 0x23e05d800d8032 0x1bc05d800d03fd 0x252006c3810686))) (q (q (w 0x25625d84bd09ea 0x9413683d70355 0x8b401e4097800a 0x2740828128813b) (w 0xb940ff803900de 0xcec21b84ef0492 0x5c00380010082 0xfb40f6801d04a6)) (q (w 0x540a7840d0872 0xb540f080c70632 0x47c015409d840a 0xe62015c0510afa) (w 0x4341c1843501c6 0x4e40f1808f099e 0xac006837f07aa 0x11041a9839505ca))))))))) (q (q (q (q (q (q (q (q (w 0x8b4129843709de 0x103421c83ed03da 0x81416a81e1029e 0x419d809d03f2) (w 0x740038319002a 0xb9404b80c7002e 0x94c2208395086e 0xc6400a814f081a)) (q (w 0x7404e82d503c2 0x7b4116803d018e 0x92410282d503c2 0x53c206843907da) (w 0xc6400b8007002a 0x37a006c0c7003a 0xd141aa80cd085e 0xa609380288057))) (q (q (w 0x66c04a819b0082 0x1c00a8001001a 0x7418c833b002e 0xcec014400d818e) (w 0x1c000819b0082 0xc6400a8017003a 0x77422d4029818e 0x1c12480290972)) (q (w 0xa6063801d002e 0x7b4004803100ad 0x2f418b82c70052 0x7840008253001a) (w 0x7410282e505aa 0xd4c1ca8017000e 0x13bc21c83ed0882 0x53c20684370832)))) (q (q (q (w 0x93c0638319002a 0x382000c0c7003a 0x31c034400d821a 0x6000855c802b) (w 0x232014c2510811 0x3c06a4031818e 0xf641f280ef03aa 0x2e406e80330156)) (q (w 0xee41958315050a 0xdf41f4826b014a 0xd2c204835706be 0x95c12883e10376) (w 0xe40ff81cd049e 0x10640f880450076 0xd841f6841109de 0x110421c843706a6))) (q (q (w 0x7840028031081a 0x5c10282e505aa 0x6740cf80c7003a 0x5401f400f8002) (w 0xccc063800702ba 0xfec03982308063 0x1c4241846d0996 0xd1405f803f092a)) (q (w 0x95c128825307c2 0x67c0ce800f049e 0x5c003801d03ee 0x10641998001018e) (w 0xfb40f88041086e 0xb54018840d0872 0xfb40f681e1040a 0x784018840d0872))))) (q (q (q (q (w 0xa2007c20505aa 0xc5c0ff80bd039a 0xb940f0800500d6 0xe72002c14f040a) (w 0x43409680ab030e 0x1bc09c80bb03c6 0x94412983e1068a 0x7b40cf819d000a)) (q (w 0xe541a983ed09de 0x16242208439086e 0xb540f0800f029e 0x31c00e820505ca) (w 0x157c01e40018002 0x8b41248017000e 0x31c00e80150002 0x117c2cd8000800b))) (q (q (w 0x1426880c7002e 0x1662000c33b002a 0x4e2002c04f0a9e 0x6d2003c107028e) (w 0x9d2007c02f0556 0x13c22e401584d6 0x640ff4017896a 0x119402784b8803b)) (q (w 0x3e10e800e8053 0x148c22a805308b5 0xc603b813e805f 0x12019c16b0b21) (w 0x544104400585aa 0x157c24a403980ce 0x66c007403b8922 0xfb413581c6801f)))) (q (q (q (w 0xcec01d403d8822 0xfe02780808077 0xca022c0410a81 0x121403980338a8a) (w 0xfb421c840d02aa 0xb540f0804503e6 0x95c127803b040a 0x115a028c24f0936)) (q (w 0x7cc1f684390b32 0xb540f0803f00af 0x92401d820505ca 0x1a61168051049e) (w 0x1c60f985170b31 0x1a4002c00508ad 0x81417281e100a2 0x9240ee40518076))) (q (q (w 0x5c0384069898a 0x784028806908ba 0x44c10282e505aa 0x4247824f0076) (w 0x1cc19d8032802f 0x124c12b8485049e 0x4c112804a8067 0x9c11e82770016)) (q (w 0x81417282d502b6 0x7ac127803b0002 0x94c12881c30376 0xfb4220835106e2) (w 0x166421b84ef0872 0x115c01d820505ca 0x94412781c309e6 0xccc019801704a6)))))) (q (q (q (q (q (w 0xb94102803b000a 0x4247803303c2 0xf9c02d8592800b 0x1140f983eb09de) (w 0x1410282d503c2 0x13c22b401781e6 0xb9416a81e100ae 0x3c00b803b040a)) (q (w 0x1842a28484801f 0x40c15580d6802f 0x9e104815b08be 0x125400b800f08ad) (w 0x3c19d802700b6 0x124c07980050076 0x115a002c001091e 0xb2a007c0410b3e))) (q (q (w 0x874016824703b2 0x9c42b0401782f6 0x7cc08e81c30026 0xb629984aa804f) (w 0x8b4013803f001e 0xfb41a880070002 0xc941dc82490672 0x101c04d843903c2)) (q (w 0x51c194813100b6 0x11041ca82e5020e 0xb54102800505ce 0x5c25540338076) (w 0x11cc01181b30966 0x7c40208053001e 0x4c4203805b0066 0x417282490652)))) (q (q (q (w 0xfb40f08107028e 0xb9c22083950872 0x1401d82d5040a 0x5e19c83330676) (w 0x14a406083c700bd 0x341a283270732 0x4c0b780e90772 0x47408d80270336)) (q (w 0x41c0f0800f03e6 0x6ca011c1a507da 0xb941168023005a 0x10e40f080070002) (w 0xcec220839506a2 0x13bc29880390672 0x81416a82e7086e 0x5c104806b00b6))) (q (q (w 0x1e002803b028e 0x6cc259859d0955 0x7c4029800f08e6 0xe4104805b000e) (w 0xfb41998339002e 0x140a382e70872 0x81416a81e10076 0x86c27c40018002)) (q (w 0x11ec0248464800b 0x7cc29b82ec800f 0xd3c11e400f83c2 0xec41da83ed06de) (w 0x52c04f800e802f 0x941a6400f8092 0xdac0d481bb09e2 0xe4c29e822304a6))))) (q (q (q (q (w 0x52c04f807d05da 0x8e03382f303c2 0x28c23a817b096d 0x8b40f582390642) (w 0x7e00f812c804b 0xd3c122844d0585 0x94c15b81fb07f2 0x42504027834e)) (q (w 0xce002849a805b 0x161c0d04039805a 0xfe10084f88077 0xe4022c3350945) (w 0x12419e803a8093 0x12e201cc02d0072 0x425f833d000a 0x40c06b40498072))) (q (q (w 0xaa402484b70097 0x601c8001097e 0x102201cc1af0575 0xffc0ff82530032) (w 0x7841b683f700fe 0xdbc1f8823c8033 0x1261d183ab09de 0x15c2028c06709da)) (q (w 0x86c133405785be 0xbbc17984c880bf 0x13c16f805080c3 0x5bc2a9840680a3) (w 0x19c0a28051002e 0x1a60d482e280a3 0x4740af801303e5 0x1c616f83a507da)))) (q (q (q (w 0x1fa039c3e309d5 0x1941b683f7003a 0x30c0d48538803b 0x1de1a683a080cb) (w 0x163c22f82ad0095 0x8415680d88103 0x7f41fe837100fe 0x514033804f03c2)) (q (w 0x23e177808d849e 0x23c15485270925 0x1324179808c812b 0x2360f382a1012a) (w 0x7f411681f507f9 0x13c16f81e107ea 0x86c24d409785e6 0x20404680328137))) (q (q (w 0x8841d340018002 0x3d2046c4590103 0xe8c0cf809d8832 0x9ac008811d03de) (w 0x50c08382df015e 0xfc411a81f08147 0x46c02b83ab0132 0x50c08382df03c2)) (q (w 0x26605681ca80af 0x5bc0c980f9019e 0x10840c0818500ae 0x1bc03883b10722) (w 0x41c17581e100d6 0x15e0518143017a 0xaa052c53503f9 0x4406880f5083e))))))) (q (q (q (q (q (q (w 0x2f408380af071e 0x160c01740118286 0xb3c134402b8082 0xc0423384fb060e) (w 0x34c1608420805f 0x3e40ca80210302 0x5ec017851f0106 0x10402a80110056)) (q (w 0x16c035806f00ae 0x23405e8143014a 0xb7c08981e1049e 0x159c015c10705d6) (w 0x38c05680b2805f 0x108406980d1030a 0x2241d883910042 0x16c035806f00e2))) (q (q (w 0x2f408382eb03c2 0x6a02bc0a30286 0x1c40f881f30006 0xec40d3825107da) (w 0x1940998539014a 0x78405184fb00ae 0x136c08382eb05be 0x192001c143017a)) (q (w 0x147c238401b80de 0xecc1a080d301f2 0x22c02d80210266 0x6c00884fb010e) (w 0x1040298055008e 0xbc05e81430006 0x78401584db0616 0xbac16f80010602)))) (q (q (q (w 0xb3c2a84003820e 0x8614d84688023 0xfac1ca800d0131 0x11f2006c14307e6) (w 0x7c2015c47f0532 0x150c270402f8a22 0xc0426d830905ea 0x12bc14f8458808f)) (q (w 0xeac1f8852e80af 0x5bc0bd811b0056 0x1dc006402b85be 0xd4408d811d015a) (w 0x360a1810707e6 0x4c0cc80f901a9 0x340af81f30016 0xb7c03883910056))) (q (q (w 0x11fa005c143020e 0x60427b400d853e 0x340bd81950642 0x8bc11a8409039e) (w 0x21429781f1045a 0xeac277844907e2 0x2c057811d0746 0x41c17582df03c2)) (q (w 0x1bc0358143049e 0x6040d8800c8017 0x2c1fa80730472 0x93c08382eb05be) (w 0x16c2c1400b8286 0x5ec0ca818100e6 0x2c0208053001a 0x93c02b81430042))))) (q (q (q (q (w 0xbac0008003008e 0x1172001c495020e 0xe00180810a92 0x105c20783530139) (w 0x41c13580af04ea 0x361e283a68017 0x120c22d401382f2 0xc04090800c8043)) (q (w 0xc18080210026 0x4e0d084b6801b 0x1592001c003001a 0x93c033807d04c2) (w 0x12b2006c04f05be 0xedc0f980c904e2 0xdc41a883ed00fe 0xff41fb834f059a))) (q (q (w 0x25c27580a5061a 0xb7c0f08067020e 0x5140064021809e 0xae0ab848e801b) (w 0xfc400c819d03e5 0x661db83ab074a 0x5c1d280af076d 0x19c20380478762)) (q (w 0x6202bc04f05be 0xb7c17581e1015e 0x1fa00cc067009e 0xff41db83710192) (w 0x41c2758049014a 0x13c16f81e100ce 0x1fc036836a80cb 0xedc05480c9073e)))) (q (q (q (w 0x1240c281870266 0x19c0838057002e 0x13c16f82eb03c2 0x28c00c401780ca) (w 0xbac00b4019809e 0x19613e84c6802f 0x5c01082510031 0x7c200cc02b05d6)) (q (w 0xd441f88117057a 0xabc13a8417082a 0x131c057826b02c6 0xb7c0f080190992) (w 0x124a00cc02b009e 0xb3c00c826f002e 0xac2a382f905ea 0x424780010006))) (q (q (w 0x5c2418490802f 0xd4420983c2802f 0x4ca00cc3f307de 0x19c16f8107008e) (w 0x104415783c28043 0xff41fb832306a2 0x7842b281fd045a 0x45a023c2eb05be)) (q (w 0x13ac0b783fd06a2 0x11e05782eb008e 0x4c010c04f0041 0x130c29f80bd0027) (w 0xb8417a82f909aa 0xc00b84a90a8e 0xe2b780018002 0xeda00bc2910ad1)))))) (q (q (q (q (q (w 0x19c01080490196 0x12602782df05e6 0xbd4146813508d1 0x1b6110845880d7) (w 0xc2c036858f08ad 0x40358291051a 0x9f4233406b8006 0x1b6146830b0442)) (q (w 0xe615981030071 0x1ae035806d0001 0x132400684830979 0x1382036c2f905ea) (w 0x4146806d0a96 0x1b6035800305ea 0x129c241800d0949 0x147c291400d85f2))) (q (q (w 0xfd401281f280df 0xb6c0f0810300de 0xfdc1f683fd06e2 0x12d4033824f09d6) (w 0xb3c00680950076 0x1b414882f905c2 0x36000800300d6 0xa341858033002d)) (q (w 0x962a184b8802f 0x4036800d002d 0xac0248064801b 0xf2200bc0c7051a) (w 0x940dc824f0142 0x53424182cf0976 0x12d40e484c68057 0xbe416780170056)))) (q (q (q (w 0x13c16f8050802f 0xe601c830a8057 0xb8401584a7098e 0x3400b828d05f2) (w 0xae000800300d6 0xb3c25681c90949 0xe42c384ba8077 0xac000828d0076)) (q (w 0x4035800d002e 0x53400940018006 0xbd426a82e1017a 0xc17c80010986) (w 0x23c25b400d80d6 0x135400281a109a2 0xc17c84c305ea 0x400684a900d6))) (q (q (w 0x1282001c02d0003 0x9f424e40018002 0xc146848f052a 0xc146804b0002) (w 0x46c04980348003 0x78402981f100e2 0x3d2001c3ed020e 0x10441a082450162)) (q (w 0x9ac16d83b10766 0x82006c107015e 0x4ea009c2ef017a 0x424a40178312) (w 0x1282010c33d0003 0x1382015c29d0a4a 0x1094076402d8436 0x42c1a8841309ae))))) (q (q (q (q (w 0x7c401783f307de 0x9ac289819d033e 0x13c0f082df015e 0x8404d40358522) (w 0xe615382f9060a 0xa44006c00d0841 0x54c22e84690306 0x41c14884c88077)) (q (w 0xb7c0f8802f0032 0x60c0064019815e 0x13842d0847e801b 0x11dc2ce84c4805f) (w 0xbc148800b0093 0x13c02980550076 0xc84157822d0032 0x660a982df063e))) (q (q (w 0x60c0b9843b0841 0x139c26380e7020e 0xc1c16783210032 0x54c01c82a70042) (w 0xbac015800103c2 0x9601080248033 0xa4400a40198032 0xea41578413002b)) (q (w 0xb7c057811702c6 0x5040c08190805f 0xdc023805b00f6 0x3ec06a817f0122) (w 0xd426b82d9080a 0x104c00e810b0212 0x67c2c084ef0682 0xc341d183a9074a)))) (q (q (q (w 0x9ac01781170a26 0xc640f080af0522 0x54c16f816f031a 0x7602782eb0002) (w 0xb400e821b09bd 0x8418482f909b6 0x7600c802b05f2 0x14cc23f822d0a59)) (q (w 0xec1d5859d07e2 0x41c0c180570232 0xb7c0f084c909c2 0x2bc030800102a6) (w 0xec0068048805b 0xa44017804f00a6 0x40a981e1005a 0xe94001400d80c2))) (q (q (w 0x16741d883b508fa 0x60c233801b0842 0x131c26f8013020e 0xc1c167800d09ce) (w 0x7403082a70042 0x40f082df02a6 0x9400c816f0056 0xa8c13e40038942)) (q (w 0x12aa001c003001b 0x12c4009c5430042 0xb5c17340038006 0x6e169828e8033) (w 0x1f200ec2db0161 0xba40134025840e 0xb74148800a804f 0x842a184c48017)))))))) (q (q (q (q (q (w 0x13c400f84088057 0x7340ce836b04a2 0x15fc00782ed004a 0xb6c0338183013e) (w 0x158c11184f2801f 0xd3c0f8801d0046 0xed41f68411007a 0xa4409680270762)) (q (w 0x137c05e82db04d6 0xcf40c181e109c2 0x11fa00ec14900ce 0x17a007c4e7001e) (w 0xed41a785630492 0x146c00780bd025a 0x5241538305059e 0x86c03380010306))) (q (q (w 0x3e0008319003a 0xa94000833d0935 0x3e015829b001e 0x4153833d0ab5) (w 0x4c0018549001e 0x419e8032801f 0xa9c221400f801e 0x3e250800f0027)) (q (w 0xd3c034825103f9 0x4b41d883b5007a 0x138405e8291026e 0x78426f829b05b6) (w 0x76000818305e6 0x48c0be833d000d 0xc10080010082 0x119200fc00f0402)))) (q (q (q (w 0x84011c2070406 0x740088304804b 0x19c0be84c5054e 0x1314026853f0086) (w 0x9423280070956 0x3c00f80030a92 0x2040118001031a 0x138c1018020800f)) (q (w 0x462a18007800e 0xc10082470a05 0x3c25f80530902 0x492001c011000e) (w 0x3c00180078082 0x3c19e80288007 0x1400140118002 0x163c001803f0022))) (q (q (w 0x1c00740038006 0x2001c4a10006 0x600182050676 0xf72001c0170061) (w 0x15b42cc400585ba 0x51c0838293017a 0xd440048004800f 0x2c00a841706a6)) (q (w 0x41c16e8291015e 0x14ac28a4005817a 0x125a004c2150936 0x98a004c0090002) (w 0x2e12c820f0482 0x1262007c0090931 0x96a004c0090016 0x240ec81bd041e))))) (q (q (q (q (w 0xcdc24a4009841e 0x4610884f88017 0x5617d81ad0515 0x128200bc17700b1) (w 0x7607f84570102 0x118a00fc5430935 0x12010c4610002 0xbc400340058286)) (q (w 0x4c42aa811a800f 0x85c00b4023820e 0x12440908125074e 0x19c01140178102) (w 0xa011c14505e6 0xd44011849305f2 0x128c11b83f3072a 0x126416f804f0002))) (q (q (w 0x14ac1d38213092e 0x60098081002e 0xe10980210089 0x4e1808219074d) (w 0x4c0f48003074d 0x600f80810002 0x13fa001c4dd0921 0x3a009c0190a12)) (q (w 0x62c09d40098012 0x7140278432802f 0x6c009805d00c6 0x8340578005000e) (w 0x126a001c2950006 0x128424e80030012 0x123c0fb845705ee 0xa7400a4003893e)))) (q (q (w 0x1252001c00d0006 0x1d400b4005867a 0x1e4001849305fe 0xe251800f003a) (w 0x128400880050935 0x128c007800301fe 0xce400084a08007 0x128c00180090936)) (w 0x2a002c3330007 0x1425080030002 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1881065 : (runProg 5 (evenMask 217) (s1881065,get4 s1881065 0) p1881065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  intro h36 h63 h64 h80 h81 h92 h100 h120 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have good : Claims4 f s1881065 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2223,Z3742,(R u1 Z3 1)⟩,⟨Z591,Z2610,Z3958,Z591⟩,⟨Z1194,Z3052,Z1194,Z1194⟩,⟨Z1553,Z3489,Z1553,Z1553⟩⟩,⟨⟨Z141,(R u100 Z2269 100),Z3810,Z141⟩,⟨Z790,Z2682,(R u81 Z4012 81),Z790⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R Z3207 u122 122) u128 128),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R (R Z1734 u33 33) u36 36),Z3560,(R (R Z1734 u33 33) u36 36),(R (R Z1734 u33 33) u36 36)⟩⟩,⟨⟨Z459,Z2358,Z3864,Z459⟩,⟨Z954,(R u57 Z2922 57),Z4048,Z954⟩,⟨(R (R Z1393 u83 83) u89 89),Z3318,(R (R Z1393 u83 83) u89 89),(R (R Z1393 u83 83) u89 89)⟩,⟨(R u37 Z1907 37),Z3603,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z519,(R u64 Z2451 64),Z3929,Z519⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2999,Z4134,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1414,Z3399,Z1414,Z1414⟩,⟨(R u57 Z2067 57),Z3665,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2233,Z3763,(R u1 Z37 1)⟩,⟨(R (R Z616 u80 80) u92 92),Z2619,Z3966,(R (R Z616 u80 80) u92 92)⟩,⟨(R u57 Z1242 57),(R (R (R Z3101 u92 92) u122 122) u128 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1585,Z3501,Z1585,Z1585⟩⟩,⟨⟨(R Z163 u36 36),(R u37 Z2296 37),Z3825,(R Z163 u36 36)⟩,⟨Z894,(R u120 Z2691 120),Z4019,Z894⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),(R u64 (R u63 Z3221 63) 64),(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨Z1785,Z3568,Z1785,Z1785⟩⟩,⟨⟨Z472,Z2382,Z3880,Z472⟩,⟨Z992,(R u57 Z2927 57),Z4058,Z992⟩,⟨Z1399,Z3323,Z1399,Z1399⟩,⟨(R u101 Z1941 101),Z3620,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨Z525,(R (R Z2487 u80 80) u128 128),Z3933,Z525⟩,⟨(R u21 Z1081 21),(R u63 (R u57 Z3010 57) 63),Z4152,(R u21 Z1081 21)⟩,⟨(R u21 Z1464 21),Z3427,(R u21 Z1464 21),(R u21 Z1464 21)⟩,⟨Z2117,Z3689,Z2117,Z2117⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2255,Z3776,(R u1 Z44 1)⟩,⟨Z671,Z2651,(R u81 Z3984 81),Z671⟩,⟨(R Z1256 u17 17),(R u57 Z3111 57),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z1627,Z3509,Z1627,Z1627⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z2335,Z3840,(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨Z899,(R (R Z2777 u53 53) u56 56),Z4031,Z899⟩,⟨Z1364,(R u63 Z3237 63),Z1364,Z1364⟩,⟨(R u100 Z1865 100),Z3574,(R u100 Z1865 100),(R u100 Z1865 100)⟩⟩,⟨⟨Z477,(R u63 Z2394 63),Z3903,Z477⟩,⟨Z1013,(R u57 Z2947 57),Z4070,Z1013⟩,⟨Z1404,Z3339,Z1404,Z1404⟩,⟨(R u37 Z1971 37),Z3639,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨Z533,Z2551,(R u81 Z3942 81),Z533⟩,⟨(R u21 Z1130 21),(R u57 Z3014 57),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1506,Z3439,Z1506,Z1506⟩,⟨Z2140,Z3713,Z2140,Z2140⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u100 Z2264 100),Z3784,(R u1 Z92 1)⟩,⟨(R Z723 u80 80),Z2675,(R u81 Z3998 81),(R Z723 u80 80)⟩,⟨Z1310,Z3158,Z1310,Z1310⟩,⟨(R (R (R Z1658 u80 80) u92 92) u128 128),Z3521,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R (R Z1658 u80 80) u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z2342,Z3859,(R u1 Z408 1)⟩,⟨Z943,(R (R Z2829 u53 53) u56 56),Z4041,Z943⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),(R u64 (R u63 Z3270 63) 64),(R (R (R Z1388 u83 83) u89 89) u92 92),(R (R (R Z1388 u83 83) u89 89) u92 92)⟩,⟨(R u37 Z1879 37),Z3589,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z2409,Z3922,(R (R Z507 u66 66) u73 73)⟩,⟨(R (R (R Z1039 u82 82) u83 83) u92 92),(R u57 Z2952 57),Z4077,(R (R (R Z1039 u82 82) u83 83) u92 92)⟩,⟨Z1409,Z3359,Z1409,Z1409⟩,⟨(R u100 Z2048 100),Z3649,(R u100 Z2048 100),(R u100 Z2048 100)⟩⟩,⟨⟨Z565,Z2567,Z3946,Z565⟩,⟨Z1182,(R u121 Z3029 121),Z1182,Z1182⟩,⟨Z1539,Z3470,Z1539,Z1539⟩,⟨Z2188,Z3721,Z2188,Z2188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z2224,Z3746,(R u1 Z5 1)⟩,⟨(R (R Z612 u80 80) u92 92),Z2615,Z3959,(R (R Z612 u80 80) u92 92)⟩,⟨(R u120 Z1226 120),Z3076,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u63 Z1560 63),Z3491,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z149,(R u37 Z2278 37),Z3813,Z149⟩,⟨Z796,(R u120 (R u100 Z2685 100) 120),(R u81 Z4014 81),Z796⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z3210 u122 122) u128 128),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R (R Z1735 u33 33) u36 36),Z3563,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩⟩,⟨⟨Z463,Z2367,Z3866,Z463⟩,⟨Z956,(R u57 Z2923 57),Z4050,Z956⟩,⟨Z1396,Z3319,Z1396,Z1396⟩,⟨(R u37 Z1910 37),Z3613,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z520,(R (R Z2484 u80 80) u128 128),Z3930,Z520⟩,⟨(R u21 Z1077 21),(R u57 Z3001 57),Z4138,(R u21 Z1077 21)⟩,⟨(R u21 Z1449 21),Z3408,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u57 Z2070 57),Z3666,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2239,Z3773,(R u1 Z39 1)⟩,⟨(R (R Z617 u80 80) u92 92),(R (R Z2644 u83 83) u113 113),Z3973,(R (R Z617 u80 80) u92 92)⟩,⟨(R u57 Z1245 57),(R (R (R Z3104 u92 92) u122 122) u128 128),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z3503,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩⟩,⟨⟨(R Z164 u36 36),Z2299,Z3830,(R Z164 u36 36)⟩,⟨Z896,(R u120 (R u100 Z2692 100) 120),Z4025,Z896⟩,⟨Z1355,(R u63 Z3225 63),Z1355,Z1355⟩,⟨(R (R Z1788 u33 33) u36 36),Z3569,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩,⟨⟨Z473,Z2383,Z3881,Z473⟩,⟨Z993,(R u57 Z2928 57),Z4063,Z993⟩,⟨Z1400,Z3325,Z1400,Z1400⟩,⟨(R u37 Z1959 37),Z3632,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨Z528,(R u57 Z2490 57),Z3937,Z528⟩,⟨(R u21 Z1084 21),(R u63 (R u57 Z3011 57) 63),(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R u21 Z1467 21),Z3432,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2135,Z3707,Z2135,Z2135⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u100 Z2257 100),Z3780,(R u1 Z45 1)⟩,⟨Z681,Z2656,(R u81 Z3986 81),Z681⟩,⟨Z1288,(R u57 Z3112 57),Z1288,Z1288⟩,⟨(R (R Z1654 u92 92) u128 128),Z3512,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩⟩,⟨⟨(R Z326 u5 5),Z2336,Z3841,(R Z326 u5 5)⟩,⟨(R Z906 u17 17),(R u120 Z2790 120),Z4032,(R Z906 u17 17)⟩,⟨Z1365,(R u64 (R u63 Z3265 63) 64),Z1365,Z1365⟩,⟨(R u100 Z1866 100),Z3577,(R u100 Z1866 100),(R u100 Z1866 100)⟩⟩,⟨⟨Z478,(R u63 Z2399 63),Z3916,Z478⟩,⟨Z1014,(R u57 Z2948 57),Z4071,Z1014⟩,⟨Z1405,Z3341,Z1405,Z1405⟩,⟨(R u37 Z1972 37),Z3641,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨Z544,Z2562,Z3943,Z544⟩,⟨(R u21 Z1131 21),(R u57 Z3015 57),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1512,Z3446,Z1512,Z1512⟩,⟨Z2141,Z3715,Z2141,Z2141⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u100 Z2266 100),Z3789,(R u1 Z102 1)⟩,⟨(R Z775 u80 80),(R u120 Z2678 120),(R u81 Z4000 81),(R Z775 u80 80)⟩,⟨Z1311,Z3178,Z1311,Z1311⟩,⟨Z1712,Z3522,Z1712,Z1712⟩⟩,⟨⟨(R u1 Z414 1),Z2347,Z3861,(R u1 Z414 1)⟩,⟨Z944,(R (R u120 Z2911 120) u128 128),Z4042,Z944⟩,⟨(R (R (R Z1389 u83 83) u89 89) u92 92),(R u64 (R u63 Z3271 63) 64),(R (R (R Z1389 u83 83) u89 89) u92 92),(R (R (R Z1389 u83 83) u89 89) u92 92)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3598,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨Z512,Z2413,Z3923,Z512⟩,⟨(R u21 Z1044 21),(R u57 Z2954 57),Z4121,(R u21 Z1044 21)⟩,⟨Z1410,Z3384,Z1410,Z1410⟩,⟨(R u120 (R u100 Z2054 100) 120),Z3651,(R u120 (R u100 Z2054 100) 120),(R u120 (R u100 Z2054 100) 120)⟩⟩,⟨⟨Z570,(R (R Z2588 u113 113) u122 122),Z3952,Z570⟩,⟨Z1187,(R u121 Z3039 121),Z1187,Z1187⟩,⟨Z1542,Z3471,Z1542,Z1542⟩,⟨Z2191,Z3722,Z2191,Z2191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2226,Z3749,(R u1 Z9 1)⟩,⟨(R Z613 u80 80),Z2616,(R u81 Z3962 81),(R Z613 u80 80)⟩,⟨(R u120 Z1228 120),(R (R Z3099 u122 122) u128 128),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u63 Z1566 63),Z3495,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z155,(R u37 Z2284 37),Z3817,Z155⟩,⟨Z800,(R u100 Z2687 100),Z4017,Z800⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R u64 (R u63 Z3214 63) 64),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨Z1765,Z3564,Z1765,Z1765⟩⟩,⟨⟨Z466,Z2369,Z3868,Z466⟩,⟨(R Z962 u17 17),(R u57 Z2925 57),Z4056,(R Z962 u17 17)⟩,⟨Z1397,Z3321,Z1397,Z1397⟩,⟨(R u37 Z1911 37),Z3615,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z521,(R (R Z2485 u80 80) u128 128),Z3931,Z521⟩,⟨(R u21 Z1078 21),(R u57 Z3002 57),Z4139,(R u21 Z1078 21)⟩,⟨(R u21 Z1452 21),Z3412,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u57 Z2074 57),Z3668,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2242,Z3774,(R u1 Z42 1)⟩,⟨(R Z640 u5 5),Z2647,Z3979,(R Z640 u5 5)⟩,⟨(R u57 Z1248 57),Z3105,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1606,Z3506,Z1606,Z1606⟩⟩,⟨⟨(R u100 Z185 100),Z2329,Z3833,(R u100 Z185 100)⟩,⟨Z897,(R u100 Z2693 100),Z4026,Z897⟩,⟨Z1362,(R u63 Z3227 63),Z1362,Z1362⟩,⟨(R u100 Z1799 100),Z3570,(R u100 Z1799 100),(R u100 Z1799 100)⟩⟩,⟨⟨Z474,Z2387,Z3885,Z474⟩,⟨Z995,(R u57 Z2929 57),Z4068,Z995⟩,⟨Z1402,Z3327,Z1402,Z1402⟩,⟨(R u37 Z1969 37),Z3635,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨Z531,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3938,Z531⟩,⟨(R u21 Z1085 21),(R u63 (R u57 Z3012 57) 63),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1470,Z3433,Z1470,Z1470⟩,⟨Z2138,Z3708,Z2138,Z2138⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u100 Z2260 100),Z3782,(R u1 Z90 1)⟩,⟨Z687,Z2662,(R u81 Z3988 81),Z687⟩,⟨Z1305,(R u63 (R u57 Z3118 57) 63),Z1305,Z1305⟩,⟨(R (R (R Z1655 u80 80) u92 92) u128 128),Z3515,(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z1655 u80 80) u92 92) u128 128)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z2340,Z3854,(R (R Z348 u67 67) u69 69)⟩,⟨(R Z908 u17 17),Z2796,Z4034,(R Z908 u17 17)⟩,⟨Z1366,(R u64 (R u63 Z3267 63) 64),Z1366,Z1366⟩,⟨(R u100 Z1870 100),Z3578,(R u100 Z1870 100),(R u100 Z1870 100)⟩⟩,⟨⟨Z479,Z2400,Z3918,Z479⟩,⟨Z1015,(R u57 Z2949 57),Z4072,Z1015⟩,⟨Z1407,Z3351,Z1407,Z1407⟩,⟨(R (R Z2032 u36 36) u56 56),Z3644,(R (R Z2032 u36 36) u56 56),(R (R Z2032 u36 36) u56 56)⟩⟩,⟨⟨Z557,Z2563,Z3944,Z557⟩,⟨(R u21 Z1133 21),(R u121 Z3027 121),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1524,Z3458,Z1524,Z1524⟩,⟨Z2143,Z3716,Z2143,Z2143⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u100 Z2267 100),Z3791,(R u1 Z103 1)⟩,⟨Z788,(R u120 (R u100 Z2679 100) 120),(R u81 Z4002 81),Z788⟩,⟨Z1312,(R (R Z3205 u122 122) u128 128),Z1312,Z1312⟩,⟨Z1729,Z3524,Z1729,Z1729⟩⟩,⟨⟨(R u1 Z420 1),Z2348,Z3862,(R u1 Z420 1)⟩,⟨Z945,(R u57 Z2917 57),Z4043,Z945⟩,⟨(R (R Z1390 u89 89) u92 92),(R u64 (R u63 Z3274 63) 64),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3601,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z515,(R u64 Z2438 64),Z3924,Z515⟩,⟨(R u21 Z1046 21),(R u57 Z2955 57),Z4131,(R u21 Z1046 21)⟩,⟨Z1411,Z3385,Z1411,Z1411⟩,⟨(R u100 Z2055 100),Z3661,(R u100 Z2055 100),(R u100 Z2055 100)⟩⟩,⟨⟨Z588,(R (R (R Z2589 u82 82) u113 113) u122 122),Z3953,Z588⟩,⟨Z1188,(R u121 Z3040 121),Z1188,Z1188⟩,⟨Z1545,Z3475,Z1545,Z1545⟩,⟨Z2193,Z3724,Z2193,Z2193⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z2227,Z3756,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R Z614 u80 80) u92 92),Z2618,Z3964,(R (R Z614 u80 80) u92 92)⟩,⟨(R u57 Z1239 57),(R (R (R Z3100 u92 92) u122 122) u128 128),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 Z1571 63),Z3500,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z158,(R u37 Z2287 37),Z3823,Z158⟩,⟨Z802,(R u120 (R u100 Z2690 100) 120),Z4018,Z802⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R u64 (R u63 Z3215 63) 64),(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨Z1782,Z3566,Z1782,Z1782⟩⟩,⟨⟨Z469,Z2371,Z3875,Z469⟩,⟨Z989,(R u57 Z2926 57),Z4057,Z989⟩,⟨Z1398,Z3322,Z1398,Z1398⟩,⟨(R u37 Z1913 37),Z3616,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z522,(R (R Z2486 u80 80) u128 128),Z3932,Z522⟩,⟨(R u21 Z1080 21),(R u57 Z3003 57),Z4141,(R u21 Z1080 21)⟩,⟨(R u21 Z1456 21),Z3424,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u57 Z2083 57),Z3670,(R u57 Z2083 57),(R u57 Z2083 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u100 Z2254 100),Z3775,(R u1 Z43 1)⟩,⟨(R Z644 u5 5),Z2649,(R u81 Z3982 81),(R Z644 u5 5)⟩,⟨(R u57 Z1251 57),(R u63 (R u57 Z3106 57) 63),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u64 Z1626 64),Z3508,(R u64 Z1626 64),(R u64 Z1626 64)⟩⟩,⟨⟨(R u100 Z187 100),Z2330,Z3835,(R u100 Z187 100)⟩,⟨Z898,Z2753,Z4027,Z898⟩,⟨Z1363,(R u63 Z3231 63),Z1363,Z1363⟩,⟨(R u100 Z1855 100),Z3572,(R u100 Z1855 100),(R u100 Z1855 100)⟩⟩,⟨⟨Z475,(R u63 Z2388 63),Z3901,Z475⟩,⟨Z1011,(R u121 Z2935 121),Z4069,Z1011⟩,⟨Z1403,Z3328,Z1403,Z1403⟩,⟨(R u37 Z1970 37),Z3637,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨Z532,Z2541,Z3940,Z532⟩,⟨(R u21 Z1086 21),(R u57 Z3013 57),(R u21 Z1086 21),(R u21 Z1086 21)⟩,⟨Z1500,Z3437,Z1500,Z1500⟩,⟨Z2139,Z3712,Z2139,Z2139⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u100 Z2263 100),Z3783,(R u1 Z91 1)⟩,⟨Z692,(R u120 Z2674 120),(R u81 Z3996 81),Z692⟩,⟨Z1309,(R u57 Z3124 57),Z1309,Z1309⟩,⟨(R (R Z1656 u80 80) u128 128),Z3517,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩⟩,⟨⟨Z377,Z2341,Z3858,Z377⟩,⟨Z941,(R u63 Z2823 63),Z4035,Z941⟩,⟨Z1367,(R u64 (R u63 Z3268 63) 64),Z1367,Z1367⟩,⟨(R u37 Z1873 37),Z3579,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨Z480,(R u63 Z2401 63),(R u81 Z3921 81),Z480⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),(R u57 Z2950 57),Z4076,(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨Z1408,Z3353,Z1408,Z1408⟩,⟨(R u120 Z2045 120),Z3645,(R u120 Z2045 120),(R u120 Z2045 120)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z2565,Z3945,(R (R Z560 u67 67) u73 73)⟩,⟨(R u21 Z1144 21),(R u121 Z3028 121),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1538,Z3469,Z1538,Z1538⟩,⟨Z2170,Z3718,Z2170,Z2170⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2268,Z3792,(R u1 Z104 1)⟩,⟨Z789,(R u100 Z2681 100),(R u81 Z4004 81),Z789⟩,⟨Z1314,(R (R Z3206 u122 122) u128 128),Z1314,Z1314⟩,⟨Z1732,Z3525,Z1732,Z1732⟩⟩,⟨⟨Z429,Z2353,Z3863,Z429⟩,⟨Z946,(R u57 Z2918 57),Z4047,Z946⟩,⟨(R (R (R Z1391 u83 83) u89 89) u92 92),Z3317,(R (R (R Z1391 u83 83) u89 89) u92 92),(R (R (R Z1391 u83 83) u89 89) u92 92)⟩,⟨(R u37 Z1906 37),Z3602,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z516,Z2439,Z3925,Z516⟩,⟨(R u21 Z1050 21),(R u57 Z2956 57),Z4133,(R u21 Z1050 21)⟩,⟨Z1412,Z3390,Z1412,Z1412⟩,⟨(R u120 Z2057 120),Z3663,(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩,⟨⟨Z589,(R (R Z2593 u82 82) u122 122),Z3954,Z589⟩,⟨Z1193,(R u121 Z3041 121),Z1193,Z1193⟩,⟨(R (R Z1547 u86 86) u93 93),Z3488,(R (R Z1547 u86 86) u93 93),(R (R Z1547 u86 86) u93 93)⟩,⟨Z2194,Z3733,Z2194,Z2194⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1881065 ok1881065)
