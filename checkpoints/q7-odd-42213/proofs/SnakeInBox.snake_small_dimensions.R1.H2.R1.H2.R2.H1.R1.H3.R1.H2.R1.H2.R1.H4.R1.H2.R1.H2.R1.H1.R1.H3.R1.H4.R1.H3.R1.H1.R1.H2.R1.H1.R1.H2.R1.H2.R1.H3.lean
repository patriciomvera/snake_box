import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2745700 : Store4 := (node (node (node (node (node (lf 57349) (lf 12752183474) (lf 893035) (lf 3416479)) (node (lf 7674566190327676371080) (lf 4228358177) (lf 974899) (lf 15302156388)) (node (lf 2214846481) (lf 5302181903) (lf 141304358985919) (lf 983107)) (node (lf 7315365933) (lf 53332690001999) (lf 3211591) (lf 7315365933))) (node (node (lf 4630814725) (lf 12685107355) (lf 110016824881924623630434348) (lf 100065222246416)) (node (lf 46731190509573) (lf 11953940561512599404548) (lf 8389566565) (lf 11275075624)) (node (lf 1466531) (lf 14027432081) (lf 3293443) (lf 786518)) (node (lf 7449600047) (lf 1585320401323032608) (lf 3473749) (lf 7449600047))) (node (node (lf 891803995215036551) (lf 68723570810909) (lf 69826438291503) (lf 126454307012636)) (node (lf 10256632915856606773254) (lf 1044949476048404616) (lf 2056315) (lf 131953475846196)) (node (lf 8412526040113556504708) (lf 12617996332616565440534) (lf 3326231) (lf 126459138850916)) (node (lf 3288703017) (lf 1062977070777794724) (lf 3490145) (lf 3288703017))) (node (node (lf 112710479126669) (lf 8523341879) (lf 13577312605488510992432) (lf 15771877406)) (node (lf 121506572181645) (lf 7315497029) (lf 14020088513050675216444) (lf 139650191573046)) (node (lf 1384489) (lf 53332555767885) (lf 3522861) (lf 17047576702)) (node (lf 12550856883) (lf 66527500754985) (lf 3457393) (lf 12550856883)))) (node (node (node (lf 1106053) (lf 450613) (lf 1941739) (lf 3359103)) (node (lf 7674638256168252833928) (lf 1597507) (lf 811091) (lf 1925283)) (node (lf 6509830161) (lf 16040714439) (lf 1153061709118423230) (lf 17046683715)) (node (lf 12685025453) (lf 69825364451415) (lf 3195211) (lf 12685025453))) (node (node (lf 13221601413) (lf 1548349) (lf 139104396091597) (lf 9664659472)) (node (lf 10537312403) (lf 1630279) (lf 7852564533) (lf 138549740404776)) (node (lf 55528894341157) (lf 5839151123) (lf 3449251) (lf 1925206)) (node (lf 11879702671) (lf 8634112179769926238370) (lf 3408215) (lf 11879702671))) (node (node (lf 11342520455) (lf 139100906021021) (lf 140203907735759) (lf 138548935098396)) (node (lf 50029859676187) (lf 1794253) (lf 8523833435) (lf 12214362166)) (node (lf 88858040197222780681601030) (lf 1794139) (lf 3522845) (lf 138553766936676)) (node (lf 132503030849705) (lf 108203214782563847118798886) (lf 3457381) (lf 132503030849705))) (node (node (lf 1171471) (lf 69823216705567) (lf 141303419363561) (lf 139648580960286)) (node (lf 8117414157133615890572) (lf 14832738501) (lf 1153060609606910172) (lf 1597526)) (node (lf 1044928033423917192) (lf 68725987057693) (lf 3424565) (lf 17046683768)) (node (lf 4094074901) (lf 66528037642281) (lf 3252619) (lf 4094074901)))) (node (node (node (lf 1597575) (lf 434217) (lf 1941613) (lf 3473791)) (node (lf 14161191059) (lf 811075) (lf 2056371) (lf 16912769148)) (node (lf 10805813393) (lf 1712209) (lf 17249059068) (lf 15301640276)) (node (lf 11611185293) (lf 140202699612319) (lf 3342667) (lf 11611185293))) (node (node (lf 7231862348606289805445) (lf 68723570860061) (lf 9298240007368015970476) (lf 98966515908636)) (node (lf 12147990677) (lf 15503843527) (lf 8121147479) (lf 13087703092)) (node (lf 95119098552453) (lf 12544308438262509879364) (lf 3178761) (lf 17046683734)) (node (lf 16040452263) (lf 107598678076773038304280644) (lf 3539287) (lf 16040452263))) (node (node (lf 1122437) (lf 139100905906333) (lf 8855513644349823500462) (lf 98966650126366)) (node (lf 102814874558611) (lf 1925327) (lf 16980599003) (lf 12214599734)) (node (lf 100616656707719) (lf 14832853147) (lf 3522847) (lf 131956831289446)) (node (lf 1080961229026328720) (lf 1071984270166999206) (lf 3424615) (lf 1080961229026328720))) (node (node (lf 113810124972175) (lf 140200551866527) (lf 8892402629997261095088) (lf 12080930868)) (node (lf 86441664369572614550765582) (lf 14832738445) (lf 1153060608667254972) (lf 15302418532)) (node (lf 1433773) (lf 105181121517887267174711324) (lf 3375425) (lf 1433773)) (node (lf 103366241173668) (lf 128108608659625) (lf 3473785) (lf 103366241173668)))) (node (node (node (lf 1089541) (lf 4228358203) (lf 68727060930637) (lf 86871082516496)) (node (lf 29139004465171) (lf 1859779) (lf 8389599349) (lf 11274838056)) (node (lf 319523) (lf 62128917192721) (lf 3187075) (lf 16107044948)) (node (lf 15906218125) (lf 1585320401457348688) (lf 3293521) (lf 15906218125))) (node (node (lf 4764917767) (lf 4094009373) (lf 62129856897071) (lf 10469670940)) (node (lf 47832446984211) (lf 1908935) (lf 8523800631) (lf 125356405981236)) (node (lf 125905424130181) (lf 102762974726246480931749908) (lf 3227925) (lf 16107044960)) (node (lf 1450033) (lf 1062977070778040516) (lf 3375457) (lf 1450033))) (node (node (lf 15944059559941) (lf 4228341791) (lf 62129856946257) (lf 10603905054)) (node (lf 51129237069845) (lf 5436448837) (lf 16846119099) (lf 15772074038)) (node (lf 127005875364007) (lf 53332555817045) (lf 3195179) (lf 16108052592)) (node (lf 92484965266054652776169490) (lf 1908841) (lf 3309933) (lf 92484965266054652776169490))) (node (node (lf 927837191354310790) (lf 140200551768223) (lf 1007733) (lf 1335363)) (node (lf 999903581552459918) (lf 7449747535) (lf 14093884496544902398014) (lf 1597547)) (node (lf 1053944579064430754) (lf 121510666272924) (lf 3547567) (lf 1053944579064430754)) (node (lf 103366241058964) (lf 16175145189) (lf 3219847) (lf 103366241058964))))) (node (node (node (node (lf 155653) (lf 12282380454) (lf 909419) (lf 3441021)) (node (lf 7674638247921714299016) (lf 516129) (lf 1007715) (lf 15436374118)) (node (lf 6509830175) (lf 7449862223) (lf 141304358887615) (lf 1597560)) (node (lf 7315234829) (lf 69825498701911) (lf 3227975) (lf 7315234829))) (node (node (lf 11074084997) (lf 12819325083) (lf 139104396091621) (lf 13087408144)) (node (lf 46732801187861) (lf 15369609413) (lf 8389566549) (lf 11275165736)) (node (lf 1859747) (lf 16174948497) (lf 3326211) (lf 15301640278)) (node (lf 7449468943) (lf 1859683) (lf 3490133) (lf 7449468943))) (node (node (lf 1188972292462395396) (lf 68723570745373) (lf 110620845065368920025317422) (lf 15771861020)) (node (lf 1319061) (lf 12175328519692063703106) (lf 8523849851) (lf 12080578612)) (node (lf 1368103) (lf 12618104422856248672278) (lf 3277083) (lf 15772450916)) (node (lf 3288702993) (lf 1892455) (lf 3514795) (lf 3288702993))) (node (node (lf 95118293049477) (lf 4228243487) (lf 13577312605488242360368) (lf 131951999451166)) (node (lf 6936696433977169445004) (lf 7315628109) (lf 14020088513050138345532) (lf 688195)) (node (lf 97318121824421) (lf 68725987057749) (lf 3227955) (lf 16107110512)) (node (lf 12282388627) (lf 66528037642341) (lf 3482023) (lf 12282388627)))) (node (node (node (lf 1335429) (lf 8120623157) (lf 1958123) (lf 3383707)) (node (lf 1543675923) (lf 565315) (lf 679987) (lf 16107462768)) (node (lf 10805829789) (lf 13893165199) (lf 1153061708313116862) (lf 17047249022)) (node (lf 11879686285) (lf 69825364418639) (lf 3244363) (lf 11879686285))) (node (node (lf 11074183301) (lf 4094124085) (lf 139104396091565) (lf 86871887822876)) (node (lf 12147925139) (lf 56630687948871) (lf 7852433461) (lf 139649252048936)) (node (lf 55528357404677) (lf 14698569875) (lf 3514795) (lf 16107044950)) (node (lf 16040468655) (lf 1876069) (lf 3424599) (lf 16040468655))) (node (node (lf 9731907717) (lf 103915996946589) (lf 140203907735727) (lf 139648446742556)) (node (lf 10404369013426366930962) (lf 1925325) (lf 8523833403) (lf 13087719478)) (node (lf 100617059377319) (lf 8255168603) (lf 3359007) (lf 139653278580836)) (node (lf 97318390276241) (lf 108203214755541699262988326) (lf 3506533) (lf 97318390276241))) (node (node (lf 17043571204103) (lf 69823216672799) (lf 141303419347153) (lf 11274616867)) (node (lf 1302559) (lf 15906480325) (lf 1153060609606910140) (lf 786499)) (node (lf 1044931881915957384) (lf 68725718556749) (lf 3506485) (lf 139654889193596)) (node (lf 3557072917) (lf 13282196226605860044840) (lf 3375481) (lf 3557072917)))) (node (node (node (lf 1335443) (lf 991285) (lf 68727060930661) (lf 3506559)) (node (lf 14161240211) (lf 1614019) (lf 1859763) (lf 17046986878)) (node (lf 88521290514576) (lf 62128917192783) (lf 17249059056) (lf 15435874388)) (node (lf 15906218149) (lf 140202699514015) (lf 3440975) (lf 15906218149))) (node (node (lf 1105927) (lf 4094074925) (lf 1957999) (lf 100066027552796)) (node (lf 12147925125) (lf 15503777927) (lf 8121147447) (lf 12080283700)) (node (lf 125905692598437) (lf 12544200348022960848916) (lf 3211529) (lf 15301640288)) (node (lf 12819226767) (lf 107598678076773038304280612) (lf 3178845) (lf 12819226767))) (node (node (lf 11342585993) (lf 1135011022429847708) (lf 9372026984762365821102) (lf 100066161770526)) (node (lf 120409073901723) (lf 1794243) (lf 16980598971) (lf 125356540198966)) (node (lf 127005875314855) (lf 14967070931) (lf 3227941) (lf 15436021862)) (node (lf 1466419) (lf 1044962122311188646) (lf 3457383) (lf 1466419))) (node (node (lf 96217938911367) (lf 105015642808479) (lf 9445818464107209818288) (lf 12214255651)) (node (lf 855771900802187406) (lf 15906480269) (lf 2089087) (lf 15435874371)) (node (lf 1532077) (lf 139103053766813) (lf 3408193) (lf 1532077)) (node (lf 103366241173652) (lf 16175145191) (lf 3506553) (lf 103366241173652)))) (node (node (node (lf 1409392645) (lf 4228341811) (lf 68726792429645) (lf 10939924496)) (node (lf 46731190509587) (lf 1613893) (lf 8121131109) (lf 13087604776)) (node (lf 417827) (lf 12396716465226540220432) (lf 3195139) (lf 983124)) (node (lf 1433647) (lf 12986944728738600452128) (lf 3375445) (lf 1433647))) (node (node (lf 11208302727) (lf 8389107757) (lf 69826572574799) (lf 10469687324)) (node (lf 47830836371463) (lf 1630345) (lf 7986798679) (lf 126455917625396)) (node (lf 125906229502117) (lf 12544308438262509764628) (lf 3326229) (lf 983136)) (node (lf 3288719401) (lf 1062977070778040484) (lf 3408225) (lf 3288719401))) (node (node (lf 24740957921293) (lf 8523341883) (lf 62129856716849) (lf 10603986974)) (node (lf 85837127663781805736280084) (lf 6241787981) (lf 2072701) (lf 131953610063926)) (node (lf 127005875298439) (lf 68725987057755) (lf 3244331) (lf 983147)) (node (lf 12282405043) (lf 62129454243941) (lf 3211631) (lf 12282405043))) (node (node (lf 44533509398543) (lf 860289795624386718) (lf 958547) (lf 1335380)) (node (lf 1318945) (lf 5436465167) (lf 14093884496544365527102) (lf 1925315)) (node (lf 1417261) (lf 1826911) (lf 3178821) (lf 1417261)) (node (lf 1499191) (lf 132506789388457) (lf 3309947) (lf 1499191))))) (node (node (node (node (lf 155655) (lf 12752183462) (lf 876643) (lf 3506557)) (node (lf 7674638256168252850316) (lf 499745) (lf 1007699) (lf 1925155)) (node (lf 2214830097) (lf 100949364644900102929432590) (lf 1153061709118554334) (lf 16912449603)) (node (lf 90673421238059478307602444) (lf 53332690001951) (lf 3342663) (lf 90673421238059478307602444))) (node (node (lf 10000375941) (lf 16845889723) (lf 132507057823949) (lf 9664462864)) (node (lf 46732801122309) (lf 15369543813) (lf 8389566517) (lf 15771959336)) (node (lf 1351717) (lf 5839167571) (lf 3350935) (lf 15435874390)) (node (lf 11879702695) (lf 6913040483) (lf 3539285) (lf 11879702695))) (node (node (lf 9731907719) (lf 103916399665309) (lf 140203907735783) (lf 131951865233436)) (node (lf 10738630792) (lf 1695949) (lf 8389615707) (lf 138550545711156)) (node (lf 56628540203047) (lf 12618104419007622332438) (lf 3326235) (lf 131956697071716)) (node (lf 7583703057) (lf 61029942616135) (lf 3539297) (lf 7583703057))) (node (node (lf 918828891648401540) (lf 8523341871) (lf 13577312604388730732592) (lf 10604183582)) (node (lf 8117414157133615939724) (lf 7315496973) (lf 14020088509751603462204) (lf 1597524)) (node (lf 792726454291169416) (lf 53332555767837) (lf 3309875) (lf 138554572243056)) (node (lf 12550824083) (lf 62129454227497) (lf 3359091) (lf 12550824083)))) (node (node (node (lf 1597573) (lf 450601) (lf 1925347) (lf 3408255)) (node (lf 3422724115) (lf 581699) (lf 111830139851395718072385586) (lf 983075)) (node (lf 88521357631633) (lf 16040845519) (lf 1148555359906676926) (lf 704596)) (node (lf 15906250925) (lf 52232641437727) (lf 3260747) (lf 15906250925))) (node (node (lf 13221666949) (lf 8389107771) (lf 139104127590573) (lf 10940022812)) (node (lf 99516339626131) (lf 56630687883271) (lf 8523817079) (lf 100067638165556)) (node (lf 88253503491431971867082756) (lf 119860928987282) (lf 3547567) (lf 983126)) (node (lf 12819226791) (lf 59930162520133) (lf 3473751) (lf 12819226791))) (node (node (lf 9731907717) (lf 139100905971885) (lf 140203773452495) (lf 10940039198)) (node (lf 10404369013426501148690) (lf 1695939) (lf 114248139091603012690067514) (lf 12214501430)) (node (lf 96218610196615) (lf 8255135771) (lf 3408159) (lf 15435915366)) (node (lf 132503030833321) (lf 131407143526599) (lf 3359079) (lf 132503030833321))) (node (node (lf 87420906365063) (lf 105015911309471) (lf 141303419117745) (lf 11275624488)) (node (lf 86441664369572614550798358) (lf 13758931085) (lf 1153060609606779068) (lf 1597536)) (node (lf 1044931881915941000) (lf 68725718556701) (lf 3522869) (lf 1044931881915941000)) (node (lf 93091568025196665124454420) (lf 132506789404901) (lf 3408249) (lf 93091568025196665124454420)))) (node (node (node (lf 1597587) (lf 8120606761) (lf 62129722662989) (lf 3539327)) (node (lf 945853788618653843) (lf 1630403) (lf 1728691) (lf 98967321215016)) (node (lf 1335331) (lf 62128917192781) (lf 17249042672) (lf 876628)) (node (lf 12684992653) (lf 122610177917086) (lf 3178833) (lf 12684992653))) (node (node (lf 1543626759) (lf 4094074909) (lf 69826572574823) (lf 10469531676)) (node (lf 99516339626117) (lf 1035941177349128326) (lf 8523800679) (lf 12080300084)) (node (lf 99517145063557) (lf 12544308438262509879316) (lf 3522833) (lf 15435874400)) (node (lf 16040583343) (lf 107598678058756990325784612) (lf 3277149) (lf 16040583343))) (node (node (lf 1187977) (lf 1564735) (lf 1974385) (lf 10603749406)) (node (lf 981886983952629915) (lf 1925339) (lf 17114816731) (lf 126456051843126)) (node (lf 127004935774343) (lf 14698569883) (lf 3227943) (lf 138553901154406)) (node (lf 3691421747) (lf 1071984270166769830) (lf 3211625) (lf 3691421747))) (node (node (lf 113810124955783) (lf 140200551833775) (lf 9445818464106941382832) (lf 12215148598)) (node (lf 999903581619609754) (lf 5436465223) (lf 69827243663423) (lf 15436636262)) (node (lf 1925295) (lf 139103053652125) (lf 3506497) (lf 1925295)) (node (lf 99517749035156) (lf 132506789404841) (lf 3539321) (lf 99517749035156)))) (node (node (node (lf 2483200005) (lf 8254873627) (lf 68726792429613) (lf 92368640737296)) (node (lf 46732801122323) (lf 55531042086981) (lf 8121131093) (lf 11274977320)) (node (lf 1351843) (lf 16174948559) (lf 3227907) (lf 16912449620)) (node (lf 7449485359) (lf 1585320401457348640) (lf 3391829) (lf 7449485359))) (node (node (lf 11208351879) (lf 8389107741) (lf 69826572574767) (lf 10469769244)) (node (lf 47832447049751) (lf 1908933) (lf 7986667575) (lf 12080472116)) (node (lf 125906229436549) (lf 52232641372183) (lf 3211543) (lf 16912449632)) (node (lf 3288719377) (lf 1044961022799544484) (lf 3440993) (lf 3288719377))) (node (node (lf 86321394720901) (lf 4228309039) (lf 62129722499121) (lf 125354929586206)) (node (lf 85837127663781805736230924) (lf 7315529805) (lf 14020088513050675347548) (lf 12214796342)) (node (lf 8486285992611741450374) (lf 53332555816989) (lf 3309867) (lf 1925240)) (node (lf 12550840499) (lf 66527500755045) (lf 3285391) (lf 12550840499))) (node (node (lf 82209907429036952849072136) (lf 1144019321196232862) (lf 1007735) (lf 1335382)) (node (lf 2214846493) (lf 6375989319) (lf 14093884494345342271550) (lf 16107044931)) (node (lf 4094009381) (lf 53332690034775) (lf 3227973) (lf 4094009381)) (node (lf 3691307031) (lf 15638241449) (lf 3375485) (lf 3691307031))))) (node (node (node (node (lf 9518817198302440767492) (lf 104465887019174) (lf 1007723) (lf 3539325)) (node (lf 7674638256168252850312) (lf 1441185969645944864) (lf 1007667) (lf 1335403)) (node (lf 6509830173) (lf 16040730831) (lf 1153061709118554302) (lf 16913031292)) (node (lf 11879686309) (lf 69825498701855) (lf 3162443) (lf 11879686309))) (node (node (lf 11074117765) (lf 9224227824150620029082) (lf 132507057823917) (lf 15771762704)) (node (lf 10182836931262867980292) (lf 1026932878448541828) (lf 7852564565) (lf 11275272232)) (node (lf 55528894308389) (lf 6107619411) (lf 3416479) (lf 876630)) (node (lf 12819243183) (lf 15504023779) (lf 3359063) (lf 12819243183))) (node (node (lf 11342520455) (lf 139100906021045) (lf 132507192058031) (lf 10469965852)) (node (lf 1269787) (lf 1679555) (lf 8389615675) (lf 139650057355316)) (node (lf 56628540137479) (lf 12618104422856248573974) (lf 3440925) (lf 15301804132)) (node (lf 97318524493969) (lf 108203214782563847118798918) (lf 3391845) (lf 97318524493969))) (node (node (lf 918828892453707908) (lf 8523341855) (lf 141303419363565) (lf 138549069316126)) (node (lf 8117414155484147122316) (lf 14832771277) (lf 141304224653501) (lf 704579)) (node (lf 1044931881915957412) (lf 68725987057741) (lf 3391797) (lf 16912449656)) (node (lf 1482805) (lf 66527500738601) (lf 3391859) (lf 1482805)))) (node (node (node (lf 1335431) (lf 991287) (lf 2056427) (lf 3441023)) (node (lf 3422740499) (lf 680003) (lf 2056419) (lf 1335416)) (node (lf 10805829777) (lf 16040714383) (lf 141304359002353) (lf 786516)) (node (lf 12684992677) (lf 69825364418591) (lf 3293515) (lf 12684992677))) (node (node (lf 13221798021) (lf 68723570860085) (lf 8855504637150434525356) (lf 92369446043676)) (node (lf 10537312389) (lf 12027736546106338197510) (lf 8121147495) (lf 12080144436)) (node (lf 99517413531813) (lf 51132995510293) (lf 3383707) (lf 16912449622)) (node (lf 11745419407) (lf 59930430971973) (lf 3490135) (lf 11745419407))) (node (node (lf 11342520453) (lf 139100905971869) (lf 140203773452463) (lf 92369580261406)) (node (lf 102815008792731) (lf 1794255) (lf 17114833147) (lf 12214517814)) (node (lf 127005338443943) (lf 14967087323) (lf 3440927) (lf 15772467302)) (node (lf 132503030800529) (lf 1071984270166999238) (lf 3408231) (lf 132503030800529))) (node (node (lf 96217938927759) (lf 140200551866551) (lf 9445818464107210014896) (lf 12080021539)) (node (lf 86441664369572614550798350) (lf 15906611405) (lf 1139548160517701820) (lf 15301640259)) (node (lf 10994736881380318609442) (lf 105181121531399715726917660) (lf 3350935) (lf 10994736881380318609442)) (node (lf 103915996881045) (lf 15638257893) (lf 3449251) (lf 103915996881045)))) (node (node (node (lf 873787397950718084) (lf 991273) (lf 62129722662957) (lf 85771570872336)) (node (lf 1220629) (lf 1728707) (lf 137454121795762) (lf 100066832859176)) (node (lf 303139) (lf 53331750395921) (lf 3162371) (lf 1925204)) (node (lf 15906349229) (lf 53332690051153) (lf 3211601) (lf 15906349229))) (node (node (lf 2617434119) (lf 8389107765) (lf 62129856897103) (lf 13087506460)) (node (lf 47830836371475) (lf 1712327) (lf 8523800663) (lf 12080382004)) (node (lf 125906229469349) (lf 12544308434414017740820) (lf 3178773) (lf 1925216)) (node (lf 16040452239) (lf 130307497435301) (lf 3318163) (lf 16040452239))) (node (node (lf 1384585) (lf 4228341815) (lf 62129856946281) (lf 13087522846)) (node (lf 981886983818403986) (lf 1053962173398220994) (lf 17114816699) (lf 12214689846)) (node (lf 100617059360903) (lf 1810525) (lf 3326247) (lf 139653412798566)) (node (lf 3959873587) (lf 1071983720075411622) (lf 3178861) (lf 3959873587))) (node (node (lf 927837190414786694) (lf 140200551833759) (lf 9445818463007429755056) (lf 1597475)) (node (lf 999903581619609742) (lf 6376005711) (lf 14093884496544902529118) (lf 1925187)) (node (lf 1925307) (lf 138553297944780) (lf 3522881) (lf 1925307)) (node (lf 846776247694688404) (lf 15638257833) (lf 3187075) (lf 846776247694688404)))) (node (node (node (lf 4630683653) (lf 12819341499) (lf 110016824881924623630630988) (lf 98965710602256)) (node (lf 29139004465157) (lf 55531042021381) (lf 8121131061) (lf 11274993704)) (node (lf 1368227) (lf 16174948557) (lf 3252619) (lf 17046683732)) (node (lf 7449468967) (lf 1585320401457250336) (lf 3424597) (lf 7449468967))) (node (node (lf 13356032135) (lf 68723570810925) (lf 69826438291535) (lf 125354795368476)) (node (lf 47832446984199) (lf 1908945) (lf 1693419988264583272) (lf 15772057652)) (node (lf 8412490009117514285188) (lf 12618104422856248672326) (lf 3227927) (lf 17046683744)) (node (lf 7583703087) (lf 1062975421309026468) (lf 3473761) (lf 7583703087))) (node (node (lf 95118293082253) (lf 4228309023) (lf 13577312605488510992464) (lf 126454441230366)) (node (lf 103914654638235) (lf 6241755205) (lf 14020088513050675347516) (lf 138550679928886)) (node (lf 8486322024707295297670) (lf 68725718605909) (lf 3326251) (lf 16913358972)) (node (lf 12148170899) (lf 66528037642343) (lf 3309935) (lf 12148170899))) (node (node (lf 6493974569610265067656) (lf 516157) (lf 974931) (lf 1335392)) (node (lf 53328528793629) (lf 7449731143) (lf 115457101795695841518534718) (lf 16107724912)) (node (lf 7315234853) (lf 69825498701915) (lf 3342661) (lf 7315234853)) (node (lf 104465887019174) (lf 16175145129) (lf 3391869) (lf 104465887019174))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5a266c4070999 0xcfa3b6c217041e 0x1b6a3b7c2ab0702 0x8023b8c6d507be) (w 0x4d40fc477383b6 0x130c27c4775816a 0x1de625c826b0eef 0x38a3bdc3250685)) (q (w 0x13e2071c18f0322 0xb023bec47f090a 0x18042e3477f87ee 0xd1c23f83408f03) (w 0xd1e30585a68683 0x16ec23fc6010bfd 0x1e161ce84dd0f07 0xba617682e901cd))) (q (q (w 0xf4203bc1b700ed 0x133c27447878926 0x1e2e30586088f13 0xe941e3478d8bfa) (w 0x182430585ea8f1f 0x1e4e305859a8f23 0x133c27647958b4e 0x1e6630585b88f2f)) (q (w 0x1794246479b8c12 0x178c2d645e58a5e 0x17742c6479d8ba6 0x8122a1c2c30a86) (w 0x9dc100479f84ee 0x1e8e300859c8f43 0x1e642d347a58b76 0xf4a3d3c33f0f33)))) (q (q (q (w 0x170c2e047a982a6 0xa1c1cf85750b83 0xd3410e80cc8f57 0xd362f7859e819b) (w 0xce606e83390a8e 0x5e22a3c4cf09d5 0x47409781370e86 0x1ebe13084f88f5b)) (q (w 0x1cca3d8c60b0ae1 0x14f406047b387ba 0x1ed617984ee8a7b 0x163a3dbc42309e1) (w 0x5bc161855d0b6e 0x102c22581788f73 0x1ef60a882028f77 0x7e23dfc1df03e5))) (q (q (w 0x11ec19d47c1825e 0x14942af43338666 0x544102455f82de 0x1f160a880408f87) (w 0x1da23e3c24f09d9 0x17a429f47c9896e 0x18e405886b28a7f 0x1f360ed81f28f97)) (q (w 0x5e22a0c5250a81 0x18042b347cf830e 0x1a3c38180168acf 0xdd421484f08e07) (w 0x1f463d283a086eb 0x7ca3e9c1e3002d 0x52c10247d5849e 0x1f6613781788faf))))) (q (q (q (q (w 0xcea3d8c7b10c11 0x170c2d1433b8fa2 0x1f76085865a8fb7 0x1f7e08e811f02d1) (w 0x17323f0c7a30bd9 0x132427c45cd8c16 0x1f9624a82028fc7 0x1f9e3ef83ff0d15)) (q (w 0x5aa2aec55d02dd 0x7423f4c3f702aa 0x1f4c10147eb830e 0x1faa3e9c1530566) (w 0x8140b5816904ea 0x12fa3f6c1530fd7 0x7340b647ef8fc2 0x10ac0e684768fe3))) (q (q (w 0x193432b80168fe7 0x195e1b480dc8c9b 0x47c09082030ce9 0x5b40c9846e8feb) (w 0x76c3ea47f787fe 0x12e43c687ae8fab 0x136424b47f98986 0x1fee2f785aa89b3)) (q (w 0x133c28247fd8c1e 0x156c2f4851c8fff 0x64c2184801800e 0x5e2401c3b9077a) (w 0x1432402c247049a 0x1e0c27048078922 0x202e2f4858a9013 0xcfa406c1db03e9)))) (q (q (q (w 0x204625b880f8706 0x7ca409c7a50661 0x9440bc48158452 0x1e6c27c42498492) (w 0x99c1c3839f102f 0x148e29285229033 0x125a04ac1df0129 0x12241d8452589aa)) (q (w 0x149c2ce85c70662 0x9b40c781788b8f 0x76c3b981f503e6 0x20761a385fc9037) (w 0x1efa2d7c5c30b5d 0x2b43ea45c3815a 0x1efe0f08178815b 0x1dda05ac0b50fa9))) (q (q (w 0x183c1ce84e10502 0x14bc29485b90bfa 0x12dc19f85a70b56 0xd8c25184c3064a) (w 0x14be26184dc8503 0x12ac1b280a30669 0x16ae3c183a08b4f 0xe723c1c7a70739)) (q (w 0x20241ce47a78f4a 0x207e3cc839c9013 0x180a410c4d702f1 0x121419a4823869a) (w 0x180c2d1882589c2 0x15a42b585290a56 0x147c28e80068a57 0x147e251852a8a3b)))))) (q (q (q (q (q (w 0x14a6294859f0669 0x12dc19a8795101d 0xe0c140452b864a 0x15a617084dc8503) (w 0x47c0ac87bf0401 0x168e0ed81f08b3f 0x15b2407c14f02f1 0x20040b7452d8a5a)) (q (w 0x200609d85a28adb 0xcd22adc55b02dd 0x209e26e88239046 0x5e22c5c58b0585) (w 0x1382414c24b048a 0x16742ff8331090a 0x178c2f045278a4e 0xe8423285bf0bc3))) (q (q (w 0x20ae09281f88bff 0xcea416c489076a 0x63c0f9433b86ca 0x20c621683ba905f) (w 0x1a419c48709f1 0xe7228bc5190a2e 0x9543b9451986ca 0x20862078820906b)) (q (w 0x135626a83910a19 0x204241bc29b0661 0x141a40fc383103e 0xc944084839899e) (w 0x149619585249077 0x21241ec2770a19 0x1e641cf408580be 0xe0c355483f8682)))) (q (q (q (w 0x9c428648418d3e 0x211602980869087 0xc941b287d10b4d 0x211e13384f88fa3) (w 0x210a424c41309b9 0x201c3d044d789ae 0x73c422480784ee 0xe0c26187ae9087)) (q (w 0xe3c4234845896e 0x6be0d78078908f 0x13fe1e3848309fd 0xcd2425c43509ed) (w 0x17bc307484d86da 0x5c40b9827c909f 0x214e227817890a3 0x1e563bd87950669))) (q (q (w 0xdb4411c82309c1 0xd1242ac4a30986 0x18042e748578f3a 0x216601f82028b9f) (w 0x1ee242dc30908a5 0xf4242ec43f0882 0xe3c3bc485f874e 0x213e42785d08ef3)) (q (w 0x174a304c7930c11 0x173c2ce45d38bc6 0x173e20984de8b3b 0x1e4e21982a907ad) (w 0x7e22e4c5e30b91 0xd1c2f545e38162 0x1e463c884be90c3 0xc9425f88610685))))) (q (q (q (q (w 0x33e067822690c3 0x1dda3fec7fd0ef5 0xcd2431c4ad0f22 0x1c723f0c4bf0fc2) (w 0x1f3a432c499093a 0x1ff43bc47cf834e 0x1de625e80bd071e 0x25c058884d0c8d)) (q (w 0x12c443047fd8946 0x219e24981f090c3 0x124c0fa48698776 0x148e291800690d7) (w 0x21a436c15b0405 0x12dc423486f80da 0x21ce10f827c90e3 0x7d23ecc2750fb1))) (q (q (w 0x6c40ff4875827a 0x133c13a850710ef 0x1dcc0d6820290f3 0x1ec427e487b83b6) (w 0xf223d8c435050e 0x21ec439487d874a 0x1fbc42648738ee6 0x7d243fc49d064a)) (q (w 0x954102482f905e 0x220e27e88818286 0x21fa415c2291055 0x20bc3ec487f8962) (w 0x83436e48858ee6 0x15e42bb420d842e 0x221e3ec87728aef 0x21ca444c3a50795)))) (q (q (q (w 0x76c0f9887b1036 0x1382439c8871037 0x21e4402488b8986 0xf403f487983b6) (w 0x17bc2e8407f8076 0x17be0fd87f48ba3 0x218a430c49d10c1 0x28c42648638932)) (q (w 0xc943ca488d8956 0x15462bc85508f2b 0x211a3e4c4b10f91 0x8f431948478986) (w 0x202c2be488f8dbe 0x1e822bec2a10586 0x9c4284480b83b6 0x4fa448c82102f2))) (q (q (w 0x1da09fc0270322 0xf40d74077861e 0x4fe08e813e835f 0x114215ac2950569) (w 0xa641d444518816 0xcb614b832c8753 0x57a153c293054d 0x47c0ae415f823e)) (q (w 0x114e205845282bb 0x10c2217c409085d 0x4740a044318812 0x1f3e08e87ce8283) (w 0x107a42dc40b10b5 0x1004210441f8802 0x46608c81488803 0xa8208dc11b03b1))))))) (q (q (q (q (q (q (w 0xa3415741498516 0x45e08b812c83b3 0x1fa2096c4030885 0x12ec3b742a18092) (w 0x108625684f8855f 0x2132221c4b90f5d 0x12dc423476f8946 0x1fa60e687f68f5f)) (q (w 0x209a3e9c2950fa5 0x12d427f47f78946 0x1ec625a87b089ff 0x1a413c40310b9) (w 0x146c00345218a42 0x5be2ac816e800f 0x46a0c2c5610309 0x159408d451b8ac6))) (q (q (w 0x15662c382c28237 0xb0a2b0c5890585 0x163c16145638b1a 0xb0e2c882c28acb) (w 0x1232182c5930609 0x17ec266448d8bce 0x152e305854a899b 0x1522246c6010919)) (q (w 0x15e429a45498af2 0x6162bc81848a6b 0x1a2acc5f70ab1 0x17e40b740078bf2) (w 0x15862fc856082df 0x154a29cc5e90a71 0x17a42aa45538bd2 0x15e62f485828aab)))) (q (q (q (w 0x158a28dc5e90a35 0x16dc2cc45638bba 0x14862db85208b07 0x15122b2c5b70ac9) (w 0x15bc2ab45458ade 0x14ee2b7853a8aaf 0x5a2b7c6fb002d 0xa5c00b42cd859a)) (q (w 0xa4e1498016852f 0x5a2c3c677002d 0xa2400b45898df2 0xa5614a80168513) (w 0x5a14cc299002d 0xb4c00b42c7858e 0x163634d801685a7 0x5a2c7c6f1002d))) (q (q (w 0x1c1c00b45918dca 0x166638580168b27 0x5a2dbc6ff002d 0x1b2c00b45dd8dd2) (w 0x17a637a80168bcf 0x5a2fbc6ed002d 0x188c00b45f98d62 0x5e31b80168bf7)) (q (w 0xb5a00ac01505ad 0x4416b400d801a 0xb5e344856e8023 0x161a1d4c1230751) (w 0x1a1c2c4456f822a 0xa2633c82888b0f 0x163214cc1230531 0x1a042c745898cda))))) (q (q (q (q (w 0x163e33d85908b1b 0x16622c8c6910b25 0x1a2c2db45938d26 0x16de33e85dc8b33) (w 0x17a22eec6750bcd 0x19fc2fb45e78d06 0x17de33885f88bd3 0x5a2fcc61b0bf5)) (q (w 0x167c10240178c5a 0x17ee08188188b3f 0x18062728411077d 0x3400880150e05) (w 0x12842e7460b8eba 0x77421382528b9f 0x21ac0fc81f50776 0x21f230dc3fb026e))) (q (q (w 0x502311c4351106 0xfdc1508169030e 0x77c0fa463782aa 0x1f641004675826e) (w 0x127424d87108cef 0x83c10986ac8cf7 0x14240da827a8d0f 0x7d213dc4cf0ffe)) (q (w 0x1ae2349c1db026a 0x1b6a34dc6c107c6 0x1d92358c6d307c6 0x1dea365c74907c6) (w 0xf8c3a846e58962 0x8f431846e987ba 0x54414b46ed846e 0x16419c42978fca)))) (q (q (q (w 0x1f3a02cc4a7053e 0x5ac0b481ff04de 0x54c22283f50f0e 0x11141fa87868673) (w 0x1bd60a983d08de3 0x1fc10146f9888a 0x7e409f80e880ff 0xecc24184dc827f)) (q (w 0x1bee250878108fe 0xccc19880971059 0xcce3d18781094e 0x1f8a37fc4cf0a11) (w 0xc54161470786fe 0x774067470b8626 0x1d463cd839c819f 0xdfe1ac837f0e0e))) (q (q (w 0xf961f483e50e8d 0x1e8c3c5877d0669 0x1f8e1ce85bb0b72 0x21f2176c2ed00cd) (w 0xe1c27e47e5886a 0x134044426b84d6 0x114437404d80ba 0x206618a83a0808b)) (q (w 0x173a134c26909f1 0xd8c37d45cf8986 0x131c270482d8826 0x1c0a118c231108f) (w 0xcc2022c04d008a 0x1652426c28f0516 0x1bfa2cac31b0ab2 0x146c2ad485d84ee)))))) (q (q (q (q (q (w 0xe94246421b8436 0x106c14e85c68a37 0x8b611688469107 0xf1a423c0390795) (w 0x211a181c2fd0606 0xe941d84037806e 0x101c20184f6908f 0x96c26584209127)) (q (w 0xb8e17183b0912b 0x225e25783a5006d 0x222244cc3230581 0x10442744889895e) (w 0xbc149489b899e 0x227e1d285e4913b 0x3400a80110b19 0x143422285149143))) (q (q (w 0x11141ea48a38a12 0x229e12a84f8914b 0x171a44ec11d1139 0x151a2e3c2d905ba) (w 0x1e5a454c24d0856 0x8ec2b647978a1e 0x6ec0e0855c8adb 0x70628788a88377)) (q (w 0x5400680110b6d 0x12d409648ab8e52 0x112456c4f909f6 0x1f642844045821a) (w 0x22be267850f1152 0x176c12d84cb1159 0x13ea2edc5610f72 0x13ba27dc4fd08fa)))) (q (q (q (w 0x213c27d44fd89a6 0xc7418f860a909f 0x1d463a88776863f 0x1bfc3ff81b51121) (w 0x111c1ea47ff9152 0x201421584ea9153 0x130c40448ad82f2 0x22ce24783d09163)) (q (w 0x1d8245ac3690739 0x7c245bc40f0a0a 0x22da45cc121023a 0xd8c36f48b78816) (w 0xccc11485269177 0x22fe26284dc917b 0xcd21d4c40d0751 0x23061ce87a58f4a))) (q (q (w 0xd5c1b287c70c65 0xe743cd84f69187 0x231626184f68f37 0x231e22582790a0d) (w 0xed2183c30708a5 0x213437148c9822e 0x7340e481789197 0xe7a466c47109ae)) (q (w 0x111446643038606 0x172c3ed8330919b 0xbe417a83c68b97 0x2332181c303119f) (w 0x128445e48cd87ea 0x45e0bf8116917b 0x5fe22283f3079d 0xf221f9c3f50df1))))) (q (q (q (q (w 0x1304241850d0866 0x17ac23f85cd09c2 0x1be625784bf0bda 0x1f52468c5c10be5) (w 0x2c40f948d38162 0x235e228850691ab 0x9417880e100cd 0x9604080870316)) (q (w 0x1a52033c3250fc1 0x76c10140818426 0x62e30984fa81c3 0xd0a178c22101ad) (w 0x12fa3f0c39d0f32 0x121440448d991a2 0x12ac446824111b7 0xd8c1ce85bb0f46))) (q (q (w 0x223618c84648483 0x17fa46ec3850fc1 0x13ea46fc1c50632 0x99c1c388e1886a) (w 0x236646c851891c7 0x1f82372c0bd0dc9 0xef2472c809090a 0xc4416048e790d6)) (q (w 0x16ae2d584e491d3 0x193a03bc0770a19 0x21041c288eb9016 0x1a9444248418d3e) (w 0x1db440d81db0cda 0x19b6353866d0d4a 0x1db408388410739 0xd9419a87a30b76)))) (q (q (q (w 0x127435080b10c5e 0x1a7434f83250d4e 0x1a9c040866d012e 0x1de24880768103) (w 0x19b6213813b0775 0xed234ec1070fa1 0x1e8c3c0833703d6 0xe141cf41eb894e)) (q (w 0x17ac25f469f8206 0x1f461d383ba8edb 0x1dda420c3470685 0x6d443b4885896e) (w 0x23b625d877a90ef 0x17ec2dc84851081 0xe72420c4b7073e 0x1e741e34817902e))) (q (q (w 0x12d4425479d8682 0x142443b88209097 0x2002477c7d90a16 0xf6c1d948018496) (w 0xc9c3f048f1874a 0x2132479c35b06fa 0xe7247ac3630946 0x23de1c18365020e)) (q (w 0x3da47cc44b0a15 0x1f8247dc50b036e 0x2f447ec38501fe 0x113415883ce91ff) (w 0x11361f383b48563 0x1412480c13703f1 0x83c3644505888a 0x240e10986ae8d93)))))))) (q (q (q (q (q (q (q (w 0xa4414581270899 0x22243794127893e 0x241626788c6889b 0x241e08780530189) (w 0x110a484c1030739 0x110e2d786130986 0xeea06fc0df05e1 0x98427d42f18846)) (q (w 0x1b2636487009217 0x1392486c3dd097d 0xc7423a490f846e 0x24162878904863b) (w 0x1e0a3ffc50f0ffd 0x1fbc1984911870a 0x85435747ef86c6 0x2ac33a49138d32))) (q (q (w 0x245e0f18202922b 0xe14384880b0ca9 0x5a248cc6c90706 0x85c34c491b82a6) (w 0x1f54481491d87e2 0x167a31ac7050c6a 0x1b2437b86790fb2 0x4cc09d8912923f)) (q (w 0x244e1d3891f077a 0x12bc37984ad0e12 0x12bc379891d0e02 0x2474489491f8e02) (w 0xfa434c49138e02 0xf4425f86fd02a6 0x1c1421984790846 0x184c44284fb09f2)))) (q (q (q (w 0xe0c1a385af0bd6 0x1b24147828d1022 0x1c2448f86e7074e 0x95437587011226) (w 0x64c36486f70b3e 0xfbc1d383b9077a 0x5a409b89028b3f 0x143413b8654910b)) (q (w 0xdec1c28433099e 0xcfc1e387050e12 0xd1c2e688f51022 0x12fc2f685eb0f46) (w 0x1b24148828f051a 0x119c1dc4291893a 0x124424985090a1a 0xe1432a82770f42))) (q (q (w 0x204419f870906f6 0x119e364828f051a 0x23d41b280970c69 0x16a43d188cb066e) (w 0xf641ef86fd08ce 0x1b9c371849d0522 0x1b24145828f0dd6 0x1c042cf86f3123e)) (q (w 0x50c0a9844c8523 0x1954093879f0d32 0x1c2448c83850d5e 0xd1c2e68811067e) (w 0x12fc2f685eb0f02 0x1c04258849b07c6 0x1bbc364828f051a 0x111440341278522))))) (q (q (q (q (w 0xe0c1c287090caa 0x80a226c6c906f6 0x7340e4817903c2 0x1a640a9805702d6) (w 0x17ac25f83d907ce 0x1bcc226833f068e 0xa3c37b8679051a 0x126c25886fd0d92)) (q (w 0x50c3cf8654889b 0xcfc4448709070a 0xa341a385cd1022 0xf7425886c9051e) (w 0x126c22683dd0eda 0x49c380844d8962 0x49e37382910dde 0x80a148c2130e01))) (q (q (w 0x49c375446782a6 0x167e10b8700824f 0x2ac0fa46358d32 0xa240f18903026e) (w 0xa4614886ae8513 0x1a6438082890d91 0x203448142898b3e 0x49c364802d005e)) (q (w 0x11c44241278e02 0x1a64093828902a2 0xff438086c90b3e 0x12c437341278c6a) (w 0x246414842898e02 0x12fc2f58347067e 0xa34373844d07c6 0x1b8c380849d051e)))) (q (q (q (w 0x1bac14481270dde 0xa2609b880c824f 0x4400680150b1d 0x9c4067428f8e2e) (w 0xa460d58452819f 0x113609b81dd03e1 0x5aa2cfc2ab1075 0x1e9a31ac14f0392)) (q (w 0x3fe1b285a701fe 0x128c1b184c30f09 0xf2c0cf81188cab 0xe9c3d4419f878e) (w 0xd8c261879a878f 0x42408186188cf3 0x5e412484fc8c33 0x274052852289fb))) (q (q (w 0x1b8e1b185268d33 0x5e2373c7d91071 0x13b42748197043e 0x15602a80c48dd7) (w 0x11421e3c3f1078d 0x20220dbc1b7061e 0x21d2187c369047a 0x215c1e546ef8166)) (q (w 0x19ae10b866a8de7 0x21ca37bc0b30d25 0x1a1408a880d025e 0x2ac059856e822b) (w 0x76c1018151022a 0x217a08ac68d0cd6 0x12540fa456f82b2 0x19ae09d8830892b)))))) (q (q (q (q (q (w 0x1a32342c4451071 0xff443446fd841e 0x1bf43394705826e 0x213c1e44115822a) (w 0x130c1c184f68ce7 0x1c260a788a88dfb 0x19ba3b6c0470189 0xc7208ac1150426)) (q (w 0x454346431d8892 0x19be02b80c4822b 0xdc2346c3611031 0x143c342437185b6) (w 0x1e161ee88888d0b 0x18d2403c3dd112d 0xfd4384463587ea 0x9ae25c826a8e13))) (q (q (w 0x149a004c0090c6d 0x128c44144b98946 0x171e25385c68a4f 0x162033c4b100cd) (w 0xe0c42040598142 0x1be624c86f88c6f 0x1bf240cc2170101 0x12400446fd896e)) (q (w 0x149e1b585268013 0x19a2e3c2db0b8d 0x1243814067893a 0x19ce25a86729083) (w 0x213e1ac83610585 0x134626883730f8d 0x215e25884bb0ea5 0x125a42fc7431141)))) (q (q (q (w 0x202c3334869899e 0x21ce36286df0ed6 0x21d6023815102d1 0x220e25f88d10741) (w 0x3dc07c810b01ad 0xdac2b48330910b 0x15b22b4c47f0f46 0xcd419884e1003e)) (q (w 0x15b608a847f0f46 0x45428b8537014d 0xe1c1c287308a6f 0x19641c186689113) (w 0x12cc36746599112 0x113c28644b38962 0x1b7425e872c8cd3 0x1e641a044b38966))) (q (q (w 0x22260a681648f33 0x14da429c40b10a5 0x1ee244bc0b9017e 0xed41d982e1082e) (w 0x16140ec48a1822a 0xe7c16d839c8b0b 0x209e08a88269153 0x1a28bc1150a2d)) (q (w 0x4542914007822a 0x147608a851c8a47 0x1572290c1150a41 0x4542af455d822a) (w 0x156e08a855a8abf 0x176a0b7c11502dd 0x4543dc45db822a 0x86e08a821a8f73))))) (q (q (q (q (w 0x1a620ddc1150375 0x12044194115822a 0x165c0e1831a8903 0xbe434cc5610f72) (w 0x100c1cf88a908b6 0x5aa22dc19d024e 0x502419c04702a2 0x116c14348cb90a2)) (q (w 0x15ac2b385c10ae6 0x132c38384fb0206 0x116e133838709f2 0x159e3d883f70ea5) (w 0x159c2b5c3ff0ec5 0x14c0a981648acf 0x71447186290ea6 0x4942b381b90ad6))) (q (q (w 0x844040845b03da 0x11e410482130dba 0x40c1c3848109f2 0x15c0b6456784ce) (w 0x14723d8c1b90ad7 0x162c01c80b70042 0x22a44088343066e 0xe1c21f872d0e36)) (q (w 0x80a010c1270806 0x23d60a988d18f0e 0x170447a80210ea5 0x15cc2ba83470f46) (w 0x159c3d882870ae2 0x116c0f681250dba 0x84c10482110102 0x10cc240877d0206)))) (q (q (q (w 0x13e423c870709f6 0x1b52010c267070e 0x148a22dc6d307ba 0x26407680ef006a) (w 0x3ba04cc09f01b2 0x45406580ed006a 0x16cc04c8371013a 0xbe416185590a8a)) (q (w 0xd61ce839f1152 0x17042b8854b0806 0x70c31440998aea 0x31428e81110ab6) (w 0x191c39683430176 0x28c04e80a500ae 0xa1c0ce871b012e 0x40c3fd82130132))) (q (q (w 0x1ddc27d84030efa 0x49c01084cb0e0e 0x266133838709f2 0x2642a785bd0069) (w 0x13ec2018103024e 0x13e426587070eee 0x860108267070e 0x8401ac2110101)) (q (w 0x266290855c8043 0x27e1cf88a90d31 0xe9c0a983f107a1 0x12dc256872c81b3) (w 0x45416140218042 0xc942cf82ad066e 0xa6c255837f1076 0x1cb415a82c10e36))))))) (q (q (q (q (q (q (w 0x1d4c25a875b024e 0x1d9c27e8646833b 0xd8c1b28133076e 0xb0438d802f054e) (w 0xbe02b83570eba 0xaa4396883b0e35 0x52c0ce82c5005e 0x5b40b587df02a6)) (q (w 0x22a4188883300ae 0x1e8c1c3839d073e 0x170430787fb0c1a 0xd414381b90c26) (w 0x15dc10982090dba 0x40c13380210c2a 0x1d8c22e88f0805f 0x1e041fb83ff0ea6))) (q (q (w 0xff43a384a90c1a 0x12d40a187e4833b 0xffc3a981650ec6 0x4941ec83f700ae) (w 0x17441fe8747033a 0xbc1cf81b90c1e 0x17041438213006a 0x8430a86130aee)) (q (w 0x86081838704ce 0x13f4248814b0405 0x52c0bc402f89de 0xd624884d30406) (w 0xbc27684230a25 0x61c238419d806a 0xf6c33941c38326 0x1f8a17cc3a5086a)))) (q (q (q (w 0xd6446043718706 0x148c16143b786fa 0x22c01c82f508bb 0x1dec1cc801f053a) (w 0x170419a8331067e 0x183c30987a30ff6 0xe0c25383250c1a 0x41c45a4481896e)) (q (w 0x124c1fb83d08953 0x6640cb80e889fb 0x152e08f880e8333 0x10ec27b82f708bd) (w 0x17c42f085eb0f16 0x14f6003853c88bf 0x162a2a7c08b0a6d 0x1efa2b3c38106fa))) (q (q (w 0x15c610286770296 0x24222b9c7d90a19 0x54c1eb457586c6 0x102420784ea87af) (w 0x162c2bc81d88b67 0x174618c88828b7b 0x3122c2c5230b09 0x2e41a14615815e)) (q (w 0x2ac05982d68687 0x1a6610786d885af 0xe1428682770cc1 0x1c1e205840f06f6) (w 0x1d723bbc8190eb9 0x84c35f47b1841e 0x1d0c3d683ba8f7f 0x1034204817702ea))))) (q (q (q (q (w 0x103420586f482eb 0x103420583d682ef 0x1afc24d817487af 0x1b6237ac213097e) (w 0x84c35f820f01c2 0x5f40c083b28f5b 0x13c09a816882fb 0x8ee11d87b88303)) (q (w 0x241a1d9c7ad0eb9 0x5d43df47ad8152 0x5d61f083dd0d4a 0x5440ed82d703e9) (w 0x84c0b186d90d7e 0x58e1d98819041e 0x1d7216bc3630739 0x130c26f416382c6))) (q (q (w 0x137e1ad88268767 0x45e1da81170761 0x11921d8c01d0769 0xf5a2e3c4150b8e) (w 0x5da1ebc74f0552 0x9dc1ca47e587ee 0x102c2078507116e 0xb463b082d505a2)) (q (w 0x1c1e1c187070ec1 0x203e132825b0ab9 0x189a2b4c3250ad1 0xc44191839f0212) (w 0x19ba238c4710e6e 0x120c1e446278162 0x1d3c425c4351096 0x12c410287e50286)))) (q (q (q (w 0x173439b83830eba 0xf5c40847e58f16 0x1f9412a877d11c2 0x1e2c1a387370706) (w 0x102c1ff847087af 0x1d640b1c1630812 0x17ac39b838307ae 0x1a62205c5f30b82)) (q (w 0x11c612a875d0ee6 0x1a9436c83d70bd5 0x127c10a820b097e 0x82e3ae87610962) (w 0x16cc274824f06f1 0xb54165840f0a26 0x218c3af84550812 0x1d841c1875d08e2))) (q (q (w 0x82e10586bf0e6e 0x126c37a83fb0e85 0x12c440c840b097e 0x82c3ac87610eba) (w 0x11ba105c75d0d32 0x19ec46c42cb87fe 0x2b448a86430e2e 0x103c37b8497052e)) (q (w 0x1d74258840d0d12 0xa5e0ed87370e0e 0x12fc2f985c102c5 0xa5c3af85150932) (w 0x12c440586610206 0x13cc16887070eba 0x1efc3bb87370416 0x13c30a41638eba)))))) (q (q (q (q (q (w 0x58c3d886d88417 0x5d43a741638e52 0x1d740b183d902ee 0x58e3ae86990eee) (w 0xcc20bac0390a9d 0xdba0bbc29d05c6 0xad214bc5630b6a 0xb04043830b00da)) (q (w 0xbd41ac858a856b 0xe7c19f88a9073a 0x1b1a168c3250962 0xb0a16ac6510f42) (w 0xe241c584c30ad2 0x23c44f81d885c7 0xb0c2c585230af2 0x1e2c46284c305fe))) (q (q (w 0x202c32d430b8072 0x80c08f888686df 0x4fa1ebc16303b6 0xdbc368413f8496) (w 0x192c46986e08497 0x150400180c086df 0xb7c093884f0afa 0x2204470400386b2)) (q (w 0x56c1e944099096 0x130445382008817 0x9a62658268881b 0x13e417f84c90585) (w 0xbfc14b440f89f6 0xa5e21084fb0992 0x13e2210c06d0081 0x162a10cc4cb0432)))) (q (q (q (w 0x156a1b5c36b06be 0x5d212cc25904c6 0xd1c198833f003e 0x21842f685eb0f46) (w 0xc94258849d097e 0x4744434175824e 0x1dac0ed880d105e 0x98e0b186c50dbe)) (q (w 0x11c61d383ed0771 0x9220bcc16302f1 0x58c414424982c6 0x156e0b18802893f) (w 0x1f622b1c1630f9d 0x58c402457982c6 0x16d60b188908b67 0x21e2321c1631035))) (q (q (w 0x58c443466182c6 0x19de0b186768d13 0x3219cc1630671 0x58c008400d82c6) (w 0x560b180148023 0x1ffa34cc163115d 0x58c45646a582c6 0x1b660b188cc8d7f)) (q (w 0x1baa37ac16311dd 0x58c37346eb82c6 0xbe0b1802e8dcf 0x152a2b9c1630ae5) (w 0x58c2b8454b82c6 0xd60b180348ae3 0x17920b1c1630339 0xb641d0419d83ae))))) (q (q (q (q (w 0x14dc29181070586 0x20620ebc01f024e 0x12743f7453782c2 0x49c045853c8def) (w 0x676263819c8e0f 0x1c5e00f81270af9 0x92e35b824b0e7d 0x18cc315880b0c95)) (q (w 0x49c05d854e8e53 0x1d0e12e855c8e6f 0x1bee37d882b09c9 0x7d23a7c8770ae5) (w 0x1b4431e81db0162 0x42c32947598d6e 0x664217475d91a6 0x3a43cb84ef05e6))) (q (q (w 0x15cc43b85b28333 0x76c267882f03e6 0x1b44179c67f0e7e 0x1d7e00a85908ae7) (w 0x66612784cf0331 0x3400a80110bcd 0x26c156851c8ec3 0xcd42c583450142)) (q (w 0x17ac3d18527068e 0x12c424e83250bda 0x17b423f86fa8eef 0x15f237dc413097e) (w 0x17cc2e0828b0d1a 0x239a145c49d097e 0xeea3d8c13707f6 0x109e1fd8133084e)))) (q (q (q (w 0x197437b829b0f61 0x12c419283850cce 0x48408e81f48def 0x21ac11486008f7f) (w 0x15c2300c13703f2 0x124428447cf84ee 0x3da3ecc2770f42 0x9dc3d0890700ee)) (q (w 0x231c2da40778eda 0x16cc13c88f88fcb 0x1ffe13c81788fdf 0x9ea330c6610f99) (w 0x24142da427b83ba 0x9ec09782ef085e 0x7cc0fc854709da 0xbbe33084cf1202))) (q (q (w 0x12440ee87bb0a19 0x139420886d88f77 0x29c403823d0daa 0xaa41a2808b0e0e) (w 0x15c1ff87e70582 0xc9432986df0da6 0x7c14d84b1093a 0x2043d8820f08aa)) (q (w 0x14e40f3829b012e 0xde01b819e8a73 0x197c15483a5068a 0x15c1ff83390582) (w 0x7ec405864f0dee 0xb642b385550a72 0xe141bd85370622 0xd1c23f8067012e))))))))) (q (q (q (q (q (q (q (q (w 0xa6c42685eb0b9a 0x12fc2f687a30662 0x145424e83250962 0x19bc02a861c85b3) (w 0xb641d080fb0212 0x17cc2e080970a6e 0x19c24e84b1097e 0x54c37c86ba85b3)) (q (w 0x42c3cf86ed0286 0x1b14328807704ee 0xdec343861d8426 0x19c0408097070a) (w 0xa2a16cc2d90a6e 0xc4429c86db0df6 0x11fc04b85371106 0x7c2f585cd068e))) (q (q (w 0x12fc2f687a30662 0x19c24e83250962 0x3ec33745398dbe 0x19c04b85390c9f) (w 0x197e04d85228a73 0xdec2b3820f0a71 0x21341be8381070a 0x12c425f85ed0f46)) (q (w 0x1b4a29cc819093a 0x239a300c6df0c02 0x1802376c13707fa 0x25c29c829d041e) (w 0xcc414d847f00ce 0x12c425f85ed0f46 0x14e640c849d064a 0xffc37a812f0fe1)))) (q (q (q (w 0x1bec33180570fce 0x202c14488730cba 0x206429c81fb03b6 0x25c1c2837b03ce) (w 0xb64258849d00ce 0x20430e868705b3 0xe141bd853705b2 0x1b8216cc067012e)) (q (w 0x180616c8539841e 0x26c3bb880703ad 0x119c08587570c96 0x1964144874b0cde) (w 0x76c43982d90d56 0x25c1c2853703ce 0x17042f585cd00ce 0x213419283310be6))) (q (q (w 0x12c425f85ed0f46 0x7ec1c0837d093a 0x84c36346018c02 0xb6630082d90c3b) (w 0xb64300c20f0da1 0x1bd610786de8cc7 0x1bde00680110ebd 0x1ddc3ac812f0ced)) (q (w 0x1ce402b83390e6a 0x127442681fb0cfe 0x17b43d181db03ce 0x206416c82fd067a) (w 0x19c04b86fb097e 0xbf6331849d0962 0x80c0a187850e69 0x173416c82fd08ce))))) (q (q (q (q (w 0x12fc40c81db0bd6 0x1cfc24e84b10cc6 0xe3438b42fd85b2 0xbf43a5880b0cba) (w 0xcc404b88190512 0x12c425f85ed0f46 0x198c033849d064a 0xb8440a84e485fb)) (q (w 0x11fc033809705fa 0x12fc2f687a30662 0x76c24e83250962 0x205427042fd8cc6) (w 0x198c0ed82fd0696 0x17b423f8067012e 0xbf624e84b1097e 0xb6417e82130d6d))) (q (q (w 0xd2e04b806685fb 0xb6616c82fd0e79 0x19ba17ec44b0b65 0xe3604b86330eba) (w 0xaa4156877f0da9 0x1f7c35286da8cbb 0x1b5431083f70632 0x19741a28807120e)) (q (w 0x26c44181d70622 0x194c02b838d020e 0x17341a3809703ce 0xa6c2f985c10bd6) (w 0x1e8c19280670662 0x12c424e84bf0bda 0xdec40c820f0dc2 0xdf41c0838505b2)))) (q (q (q (w 0x18cc083828a871b 0x24043d8824f0db6 0x2064107829b0da6 0x1e8c198801f071a) (w 0x12fc03385ed012e 0x1274192838106fa 0x15ca145c2d90962 0xb641bd8097041e)) (q (w 0xed2145c0670516 0x9e437f438d874a 0x24040fa85b304f6 0x23ea13dc1370f7e) (w 0x23ac355457384f2 0x198e267874e8cbb 0x198c32c82730409 0x1efc2d9865d0296))) (q (q (w 0x19c04b81f3105e 0x76c1bd8537070a 0x19641a582f28cb3 0xa2e16c837b0516) (w 0x13bc02f8061085d 0x9e4334406181d2 0x143426b87fe85e7 0x15ce2b985b48697)) (q (w 0x1a1a2dac7dd0c79 0x143c3ec46598516 0xdec10986510d82 0x174430f465d870a) (w 0x194403b810f01f6 0x25c32e82130d2a 0x12c424e838500ce 0x196435b837b0a6e)))))) (q (q (q (q (q (w 0x1de10982d90516 0x187216cc10b0cdd 0x1d7203bc28b00ee 0x83c319428b841e) (w 0x66448080808ba3 0xb6605882d88333 0x196633386a90c92 0x93c058828b0331)) (q (w 0x143c3f787968333 0x19640cc85d08517 0xd8c1c283570a6e 0x16ca0ccc07706ca) (w 0x5440ff45d18cc6 0x4dc2178579058e 0x168c27788b9025e 0x93c05680b50f2e))) (q (q (w 0x21ca056c4cf03b6 0x6640fd872911a6 0x1dc1c2836306ca 0x1a220ccc601016b) (w 0x1742217c67f025e 0xdb439e85a3049a 0x1a8433f842f0eb2 0x2d403b837b0a6e)) (q (w 0x2d60cc81db03f6 0x1f0209fc801027d 0x66613a8579093e 0x81407b8153036d) (w 0x118c0e2861f021a 0x14342f086c10866 0x9dc26785f10a1e 0x1b1425f863110ba)))) (q (q (q (w 0xd8c1b283970ca2 0xdec258849d070a 0x1ab429b869500ee 0x2d435b80b5041e) (w 0x7340bc40b58426 0xb3c442410d8392 0x168a0dbc1b708a2 0x9b40bc4397826e)) (q (w 0xd8c39f445184e6 0x18722e8c0b500ee 0x17443b5836506de 0x2d439f8077016a) (w 0x124409b806080ef 0x18612781f303f2 0x1c1a03bc20f00ed 0x41c0ba40b5814a))) (q (q (w 0x12741928335073a 0x17461ff82c082eb 0x25c2e0864f0739 0x127425f80670be6) (w 0xc341ca45f18962 0x15c21cac6ff1072 0x10ac3c445718af2 0x43422584728c9f)) (q (w 0x13ac17382470b66 0x11ce267842909d2 0x17b43d1821302e9 0x127425f85f30b82) (w 0x6643b941758962 0x192436280b10333 0x13a635486910dbe 0x1a5c31788d30d29))))) (q (q (q (q (w 0xe7c18c86208c5f 0x143c07d81110db6 0x133c05687c70c4e 0x143c1ff87f2815b) (w 0x187c18883190d82 0x188607d8111073e 0x1ae2327c50f0c9d 0xb4428e842d053e)) (q (w 0x194408180b709de 0xcdc2fb81510f3e 0x19bc04b80af0152 0x19c42b882510c42) (w 0x49c24e80ad0d5a 0xc94258833f0072 0x4bc2d140ad899e 0x18b4344824d0bef))) (q (q (w 0x18bc05686330c62 0xc8c30f40ad89d2 0x102274c2c10212 0x5a039c14d00e6) (w 0x188600680150022 0x1e8c29b820f0159 0xd1c2f985c10bda 0x12c424e84bf0bd6)) (q (w 0xd941b1835710c2 0x235a056c07702ea 0x1f6424881530726 0x18be13b87a10f3e) (w 0x10ac0b6818f09e1 0x63e28783ff039a 0x1cca056c2130159 0x1a22144c6b70512)))) (q (q (q (w 0x1fd432cc1db105e 0xc9419a80970da2 0x12c425f85ed0f46 0x197635b820f093a) (w 0x1f7437281990da1 0x19fc31e80b10c4e 0x76c3de41998d42 0xd1c29b81988c4f)) (q (w 0x12c424e84bf0bd6 0x66635b865d06da 0x1a24217824d03e1 0x1cf4300867f03b6) (w 0x2b40cc85370d42 0x84c05686b700ee 0x6660f18466815b 0xfd422281cd08dd))) (q (q (w 0x11be0de807c885f 0x119a32ec3630be1 0x197439f466383b6 0x14dc05686ab00ee) (w 0x1dc0ba873e8cd3 0xd9439f4077815a 0x1dac107836f00ee 0x1a7a03bc0ad0cd2)) (q (w 0xdbe00183fd11d2 0xfdc23384930f51 0x2b403b861c8cd3 0x19424887b480ef) (w 0x3a40f98061025e 0x5e2030c77503f2 0x4340b540ad844e 0x5ac1fd8140844f))))))) (q (q (q (q (q (q (w 0x23408d461d82ca 0x8b429783ad0bca 0x127400f832f0afa 0x18fa08dc5650986) (w 0x46a297c7490faa 0x15a423f84b1064a 0x76208dc4c3093a 0x16002808d0a36)) (q (w 0x400e838d03b1 0x1b441448005014e 0x130c1a383450f02 0x49c1c585610b02) (w 0x29a002c3830712 0x1404580c10002 0xc9408d833106da 0xe3c40c87a30bd6))) (q (q (w 0x130c2b4838b0712 0x49c17185410a76 0x12c403b84bf0bda 0x16d43374001893a) (w 0xe0c000887f000b 0x640c8077071e 0x52c32d84510409 0x76c3e6882f0b66)) (q (w 0x1cf4368808d8f7e 0x1dc1c783830002 0x21fc31e40019032 0x168c0978450814f) (w 0x1f5a08dc5b30f86 0xfc40b441d984e6 0x3c08d42e382aa 0x1cf42f487c304e6)))) (q (q (q (w 0x29c08dc6d10cb6 0x25c05880ab0166 0x1dc1c783830002 0x15b2000c20f1032) (w 0x304132853f06d6 0x17b43d784c310c6 0xe4146878b112a 0x17ac1a38325067e)) (q (w 0x2184258849d097e 0xa2436840a780ee 0x14f405080048513 0xc9419f8039051a) (w 0x127425f85eb068e 0x16430808b0962 0xb0c291801f0761 0x13ec17f828902ee))) (q (q (w 0x21c413384830992 0x17b43c087a3000a 0xe414688190f16 0x17ac1a38325067e) (w 0x22c258849d097e 0x1603b800110c2 0x8a4480852f0da5 0xed403d836b850e)) (q (w 0x32c18d848301de 0x165c471887104ce 0x15842de80c10a8a 0xb4417a853f109e) (w 0xcbc07d801d073e 0xd841ac866f0a9e 0x1447b81750cba 0x17d42a885770116))))) (q (q (q (q (w 0x17cc2e085ed0f02 0xe4146878b112a 0x17ac1a38325067e 0x2184258849d097e) (w 0x1640c80770002 0xa3424e835f0615 0x236046873c82eb 0x99c05b8523081d)) (q (w 0xa7c0ba86d1011a 0xe4146878b0512 0xd1c19284b1067e 0x5f4143408d85be) (w 0x13ec2208827013e 0x46443e4175874a 0x5d2144c26509ea 0xe94246828911c2))) (q (q (w 0x1e040608003011e 0xdaa001c35905be 0x13ec0ba8441013e 0x16f400188e304ce) (w 0xb4417a853f0aaa 0xd6433780fb073e 0xb7c04688f70cba 0x14dc0028067066e)) (q (w 0x1e043d185f50aee 0x17cc2e085cd0bda 0xe4146878b112a 0x17ac1a38325067e) (w 0x2184258849d097e 0x1640c80770002 0x23631e836d0235 0x1ccc2f483fd1065)))) (q (q (q (w 0x8e414381b90da2 0x148c2de829f104e 0xa5c20782ff01fa 0x99c05b84c909f6) (w 0x15dc04687af10e2 0xa343c588950bea 0xd1c192833f0072 0x12c424e84bf0bd6)) (q (w 0x23616f807710c2 0x1914277846b0ba1 0x6cc47085b30dd6 0x1f14320840d04aa) (w 0x15c33481db0f86 0x18cc3168649002e 0xa6c04688f70cba 0x2cc033833706ae))) (q (q (w 0x1404b80b10156 0x17043c585ed0f46 0xcfc15488190be6 0x17ac1a383250002) (w 0x12c424e8077097e 0xcdc04580a68003 0x12fc2f687a3064a 0xbfc430849d0962)) (q (w 0xc9419f878b118a 0x1dc25f85eb068e 0x5da002c4b1093a 0x2363c087a3074a) (w 0x362000c20f0001 0x1ada047c3c710b6 0x27e00080770706 0x5ec0c2822902c5)))))) (q (q (q (q (q (w 0x107c413807b0d72 0x238c27d80ef02ea 0x32c060861f04ce 0x44400e801b0bb2) (w 0x153c2b285450a82 0xd64427839f0c62 0x3ec2cf88f706c2 0x19a406286bb0d6e)) (q (w 0x15442bb84f300ae 0x17cc2e087810bea 0x19c429b86950d5e 0xaa43c588950d5a) (w 0x17ac1a3833f0072 0x218419b808b012e 0x17b43d1833106ae 0xc942588077097e))) (q (q (w 0x27c00286c5093a 0x17c435b40058002 0x6e29b8695065e 0x2dc1ff84e90005) (w 0xa7c31185230d82 0x17042fa85770bda 0x15c01c88950be6 0x1adc42785410aae)) (q (w 0xaac2e6878b0536 0x218415486690d76 0xcfc00d80670d5e 0x12fc2f58347064a) (w 0x1a5435684b1093a 0x404f80050a6e 0xdbc35c400380ee 0x6c03386b70006)))) (q (q (q (w 0x15c33486bb0556 0xe415485f30b82 0xc9419f829b10c2 0x127425f85eb068e) (w 0x14dc34a86ad0962 0x83c04f80050002 0x78411340018426 0x54c33484670576)) (q (w 0x10f4230400387fe 0x6e12480e8800b 0x158a00ec7d30cd1 0x1f0c43a883304da) (w 0x54c1e4874c80cf 0x80c20284030286 0x127425f85eb0b9a 0x14dc03bc6a30962))) (q (q (w 0x435e86d703b6 0x14dc03b800080f7 0x1ee107807a80ef 0x75436b81d300ed) (w 0x12c425f85ed091a 0x101424e8325080e 0x19c2000c00100f6 0xb0203bc11d101a)) (q (w 0x25c321407b8536 0x25c0ed882f0d12 0x29e00086c2813f 0x13f410281b510b5) (w 0x3060a9866908ce 0x29a065c82f0ae1 0x1de04b8077013e 0x42c1b882670cc9))))) (q (q (q (q (w 0x1cec337836301f6 0x1dc00087d50ece 0xd943d2409f8162 0x1cec08dc32511ee) (w 0x61600081638c8e 0x2cc05587bd0e05 0x1dc04f8184844f 0x1a3c0ed80ca80ef)) (q (w 0x76c00082270002 0x29c00080770ed2 0x59c0d3820480ef 0x16cc0a5813707fa) (w 0x1a3c3b38747072e 0x425184a7013f 0x61609988308197 0x403b80cb0d85))) (q (q (w 0xe0c221877a80ef 0x89e22383d08197 0x1b743bc82d90cc9 0x1cea11cc00100ee) (w 0x138430285c111ee 0x8e4323823d06da 0x33a11cc4c30002 0x22ca067c1791042)) (q (w 0x53c1fb82f3089e 0xe1408187e08513 0x7240a6816a852f 0xb4605e82968577) (w 0x1b7419282d90cca 0x439d83630966 0xab43a942df80ee 0x26c14d81d70efe)))) (q (q (q (w 0xd143b783310552 0xc441a3834d0b82 0x16ac2fe86030c0a 0xe04479823d09ca) (w 0x41c1b683250fc2 0x16424188c88617 0x1724302859509c2 0x16ec2d087db0742)) (q (w 0x41c1b688bd0662 0x6f4143432f847a 0x15dc0ce87b904ba 0xe8431485c50b72) (w 0x1ee21afc3110646 0x174c11883cb028a 0xd142d485ad08fe 0x1b6416087530552))) (q (q (w 0xcbc14d83ad06be 0x1d8c2b383ff0aa6 0x1044209841d0836 0x23cc1bd83810616) (w 0x1a3c0b083250fc2 0x15c11e810706da 0x8e43b486470e76 0x1b7416f86c90966)) (q (w 0xcba11cc00100ee 0x159c2a9851d053e 0xdf4192841d0836 0x75c198430b8702) (w 0x18141a685c10ede 0xe0418584e50c06 0x8f41b6832506fa 0xc04021846e83af)))))))) (q (q (q (q (q (q (q (w 0xc441af85330aba 0xb0400385210c52 0xa6c14f8907083a 0x149c45e87fd09ca) (w 0xaa429a87a308fe 0x16ec24184c5098e 0xb5c40487830b8a 0xc9422a83ff03ae)) (q (w 0x8f4083836d02c2 0x12cc323873b00ae 0x2fc05c82df0d92 0x1dc00086dd0472) (w 0x1560878054800f 0xc641a686290ffa 0x104c27285ab0c06 0xdb419280070ec6))) (q (q (w 0x191c11e873b020e 0x2372003c00105be 0x41c0038665017a 0x1dc25986dd064a) (w 0x1cec16f864706da 0x439d40078002 0x7bc444870283af 0x7be06280ab0166)) (q (w 0x1da41bd868f0d49 0xd9419287e10706 0xa1a11cc2d90c8e 0x10542bb87b904ae) (w 0xe842ff85c5082e 0x3da16fc319038a 0x9e416f862900de 0x1a3c11485b30336)))) (q (q (q (w 0x72c043406f8ec6 0x9e4138831102f2 0x1b42dd80f70742 0x2cc19a87030f46) (w 0x18a448380970156 0x1bc277841111be 0x1d8c02b84cf0d1e 0x16cc0cd82de810f)) (q (w 0x237c20884ef0452 0x1a3c043810f0c52 0x18a2043c763099e 0x1bc0cd810f05be) (w 0x1d8c34782290b66 0x18a4036802480df 0x16ec1d083110632 0x2cc19a87030f46))) (q (q (w 0xc9433780970156 0x7e4097834a804b 0xcd423180970866 0x16ec2df87a30bc2) (w 0x18a418c81c50742 0x21c0378025021e 0x133c11c876300ae 0xe0c1be83810ed2)) (q (w 0x1a3c19287e106f6 0xb64323810706ca 0x2cc420406f8002 0x8e633781ef0156) (w 0x207c2dd808d081d 0x23dc1bf83830902 0x41c1b2832504c2 0xc2e1c8860a85bf))))) (q (q (q (q (w 0x143c1458473063a 0x18d43a982df0ed2 0x164291805707fe 0x72411c810f0c52) (w 0x1a3c19282290b66 0xb64323810706ca 0x5dc20742398002 0x120c29187a30f02)) (q (w 0x207c27c80a10b76 0x23dc1bf83830902 0xd9419282610236 0xe442854177820e) (w 0x8e413c844b06f2 0x143c34784730b66 0xb6432381770ed2 0xe443f242398002))) (q (q (w 0x11cc11c879706f2 0x133c347850f0382 0x2e405f81770ed2 0x416c864700de) (w 0x3cc1c880d68473 0x7bc05581a901ee 0x1eaa06bc2790cde 0x14742ae856704ae)) (q (w 0x16420b84150a42 0x18a418c81c511be 0x91c0cd80d7021e 0x15c34782290b66) (w 0xb643238365020e 0x21a06bc001064a 0x16ec1ce837b0702 0x25c19a83b70f46)))) (q (q (q (w 0x1d8c02b866f004a 0xb643238365020e 0x1ca012c001064a 0x1e0c0bc87030552) (w 0x4bc09a81dd03be 0x14740fc81f30ace 0xccc19a829f012e 0xe8420a85bb0f46)) (q (w 0x43c314831911be 0x1d8c02b80d7004a 0x2fc0bb87690472 0xd94083806f0172) (w 0x1a3c19282d90c8e 0x1f1c32340258002 0x16ea037c35706ca 0x940eb4087811a))) (q (q (w 0x1d9c25986dd0d92 0x5d409640258002 0x1da413582690346 0x40c12f84550f2e) (w 0x15942ef8647049e 0x2c4088806081af 0x1d8c18c8629049e 0x3c434f82fb01ae)) (q (w 0x1e042dc86130c8e 0xd841ac85770aa2 0xd1c2d7835706ca 0x1dec3f085b10b52) (w 0x97c0eb83850206 0xc940128665017a 0x1d9c25986dd0d92 0x1e03b80070002)))))) (q (q (q (q (q (w 0x13c0d881ab02c9 0x1db413c87030a1a 0x1861fe83ba804b 0x21ac0ee8253032e) (w 0x35e26d813703ea 0xe4430582a30dd9 0x245408580250726 0x124434781f9093e)) (q (w 0x9609b80b103ea 0x35e09b80d703f1 0x5b412e81b9050d 0xb940c183fd0f72) (w 0x181432b823109ca 0x1f6c02385770a92 0x2cc3fe87030b4a 0x1f841c080d7012e))) (q (q (w 0x191c11e810711e6 0x199409b8915004a 0x1da41928363052e 0xa6c25c40258196) (w 0xe841df85bb0197 0x18a41298319032e 0x21ac483876303ba 0x4dc30d81f903ea)) (q (w 0x150a06bc36309b6 0x139417280cd0702 0x195c06d84a909c2 0x1f6c2a485bb0c0a) (w 0x1ff41db85a50f46 0x8f408380d7012e 0x2e433282d90c8e 0x75c1b18025017a)))) (q (q (q (w 0x12cc36e86c9064a 0x4003874700ee 0x2e612785e2804b 0x33621183fb0775) (w 0x21ac13d84e700c1 0x5e2030c13703f2 0x16cc382844d085a 0xd1c1a282a900e6)) (q (w 0xcd4381859b008e 0x1a3c19280970166 0x1843b440d7922a 0x41c3f0837b0706) (w 0xd9447e866501ae 0x12cc19280b90c8e 0x1d9c3a3873b026e 0x1e8c41b40618002))) (q (q (w 0xe8420885bb077e 0x18a43b1831911be 0xd944358907019a 0x4dc05c8647020e) (w 0x3ce418817881af 0xf2c2d983a3089a 0xff40b48143029a 0xb8c1ce8753067a)) (q (w 0x1e8c02385cd0b76 0x2cc19a87030b36 0xc9408380d7012e 0x1cec1b289150d1e) (w 0x409b80b90c8e 0x1d9c03080bd0cca 0x1b740038747004a 0x1e03b84b30002))))) (q (q (q (q (w 0x16cc226886701e5 0x960b4816d034a 0x18609b805707fa 0x128c3b387470d1e) (w 0x1e0038001094e 0x1de02780470b21 0x127c0bc81dd11a9 0x2c424f81f881af)) (q (w 0x129c2e583b481e7 0x59625e88fe825b 0x9609b87df0049 0x1dfa096c29d0259) (w 0xa4418382c5054e 0xa8415983d50356 0x5e20bac04902aa 0x7cc0fc81dd025e))) (q (q (w 0x20fa0c1c49f02ef 0x6a61c083130556 0xb042ab82a9033d 0xc0c14d8311109e) (w 0x174c2dc8337073e 0x16a42d683470f46 0x10e40a283c8833f 0x1e00380a6828b)) (q (w 0x16bc2e9861309fd 0xe2c21f833f0b5a 0x11c14c40a78556 0xfec01280cd009e) (w 0xf020d5c137122a 0xc2a0dcc4250546 0x72423a41ef8726 0x134406b831f0896)))) (q (q (q (w 0x35e1ff81c10d1e 0x112c0b581ad0a15 0xbbc12385b3021a 0xb0c0358522835b) (w 0x32417d829d0b2a 0x3b407883310736 0x97c2a887a30b72 0x19942d885a9068e)) (q (w 0x6b41bd81ef0ef6 0xc9404b809b0142 0x11cc0fd86c9097a 0x129c267806f0d1e) (w 0x41c3b183ff00ae 0x1afc13880f480d7 0xaa41a880730186 0xa2c1a2870306f2))) (q (q (w 0x19941a380b30156 0xdec1c2859b035a 0xc940358795066a 0x1bc3478473097a) (w 0x15c3a384a7099e 0x1ae323876307fe 0x12037c2090db9 0xaac3ce4005837e)) (q (w 0xf02039c4b70716 0x3261fe8139054a 0x125c0e1832b063d 0x78c10085010a06) (w 0x5b41d481310e06 0x15c1ff83391066 0x6b63478571039a 0x1ba0dfc1090635))))))) (q (q (q (q (q (w 0x1c28a8511035a 0x4cc2b541ad8002 0x43478571039a 0x6b403781c387f6) (w 0x1c00085150a22 0x8c623e8808835b 0x1dea11cc2970206 0xd8c1c1888b103a)) (q (w 0x8e61c2823884a7 0xe430180b50a51 0xc9414080211116 0x1fe41b182370956) (w 0x2d61c182531116 0x119c10285030f0d 0xe14484425382a6 0x97e42c829484bb))) (q (q (w 0x9ae25580a30235 0x82a13dc209000d 0x6940af428b8216 0xa860f1870282bf) (w 0x130c37e84590fed 0x16ec1cc8363064a 0xcd42cd87a30f16 0xb7e1c18363064a)) (q (w 0x16bc2e986130811 0x1e3442242e38b5a 0x2d43b442e59116 0xd8c11b84ab0f92) (w 0x78c292831e816b 0x4c40c9870308ee 0x7341d4816d1066 0x1a3c2b881c30672)))) (q (q (q (w 0x1bc1ff80570002 0x70e0008007035a 0x1064209857f0291 0xcd448780a5022a) (w 0x2ec3d1847f0dc6 0xe142ba82390b76 0xd8c11b84ab064a 0x15c40b8862e822b)) (q (w 0x454332806f0473 0x75c05a81c30ec6 0x1d9c3478701035a 0x81a05ac0070002) (w 0xaac22e411584e6 0xa8423341ad855a 0x6d410241c38416 0x23e0a980d9011e))) (q (q (w 0x82c05480670e05 0x176a033c10b0cde 0x3c427d82fb0346 0x16c42d785510c26) (w 0x18dc14b877b05b6 0x40c1bf8383064a 0x21d2078c4b704ce 0x2a438187c31196)) (q (w 0x68e033866f0416 0xb0406882e9054d 0x5b4381846d021a 0xffc02b868f10ea) (w 0x209c1b0812c81a3 0x214410281430ce6 0xeac27981250282 0xd84413412d874a))))) (q (q (q (q (w 0x50c15486730f06 0xc94096816901a2 0xeac02b80010e02 0x12dc1bf83ff0706) (w 0x21c1ce40d1874a 0x64291884f0586 0x1d4c05380c301a2 0x1a3c25583250006)) (q (w 0x99c081837f0706 0x2ec1158229096e 0x8cc07881a3016e 0x115403386650042) (w 0x191c28983ff0e02 0x13cc1d5873b04d6 0x1bc000800703ce 0x2282001c001000e))) (q (q (w 0x132c0a2855d0252 0x1e0424685d30aca 0x16a42d6836106b2 0xc943bd879500e6) (w 0x7541c184b70956 0xbe200cc435074a 0x6600c838303fa 0xdcc198831f00f5)) (q (w 0x123c0c2407386ae 0x1ca017c4ef005e 0x207c15485bb0f46 0x8a40178357073a) (w 0x19c33281030042 0x15c34784ab064a 0x191c211838307fa 0x1bc03dc73b04d6)))) (q (w 0xc3a384f30a26 0xe00080b5000e 0x1340e3805d0035 0xc4418c86290222) (w 0xd5c1a385b90d3e 0x1a3c19282970ef6 0xdc0af070a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,77679719481752272075677781),(2,13577375657532561621039),(3,6235476935654773530676),(4,1040456870329131143),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(12,95043005503199350957757562276294054639478736142376980),(13,2821274324582959656703106190199195341357834262),(14,1040432130579251332),(16,572010483016966175),(18,9335097462316812542088),(23,42041622589837823623806504684919996573),(26,9335183005420361162914),(27,59488916131983744046680402108340305943),(34,62870636590033325060661368),(42,10671521937),(44,2048751176628746425861783922286597),(48,1139536611954204834),(51,8560113501852444893304),(53,1569466270612977285283999670551019059367424257927164649494),(55,12214796341),(57,3791471089553229363064079885317686180855849042),(59,1135000024628928636),(61,42041723994444297117678124800508862517),(63,55314924080981030422544519),(64,1376296),(66,62870636653085369849487502),(70,1032477055450162667136184107085),(71,9372026980363983577257),(74,945855437886095507),(76,262463237744553761983627837444),(79,6752323575427304980580),(86,619027450555899340452879679642),(90,9297920179767735935061),(92,139100368961693),(96,1144046262251085993),(100,129757741392005),(101,15385471835326009483324),(102,9335137994716478775460),(103,631406246227570903356657623197),(107,633902378470253101682613526648),(108,1071983720276615337),(111,981888633421389970),(112,12282405030),(113,6383316631413488566420),(120,21103766325433756459178003290820698134),(121,815247201072857245),(127,29319919496391666742583325),(134,1085469776657326242),(138,824256600089084063),(139,59156568563266547544185103954687098884),(140,10846928735012546469894),(141,38387674854286575228133396),(147,67),(159,544748932320315260028465684628),(160,1026919682631049348),(164,1459221259950268420),(174,1035923583082487942),(175,1035927981732978822),(177,47152792978460992837689364),(178,29319845718422571293335581),(183,1769972931565568044),(186,628946084066479764470060081284),(187,6936791018916199809172),(188,102266259734690),(190,107598678058756990325727277),(191,1148550411634622662),(192,1044934630695026821),(193,6678505073937625620628),(194,9335097462319832473769),(197,1927610466885681214),(199,77078356138422375007199368),(204,127005875314835),(206,1022576255735541137062188507191),(207,77578058811007648801021951393255695639081597532537253138599319491347386368006),(209,5152306512421276741235848072372344),(212,34155954870289456265691158),(213,1139543212245295273),(214,2150190460839210870385628521054212),(215,113260906135695),(219,4868370109736605151514842136567954),(220,1085495068914720932),(221,1819512527466668073),(223,101553901355195060925857825),(224,1148557009375109293),(225,69822218352272121028198520),(235,57181047808085),(236,100617059377311),(245,1032473428562000832011971362869),(247,1148540514217484408),(261,92919471251589),(262,1490985),(268,14093884494344268259387),(269,262462330902642123870004674578),(275,8892375605650314879142),(278,1711436585662906427),(280,309520979644560129890420490272),(284,77380661375778386278105247),(285,2535563670948496279326199804018734),(288,37782510954692559136620573),(292,1139514621251829917),(293,567506333231120414),(297,9482774999350541476009),(300,1783483730783207455),(302,1585320401323089951),(303,7342628397935618048132),(305,9297825615172019339316),(308,14093884494344268242975),(309,4685909891720541544477),(317,6235476935654773530679),(320,4686035998007800537158),(324,9408879931163330027679),(325,92919404142725),(327,119860593524820),(328,1144046262788145329),(329,887298196832829572),(330,896305396087570564),(331,35666890761360860283920406),(332,124804368744580),(336,824257147093155960),(343,12618036870511105556559),(344,1148545463832297679),(346,4706088543336633349641333143380104),(349,8892375574860163776647),(353,15053020595190753755202),(355,923326993851793540),(357,9445818464107209556137),(358,932334193106534532),(360,35666890761360860284117023),(361,986377388634980484),(362,6752319076775613595678),(363,12987070831177568526368),(364,99517145014429),(367,314474553190503132176749076500),(369,849282179992022719473184989278),(370,314474553190431071833931874359),(374,887303695062114436),(376,9335137996365948010660),(377,9408965504507206557855),(380,38387564200851427920691238),(382,77078356138432821441503394),(386,126941269766614630185615374),(391,37783433390982036237582365),(399,132505782591608),(406,14631461010),(412,9408924972107942928520),(413,287231408701640696420439924756),(416,1540282755446259734),(417,103367511432038389123571731),(419,3383639),(422,3449173),(440,2576153251072722070489298540691476),(442,9445872508949925167261),(447,38387748641265069089865760),(454,107598678058758090038738980),(458,9445881522747122106526),(459,1031427681043259561),(468,15436906723),(473,14020097521899197530172),(475,287231408923033159851550441492),(483,1040457421293019305),(491,140200014946476),(498,125351909728297),(505,9408924972110828724393),(512,13429788193594314162220),(516,7748766888976108686075570149974110),(517,8560329705973257527431),(519,67798375979971741657494453086925111358),(528,7305658338148032249991),(531,1085493419445690537),(535,77380661380311127124451497),(536,1135039063399170220),(552,860288145685758111),(553,1144046262788145326),(557,8486529194685113376822),(559,933445177517486532621052477519),(563,127005875388585),(568,1085497268072390852),(569,633902378470253114877558464674),(575,3416445),(582,126035018231867610875183154),(586,116010624778388),(591,851279847053607069),(596,1585335794821480477),(601,1491063),(604,15385147558010427047996),(614,14905536733288342437946),(618,1148548761561579679),(619,1148548761762881695),(620,1017933926403367090),(623,21104030009139818081447655068085469228),(637,1720444884026638398),(638,1071983716921057446),(642,9445881521099398504670),(651,1751936540138848260),(652,12986944728738130296861),(654,1787965337157812228),(655,11400650838089163833364),(656,1823994134176776196),(657,1842008532686258180),(661,314471832406338143370275766292),(662,3547445),(666,3547409),(668,139650191573113),(670,19949268407121976427069444),(675,1153061709319864508),(676,3547421),(677,1040433780048076967),(680,3547423),(681,3252517),(682,3252519),(683,3350823),(684,14352044320389790793794),(685,76171182117838041390874820),(687,1842030525603495980),(689,105015844151461),(690,14942340130748496445506),(695,8781695141208258961583),(696,1148518521837527202),(697,77380661294707545201705119),(698,12987070831177568526367),(699,3547457),(700,1148522920622260386),(705,3318097),(706,30830486412040401280090116),(707,80273342496875),(708,756685010740740136),(709,14610298737421724516418),(710,1026900988382969956),(711,80273342496852),(712,1134987379439861884),(713,1143994578694602878),(716,1080944183911415920),(718,2941269),(721,103366375415972),(723,12544222866021097578525),(725,309520072655047512638869700640),(727,3514711),(729,1139514621721690274),(731,80273342496854),(734,262474119257666047147430658054),(736,3514721),(737,103366241001619),(739,1032553218108844285700589854768),(742,3383655),(743,14020097521898996146236),(745,3481959),(750,819735405523927094),(752,3481969),(754,124826092412252981700476978),(755,1035908187637710950),(756,80273342496864),(759,1499299),(763,846777347407716521),(764,657604719426961424),(765,4686022498754461564959),(768,12214804576),(772,3137877),(773,119860593524856),(778,87971467427973),(780,86871083065377),(782,596741507091464576815783280772),(784,981897982155915292),(787,100617462030471),(794,1085494515534733448),(801,1144014922814079124),(806,711649014467035166),(807,1148557009375428781),(810,38388006945224996063715360),(812,1148518522441449620),(815,123615801299341883471872004),(816,77380661434325182239228052),(817,127005875413161),(820,127006882062505),(821,9335097462319832539309),(822,8892375604550803300525),(823,11342708884),(826,1031423831812767891),(827,1148518522240204962),(828,314474553264276597673174933536),(829,15301812341),(834,1148557009375518910),(835,12215287929),(836,1148518522441531554),(838,12987016787981436035104),(841,824258248953725061),(844,77078356138423475190014114),(845,8855464075059792781364),(846,3579060210201847570461),(847,1585320400987488287),(856,8855464076159304409142),(863,633901773896662832675353378978),(868,1491011),(869,9298240002412830990441),(881,126035128903314407644758076),(883,77380661434355418943291554),(884,1080990362527146085),(885,77380587633858430155210914),(886,1031432078955454612),(887,125906229543045),(888,9408924972107674493094),(889,2393581855892524277896355246293014),(890,138550679928953),(891,1135026966690889852),(893,30076785510776646253013871270965321820),(894,14093884498193632993367),(897,80273342496888),(900,1085494517078286505),(901,123314603042287727034376258),(916,6678423985497584156700),(923,26296055177628833498177540),(929,14905446627756328017964),(936,314474553264218049228617269280),(944,1035947774888738918),(952,8855473083358559150134),(953,12752183477),(954,846776247090651269),(957,12618104422856248696854),(958,1720444882952806462),(960,3416421),(961,292183169190877664491053039648),(963,1071984270166614182),(964,1153061709319864540),(965,3383679),(967,108203214782563847118823494),(968,1724945185656176744),(969,1040455769877504071),(970,292188911588520833979833827348),(972,1589822351347335190),(973,314473646569911886701293961248),(975,140200014823583),(976,140200014921887),(977,3416405),(979,1535780805556273184),(980,8560329705973257527465),(981,29319919473862673959354400),(982,761195758737318033),(983,1720444885033213983),(985,1026887242541228128),(987,9445872508951536042172),(988,262470492037476332793191841836),(989,631422266007385873780386922658),(990,100617260703879),(991,12148039828),(993,104465886945415),(994,7305734904839054360711),(996,17046626391),(997,81919253839900),(998,103366375415956),(999,9408663730893022838943),(1000,1062977070912282788),(1004,1153061707239055519),(1008,292183169190877664491052728342),(1009,2576153251072795879983591515750420),(1010,633902378359572659780545953951),(1012,9445818464102981640328),(1013,631421964144834319801950273672),(1014,631421964145050500280846778504),(1016,8892375573760652378248),(1017,77380587593332631719485609),(1021,3449175),(1022,102765373059703234716409938),(1023,9408699767386824523935),(1028,309521886338924840862301519904),(1029,140200014946463),(1030,100617461989524),(1031,1819524075560099884),(1032,12618144956902162448454),(1033,13023923784178958221380),(1035,314473646569853338256736239648),(1036,1376377),(1039,38386973855493775927328800),(1040,1148555905367113890),(1041,309521886338902317915691253780),(1042,940937193163764738970586939412),(1043,314470321470415540720478142508),(1045,99515734925349),(1046,1032479775865302696979031826468),(1047,99517749108884),(1049,1044935730676441223),(1050,12282404927),(1052,1153061709319880894),(1053,12618144956902162473030),(1054,9408965508355497320607),(1057,8892267485169968095374),(1059,107598678076773038438522948),(1060,114852565098911132782731356),(1063,123314344747336099095494722),(1065,9408915964908889538722),(1066,38388006841633956014825492),(1067,15436013655),(1070,9445881522747390484639),(1071,1026940575633997924),(1073,4686036011203080994878),(1074,16912425077),(1075,124807187701924),(1076,1148557008368713906),(1078,127005875388551),(1079,62870636594538024132477063),(1082,1044935730206638215),(1085,12282405039),(1086,108203214782563847118823462),(1094,111225344855152483302244369),(1095,1135007172124975158),(1097,1720444884563615838),(1099,215421516141055859897210675204),(1100,8892375587506359509128),(1101,1153061709319733357),(1102,108312969494662),(1105,9408974522152426127550),(1106,9408924972660920205478),(1108,1585320401457225760),(1109,119860593524822),(1112,314474553190431072933779046432),(1116,12617949347),(1117,9297978721614351212598),(1119,14020088509751603462235),(1120,287231409033736142291944603668),(1121,5192923331759285186911614091829302),(1122,14093884498194169970782),(1127,108203214755541699263078479),(1128,1071984270166646950),(1129,139100503318685),(1130,103366241173661),(1133,309520072249205632218578780192),(1135,34156139369260889183354897),(1136,14093884491596093440062),(1138,20771581045703950444968154482511970326),(1142,12618036868861838139414),(1147,12987079838376353505309),(1155,92919404069009),(1157,1720444884026638391),(1158,13872496543863466156133),(1159,14020088509751603462197),(1160,292183169117068167448493293599),(1162,125906229469331),(1163,12282282131),(1165,8560329682331811217544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2745700,get4 s2745700 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2745700 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7fc0f088530f0d 0x874266404d8af2 0x17942b280db00bb 0x166c18a83130a92) (w 0xd9408383b70b4a 0x28c11a85a70d3a 0x1c0c1d2828b0c8e 0x54c0e981e30ea6)) (q (w 0x9dc3cf87a10f86 0x1da438084ab064a 0x123402e80ec810f 0x16c42d485650aa2) (w 0x1e543bd81a906c2 0x17619283b7070a 0xcfc21b87fb0609 0x148c0d6870b0586))) (q (q (w 0x1e8c0468337053e 0x17c31440a7864a 0x31c18c835701ca 0x16ec077869f073a) (w 0x438080a70a9a 0x40c19283b7070a 0xcfc0cf878280bf 0x1a43e282a90572)) (q (w 0xe9402e80b700be 0x954101875303a6 0xcc3e181510012 0x19bc04b80a90e06) (w 0x1c0425581e702c2 0x40c0fd83ab00ae 0xe1407f864704a2 0xc9426d80870cca)))) (q (q (q (w 0x1da42b880b5000e 0x176000873b0d1e 0x8ac0f483b70f71 0xe1425583250f56) (w 0xa84100405f8206 0x10e402f82550f86 0xaa417f86690ea6 0x178419f85c708c6)) (q (w 0x16ec2dc85bf068e 0x18a418c81c50d3e 0x5ec380805d0222 0x191c34787690ae2) (w 0x21c332838501fe 0x1cec19280b509b6 0x7aa02ec001000e 0x1a7c3a985bb074a))) (q (q (w 0xa6c15e831904a6 0x18c08880310c52 0x174098820b015e 0x19941c280ff0c8e) (w 0x15c0038325010e 0x143c3b1868f0ae2 0x136c00087690e76 0x94a018c003016a)) (q (w 0x1da4018885707ee 0x1c03780030002 0x204c34f40318002 0x13bc332831906ae) (w 0x72c0c487a10c52 0xf040b684930536 0x15c421681330776 0x17e267868f064a))))) (q (q (q (q (w 0xc43a383fd00de 0x12ac02b850f0ec6 0x2d400187690e76 0x1ba001c001000e) (w 0x2d41c1876910ba 0xdec00183850cca 0xc60eb80070002 0x3c2031c6eb0409)) (q (w 0xc64034c0210466 0x42c1cf86290cca 0x191c38080fb0222 0xd1c2dc876904d6) (w 0x1d8a043c7c90ef6 0x241ff875305c6 0x2a405787030346 0x82436e80870cde))) (q (q (w 0x1da43bd826b0c8e 0x1c0f380010f92 0x6b43c740878756 0xce437387530866) (w 0x29e3478701031e 0x29c2bc83490729 0x174c0468073031e 0x1dec2d485ad0f46)) (q (w 0x1a3c05a84ab064a 0x191c052809d0006 0x1d4c1ff80070146 0x19ba039c0010672) (w 0xadc3f9408d812e 0xc05a83ff00e6 0x1d8c00d805c80e7 0x13cc05a805700e6)))) (q (q (q (w 0x191c046810b0cca 0x21c2b880070146 0x1d8a00dc0010d1e 0x1ce1ab841111be) (w 0x119c03184eb0de2 0x94400d885702a6 0x444314857102e2 0x28c323808d01f6)) (q (w 0xc000868f000e 0x6e04380b5099e 0x1c0c0b8815100c5 0x19bc10585710152) (w 0x1a3c255879506ae 0x70a031c4cf0002 0x403188570012 0x2232031c3ab03ce))) (q (q (w 0x63c2088763038a 0x178402b85710f12 0x1dec3ca85ad06ae 0x444314868f0956) (w 0x1baa053c00100c6 0x94427586f100e6 0x15c4233820502e2 0x18a4053885702a6)) (q (w 0x1c03180fb0222 0x133c00180010d1e 0x6e00d80b5010e 0x169c1b281070f4d) (w 0x4192801b0c8e 0x1c000806f000e 0x8200dc1d70062 0x191c085866503d2)))))) (q (q (q (q (q (w 0x25c337876904d6 0x1ce000800700c7 0x79c1ff81a300dd 0x1da413586470756) (w 0x462043c001000e 0x13c42ab8411000a 0x178419a8357109e 0x183430882490f46)) (q (w 0x10447082f90366 0xb8c15c8255055e 0x7ec0d187c302a2 0x2d42558161064a) (w 0x1f24001868f0e02 0x11c00487530066 0x82c33780a90e06 0x79c3b4826b0c8e))) (q (q (w 0x21c3b183ab000e 0x98400c40058002 0x21c3b180050dba 0x2a438180090ea6) (w 0x1c040f3866f0416 0x1da413586470756 0x9f2002c001000e 0x134c01a820102e2)) (q (w 0x1b741ab84ed0922 0x99c05e82290fc6 0x3ec08586650042 0x9ac3238073000a) (w 0x2d400384ab0ed2 0x1600180010d1e 0x20e200cc2570e85 0xb2a020c44f04f2)))) (q (q (q (w 0xdd41b9860b0892 0x944327842b039a 0xc640f487aa80e7 0x191c0398763038a) (w 0x15c40bd82590146 0x2f405d86dd0a3a 0x44408586290cca 0x294323808d01f6)) (q (w 0x2d4003809d0146 0xc000868f0e02 0xdcc3234073800a 0x1fcc188831f0d3a) (w 0x21e02b83ff031e 0x1c0c02e800910ad 0x3fc323820b0152 0x21c3b182390cca))) (q (q (w 0xc9436e85710cde 0x1a3c05a800703ce 0x13cc1d580030002 0x21f202ec00504f6) (w 0x10cc0a183350b3a 0x63c3f4816b06ae 0x215c3a9805707fe 0x15c421581cd085e)) (q (w 0x434783250dba 0x2d400384ab0412 0x21e03980050006 0xcd423283571135) (w 0x16ec2df87a30bc2 0x18a40e28319073e 0x199407f86470222 0x1d8c34784ab0472))))) (q (q (q (q (w 0x21c02e806f01f6 0x4192800500e6 0x6c00180b5000e 0x19a002c03103ae) (w 0x157a00dc6dd07fa 0x17ec0bc870b0336 0x13042698763085a 0x1c0427687b709e2)) (q (w 0x18c1b8405d8d1e 0x8cc115805d06ae 0x84133837f0452 0x191c00d86650206) (w 0x12ac27984b704d6 0x1d1c00180b5000e 0x6e00081d7000a 0x1e8409984930199))) (q (q (w 0x15c2039c7cf0472 0xe52043c68f04a2 0x13b421683730af2 0x1cc26780870a8e) (w 0x3fc32340878d1e 0x1da40398665010e 0x1c19286dd0036 0x1d1c001868f016a)) (q (w 0xc40eb8001000a 0x1a2a001c0070412 0x1022002c11d019a 0x1e25b85cd0f16) (w 0x182a00dc60909f5 0x14430a4031869e 0xa9409e83bc80a3 0x21e0ba870280e7)))) (q (q (q (w 0x5aa046c3110fe5 0xe1407f40a780ae 0x2d622783d0815f 0x30e3a283df0e81) (w 0x9440e4814b0c39 0x10ac21740c78492 0x5e42a580b4819b 0x123c0c28034816b)) (q (w 0x34609987f0806b 0x924128844b0dcd 0x1124018850881b7 0x10ac21486e70af2) (w 0x133c347854709da 0x9c43ff40318a1e 0x3b61f687d081cb 0x3be36182110d4d))) (q (q (w 0x3c646084790f35 0x24e04983550659 0x1bba014c02905d9 0xfe40dc411983b6) (w 0x160918004823b 0x1612094c1270a79 0x127c067412d851a 0x4c6252890e819f)) (q (w 0x11ca09ec4a11091 0x1efc0c141438a1e 0x5d645c8176828b 0x1b8a06dc50f01b5) (w 0xa342de41778946 0x60e14681ac82f7 0xeda0c7c7bf0c85 0x12f4168419b864e))))))) (q (q (q (q (q (q (w 0x68e146840e833f 0x1eea0d4c49b0df5 0x224c0d141218242 0x6a61f181a88347) (w 0x1afa0d6c3251181 0x129c08d41b384e2 0x6e639a87410c82 0x6a0e3c10b0c99)) (q (w 0x6e07883350506 0x62a078c0570049 0x20ec0b785af04ca 0xaa42ea84330706) (w 0x1ea41f583d10ed2 0x1d6c1e1815307e6 0x5be22a83d902c2 0xf6c0b681cd0ec5))) (q (q (w 0x1d4c0928747009e 0x54c0f681850e06 0x1f0c0e9849303c6 0x1f3c3d0879f0a5a) (w 0x8d43b485a504ee 0x19c323826b0b4e 0x12ac34783250e76 0x1d6c00183d90d86)) (q (w 0x19e361806f01de 0x19a40b783cd11a1 0x60a0b7c3d902a6 0x1fec19b8811053e) (w 0x13ec306860f0f46 0x2dc0b78753104e 0xc380845500d2 0x8cc0cd82670eb6)))) (q (q (q (w 0x23041b080210456 0x1da41c783250206 0x3043a940698956 0x1cec034876307b6) (w 0x19943ad80030d86 0x1a607786dd00ce 0xd5c02e807b0a25 0x1f8c114822b0466)) (q (w 0x1cec081802106fe 0xe3c3e484ab0eb6 0x1d1c07786dd04ce 0x19943b4820900d2) (w 0xc2010c6c300ce 0xe6a02ec68f01b6 0x1e8c2dd8571011a 0x17432383650b4e))) (q (q (w 0xf64361868f064a 0x40c1c2875b0006 0x1b7403386650e76 0x1a6010850f01de) (w 0x191c0e181110fd5 0x3fc004815300ae 0x1a43b183db0ea6 0xf6436183250dba)) (q (w 0x843ad80ef0006 0x19c332873b070a 0x82403440098756 0x15c02f40678d86) (w 0x1d6c00183d90956 0x1d1c033876300bf 0x1cec10486dd0012 0x2601080ef0d86))))) (q (q (q (q (w 0x16e43c5883509f1 0x191c08d88f708f2 0xe0c3e4800911a6 0x8636e873b0ed2) (w 0x19e21d84350259 0x7ec034c20d0d4d 0xaec381407b8042 0x93c3ba85c302ea)) (q (w 0x46c32380b1011b 0x1ec1ff80570e76 0x129c3b480090ec6 0x1dd42e180868183) (w 0x1d4c0b18087849e 0x1ec00183d907b6 0xeac25380c108aa 0x1ee3b480090eb6))) (q (q (w 0x1ec3a3806100d1 0x840fd80090d1e 0xc417e86e68043 0xc60e0850f0d1e) (w 0x133c02081b30d09 0x7bc3f240418a1e 0x143c26780bd0cca 0x50c01886dd0382)) (q (w 0x17da034c68f0d4e 0x7fc13a85790b66 0x27c1ed875302a6 0x1ee34784db03b6) (w 0x18a40aa82b30841 0x2ac05983190e06 0x16ec2d981750742 0xcd41bd87a30512)))) (q (q (q (w 0x41c1b287531182 0x1d1c32384a707b6 0x199402b806105b2 0x1a3c19280bd0e76) (w 0x1d6c001807b0dba 0x5ea04fc0090042 0xd1434687030066 0xd1c2dd80ab0166)) (q (w 0x166c3d185b302ea 0x129c460403385e6 0x191c09d83650e8e 0x234c1c281030b46) (w 0x1e843448665049a 0x1a9c106873b03b6 0x84004868f064a 0x27c0348762817b))) (q (q (w 0x8400480bd02c2 0x6ac035873a813f 0x143c01886dd01ae 0x2d2018c75b0ec6) (w 0x2354097849303ba 0xca05cc24f0172 0xcd4332837b0702 0xd940cd819f0fc2)) (q (w 0x12cc2678325020e 0x1d4c05c8647094e 0x1b74030874707b6 0xf6404f803100f6) (w 0x8405e875b0006 0x2639d868f0012 0x9a4010c1bb050d 0xe4094852104ce)))))) (q (q (q (q (q (w 0x207c3f085770f16 0xd9411485c50b72 0x28404d88f7020e 0x234c0ed864703e6) (w 0x2404b832503f6 0x8341c187010eb6 0x1cec3b487c901de 0x25c32c40318d4e)) (q (w 0x83434780ef0012 0x1962018c6a70062 0xab409440338d1e 0xe0c192881111da) (w 0xa94024829280c3 0x963768675004a 0x207c3c583c509f5 0x17403740498b72))) (q (q (w 0x17600480a30c8e 0x174031c0630e75 0x17600486c30062 0xf6c08887ed0ea5) (w 0x25c02f87470cde 0x1cec3ad800307b2 0x2402b80a30c8e 0x1b0c03787630062)) (q (w 0x24361805d00c6 0x35c035405d8062 0x1a428786610dba 0x9422a873b02c2) (w 0x1a3c3ad800307b2 0x2404b803100ba 0x4340a5816a80bf 0x18e3e682470b66)))) (q (q (q (w 0xcc4291829d0345 0x1f843d1878b017e 0xd942dd85b9103e 0x28404d88f7020e) (w 0x1b74130808d0c8e 0x1f241c1805700c6 0x1d1c253805f0ed2 0x2404b8325004a)) (q (w 0xc1ec868f0e02 0x17439d875b0062 0x113c27e81f280bf 0x5141278087029e) (w 0x1b72034c68f004a 0x1e2c33180671216 0x207c3f085b90072 0x1da43e4838311ee))) (q (q (w 0x1ae1b28107064a 0xc040e2804300f9 0x14d431485310626 0x17144838517025a) (w 0x1f841ce87830072 0x5d2021c70102c2 0xdec179807d8b66 0x12cc0b286650086)) (q (w 0x1ac267807b0dba 0x28404d810706ca 0xf6c3a980690c8e 0x17c3b180250e8e) (w 0x2404b832500ba 0xc400183d90d1e 0x2064004c73b0eb6 0x1a140668578804b))))) (q (q (q (q (w 0x84c33886c70a1e 0xc601280090d0e 0x10e3a583dd0ead 0x17635c83dd0d75) (w 0x4018805f8426 0x1ecc39a40318012 0x81c12a84fa80d3 0xf4c1ea84930866)) (q (w 0xd1c3c588110552 0xa2c00e406b8706 0x1ac2dc88f70c62 0xf6419286710d6e) (w 0x1ee10981530002 0x39c0f0822303fd 0xac0138249021a 0x18d40b581870282))) (q (q (w 0x15c31883571236 0x40c2dc8519073a 0x1adc328838300d6 0x41ec83250ce2) (w 0xc4343807b02a6 0x241098009004a 0xc61098008804f 0x24000802700bd)) (q (w 0x1400e8686804f 0x94076813908aa 0x7600480270846 0x1a1c02fc0d10ae1) (w 0xf6401886c700ae 0x9c00280090002 0xcfa03dc02508aa 0xf142954087878a)))) (q (q (q (w 0x31c01783570036 0x12c4192811b0c62 0x115400283d9093a 0x32402b86b70706) (w 0x1aec013807b0846 0xc40048001003a 0xd1c030401b804a 0x23dc050809b0b72)) (q (w 0xbe075810b0c62 0x1261c180490739 0xd9427780c70c61 0x1944133804906ae) (w 0x25c33780fb005e 0x7ec02b80350036 0x115400283d9064a 0x1aec06486b700f6))) (q (q (w 0xc40048001003a 0x1a1c01280270846 0xd4c3b040058012 0x1a640a186e7061a) (w 0x6e0e0850f0d06 0x1b9c186835310bd 0xf7434086990286 0x21a428781c10036)) (q (w 0x76c33183a90086 0x18d405881448037 0x230c08188c0803b 0x127410786d10ca6) (w 0xdec00483250082 0x14267850f0a0a 0x47c09183d0804f 0x14e42228027005f)))))))) (q (q (q (q (q (q (q (w 0x94002801b07b2 0x14e2013c0090002 0x401280050036 0x15c31a40318012) (w 0x14012803580fa 0xc4222802f012e 0x2400083d9004e 0xbe107845a804f)) (q (w 0x24000801b004e 0x9200dc005004a 0x72013c0050cc6 0x46c107863300ae) (w 0x140128601093a 0x7601380090036 0x1401287bf0069 0x18fa00ec01d012e))) (q (q (w 0x46c46981b907ba 0x240008069093a 0x1efc02b8062804f 0x941ec8027012e) (w 0x400e801b000a 0x400e802f0012 0x1401281ab0012 0x6e37480c2800b)) (q (w 0x400282130d35 0x6c01286630012 0x6e0048001000a 0x400d820f0d61) (w 0x2d200dc009000a 0x15e40ff849303c2 0xa44053401d82a6 0x761098671003a)))) (q (q (q (w 0x9e36083df0d75 0x54c0c283090039 0xf641d383c701b2 0x6c00280090002) (w 0x84c013401d804a 0x240028001003a 0x3c2002c0090d0e 0x14004800107b2)) (q (w 0x1dc2002c0250036 0x1c407b4009841e 0x760d381788037 0x9542198787040d) (w 0x1ac242877d09ee 0x1ea2012c78b0706 0x92018c299052a 0xd0a012c4b702a6))) (q (q (w 0x1e4c19f40358652 0x1cea020c77d09f6 0xd741ce40498426 0x126c25f406186fa) (w 0x1e00385ea80c7 0x12fa035c20f0da5 0x185a003c4b1000e 0xcfa038c1070212)) (q (w 0x1ee46782f70912 0x23635980050d69 0xa3a04fc4ad0e61 0x1392053c8ab000a) (w 0x1b3205ac4e308f2 0xc205cc6cf000a 0x54c0b48875009e 0x1438740318332))))) (q (q (q (q (w 0x30621180ec817b 0x30e2f7820f0bb9 0x1a3a063c0010b1d 0x3c00580130186) (w 0x3e1ad88be8017 0xf4c1e781b108a5 0xf8c2ad885e8187 0x1c0c001845507b2)) (q (w 0x22ac14985870532 0xb1c16980a70b1e 0x22aa001c00b059a 0xb4c16382cd018e) (w 0xb34169860b0016 0x182a063c00b058e 0xc2c480c707d2 0x2c16382cd05a6))) (q (q (w 0x1425187668007 0x32619082c0818f 0x33625786630e49 0x1b3c10986930d69) (w 0x5b2068c819041e 0x3cc089805307fe 0x21ec337812f039a 0x76c33e80ab0cee)) (q (w 0x1ef42db40d79016 0x1ad206bc1db01ae 0x83c3678213031e 0x2cc2db40d989e6) (w 0x84c35a80d90156 0x84c35a81db0f7a 0x36640c820f0d9e 0x84c35a80b301a1)))) (q (q (q (w 0x1f40d4872e81a3 0x4bc079863b06ca 0x76c33e867710f6 0x24543958723019a) (w 0x3442db80d70156 0x1c3406c87310c4e 0x1ad410786cf1032 0x208a03ec7210426)) (q (w 0x147c0f684870916 0x64401440cd8946 0x3461c188b08053 0x35e1b184a30359) (w 0x1ab206cc42508e1 0x6f42af40db841e 0x68410c823a81cf 0x3ae26184f9118a))) (q (q (w 0x2032076c4990765 0x3be1eb80ab0276 0x243203dc2f500f5 0x72078c7110cf6) (w 0x3c200ec21f0312 0x1f2404f40f1895e 0x3fe083830e813f 0xda007c4a1001d)) (q (w 0xd1c1a0833f0912 0xacc20540378b9a 0xeec0cb81f0821b 0xcac26c41118276) (w 0x15bc0da82068237 0x87c3e6412382b2 0x1dca048c0910ee6 0xe9c0488497044a)))))) (q (q (q (q (q (w 0x4440bc409183b6 0x4c0ed83a702b2 0x7da009c0e10122 0x24609d83bb032e) (w 0xf4c061815b0599 0x76c1d3807304be 0xa042f440c38026 0x163c2db85910b26)) (q (w 0x76c1d3807310da 0xe9c08641118026 0x108c14983b88253 0x2c03980c30252) (w 0x444061c013074e 0x162410b87028223 0xf4c1e3815b00e6 0x4c1d381110552))) (q (q (w 0x56c03982948223 0xe9c1e883cf023e 0x16cc05640738026 0x133c22785790126) (w 0xe9c33580c310d2 0x2272049c07303b6 0x10c42ad83bb021a 0x208424b832d0592)) (q (w 0x24c00981db074e 0xa4a039c073088a 0x2441de802d021a 0x4c0ed83a70276) (w 0x4c03981108027 0x4e00581db0246 0x21b4001c0030b31 0x4c1f681db0232)))) (q (q (q (w 0x20bc33b818e8027 0x2ac009402d83b6 0x4e00980ef031e 0x1acc36180010d69) (w 0x1c6c002872c80e7 0x20e04181128123 0x8140b581e10ac5 0xfdc018805708ce)) (q (w 0x1274063409382a6 0xd625e8034815b 0x15ca031c3e300c5 0x12ec03d40c38016) (w 0xb63df802c80f7 0x3aa02fc3fb00bd 0xf743a440c79126 0xfa43b240eb8eaa))) (q (q (w 0xf7c3aa40ef8d52 0xa8c06c410d8eca 0x21e04388c481b3 0xf42088c7090289) (w 0x44e2478821034a 0x225a08fc0050e21 0x1e8c198801f0412 0xb5c46087e10b76)) (q (w 0x4f2091c363064a 0xa941de41298986 0x14389412d87de 0x78421381788277) (w 0x23c36f413d8926 0x1b2c08680ef041e 0x442047c7670002 0x60405881db04be))))) (q (q (q (q (w 0x23dc10986490d8a 0x940a981990b72 0x1d9c00083d90d22 0x1d9c3b588190e7a) (w 0x4dc43a8590804b 0x84c3628119122a 0x1d5407583e10d52 0x1d9c00083d9004a)) (q (w 0x9604787670dea 0x1b7c047c20f0ecd 0x2cc055859081d7 0x61c2b840ef8c4e) (w 0x1a442c888751066 0x4340e685708223 0x444015803102da 0xae1ec869100ee))) (q (q (w 0x1e8432480af0ccd 0x1b1401581e30152 0x1cf419280eb01de 0xae01287670002) (w 0x1d9c047821304c5 0x2064015802509e6 0xa8c06440258ece 0xab405f86f28057)) (q (w 0x943974031897a 0x5f407640778e3a 0x23e23f8781083a 0x205a057c2170d85) (w 0x3261338103070e 0x3ae16282cf06ed 0x3b61c2879904b9 0xe0c14083c50cf1)))) (q (q (q (w 0x24c34a40ef8976 0x17a049c671015e 0x40c07786c700ae 0xf8402e86b70d2a) (w 0x1ad40468073004a 0x1b0c04986bb0ce2 0x17c013807280bf 0x1ca013c6c30126)) (q (w 0x24c35d86c307be 0xa43d6889c80bf 0x1b4044816d056a 0x43c1918843039e) (w 0x3bc35a402980ae 0x187c084813d05aa 0x1b140ec86b70052 0xf8402e808d0d2a))) (q (q (w 0x17c360807307b2 0x24c35d86c30ce2 0x9e35980270ca2 0xd9c1cc82dd09b9) (w 0x1b0c01380da8053 0xe9c1f6866c804f 0x17e1b1833480bb 0x262036c38301ad)) (q (w 0x8fc11781a10072 0x1f8404e80a5102e 0x207c26180d10cf2 0x12ac1c1806d096e) (w 0x1c62039c363064a 0xec1024089800a 0x24e09d8724811b 0x1c8a04cc0bd0e41))))))) (q (q (q (q (q (q (w 0xd9c26f40af823e 0x36e08d8014817b 0x43631c80050c75 0x1bf43bd803900cd) (w 0xe61c184b71076 0x18ca033c4a305bd 0xc9402f411181fe 0x17e00280250946)) (q (w 0xd4198801f0071 0x180c1a3878b069a 0xc941b184a30bfa 0x48a00fc38300ce) (w 0x1b241c182e5050a 0xd8c25184bd03f6 0xd8c00f8128806b 0xe60f98026803f))) (q (q (w 0x11fc416882b0169 0xcea08dc3630826 0x79406d4123820e 0xd1c3c5808681b7) (w 0xd8c1984087896a 0xe4c00d4129864a 0x2c605880268037 0x16aa09dc773004d)) (q (w 0x9a09ec3150832 0x236c3c1414183be 0x13141ad88088287 0x106c18b85aa828b) (w 0x188411e86f682b3 0x1694303882482b7 0x152406e41618946 0x9a06ec36d02c2)))) (q (q (q (w 0x7c4013412f825e 0x5960fa802682c7 0x9a0b7c1f7004d 0x2ac013417583f2) (w 0x2ce05980268157 0x9a09ac135004d 0x774013417b83b6 0x606122802682fb)) (q (w 0x9a09bc137004d 0x127c01341858b46 0x65e40680268317 0x9a0ccc80b004d) (w 0x63c013419b8b66 0x6863fe8026831f 0x9a0d1c689004d 0x219c01341a790f6))) (q (q (w 0x25604a80268353 0x9a08cc119004d 0xf5c01341ab91a6 0x3860708026835b) (w 0x9a090c121004d 0x33c01341b18cc6 0x6ce1cb8026819f 0x9a09fc13f004d)) (q (w 0x3cc01341b58e52 0xce019802681e7 0x9a016c02d004d 0x125401340138026) (w 0x17602e80268373 0x4b2013c11b004d 0x1e44462411b874e 0x6040b7412d895a))))) (q (q (q (q (w 0xd9c09e416f82fa 0x11ec24280fe827b 0x1ae035874681ff 0x1cb2012c0050049) (w 0xa4063418180fa 0xd601a8024818f 0x20208ac1570229 0x22ec36641578366)) (q (w 0x1c7c00287308367 0x5b60b68080800b 0x2020ddc4930071 0x5040b24137826e) (w 0x28432f41418156 0x4a609480248143 0x2020dec3e10001 0x5a40404047808e))) (q (q (w 0x706058802c82d3 0x40c27981fb036a 0x3f432d41b5820e 0x4bc079863d0387) (w 0x6d400581a302e2 0x2ac01641a38332 0x6640da81c2838b 0x314058863c8387)) (q (w 0x69c070815d0076 0x3ec0da81a30386 0x17a4083801682bb 0x41c081862a802f) (w 0x92c07e863c8347 0x40412540fd8346 0xb9c04286190c4a 0x3ac1a881af06ee)))) (q (q (q (w 0x3cc09f856301c6 0x7ec07e81ab0162 0x6640d884f301f6 0x4ec070800b034e) (w 0x2160ae81ad02e6 0xc94071c23d10a9 0x1894082863c81d7 0x8c0d380f300e2)) (q (w 0x3ec05980c50096 0x2140c740238016 0x1c8407580768097 0x1fa075c70f0132) (w 0x25c075407f8322 0x1cfc0e0863d0096 0x158c03f404b810a 0x66c228826d030a))) (q (q (w 0x1fe0bd81150276 0xe0c02f80870b35 0x25c31d8001064a 0x5ec43686410f96) (w 0x1fc03b86470162 0x68c038864b002e 0x21407d80b10156 0x63c08380230016)) (q (w 0xa4a00bc0850096 0xb4c05340238016 0x164400582cd058e 0x1fe1ff80808097) (w 0x92042c0250e29 0xb5c012406d80da 0x29e06b8024810f 0x4b200fc01f0049)))))) (q (q (q (q (q (w 0x126c04740d78932 0xc60a38030811f 0x92075c1a10e35 0xf7c003407380e6) (w 0xde25d8036800f 0x20207dc1cd0101 0xfec04040fd825e 0x4161fe80808203)) (q (w 0x20208ac3f50101 0x73c040412d87ee 0x4fe0e48080825f 0x202029c0530101) (w 0x13c040405780ae 0x4d609a8080809f 0x2020a3c14b0101 0x53c040414b829a))) (q (q (w 0x53e0aa8080829b 0x2020a9c1530101 0x4e404041338266 0x5460a880808273) (w 0x2020aac1670101 0x4dc1de408182d6 0x1fc029889882bb 0x5ae00085b682cf)) (q (w 0xf741f0815d0b19 0x179c011816b07b2 0xc14c829502fe 0x71a0aec58f0426) (w 0x27c07484c30192 0x59c0ae80650b26 0x56c058817501fa 0xa5401180030452)))) (q (q (q (w 0xb4c1638377059a 0x17a402584db0016 0x16dc08480d080cb 0x59c0ae85f90b26) (w 0x12c24c80230006 0x17a4032800b052a 0x8c1b185e88047 0x84c10b804b0b1e)) (q (w 0xa541e740238e06 0xa6400184450016 0xe00181150b26 0x8a025c05702d1) (w 0x4fc0bc406582a2 0xd8c098409f81f6 0x1064209814881d3 0x95424980408263))) (q (q (w 0xd1c0a982050406 0x53c1ea40418f16 0x83c39d41498566 0x5b40af816882b7) (w 0x8140a3817882bb 0x57e33b857903c2 0x1c3a0b3c0fb02d9 0x5ce39d816b8002)) (q (w 0xc9404c80e30e79 0x61609b81968133 0x1c3c04c80970146 0x56c36883c300d2) (w 0x26639d817307c2 0x6120c7c2130161 0x26431e818f0426 0x1a41f0815b0da2))))) (q (q (q (q (w 0x26639d83c302e6 0x26439a815301c1 0x8a0c2c73b0426 0x63e023804f122e) (w 0x4c39983e702d5 0x1cec04c8735030a 0x180439d8185042a 0x54407040998e76)) (q (w 0x8c10b820f0da2 0x61639d80b30156 0x15c0b6813302bd 0xf6433f815300d2) (w 0x1a40c7808080d3 0x1cfc39d817307b2 0xebc05a40698132 0x1cec03486008267))) (q (q (w 0x56c0af86d080d3 0x3ec04c873f0cfe 0x1a639d821700d2 0x1cec09b81970c01) (w 0x85c3998049030a 0xf8c0b540498e76 0x1cec03487390092 0x1fc22281488093)) (q (w 0x5e407e816c80d3 0x89a01dc14b0076 0x8a04cc115029a 0x360068011002a) (w 0x8a008c03b02a9 0x64c0b64015809e 0x2cc032403b831a 0x5260e2802d01c2)))) (q (q (q (w 0x1b3a024c0490e41 0x3ca0a5c6cd0002 0x540b6415b81fa 0x3cc0b7813f0022) (w 0x4dc0a081010162 0x5610786cc8023 0x192067c15b019d 0x31410280510152)) (q (w 0x146085805704ee 0x2d2032c0fd02cd 0x59e447863306da 0x220b5c00100f9) (w 0x26109816b0292 0xbc008c00b0021 0x69c0ad81ac82df 0x5ce09f816c82b7))) (q (q (w 0x84c0b7800b02b5 0x194a0adc00902d6 0x83c1bd838501f2 0x25c10f8221014e) (w 0x1c40be816502c6 0x57401e812f013e 0x1240c0816902da 0xf6409b800b00ae)) (q (w 0x1940af402f805e 0xbc00583d900ae 0x5ac109800902b6 0x84c0a480148013) (w 0x41c03040098012 0x5a401f815c805f 0x18609c811a807f 0x12c04081870099))))))))) (q (q (q (q (q (q (q (w 0x12e0a9812d00ae 0x111408a815311a1 0x5340c581ba809b 0x45422288a5079e) (w 0x4fc0a6808080e3 0x9403e4139822a 0x10c402b803a80fb 0x4dc1dd83bd05d6)) (q (w 0x4fe09684db074e 0x83c09f86b10295 0x24005807d0096 0x36c001413f8426) (w 0x46c04c82b102f2 0xe9c02e813701b2 0xe034811509e6 0xa1415489110ca5))) (q (q (w 0x59c05a8071019e 0x4a402f83af012e 0xd8c26d87a308fe 0x12a4319405d864a) (w 0x194c26b80cf06f6 0x16ea034c36304ba 0x4e40bc806900ba 0x111424e805700ca)) (q (w 0x1b3c00186d3022a 0x2c02584b30296 0x1f409f82130012 0x12a02ec049041e) (w 0x17400a80090016 0xe440064009842e 0x1c4a006c01b0186 0x208200dc75506c6)))) (q (q (q (w 0x2c0cd404b8016 0x1a600580f280bb 0x72038c00b01c9 0x2c089401d8016) (w 0x26600580ce80fb 0x57a04fc00b013d 0x2c00140c38016 0xc8c09780448007)) (q (w 0x11611888e48017 0x424039c0730e35 0x1cb43b4875b0e02 0x191c054800a819f) (w 0x94033826b0ec6 0x43c06280970e36 0x1da439680cf0c52 0x40c039400b80ae))) (q (q (w 0x1d6c380800b0cca 0x2e10887690e5a 0x6dc07d846902d9 0x124406187d9107a) (w 0x9dc10081e303c2 0x19e3cf814702a6 0x41c1b480ff0f05 0x24428a87d880e7)) (q (w 0x1cb41bd83850cca 0x902054c00b00de 0x15ec09840c3820e 0x11fc25c851701d2) (w 0x16ec04e80a50176 0x40c2ba80a7008a 0x9411b83630956 0x19941088050813b))))) (q (q (q (q (w 0x940618647013a 0x1c043b180a90e36 0x276037872d0016 0xe1409280670cc9) (w 0x28c06180cd06f6 0x8dc1b1806f0016 0x15c396871b004a 0x12e417080e880cf)) (q (w 0x2dc052818308fe 0x29c0a287830b76 0x40c1c28575052e 0x19c32380510cca) (w 0x1d6c026875310ae 0x12ac04e806f0016 0x9411b8363064a 0x1cec108872d0e36))) (q (q (w 0x1361be81448017 0x2a028c1bf0731 0x24c3aa400b8426 0x1be0a381fe80cf) (w 0x1c9a049c0b90dbd 0x240024085810a 0x276004871e800b 0x1ee1c0807b073d)) (q (w 0x232051c1a90775 0x5440aa8169003a 0x1d4069860a803b 0x57203ac0f701ea) (w 0x1b3a027c023009e 0x5cc02e408d841e 0xbc402781a9008e 0x4dc0a081010182)))) (q (q (q (w 0x130c08840478016 0x14e402ec383041e 0x44023807710ca 0x85c00581810012) (w 0x5601280148023 0x1dc4034814d02d1 0x52c02e810500ae 0x4dc00a820f0932)) (q (w 0x85c00485390016 0x1d42008c1810022 0xe0c1308035020e 0x37a00ac02506c6) (w 0x1d407c816301a6 0x1c404f803d0242 0x1940b6816903de 0xc02b811d009e))) (q (q (w 0x2c09b81410202 0xd8c192819f0cca 0x1b7400a8769004a 0x440c084b30e36) (w 0x53c0114003841a 0xec051403580c2 0x2c09b816d0312 0x43c015800c8077)) (q (w 0xfc01d807103a2 0x5b40b481a5006a 0x4dc0a0810500ae 0xc940cf86650016) (w 0x543b4802506c6 0x1454259871b0dba 0x44001820d0122 0x83c38d40038302)))))) (q (q (q (q (q (w 0x460058164801b 0xe2015c00b0275 0x2c0ba40358016 0xee00580aa8073) (w 0x5ea01ec00b0165 0x2c0cc403f8016 0x13e00580ea808f 0x252030c00b0435)) (q (w 0x2c08c40758016 0x27e00581aa812b 0x1cda051c00b01c1 0x2c03440a58016) (w 0xce005803280d3 0x45a016c00b0059 0x2c00940a98016 0x2ae00581b88027))) (q (q (w 0x2c2013c00b004d 0x2c09b40b18016 0x2e600581ba8167 0x5a060c00b0269) (w 0x2c0d640178016 0x33600580fc8187 0x55a067c00b0281 0x2c04c40d38016)) (q (w 0x2e00580648133 0x1da001c0030091 0x27438d40658122 0x2540678022813b) (w 0x7204ac0030166 0x34c0598095020a 0x85c38d401d8006 0x242059c01d012b)))) (q (q (q (w 0x33e00e8077042e 0x1c4c38d83e110c5 0x1ebc30985c1010e 0x5c00e801304ce) (w 0x1240018181070a 0x1d5c0de876881a7 0x27400e80030026 0x25c00480328027)) (q (w 0x34c04e80a70026 0x1241c28017019e 0x19200ec0030302 0xd2002c077000a) (w 0xd8c40480970452 0xc01f838300da 0x191a019c0250986 0xd604b80b101c6))) (q (q (w 0x2b400b80330091 0x11c33240338006 0x2cc01980130012 0xe0c0801d0006) (w 0x48c011831110dd 0x31404b803b007a 0x4e0978053021e 0x76121805b01b9)) (q (w 0xce001820f0e8d 0x14e0c080250019 0x12dc10780150e35 0x4ac200405b8302) (w 0xa6c054838d108e 0x175c01b82a90582 0x156418885530aaa 0xe7c03f80570b16))))) (q (q (q (q (w 0x170403d802f1152 0x17cc3c083470b9a 0x3c41d285ed0bd6 0x214012838307ba) (w 0x47c24d80170112 0xc049809f021a 0xde0a98202805f 0x24c01f802f00ce)) (q (w 0x9438d8077024e 0xe72017c05b0302 0x203c05e858300a2 0x11fc04785c10052) (w 0x17cc12d8403087e 0x12fc43180d70bda 0xe0c25b83dd074a 0x2014c4990986))) (q (q (w 0x1b4c00b871101de 0xa600181270052 0x194c028c10b0189 0x12dc0d980570192) (w 0x19605884c309b6 0x6c3a8827f01a1 0x126426d8383096e 0x6e01f8017006e)) (q (w 0x126400d806500b9 0x184246401b8052 0x22c2dd8441083a 0x19e432a87510fc2) (w 0xc941b1806d010e 0xe0c25b83a50e36 0x1d1c250875b0986 0xa600186dd002e)))) (q (q (q (w 0xa402ec0370ea5 0xbc00d86dd007e 0x25200dc05b0302 0xa60c0801b004a) (w 0x5401a802d0db9 0x12dc10b871b064a 0x5600d80290302 0x6e00180af0e91)) (q (w 0x12dc003804100cd 0x19ec03185eb042e 0x14c049801b0e36 0x6041c184b7004a) (w 0x31a003c003002a 0x1e2c2e085cf001e 0x17ac2f9845f08fe 0x12dc03183e30bda))) (q (q (w 0x128409384c30706 0x7c019400f8826 0x5c32a400d801a 0x195200dc71b0dba) (w 0x5c000867908ae 0x12dc3a387110da6 0x7e001800d0706 0x7c209800f0035)) (q (w 0x6041c18007001a 0x1aa003c049002a 0x1c002400d8006 0x56046872c801f) (w 0x341ee80010139 0x14200dc007002a 0x1ca00fc0570162 0xa1a014c3810556))))))) (q (q (q (q (q (w 0x642bb819d01ce 0x17c00e81610b36 0xb0c2b285230136 0xd8c192815900b2) (w 0x1284083823d009a 0xc8c14d82b48033 0x15c0878013025e 0x4cc0bb401380fe)) (q (w 0xc41a285a908fe 0xc941d280bf055a 0x4c323401d86c6 0x28402f4013803e) (w 0x2d41618603069a 0x4c3b18413027a 0x13400e80190c52 0x191c11e8029020e))) (q (q (w 0xd8c0cf8665003e 0x3c25083a50d92 0x1d6c1e18857001a 0x274192801b0dba) (w 0x360248007002a 0x27400480430001 0x1c00183c30302 0xfc13a806e8003)) (q (w 0x5b415f8082801f 0xb3c03c8057018a 0x1d40c4819501aa 0x1a401d80390156) (w 0x9bc0a880cd0046 0x3c01580a30186 0x3e0038769008e 0xfc060803d0021)))) (q (q (q (w 0x60068001001e 0x3600480070a71 0xaa42dd80cb0581 0xdec18f8143010e) (w 0x228c26a8107047a 0x26402580710c8e 0x12f402b81390016 0x19943a384a70122)) (q (w 0x1b740028363033e 0x45400a871b064a 0x1da40008753088a 0x2e0018007001a) (w 0x9e4040807d0a0d 0x3e0b8844f029a 0xd34314804f00a9 0x2d42d586030632))) (q (q (w 0x2643238107047a 0x1d8c28a8413001e 0x199409680570016 0x129c1928363033e) (w 0x1d1c38d80050122 0x1b743b480010ea6 0xc0038015001a 0x1d5a002c00d0e76)) (q (w 0xfc01b80070012 0x172005c0050002 0x40058005007e 0x2002c20d0003) (w 0x272005c00307ca 0x85c3b4400d800e 0x5fa003c0070002 0xaa411488570172))))) (q (q (q (w 0x129c07680450fc2 0xd8c19280090e8e 0xe140538097004a 0x82007c003001a) (w 0xac11e852104aa 0x3c05d80a5016e 0x11fc094822d053e 0x17142dd85770f46)) (q (w 0x19941c2825d014e 0x129c380875b008e 0xd8c00b80090e8e 0xc0068001004a) (w 0x2439d8181000a 0x25c0134001800e 0xe1412e80a70b76 0x243a380470cca))) (q (w 0x2c0128363002e 0x43b18003001a 0x2439d8181000a 0xe) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h64 h75 h76 h100 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u107 := (R u108 (R u100 (R u76 Z2258 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2264 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2267 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2269 76) 100) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2745700 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1390 u75 75) u92 92) u123 123),(R u37 (R u21 Z2710 21) 37),Z3875⟩,⟨Z401,(R u32 Z1609 32),(R u57 Z2922 57),Z4002⟩,⟨(R u32 Z785 32),(R u37 Z1971 37),Z3241,(R Z4097 u124 124)⟩,⟨(R u21 Z1085 21),Z2387,Z3644,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1481 85),Z2777,Z3902⟩,⟨Z477,(R Z1735 u36 36),(R u57 Z2951 57),(R Z4025 u112 112)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z2050 100),Z3325,(R (R Z4124 u107 107) u112 112)⟩,⟨(R u21 Z1144 21),(R (R Z2461 u44 44) u64 64),Z3712,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z139 u75 75),Z1519,Z2824,Z3954⟩,⟨(R Z533 u12 12),(R u100 Z1867 100),Z3105,Z4046⟩,⟨Z934,(R Z2192 u44 44),Z3430,Z4141⟩,⟨(R u32 Z1193 32),(R Z2593 u122 122),Z3762,(R u32 Z1193 32)⟩⟩,⟨⟨Z288,(R u32 Z1560 32),(R Z2881 u64 64),Z3976⟩,⟨Z715,(R u37 Z1911 37),(R Z3181 u64 64),Z4064⟩,⟨Z989,Z2340,Z3534,Z4161⟩,⟨(R u121 Z1274 121),Z2656,Z3829,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 (R u28 Z1395 28) 32),(R u101 (R u85 Z2736 85) 101),Z3880⟩,⟨Z405,Z1659,(R u57 Z2926 57),Z4008⟩,⟨(R u32 Z797 32),(R u101 Z1996 101),(R Z3260 u123 123),Z4101⟩,⟨(R u85 Z1104 85),Z2394,Z3663,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1500,Z2793,(R Z3915 u124 124)⟩,⟨(R u76 Z486 76),Z1765,(R u57 Z2955 57),Z4032⟩,⟨Z901,(R u57 Z2080 57),Z3333,(R Z4128 u107 107)⟩,⟨(R u85 Z1158 85),Z2537,Z3718,(R u85 Z1158 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1536,Z2840,Z3959⟩,⟨Z622,(R u101 Z1891 101),(R u57 Z3117 57),Z4051⟩,⟨Z957,Z2276,Z3458,Z4146⟩,⟨Z1215,Z2616,Z3780,Z1215⟩⟩,⟨⟨Z300,Z1569,Z2890,Z3980⟩,⟨Z723,(R u101 Z1936 101),(R Z3205 u122 122),(R Z4084 u107 107)⟩,⟨(R Z1039 u92 92),Z2345,Z3566,(R Z4166 u124 124)⟩,⟨(R u28 Z1300 28),Z2665,Z3854,(R u28 Z1300 28)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 (R u28 Z1405 28) 32),Z2753,Z3884⟩,⟨(R u65 Z441 65),(R u37 (R u1 Z1678 1) 37),(R u121 Z2941 121),Z4014⟩,⟨(R u76 Z814 76),Z2011,(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z4116 u106 106)⟩,⟨(R u85 Z1108 85),Z2424,Z3670,(R u85 Z1108 85)⟩⟩,⟨⟨Z87,Z1510,Z2803,Z3944⟩,⟨(R u76 Z497 76),(R u100 Z1797 100),(R u57 Z3002 57),Z4037⟩,⟨Z921,(R Z2138 u44 44),Z3351,(R Z4132 u107 107)⟩,⟨(R u85 Z1168 85),Z2562,Z3724,(R u85 Z1168 85)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1546,Z2855,Z3964⟩,⟨Z650,(R u101 Z1896 101),(R u121 Z3137 121),(R Z4056 u112 112)⟩,⟨Z970,(R u101 Z2311 101),Z3467,Z4150⟩,⟨(R Z1232 u96 96),(R Z2642 u123 123),Z3787,(R Z1232 u96 96)⟩⟩,⟨⟨Z335,Z1595,Z2908,Z3984⟩,⟨Z749,(R u101 Z1940 101),(R Z3210 u122 122),Z4088⟩,⟨(R u85 Z1060 85),Z2354,Z3614,(R u85 Z1060 85)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2677,Z3862,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1449 21),Z2767,Z3897⟩,⟨Z465,(R u101 (R u65 Z1704 65) 101),(R u57 Z2947 57),Z4020⟩,⟨(R u21 (R u1 Z842 1) 21),Z2031,Z3318,(R Z4120 u106 106)⟩,⟨(R u85 Z1112 85),(R (R Z2456 u44 44) u64 64),Z3694,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1514 32),Z2813,(R Z3950 u106 106)⟩,⟨Z528,(R u108 (R u100 Z1852 100) 108),(R u57 Z3012 57),Z4042⟩,⟨Z925,Z2142,Z3415,(R Z4137 u112 112)⟩,⟨Z1182,(R Z2588 u122 122),Z3758,Z1182⟩⟩,⟨⟨Z258,(R u32 Z1556 32),Z2862,(R Z3971 u107 107)⟩,⟨Z678,(R u37 Z1906 37),(R u121 Z3150 121),Z4060⟩,⟨Z980,Z2330,Z3519,Z4155⟩,⟨Z1256,Z2647,Z3816,Z1256⟩⟩,⟨⟨(R Z352 u69 69),Z1599,(R u57 Z2915 57),Z3991⟩,⟨(R Z776 u75 75),(R u37 Z1961 37),(R Z3234 u64 64),Z4093⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2377 u106 106) u112 112),Z3620,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u100 Z2685 100),Z3868,(R (R Z1340 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1391 u75 75) u92 92) u123 123),(R u37 (R u21 Z2716 21) 37),Z3876⟩,⟨Z402,(R u32 (R u28 Z1612 28) 32),(R u57 Z2923 57),Z4004⟩,⟨(R u32 Z787 32),(R u37 Z1972 37),Z3246,(R Z4098 u124 124)⟩,⟨(R u21 Z1086 21),Z2388,Z3645,(R u21 Z1086 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1487 85),Z2790,Z3905⟩,⟨Z478,(R u100 Z1750 100),(R u57 Z2952 57),Z4028⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z2056 100),Z3327,(R Z4125 u107 107)⟩,⟨(R u21 Z1145 21),Z2488,Z3713,(R u21 Z1145 21)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z1520,Z2829,Z3956⟩,⟨(R u108 (R u76 Z604 76) 108),(R u37 (R Z1888 u5 5) 37),(R u57 Z3106 57),(R Z4047 u124 124)⟩,⟨Z936,(R Z2193 u44 44),Z3446,Z4143⟩,⟨(R u32 Z1196 32),Z2594,Z3763,(R u32 Z1196 32)⟩⟩,⟨⟨Z290,(R u32 Z1561 32),(R Z2884 u64 64),Z3977⟩,⟨Z718,(R u37 Z1913 37),(R Z3182 u64 64),(R Z4081 u106 106)⟩,⟨Z1016,Z2341,Z3557,(R Z4162 u124 124)⟩,⟨(R u121 Z1277 121),Z2658,Z3830,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u28 Z1398 28),(R u101 (R u85 Z2742 85) 101),Z3881⟩,⟨(R u1 Z408 1),(R u37 (R u1 Z1666 1) 37),(R u57 Z2928 57),Z4010⟩,⟨(R u76 Z804 76),(R u101 Z1997 101),(R Z3262 u123 123),Z4102⟩,⟨(R u85 Z1105 85),Z2399,Z3665,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1501 32),Z2794,Z3940⟩,⟨(R u76 Z488 76),Z1782,(R u57 Z2956 57),Z4033⟩,⟨Z902,(R u121 Z2109 121),Z3337,(R Z4129 u107 107)⟩,⟨(R u85 Z1159 85),Z2541,Z3719,(R u85 Z1159 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1543,Z2841,Z3960⟩,⟨(R Z643 u5 5),(R u101 Z1892 101),(R u57 Z3118 57),Z4052⟩,⟨Z967,(R u37 Z2290 37),Z3460,Z4147⟩,⟨Z1220,Z2618,Z3782,Z1220⟩⟩,⟨⟨Z305,Z1572,Z2899,Z3981⟩,⟨Z724,(R u101 Z1937 101),(R Z3206 u122 122),(R Z4085 u112 112)⟩,⟨(R Z1040 u92 92),Z2346,Z3569,Z4167⟩,⟨(R u28 Z1302 28),(R Z2672 u36 36),Z3858,(R u28 Z1302 28)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 (R u28 Z1407 28) 32),Z2764,Z3885⟩,⟨(R u65 Z450 65),(R u101 (R u65 Z1692 65) 101),(R u121 Z2943 121),Z4016⟩,⟨(R (R Z827 u96 96) u112 112),Z2019,(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z4117 u106 106)⟩,⟨(R u85 Z1109 85),Z2428,Z3683,(R u85 Z1109 85)⟩⟩,⟨⟨Z88,(R u32 Z1511 32),Z2806,Z3945⟩,⟨(R u76 Z499 76),(R u100 Z1801 100),(R u57 Z3003 57),(R Z4039 u106 106)⟩,⟨Z922,(R Z2139 u44 44),Z3352,(R Z4133 u112 112)⟩,⟨(R u85 Z1169 85),Z2563,Z3742,(R u85 Z1169 85)⟩⟩,⟨⟨(R u76 Z184 76),(R Z1550 u96 96),Z2856,Z3965⟩,⟨Z660,(R u101 Z1898 101),(R u121 Z3138 121),Z4057⟩,⟨Z971,(R u101 Z2313 101),Z3491,(R Z4151 u124 124)⟩,⟨Z1235,(R Z2644 u123 123),Z3789,Z1235⟩⟩,⟨⟨Z343,Z1596,Z2909,Z3985⟩,⟨(R Z771 u75 75),(R u101 Z1941 101),Z3211,Z4089⟩,⟨(R u85 Z1062 85),Z2365,Z3615,(R u85 Z1062 85)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u100 Z2679 100),Z3863,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u21 Z1458 21),Z2770,Z3899⟩,⟨Z466,Z1712,(R u57 Z2948 57),Z4021⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z2034 u36 36),Z3319,(R (R Z4121 u106 106) u124 124)⟩,⟨Z1129,(R Z2457 u44 44),Z3707,Z1129⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1515 32),Z2814,(R Z3951 u107 107)⟩,⟨Z530,(R u108 (R u100 Z1853 100) 108),(R u57 Z3013 57),Z4043⟩,⟨Z927,(R Z2143 u44 44),Z3420,(R (R Z4138 u112 112) u124 124)⟩,⟨(R u32 Z1187 32),(R Z2589 u122 122),Z3759,(R u32 Z1187 32)⟩⟩,⟨⟨Z261,(R u32 Z1557 32),Z2869,(R Z3972 u112 112)⟩,⟨Z694,(R u37 Z1907 37),Z3158,Z4061⟩,⟨Z982,Z2332,Z3521,(R Z4156 u124 124)⟩,⟨(R u121 Z1265 121),Z2648,Z3820,(R u121 Z1265 121)⟩⟩,⟨⟨Z363,(R Z1600 u96 96),(R u57 Z2917 57),(R Z3996 u106 106)⟩,⟨Z777,(R u37 Z1962 37),(R Z3235 u64 64),Z4094⟩,⟨Z1076,Z2382,Z3632,Z1076⟩,⟨Z1341,Z2686,Z3871,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1392 u75 75) u92 92) u123 123),(R u37 (R u21 Z2719 21) 37),Z3878⟩,⟨Z403,(R u32 (R u28 Z1618 28) 32),(R u57 Z2924 57),Z4006⟩,⟨(R u32 Z791 32),Z1983,(R Z3258 u123 123),Z4099⟩,⟨Z1102,Z2389,Z3651,Z1102⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1488 85),Z2791,(R Z3909 u112 112)⟩,⟨Z479,(R u100 Z1754 100),(R u57 Z2953 57),Z4029⟩,⟨Z883,(R u57 Z2067 57),Z3328,(R Z4126 u107 107)⟩,⟨(R u85 Z1156 85),(R u57 Z2490 57),Z3715,(R u85 Z1156 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1532,Z2837,Z3957⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R u101 Z1889 101),(R u57 Z3111 57),Z4048⟩,⟨Z954,(R Z2194 u44 44),Z3449,Z4144⟩,⟨(R u32 Z1202 32),Z2600,Z3764,(R u32 Z1202 32)⟩⟩,⟨⟨(R Z296 u69 69),(R u32 Z1562 32),(R Z2885 u64 64),(R Z3978 u124 124)⟩,⟨Z721,(R u37 Z1915 37),(R Z3184 u64 64),(R Z4082 u106 106)⟩,⟨(R Z1036 u92 92),Z2342,Z3560,Z4163⟩,⟨(R u121 Z1280 121),Z2660,Z3833,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 (R u28 Z1399 28) 32),(R u101 (R u85 Z2745 85) 101),Z3882⟩,⟨(R u1 Z414 1),(R u37 (R u1 Z1672 1) 37),(R u57 Z2929 57),(R Z4011 u124 124)⟩,⟨Z805,(R u101 Z1998 101),(R Z3263 u123 123),(R (R Z4114 u106 106) u107 107)⟩,⟨(R u85 Z1106 85),Z2400,Z3666,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1504 32),Z2797,Z3942⟩,⟨Z491,Z1785,(R u57 Z3000 57),Z4034⟩,⟨Z904,(R (R Z2112 u106 106) u107 107),Z3339,(R (R Z4130 u107 107) u124 124)⟩,⟨(R u85 Z1166 85),Z2547,Z3721,(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1544,Z2849,Z3962⟩,⟨(R Z644 u5 5),(R u101 Z1894 101),Z3129,(R Z4054 u106 106)⟩,⟨Z968,(R u37 Z2296 37),Z3462,Z4148⟩,⟨Z1221,Z2632,Z3784,Z1221⟩⟩,⟨⟨Z331,Z1591,Z2905,Z3982⟩,⟨Z747,(R u101 Z1938 101),(R Z3207 u122 122),(R Z4086 u112 112)⟩,⟨(R Z1041 u92 92),Z2348,Z3570,(R Z1041 u92 92)⟩,⟨Z1313,Z2674,Z3859,Z1313⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u28 Z1409 28),Z2765,Z3886⟩,⟨(R Z455 u75 75),(R u101 (R u65 Z1698 65) 101),(R u121 Z2944 121),Z4017⟩,⟨Z830,Z2025,(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z4118 u106 106)⟩,⟨(R u85 Z1110 85),(R (R Z2430 u107 107) u112 112),Z3689,(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z99 1),(R u32 Z1512 32),Z2811,Z3947⟩,⟨Z502,(R Z1817 u107 107),(R u57 Z3010 57),(R Z4040 u107 107)⟩,⟨Z923,(R Z2140 u44 44),Z3399,(R Z4134 u112 112)⟩,⟨(R u85 Z1170 85),Z2565,Z3746,(R u85 Z1170 85)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1553,Z2859,Z3967⟩,⟨(R Z668 u69 69),(R u101 Z1901 101),(R u121 Z3143 121),Z4058⟩,⟨Z972,(R u101 Z2320 101),Z3501,Z4152⟩,⟨(R u57 Z1239 57),(R Z2645 u123 123),Z3794,(R u57 Z1239 57)⟩⟩,⟨⟨Z344,Z1597,Z2910,Z3986⟩,⟨(R Z773 u75 75),(R u37 Z1959 37),Z3226,Z4090⟩,⟨(R u85 Z1068 85),Z2375,Z3618,(R u85 Z1068 85)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2680,Z3864,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1467 21),Z2771,Z3900⟩,⟨Z469,Z1729,(R u57 Z2949 57),(R Z4023 u106 106)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z2043 100),Z3321,(R Z4122 u106 106)⟩,⟨(R u21 Z1133 21),(R (R Z2458 u44 44) u64 64),Z3708,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1516 32),Z2815,(R Z3952 u112 112)⟩,⟨Z531,(R u108 (R u100 Z1858 100) 108),(R u57 Z3015 57),Z4044⟩,⟨Z929,Z2188,Z3424,(R Z4139 u112 112)⟩,⟨(R u32 Z1190 32),(R Z2591 u122 122),Z3760,(R u32 Z1190 32)⟩⟩,⟨⟨Z284,(R u32 Z1558 32),Z2875,Z3973⟩,⟨Z697,(R u37 Z1908 37),(R Z3179 u64 64),(R Z4062 u124 124)⟩,⟨Z985,Z2333,Z3524,(R Z4157 u124 124)⟩,⟨(R u121 Z1268 121),Z2649,Z3823,(R u121 Z1268 121)⟩⟩,⟨⟨Z378,(R Z1603 u96 96),(R u57 Z2919 57),(R Z3998 u107 107)⟩,⟨(R u32 Z780 32),(R u37 Z1969 37),(R Z3236 u64 64),Z4095⟩,⟨(R u21 Z1081 21),Z2383,Z3635,(R u21 Z1081 21)⟩,⟨(R u28 Z1349 28),(R u100 Z2689 100),Z3873,(R u28 Z1349 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1393 u75 75) u123 123),(R u37 (R u21 Z2720 21) 37),Z3879⟩,⟨Z404,(R (R u32 Z1630 32) u64 64),(R u57 Z2925 57),Z4007⟩,⟨(R u32 Z793 32),(R u101 Z1987 101),(R Z3259 u123 123),Z4100⟩,⟨(R u85 Z1103 85),Z2392,Z3661,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1496,Z2792,Z3913⟩,⟨(R Z480 u12 12),(R Z1763 u106 106),(R u57 Z2954 57),(R Z4031 u124 124)⟩,⟨Z898,(R u57 Z2076 57),Z3331,(R Z4127 u107 107)⟩,⟨(R u85 Z1157 85),(R u121 Z2516 121),Z3716,(R u85 Z1157 85)⟩⟩,⟨⟨(R u76 Z175 76),Z1533,Z2839,(R Z3958 u124 124)⟩,⟨Z618,(R u101 Z1890 101),(R u57 Z3112 57),Z4049⟩,⟨Z956,(R Z2195 u44 44),Z3454,(R Z4145 u124 124)⟩,⟨Z1214,Z2615,Z3776,Z1214⟩⟩,⟨⟨(R Z298 u69 69),(R u32 Z1563 32),Z2887,Z3979⟩,⟨Z722,(R u101 Z1933 101),Z3199,(R Z4083 u107 107)⟩,⟨(R Z1037 u92 92),Z2343,Z3564,(R Z4165 u124 124)⟩,⟨Z1288,Z2662,Z3835,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 (R u28 Z1401 28) 32),(R u101 (R u85 Z2746 85) 101),Z3883⟩,⟨(R u1 Z420 1),(R u37 (R u1 Z1677 1) 37),(R u121 Z2939 121),(R Z4012 u124 124)⟩,⟨(R u76 Z808 76),(R u101 Z2000 101),Z3292,(R (R Z4115 u106 106) u112 112)⟩,⟨(R u85 Z1107 85),Z2401,Z3668,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1507,Z2802,Z3943⟩,⟨(R u76 Z496 76),(R Z1788 u36 36),(R u57 Z3001 57),Z4036⟩,⟨Z920,Z2135,Z3341,(R Z4131 u107 107)⟩,⟨(R u85 Z1167 85),Z2553,Z3722,(R u85 Z1167 85)⟩⟩,⟨⟨(R u76 Z181 76),Z1545,Z2850,Z3963⟩,⟨Z647,(R u101 Z1895 101),(R u121 Z3132 121),(R Z4055 u107 107)⟩,⟨Z969,(R u101 Z2304 101),Z3463,Z4149⟩,⟨Z1227,(R Z2641 u123 123),Z3786,Z1227⟩⟩,⟨⟨Z334,Z1592,Z2907,Z3983⟩,⟨Z748,(R u101 Z1939 101),(R Z3209 u122 122),Z4087⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2353,Z3613,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1331,(R u100 Z2676 100),Z3861,Z1331⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 (R u28 Z1412 28) 32),Z2766,Z3896⟩,⟨Z459,(R u101 (R u65 Z1703 65) 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4018⟩,⟨(R u21 (R u1 Z836 1) 21),Z2026,Z3317,(R Z4119 u106 106)⟩,⟨(R u85 Z1111 85),Z2437,Z3690,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1513 32),Z2812,Z3948⟩,⟨Z525,(R u108 (R u100 Z1849 100) 108),(R u57 Z3011 57),(R Z4041 u112 112)⟩,⟨Z924,(R Z2141 u44 44),Z3412,(R Z4136 u112 112)⟩,⟨(R u85 Z1171 85),Z2586,Z3756,(R u85 Z1171 85)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u32 Z1554 32),Z2860,Z3968⟩,⟨(R Z669 u69 69),(R u101 (R Z1904 u69 69) 101),(R u121 Z3144 121),Z4059⟩,⟨Z979,Z2329,Z3506,Z4153⟩,⟨(R u57 Z1248 57),(R Z2646 u123 123),Z3810,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z349 u69 69),Z1598,Z2911,Z3990⟩,⟨(R Z775 u75 75),(R u37 Z1960 37),(R Z3232 u64 64),Z4092⟩,⟨(R u85 Z1073 85),(R (R Z2376 u106 106) u112 112),Z3619,(R u85 Z1073 85)⟩,⟨(R Z1339 u122 122),(R u100 Z2683 100),Z3866,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1475 85),Z2774,Z3901⟩,⟨Z476,Z1732,(R u57 Z2950 57),(R Z4024 u107 107)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z2049 100),Z3322,(R Z4123 u106 106)⟩,⟨(R u21 Z1142 21),(R (R Z2460 u44 44) u64 64),Z3710,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1518,Z2823,Z3953⟩,⟨Z532,(R u108 (R u100 Z1861 100) 108),(R (R Z3073 u44 44) u64 64),Z4045⟩,⟨Z932,(R Z2191 u44 44),Z3425,(R Z4140 u112 112)⟩,⟨(R u32 Z1191 32),(R Z2592 u122 122),Z3761,(R u32 Z1191 32)⟩⟩,⟨⟨Z287,(R u32 Z1559 32),(R Z2880 u64 64),Z3974⟩,⟨Z700,(R u37 Z1910 37),(R Z3180 u64 64),Z4063⟩,⟨Z988,Z2335,Z3525,Z4159⟩,⟨(R u121 Z1271 121),Z2652,Z3824,(R u121 Z1271 121)⟩⟩,⟨⟨Z400,(R u32 (R u28 Z1607 28) 32),(R u57 Z2921 57),(R Z4000 u112 112)⟩,⟨Z781,(R u37 Z1970 37),Z3237,Z4096⟩,⟨(R u21 Z1083 21),Z2385,Z3641,(R u21 Z1083 21)⟩,⟨(R (R Z1389 u92 92) u123 123),(R u100 Z2692 100),Z3874,(R (R Z1389 u92 92) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
