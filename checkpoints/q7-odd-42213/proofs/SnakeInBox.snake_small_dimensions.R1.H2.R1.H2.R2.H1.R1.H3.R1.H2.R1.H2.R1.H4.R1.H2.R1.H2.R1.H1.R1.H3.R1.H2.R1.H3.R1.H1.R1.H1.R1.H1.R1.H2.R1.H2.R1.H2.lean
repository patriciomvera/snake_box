import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1458329 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1491102) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 132505178546321) (lf 8389566549)) (node (node (lf 86321394720901) (lf 131953475846196) (lf 86321394720901) (lf 86321394720901)) (lf 105015642841239) (lf 14564384969) (lf 17249067249)) (node (node (lf 963870385950048390) (lf 139653278580836) (lf 963870385950048390) (lf 963870385950048390)) (lf 1614019) (lf 141302345490649) (lf 3506485)) (node (lf 125906229436549) (lf 647245) (lf 139104127590605) (lf 3342703))) (node (node (node (lf 9463472261) (lf 1491107) (lf 9463472261) (lf 9463472261)) (lf 62125695672361) (lf 1744981) (lf 8389615675)) (node (node (lf 927837191354310790) (lf 13423370312) (lf 927837191354310790) (lf 927837191354310790)) (lf 12685107355) (lf 16846151899) (lf 3350935)) (node (lf 121506572230797) (lf 125908377215173) (lf 59930430971973) (lf 3375433)) (node (lf 6715398561535624495238) (lf 7315497029) (lf 140203907735759) (lf 3391869))) (node (node (node (lf 4765048839) (lf 1335403) (lf 4765048839) (lf 4765048839)) (lf 11289668610479358230546) (lf 990909030104334484) (lf 139105067180253)) (node (node (lf 14161240211) (lf 117661166649416) (lf 14161240211) (lf 14161240211)) (lf 139100906021021) (lf 123709890928797) (lf 3375385)) (node (lf 855771350710796430) (lf 12027664488512300269574) (lf 15973761190) (lf 3342673)) (node (lf 828759099802173576) (lf 5302181903) (lf 132507192107217) (lf 11275468840))) (node (node (node (lf 2751537157) (lf 125355600674856) (lf 2751537157) (lf 2751537157)) (lf 101716973740181) (lf 122609976533143) (lf 14093884496544365527102)) (node (node (lf 117110136283269) (lf 125358687682646) (lf 117110136283269) (lf 117110136283269)) (lf 140200551866527) (lf 140202833862875) (lf 3457321)) (node (lf 29140078370853) (lf 99135164195684672269221896) (lf 2056427) (lf 3342685)) (node (lf 12685025453) (lf 62127843418185) (lf 974899) (lf 1491100)))) (node (node (node (node (lf 1597573) (lf 14362591318) (lf 1597573) (lf 1597573)) (lf 12819226791) (lf 5839167571) (lf 7852433461)) (node (node (lf 112711552868493) (lf 1597622) (lf 112711552868493) (lf 112711552868493)) (lf 855785096552530070) (lf 15101272265) (lf 17249050849)) (node (node (lf 172041) (lf 16913358972) (lf 172041) (lf 172041)) (lf 1613893) (lf 141302345474257) (lf 3375425)) (node (lf 1368103) (lf 1695949) (lf 9298240007368016167084) (lf 3457393))) (node (node (node (lf 11074117765) (lf 13422362659) (lf 11074117765) (lf 11074117765)) (lf 132503030849705) (lf 102762974708232082422267924) (lf 16980598971)) (node (node (lf 7674638247921714299016) (lf 1835075) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550824091) (lf 1810525) (lf 3514795)) (node (lf 846763051944411276) (lf 117111747289221) (lf 107598678076773038304280612) (lf 3490121)) (node (lf 10920940892388331929636) (lf 15906513101) (lf 16040714415) (lf 3506557))) (node (node (node (lf 13355786375) (lf 16912449571) (lf 13355786375) (lf 13355786375)) (lf 12550856883) (lf 52232641372183) (lf 139104127525053)) (node (node (lf 5704425491) (lf 131954818023496) (lf 5704425491) (lf 5704425491)) (lf 139100905906333) (lf 121510330736797) (lf 3490073)) (node (lf 999903581552427150) (lf 118210990497927) (lf 62129454227529) (lf 3473749)) (node (lf 10994736881380318609442) (lf 14027448519) (lf 1153054011731837136) (lf 13422952520))) (node (node (node (lf 92918464454791) (lf 138549740404776) (lf 92918464454791) (lf 92918464454791)) (lf 846777897163571364) (lf 999917878962077846) (lf 141304358985919)) (node (node (lf 1237015) (lf 138552827412566) (lf 1237015) (lf 1237015)) (lf 140200551768223) (lf 123710025162911) (lf 3260715)) (node (lf 55528088969221) (lf 114912455614661) (lf 62129722662957) (lf 3228003)) (node (lf 11611185293) (lf 132505178595529) (lf 811091) (lf 14228357204)))) (node (node (node (node (lf 1335443) (lf 16107421808) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 5839151123) (lf 2097336)) (node (node (lf 148439304364038) (lf 1835190) (lf 148439304364038) (lf 148439304364038)) (lf 101717107974313) (lf 6241869907) (lf 3162371)) (node (node (lf 87421711769747) (lf 139654083887216) (lf 87421711769747) (lf 87421711769747)) (lf 46734143692805) (lf 1153045214564909264) (lf 3522881)) (node (lf 96218610196615) (lf 1794255) (lf 1957999) (lf 3359091))) (node (node (node (lf 13221798021) (lf 14362001443) (lf 13221798021) (lf 13221798021)) (lf 132503030833297) (lf 121510330785989) (lf 9372081034554964132026)) (node (node (lf 1204243) (lf 1597547) (lf 1204243) (lf 1204243)) (lf 4094124085) (lf 1567320846287716428) (lf 3211529)) (node (lf 8117414155484147122316) (lf 8412634141899923931268) (lf 129757741859012) (lf 3244363)) (node (lf 97318121824421) (lf 15906611405) (lf 62129856946257) (lf 3408255))) (node (node (node (lf 11208417415) (lf 98967321215016) (lf 11208417415) (lf 11208417415)) (lf 1482805) (lf 103367511405016791359471638) (lf 1139548160517701820)) (node (node (lf 46732801122309) (lf 15034122324) (lf 46732801122309) (lf 46732801122309)) (lf 1135011022429847708) (lf 8265136760400524181660) (lf 3293467)) (node (lf 319523) (lf 13893165191) (lf 1621357445551783976) (lf 3408215)) (node (lf 1433763) (lf 16040714439) (lf 1153054011597390000) (lf 16107307120))) (node (node (node (lf 110510650499205) (lf 13087703092) (lf 110510650499205) (lf 110510650499205)) (lf 846777897163456660) (lf 5973401685) (lf 140204578824383)) (node (node (lf 118208171532435) (lf 1925344) (lf 118208171532435) (lf 118208171532435)) (lf 516157) (lf 140202699612319) (lf 3522861)) (node (lf 95119098552453) (lf 119310502125705) (lf 68726792429613) (lf 3424613)) (node (lf 1433647) (lf 132505178595473) (lf 2056419) (lf 1278059)))) (node (node (node (node (lf 4630585349) (lf 11275624488) (lf 4630585349) (lf 4630585349)) (lf 3288719401) (lf 14698602707) (lf 17181638840)) (node (node (lf 96217938911367) (lf 16107618416) (lf 96217938911367) (lf 96217938911367)) (lf 101717040857256) (lf 14967087323) (lf 3252619)) (node (lf 120407060603027) (lf 97926681079912863791333380) (lf 1876195) (lf 3211591)) (node (lf 11342766215) (lf 1679437) (lf 13503521126143666798638) (lf 3449251))) (node (node (node (lf 2617319431) (lf 15301640227) (lf 2617319431) (lf 2617319431)) (lf 1080961229026328720) (lf 119311307415701) (lf 14020088513050675216444)) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (lf 8389107765) (lf 121510733455517) (lf 3260687)) (node (lf 122608365592731) (lf 47834058006599) (lf 129757741613220) (lf 3359055)) (node (lf 6789194545579406164104) (lf 6376005711) (lf 111225344864161882050265136) (lf 1278096))) (node (node (node (lf 1122313) (lf 109962437656616) (lf 1122313) (lf 1122313)) (lf 11363716799950764785700) (lf 122610110881991) (lf 69826438225983)) (node (node (lf 117110136283283) (lf 131955623329876) (lf 117110136283283) (lf 117110136283283)) (lf 8523341871) (lf 69825364451415) (lf 3309863)) (node (lf 1368227) (lf 44535120453701) (lf 1007723) (lf 3539287)) (node (lf 1053944579064430754) (lf 16040714383) (lf 958515) (lf 1277987))) (node (node (node (lf 900799099506311300) (lf 15033860148) (lf 900799099506311300) (lf 900799099506311300)) (lf 105015777091751) (lf 119311441764553) (lf 1153061708313116862)) (node (node (lf 118209782210711) (lf 15301697636) (lf 118209782210711) (lf 118209782210711)) (lf 565315) (lf 9371954918371161194702) (lf 3375413)) (node (lf 125905424130181) (lf 936859236700815496) (lf 132507057823917) (lf 3211625)) (node (lf 4228243495) (lf 123709085556881) (lf 1859763) (lf 1294371))))) (node (node (node (node (node (lf 1106053) (lf 1597598) (lf 1106053) (lf 1106053)) (lf 12819243183) (lf 132506252353681) (lf 8389566517)) (node (node (lf 112709673787525) (lf 138550545711156) (lf 112709673787525) (lf 112709673787525)) (lf 100617327796375) (lf 123709622493385) (lf 17249067233)) (node (node (lf 963870386419851398) (lf 16107044971) (lf 963870386419851398) (lf 963870386419851398)) (lf 1630403) (lf 141302345490641) (lf 3522869)) (node (lf 6641602578041397330052) (lf 745549) (lf 139104127590573) (lf 3375473))) (node (node (node (lf 10000343173) (lf 548899) (lf 10000343173) (lf 10000343173)) (lf 7583703085) (lf 102762974726248130400632900) (lf 8523833435)) (node (node (lf 97316510998665) (lf 14227767363) (lf 97316510998665) (lf 97316510998665)) (lf 16845873339) (lf 14967070875) (lf 3416479)) (node (lf 103914386137229) (lf 117111478853765) (lf 59930430971941) (lf 3408201)) (node (lf 1384489) (lf 7315628109) (lf 140203907735727) (lf 3416479))) (node (node (node (lf 9597689991) (lf 1925283) (lf 9597689991) (lf 9597689991)) (lf 12282405043) (lf 990910679573102740) (lf 139105067180221)) (node (node (lf 7748434236364146507923) (lf 15034024008) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996946589) (lf 139103322218701) (lf 3408153)) (node (lf 999886538786652302) (lf 118211393167559) (lf 15168225446) (lf 3375445)) (node (lf 828759099802157192) (lf 7449862223) (lf 141303419363537) (lf 12080775220))) (node (node (node (lf 4899020805) (lf 11275165736) (lf 4899020805) (lf 4899020805)) (lf 103916265447589) (lf 999917878962176198) (lf 14093884494345342271550)) (node (node (lf 810733704834072708) (lf 14362173526) (lf 810733704834072708) (lf 810733704834072708)) (lf 105015642808479) (lf 123710025195679) (lf 3506473)) (node (lf 55528357437477) (lf 99135754527523827993837576) (lf 1941613) (lf 3211615)) (node (lf 11879686285) (lf 1513254010252525640) (lf 1007715) (lf 1278019)))) (node (node (node (node (lf 1204359) (lf 1835166) (lf 1204359) (lf 1204359)) (lf 11745419407) (lf 6107603027) (lf 8523800663)) (node (node (lf 95118293049477) (lf 13423263816) (lf 95118293049477) (lf 95118293049477)) (lf 828762948696850582) (lf 1008925627905638600) (lf 141304224686305)) (node (node (lf 729097) (lf 17046683755) (lf 729097) (lf 729097)) (lf 46734412161093) (lf 1013431976714764496) (lf 3408193)) (node (lf 1324080283297005574) (lf 1679555) (lf 8855504637150434525356) (lf 3482023))) (node (node (node (lf 13221601413) (lf 13423108168) (lf 13221601413) (lf 13221601413)) (lf 132503030849681) (lf 102762974726246480931749908) (lf 17114816731)) (node (node (lf 936845489248256140) (lf 1835203) (lf 936845489248256140) (lf 936845489248256140)) (lf 16845856923) (lf 68725718605909) (lf 3522821)) (node (lf 990878240020267148) (lf 125907840311429) (lf 107598678058756990325784612) (lf 3539273)) (node (lf 10920940888539839889416) (lf 14832738501) (lf 9372026984762365821102) (lf 3539325))) (node (node (node (lf 10134610055) (lf 16912769148) (lf 10134610055) (lf 10134610055)) (lf 12282388627) (lf 103367511432038939215151174) (lf 1153060609606910172)) (node (node (lf 3556941829) (lf 138551887888456) (lf 3556941829) (lf 3556941829)) (lf 851282596235411612) (lf 139103053717661) (lf 3522841)) (node (lf 8191210140077751713934) (lf 13490512007) (lf 62129454227497) (lf 3490133)) (node (lf 1433773) (lf 14966989007) (lf 1153054011731837104) (lf 14228258900))) (node (node (node (lf 110510650499207) (lf 139649252048936) (lf 110510650499207) (lf 110510650499207)) (lf 846777897163571348) (lf 999917328870719638) (lf 141304358887647)) (node (node (lf 5838659603) (lf 139652339056726) (lf 5838659603) (lf 5838659603)) (lf 1144019321196298414) (lf 123710025097375) (lf 3309867)) (node (lf 55528894341157) (lf 119310502125765) (lf 68727060930637) (lf 3309923)) (node (lf 15906218149) (lf 114912858284177) (lf 811059) (lf 14362574934)))) (node (node (node (node (lf 1597587) (lf 16912728188) (lf 1597587) (lf 1597587)) (lf 16040452239) (lf 14430150867) (lf 17181638840)) (node (node (lf 87420906365063) (lf 15302312036) (lf 87420906365063) (lf 87420906365063)) (lf 12416639157) (lf 6241869851) (lf 3187075)) (node (node (lf 102815008792731) (lf 139654889193596) (lf 102815008792731) (lf 102815008792731)) (lf 55530236715013) (lf 1153045214430691536) (lf 3547567)) (node (lf 11745435815) (lf 1925327) (lf 69826572574799) (lf 3391859))) (node (node (node (lf 7231862348606289805445) (lf 14362632278) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132503030800529) (lf 117112149942421) (lf 2072701)) (node (node (lf 82814444134824463330082835) (lf 16107044931) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8389107771) (lf 123709890978005) (lf 3326217)) (node (lf 990895282651824268) (lf 8412670170696942895236) (lf 129757741858980) (lf 3260747)) (node (lf 101716168335525) (lf 15906480269) (lf 62129856946225) (lf 3441023))) (node (node (node (lf 13355901063) (lf 12215189544) (lf 13355901063) (lf 13355901063)) (lf 33538661834789) (lf 103367511432038939215052822) (lf 1153060608667254972)) (node (node (lf 10182981059645083369476) (lf 125358553464916) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1135011022027194524) (lf 9298167940976811278492) (lf 3326235)) (node (lf 417827) (lf 14430036103) (lf 893035) (lf 3424599)) (node (lf 1532079) (lf 13893165199) (lf 974965) (lf 16912613500))) (node (node (node (lf 110512261111941) (lf 109963242962996) (lf 110512261111941) (lf 110512261111941)) (lf 105015777091763) (lf 5973401673) (lf 1153061709118554334)) (node (node (lf 118209782145171) (lf 16107962480) (lf 118209782145171) (lf 118209782145171)) (lf 516145) (lf 122609976598687) (lf 3408175)) (node (lf 125905692598437) (lf 119311039013061) (lf 110016382146554406048989228) (lf 3457381)) (node (lf 3288719399) (lf 123709085556937) (lf 2056403) (lf 16107405424)))) (node (node (node (node (lf 4630683653) (lf 12080021539) (lf 4630683653) (lf 4630683653)) (lf 62125695688745) (lf 14430134419) (lf 2056315)) (node (node (lf 113810124955783) (lf 16912924796) (lf 113810124955783) (lf 113810124955783)) (lf 1531963) (lf 14832853203) (lf 3285391)) (node (lf 102815008776339) (lf 117111747322053) (lf 1876069) (lf 3227975)) (node (lf 12282355879) (lf 5436448837) (lf 17114734831) (lf 3187075))) (node (node (node (lf 4764803079) (lf 15302156388) (lf 4764803079) (lf 4764803079)) (lf 1466419) (lf 990910679573217476) (lf 114852565098911132447113276)) (node (node (lf 10403111059) (lf 17046683715) (lf 10403111059) (lf 10403111059)) (lf 8389107757) (lf 139103053766813) (lf 3391763)) (node (lf 122606218043535) (lf 47833655336967) (lf 15235342503) (lf 3178833)) (node (lf 828759099802173604) (lf 7449747535) (lf 13577312605488242360368) (lf 1294480))) (node (node (node (lf 2751537159) (lf 116559507521576) (lf 2751537159) (lf 2751537159)) (lf 11363716799950764785684) (lf 119311441649815) (lf 14093884496544902529118)) (node (node (lf 99516339626117) (lf 138552693194836) (lf 99516339626117) (lf 99516339626117)) (lf 1432213954964701230) (lf 69825364418639) (lf 3375401)) (node (lf 1466531) (lf 40136939708425) (lf 1941739) (lf 3178845)) (node (lf 1417261) (lf 8781650092566125265038) (lf 1007735) (lf 1335452))) (node (node (node (lf 900812293645844612) (lf 125356405981236) (lf 900812293645844612) (lf 900812293645844612)) (lf 105015777091735) (lf 14564384981) (lf 1148555359906676926)) (node (node (lf 118209782145159) (lf 15772450916) (lf 118209782145159) (lf 118209782145159)) (lf 581699) (lf 123710025212121) (lf 3391797)) (node (lf 99517413499013) (lf 972888033719779464) (lf 139104396091597) (lf 3178861)) (node (lf 7449468967) (lf 132505178579089) (lf 1728691) (lf 1335454))))) (node (node (node (node (node (lf 1204357) (lf 13423067208) (lf 1204357) (lf 1204357)) (lf 11879702671) (lf 8855446076609906966728) (lf 7852564565)) (node (node (lf 95118293082253) (lf 139650057355316) (lf 95118293082253) (lf 95118293082253)) (lf 105015642742935) (lf 15101272277) (lf 141304358904033)) (node (node (lf 188437) (lf 16108052592) (lf 188437) (lf 188437)) (lf 1728707) (lf 123709890961617) (lf 3277119)) (node (lf 8412490009117514285188) (lf 745551) (lf 130307497500845) (lf 3408241))) (node (node (node (lf 11074084997) (lf 1597475) (lf 11074084997) (lf 11074084997)) (lf 7583703081) (lf 102762089264516544363790356) (lf 17114833147)) (node (node (lf 792713258540826760) (lf 14228676692) (lf 792713258540826760) (lf 792713258540826760)) (lf 12819325083) (lf 14698569883) (lf 3449251)) (node (lf 121508719730837) (lf 125907571875973) (lf 59930162274341) (lf 3424585)) (node (lf 22542605918217) (lf 14027432133) (lf 17114718415) (lf 3441021))) (node (node (node (lf 10134560903) (lf 16107044899) (lf 10134560903) (lf 10134560903)) (lf 12550840499) (lf 1761367) (lf 141304224653533)) (node (node (lf 1220629) (lf 125357748158536) (lf 1220629) (lf 1220629)) (lf 139100905971885) (lf 123709890863261) (lf 3424537)) (node (lf 999903581552459926) (lf 13893181639) (lf 15973531814) (lf 3391829)) (node (lf 368675) (lf 7449731087) (lf 141303419363505) (lf 1491088))) (node (node (node (lf 4899282953) (lf 15771959336) (lf 4899282953) (lf 4899282953)) (lf 101716973625493) (lf 999917878962176150) (lf 141304358985967)) (node (node (lf 954848892909928580) (lf 15772336214) (lf 954848892909928580) (lf 954848892909928580)) (lf 140200551833775) (lf 123710025162959) (lf 3522857)) (node (lf 29139809902597) (lf 99135754527527676485877768) (lf 68727060930661) (lf 3318163)) (node (lf 15906250925) (lf 1513271052884099148) (lf 1007699) (lf 1597596)))) (node (node (node (node (lf 1335431) (lf 15302115428) (lf 1335431) (lf 1335431)) (lf 16040452263) (lf 5704933395) (lf 17248755897)) (node (node (lf 112711552966797) (lf 14228570196) (lf 112711552966797) (lf 112711552966797)) (lf 855785096552431766) (lf 1794139) (lf 17248952545)) (node (node (lf 1261056275651919880) (lf 17047576702) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 55530505183301) (lf 1153045214564942040) (lf 3440961)) (node (lf 1324083581831888902) (lf 1794253) (lf 9298240007368015970476) (lf 3506545))) (node (node (node (lf 11074183301) (lf 14227767331) (lf 11074183301) (lf 11074183301)) (lf 97318390276241) (lf 102762974726248130400518164) (lf 17114816699)) (node (node (lf 936845489248256136) (lf 15301640259) (lf 936845489248256136) (lf 936845489248256136)) (lf 9224227824150620029082) (lf 68725718556749) (lf 3547567)) (node (lf 990895282651873428) (lf 125908377182341) (lf 107598678076773038304034852) (lf 3162443)) (node (lf 10920940892388331929608) (lf 15906480325) (lf 1974385) (lf 3359103))) (node (node (node (lf 11208351879) (lf 17046683683) (lf 11208351879) (lf 11208351879)) (lf 12550824083) (lf 103366625961301253300994070) (lf 1153060609606910140)) (node (node (lf 5704425477) (lf 139651399532616) (lf 5704425477) (lf 5704425477)) (lf 1135011022429913260) (lf 139103053652125) (lf 3195163)) (node (lf 1335331) (lf 14430101703) (lf 57731139051561) (lf 3539285)) (node (lf 1532077) (lf 16040730831) (lf 1085498367919390896) (lf 1835152))) (node (node (node (lf 110512261111943) (lf 12215287860) (lf 110512261111943) (lf 110512261111943)) (lf 828761849185206420) (lf 1777753) (lf 141304358887615)) (node (node (lf 5838659591) (lf 15302656100) (lf 5838659591) (lf 5838659591)) (lf 1144019321196232862) (lf 140202833862815) (lf 3326251)) (node (lf 55528894275589) (lf 110514274869385) (lf 68727060930605) (lf 3375461)) (node (lf 15906349229) (lf 132506252353743) (lf 679987) (lf 1835164)))) (node (node (node (node (lf 873787397950718084) (lf 17046945918) (lf 873787397950718084) (lf 873787397950718084)) (lf 8781505959783715618958) (lf 14698586323) (lf 1769656)) (node (node (lf 96217938927759) (lf 1491051) (lf 96217938927759) (lf 96217938927759)) (lf 12416639145) (lf 6376087635) (lf 3195139)) (node (lf 120407194837147) (lf 55531042086981) (lf 1859683) (lf 3178821)) (node (lf 100616656707719) (lf 1794243) (lf 69826572574767) (lf 3424627))) (node (node (node (lf 1105927) (lf 1835043) (lf 1105927) (lf 1105927)) (lf 797232803100295312) (lf 121510599237829) (lf 14020088513050675347548)) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (lf 68723570860085) (lf 139103322218715) (lf 3178765)) (node (lf 105014032031895) (lf 8412670172895966150788) (lf 125909249589412) (lf 3293515)) (node (lf 101716705222823) (lf 8707854109071898083468) (lf 13577312605488510992464) (lf 3506559))) (node (node (node (lf 13356032135) (lf 11274838056) (lf 13356032135) (lf 13356032135)) (lf 29140480991253) (lf 122610110882003) (lf 2089087)) (node (node (lf 99516339626131) (lf 14227955796) (lf 99516339626131) (lf 99516339626131)) (lf 1564735) (lf 9298154428528259072156) (lf 3211559)) (node (lf 811043) (lf 7896134315035445444742) (lf 909419) (lf 3473751)) (node (lf 1925295) (lf 16040845519) (lf 1007733) (lf 17046831230))) (node (node (node (lf 110512261177481) (lf 116560312827956) (lf 110512261177481) (lf 110512261177481)) (lf 101717107957927) (lf 5973385289) (lf 1153061709118554302)) (node (node (lf 100615985488007) (lf 16913268860) (lf 100615985488007) (lf 100615985488007)) (lf 499761) (lf 140202699579551) (lf 3522863)) (node (lf 99517145063557) (lf 119310502109321) (lf 139104396091621) (lf 3506533)) (node (lf 4228259887) (lf 114912724066449) (lf 2056371) (lf 16912711804)))) (node (node (node (node (lf 4630814725) (lf 12080930868) (lf 4630814725) (lf 4630814725)) (lf 7583703087) (lf 14698569875) (lf 8523849851)) (node (node (lf 113811198828687) (lf 17047142526) (lf 113811198828687) (lf 113811198828687)) (lf 4094124083) (lf 16846135515) (lf 3293443)) (node (lf 120409073901723) (lf 125907840344261) (lf 59930162520101) (lf 3293511)) (node (lf 11745419399) (lf 6241787981) (lf 16175194319) (lf 3219847))) (node (node (node (lf 2617434119) (lf 876579) (lf 2617434119) (lf 2617434119)) (lf 3959857203) (lf 990910679573217428) (lf 141304224768237)) (node (node (lf 12013723795) (lf 17047249022) (lf 12013723795) (lf 12013723795)) (lf 103916399665309) (lf 123709890928845) (lf 3522835)) (node (lf 122608365592727) (lf 47834057990151) (lf 16040648871) (lf 3211601)) (node (lf 792726454291169416) (lf 6375989319) (lf 13577312604388730732592) (lf 1179683))) (node (node (node (lf 4899020807) (lf 117659019165736) (lf 4899020807) (lf 4899020807)) (lf 11363716796102272647188) (lf 122609976631495) (lf 14093884496544902529086)) (node (node (lf 117108525670533) (lf 139652204838996) (lf 117108525670533) (lf 117108525670533)) (lf 105015911309471) (lf 1576329145188302926) (lf 3408169)) (node (lf 1859747) (lf 44535120453641) (lf 1958123) (lf 3277149)) (node (lf 90673421238059478307602444) (lf 1712209) (lf 974947) (lf 11275567144))) (node (node (node (lf 147339658502148) (lf 12080472116) (lf 147339658502148) (lf 147339658502148)) (lf 101717107859607) (lf 123709622509769) (lf 17249067261)) (node (node (lf 963857191810515078) (lf 131956697071716) (lf 963857191810515078) (lf 963857191810515078)) (lf 680003) (lf 141302345490653) (lf 3424565)) (node (lf 125906229502117) (lf 972891882211819656) (lf 139104396091565) (lf 3309933)) (node (lf 7449600047) (lf 132506252353737) (lf 137454121795762) (lf 11275583528))))) (node (node (node (node (node (lf 1335429) (lf 14228373588) (lf 1335429) (lf 1335429)) (lf 16040468655) (lf 1728595) (lf 7852564533)) (node (node (lf 112710479126669) (lf 1491011) (lf 112710479126669) (lf 112710479126669)) (lf 855785096552530086) (lf 14564368585) (lf 17249050865)) (node (node (lf 188425) (lf 16912449643) (lf 188425) (lf 188425)) (lf 1859779) (lf 141302345474265) (lf 3350935)) (node (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 139104127393965) (lf 3441009))) (node (node (node (lf 13221568645) (lf 1597603) (lf 13221568645) (lf 13221568645)) (lf 97318524493969) (lf 102762974726248130400632852) (lf 16980599003)) (node (node (lf 936828446616682632) (lf 14362894422) (lf 936828446616682632) (lf 936828446616682632)) (lf 16845889723) (lf 9224371956933029675162) (lf 3482023)) (node (lf 121508719730829) (lf 125908377247941) (lf 107598678076773038304280644) (lf 3457353)) (node (lf 10920688686960707141640) (lf 14832771277) (lf 17114718383) (lf 3473789))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (lf 12148170899) (lf 52232775721043) (lf 141304224653501)) (node (node (lf 3556941843) (lf 13422649416) (lf 3556941843) (lf 3556941843)) (lf 139100905971869) (lf 139103322218653) (lf 3473689)) (node (lf 999903581552459918) (lf 14430052551) (lf 130857051930790) (lf 3424597)) (node (lf 876603) (lf 100949364644900102929432590) (lf 141303419347121) (lf 1597584))) (node (node (node (lf 9740205152082650513412) (lf 131952670539816) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 103915996881045) (lf 972895731106496662) (lf 141304358985951)) (node (node (lf 954862087049461892) (lf 131955757547606) (lf 954862087049461892) (lf 954862087049461892)) (lf 140200551833759) (lf 140202833862871) (lf 3244331)) (node (lf 55528894308389) (lf 99135754527527676485861384) (lf 62129722662989) (lf 3514795)) (node (lf 12684992677) (lf 123709085573321) (lf 1007667) (lf 13423050824)))) (node (node (node (node (lf 1597575) (lf 1294443) (lf 1597575) (lf 1597575)) (lf 12819226767) (lf 6107619411) (lf 2097368)) (node (node (lf 918828892453707908) (lf 14362787926) (lf 918828892453707908) (lf 918828892453707908)) (lf 855784546461073558) (lf 6376104027) (lf 1157564759124345056)) (node (node (lf 155037179789339) (lf 138554572243056) (lf 155037179789339) (lf 155037179789339)) (lf 55531042054213) (lf 1153045214564942032) (lf 3473729)) (node (lf 100617059377319) (lf 1695939) (lf 9298226494919463764140) (lf 3539313))) (node (node (node (lf 13221666949) (lf 14228414548) (lf 13221666949) (lf 13221666949)) (lf 132503030833321) (lf 119311307530437) (lf 16846119099)) (node (node (lf 936845489248239752) (lf 15302418532) (lf 936845489248239752) (lf 936845489248239752)) (lf 1548349) (lf 1567303803656110156) (lf 3383707)) (node (lf 990895282651873420) (lf 7822338331541218279556) (lf 130307497435301) (lf 3195211)) (node (lf 10920940892388331913224) (lf 13758931085) (lf 62129856946281) (lf 3383707))) (node (node (node (lf 13355835527) (lf 17046986878) (lf 13355835527) (lf 13355835527)) (lf 6863008549520194945170) (lf 103367511432038939215151126) (lf 1153060609606779068)) (node (node (lf 5704687637) (lf 117661971955796) (lf 5704687637) (lf 5704687637)) (lf 1135011022429913244) (lf 9298167940976811344076) (lf 3277083)) (node (lf 303139) (lf 118211393151111) (lf 62129453998121) (lf 3359063)) (node (lf 1925293) (lf 14966972615) (lf 1153054011731607728) (lf 15302000740))) (node (node (node (lf 92918464454789) (lf 12080144436) (lf 92918464454789) (lf 92918464454789)) (lf 846776247694688404) (lf 48934106603593) (lf 140204578824415)) (node (node (lf 100615985488019) (lf 1835115) (lf 100615985488019) (lf 100615985488019)) (lf 4228358193) (lf 122610245099679) (lf 3457325)) (node (lf 99517413531813) (lf 119311039013063) (lf 68726792429645) (lf 3391845)) (node (lf 15906218125) (lf 123709085573265) (lf 111830139851395718072385586) (lf 15302099044)))) (node (node (node (node (lf 1089541) (lf 11274616867) (lf 1089541) (lf 1089541)) (lf 1450033) (lf 14295916691) (lf 17181638840)) (node (node (lf 113810124972175) (lf 1925302) (lf 113810124972175) (lf 113810124972175)) (lf 12416622761) (lf 6376087579) (lf 3227907)) (node (lf 102814874558611) (lf 55531042021381) (lf 13060772240729089523746) (lf 3227973)) (node (lf 12282306727) (lf 1053962173398220994) (lf 62129856700463) (lf 3252619))) (node (node (node (lf 1543577607) (lf 1835171) (lf 1543577607) (lf 1543577607)) (lf 1080961229026328744) (lf 121510599237781) (lf 14020088513050675347516)) (node (node (lf 12013707411) (lf 16912449603) (lf 12013707411) (lf 12013707411)) (lf 4094074925) (lf 123709890977949) (lf 3195149)) (node (lf 122606218076311) (lf 1630279) (lf 1062975421309026468) (lf 3342667)) (node (lf 101716168335497) (lf 5436465223) (lf 13577312605488510992432) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 13087604776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11363464594523139899412) (lf 119311441748119) (lf 69827243663455)) (node (node (lf 117108525670547) (lf 15772319828) (lf 117108525670547) (lf 117108525670547)) (lf 8523341883) (lf 1826911) (lf 3227943)) (node (lf 1351843) (lf 1646665) (lf 876643) (lf 3490135)) (node (lf 1532067) (lf 14966972559) (lf 958547) (lf 1294492))) (node (node (node (lf 756683911430455428) (lf 117659824472116) (lf 756683911430455428) (lf 756683911430455428)) (lf 101717107957911) (lf 123709622509781) (lf 1153061709118423230)) (node (node (lf 118208171532423) (lf 17047486590) (lf 118208171532423) (lf 118208171532423)) (lf 175926021685296) (lf 140202699514015) (lf 3309875)) (node (lf 125906229469349) (lf 972891882211819716) (lf 132507057823949) (lf 3539301)) (node (lf 7449485359) (lf 132506252353741) (lf 1859795) (lf 17046929534)))) (node (node (node (node (lf 78582687194285503361908741) (lf 1490979) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 3288703017) (lf 8043744303020015894674) (lf 8389615707)) (node (node (lf 927837190414786694) (lf 13422362691) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819341499) (lf 14967070931) (lf 3326211)) (node (lf 981886983952621714) (lf 112713432342661) (lf 55531981545509) (lf 3342663)) (node (lf 12282290311) (lf 6241755205) (lf 16175194287) (lf 3375485))) (node (node (node (lf 4764917767) (lf 1925155) (lf 4764917767) (lf 4764917767)) (lf 3557187603) (lf 972894631594852500) (lf 141304224768221)) (node (node (lf 14161207443) (lf 116561655005256) (lf 14161207443) (lf 14161207443)) (lf 139100906021045) (lf 139103322218709) (lf 3293461)) (node (lf 122608365592719) (lf 12027628456416746422278) (lf 15973761222) (lf 3293521)) (node (lf 828755251310133384) (lf 7449731143) (lf 141303419363565) (lf 1335440))) (node (node (node (lf 40134925950983) (lf 15033761832) (lf 40134925950983) (lf 40134925950983)) (lf 11363716799950764670996) (lf 118211661586583) (lf 14093884496544902398014)) (node (node (lf 117110136348821) (lf 15034138710) (lf 117110136348821) (lf 117110136348821)) (lf 140200551866551) (lf 123710025195735) (lf 3424553)) (node (lf 1351717) (lf 99135754527527676485877828) (lf 1925347) (lf 3293533)) (node (lf 11879686309) (lf 62127843434569) (lf 974931) (lf 12080873524))) (node (node (node (lf 147339658756109) (lf 15772057652) (lf 147339658756109) (lf 147339658756109)) (lf 105015642841255) (lf 15101272279) (lf 141304359002337)) (node (node (lf 963870386419851410) (lf 138553766936676) (lf 963870386419851410) (lf 963870386419851410)) (lf 811075) (lf 123710025179345) (lf 3473717)) (node (lf 125905692565637) (lf 972891882211803272) (lf 132507057627309) (lf 3285391)) (node (lf 91277957943850287122137102) (lf 123709085524113) (lf 8389566565) (lf 12080889908))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x36c0bd82c304e1 0x2456121828882f7 0x245e06d817504e1 0x113a48cc61d0cbd) (w 0x7a4094491b8812 0x1794211491d83ce 0x1e943a4891f8c6a 0x1dc43b986a50d4e)) (q (w 0x159418785490a5a 0x177c2f2865e8d4f 0x248e3d1876e9243 0x113622985df0899) (w 0x1d3a229c0cf04b5 0x249e39089258f5e 0x4c2494c7a30f41 0x27a098c3af0756))) (q (q (w 0x17e42a0492b8426 0x4cc150811e925b 0x138c1cb492f8256 0x17b4227493189d6) (w 0x35c00a49338bc2 0x24d621d843d005e 0x109a49bc6250c95 0x1eb249cc40908de)) (q (w 0x24a43c2493b8f5e 0x1d3c3d78742927b 0x25063d1870a927f 0x17ba4a1c6250c9d) (w 0x762357c6af0f22 0x19f4307479185d2 0x251e3cc86fc928b 0x65c4a4c2e70519)))) (q (q (q (w 0x25362f4852a9297 0x1d124a7c2e70511 0x65c2a149518f46 0x25564a086fa92a7) (w 0x1d1a4abc34708cd 0x13a423249598f32 0x25762f2865a92b7 0xc6c21d495f8896)) (q (w 0x258e312864c92c3 0x15a34dc69b0d71 0x1ebc38446b98332 0x259e33f894292cb) (w 0x144a366c79d0d99 0x176412b496987fa 0x1ebc3c1425784be 0x17662ba865284bf))) (q (q (w 0xe1c37587650e69 0x91c135496b8392 0xf041e2895e92db 0x10942eb842c878b) (w 0x72435086ec884b 0x1bb6209843c885b 0x193a4afc5eb0a55 0x132c21e496f858e)) (q (w 0x12e4264839692e3 0xdec1d2837c92e7 0x25de0ef81d892eb 0x194a4bcc7a30df5) (w 0x10a24bdc4cd0af6 0x1d9c380497d8812 0x260612e897f8e96 0x1e2c3a449838852))))) (q (q (q (q (w 0x14ac21489858ee6 0x26260cb8544930f 0xa324c5c2c704d5 0xb7c0ec498d831e) (w 0x25964b287ac931f 0x260a4c8c7670e95 0x19f430849938c12 0x265e14b8610932b)) (q (w 0xa2a4ccc5630ca5 0x189c253499b8bf6 0x267e2f68428933b 0x1eb2375c6eb0391) (w 0x1eb632e825f84be 0x25ba4d0c1990381 0xeac1cb49a3898e 0x144428983cf0932))) (q (q (w 0x107408c84a6934b 0x1fec40180148233 0x262e121898a9007 0x96c4a3c9470f49) (w 0x24d64b98934934f 0x17f24b9c7990f49 0x37422149a9893a 0xe5c00a84c90636)) (q (w 0x26ae49a8415082e 0x74c25086670c61 0x18fc2fe49ad83aa 0x25064a087a08c7f) (w 0x1b724d7c46d0c1d 0x26ce37d89b18f46 0x8942a582590352 0xeb42c649b582ce)))) (q (q (q (w 0xf3c25184f8936f 0x14d2251c1490282 0x18bc2fe49b98642 0xd5420989349377) (w 0x24d602a81590606 0x1d4a4dec2990c29 0x26fe3d987538f32 0x1e6439249c18896)) (q (w 0x271631286729387 0x1b9c4e3c7970d2d 0x7ac2c649c98002 0x70a4e5c5310a6a) (w 0x27362c681e503d6 0x1b7a162c2c503b1 0xafc16249cf8f32 0x44e38730858b))) (q (q (w 0x19a414449c7870e 0x18e24e8c24b0bfa 0x272a4e9c6a30f42 0x1e5c39849d5865a) (w 0x2766121826c93af 0x276e3a287a30e45 0x7624eec5810a65 0x14aa160c2c10592)) (q (w 0xa9417549df82ce 0x1a7a175c1490286 0x91c061469f8d42 0x7942e389b68d43) (w 0x5dc29981c30a6a 0x17a429349b7852e 0x1d143b7842313c3 0x79c0ec46a38d46)))))) (q (q (q (q (q (w 0x2454136826b05ba 0x35400a476f8486 0x279612485fc93c7 0xdfa3abc7670ead) (w 0x3544b649e780e2 0x152c0b381a892db 0x27ae12481d893d3 0x17f24f6c0db1315)) (q (w 0x187431c49ef8c4e 0x27ce22c860e93e3 0x1d1c35287a50c69 0x159444c49f5884e) (w 0x15fc2e449f79126 0x173c0f285c893f3 0x27ce4f9867893f7 0x163a4fec47b0c1d))) (q (q (w 0x6824ffc5c913f6 0x762500c201036a 0x8940d64a038c5a 0x1cae356872a940b) (w 0x1ca2503c56d0c6d 0x282e3718a098ece 0x108a365c6ad0d95 0x25643d24a0d861e)) (q (w 0x18e42f28426941f 0x1a9435487a50e96 0x231a354c6fd0e02 0x1a5c00046fd868e) (w 0x180435446978d32 0x1a943a384268d33 0x18e412d87a50bda 0x183a352c6010d32)))) (q (q (q (w 0x26c43a246a98916 0x9742f684268e8f 0x1a9237dc6fb0e8a 0x15341b1474b8572) (w 0x284e08981449423 0x26ea50ac2931139 0x19450849bb8832 0x21cc187887a9423)) (q (w 0x1d2e067874a942f 0x222a50cc42d0f01 0x18d250dc893061e 0x27ac1444a1d8742) (w 0x9a250fc1590336 0xa9c2fe4a218486 0x76450f82491447 0x1b92512c19b02b2))) (q (q (w 0x64c0ec4a278d5a 0x28ae089812e9453 0x722356c6ad0e05 0x5f451049c99392) (w 0x28be14989d8945b 0x14d237dc0cf0df5 0x1bec212815f0612 0x96a37dc0cf0e8a)) (q (w 0xae42f386998d32 0x28c606786010e96 0x72234cc6010d31 0x178c29346e78dce) (w 0x28d62a688fc9467 0x762398c731070d 0x1e2251bc2c3057a 0x19f448047898f16))))) (q (q (q (q (w 0x4542534a3991fe 0x227251dc62b09e2 0x28fe4358a3d832e 0x27a2520c9230e45) (w 0xb413549e9844a 0x2916012807a9487 0x972523c1e704d5 0x1c9a524c609019e)) (q (w 0x33c3ef47278f16 0x29364ed84289497 0x1f02527c2931441 0xa4c48a4a5180ca) (w 0x29562c1853294a7 0x14d452bc3090851 0x296e2f3865e94b3 0x252ec9510d85))) (q (q (w 0x278a348c6930d22 0x28dc527826b005a 0x1b82349c2430526 0xabc51549e38f16) (w 0x7ac043825703b2 0x14d429889cb02be 0x297e074844c9457 0x2742530c6ad1491)) (q (w 0xb400a80b9016a 0x90c1498a4f04d6 0x280e2b08a0293a3 0x298e0a781531491) (w 0x1a4e0ac819b0d25 0x1b12532c115072d 0x189433a46c58f32 0x28060ac8a0094cf)))) (q (q (q (w 0xd52534c5e70cb5 0xb5c50c4a6b890e 0x196c32f81fd0b32 0x29b618e85309433) (w 0x1852537c41308c9 0xcb429a4a71890e 0x29d615c863694e7 0x29de0b3854d0355)) (q (w 0xc0c1aa84871355 0x2aa4d5c05502b2 0x179c31c4a79810a 0xd1c23d893494f7) (w 0xcb422149359356 0x73433486309357 0x17cc2b08a250512 0x92c2fe46698bea))) (q (q (w 0x282c53b4a25882e 0x30a53ec0651422 0x19ea53fc0d70222 0x27f45354a8185c2) (w 0x1f12535c3030c1e 0x1ebc36d4a83815a 0x2a1e34385ce950b 0x18d2544c41712e1)) (q (w 0xaa42fe4a8b8aca 0xa8416642a98556 0x68416f867a8543 0xaae0ac81d30c5a) (w 0x27a316c62d1501 0x1d44228409f8416 0x18dc3c587a69503 0x26d44f485e70dc2))))))) (q (q (q (q (q (q (w 0x2a362b282b90c06 0xaac547c1e705a1 0x1a4c0cb8a2f13a2 0x14ec02a830302b2) (w 0x73416949d18a7a 0x97c2db42cf859e 0xb4e2ca821b0cb6 0xd54548c4891121)) (q (w 0x27cc33c83cf0c1e 0xc0c0ac81a10412 0x1d2c3e14a9380aa 0x143c05684a90f96) (w 0x2a56254850e8e97 0xf3c1e483d30e95 0x2244242848906aa 0x226c307846d0606))) (q (q (w 0x1d2e02a861b0c4a 0x2a5e43a847110ed 0xd5454cc4890c1d 0x6dc3a58673079e) (w 0x14f45008a93132e 0x1d2e44880550606 0x22424d3c9a70c6d 0x2a6e3078a9388fe)) (q (w 0x1d2a54ec47f0c1d 0x1614298474b9536 0x23d44798a8d11da 0x12244fd885f10f2) (w 0xe5c1aa836f06d6 0x18ac50183cf0c1e 0x27cc33a86790ac2 0x66c13c829314ce)))) (q (q (q (w 0x5640c4874b032e 0x14f429d80550606 0x1d2e44e836f8c22 0x29f24f9c2930c21) (w 0xac0534a7d861e 0x2a7e1978a9b804e 0x57c12b89b3034d 0x244c15c8a9f0a6a)) (q (w 0x172410b82350aea 0x237406785cf13f6 0x2a7e43588cd00ca 0x1b743d18a950df5) (w 0x2444112854f035a 0x19453e8901153e 0xf3c1e483d30c12 0xd5446e88cd0712))) (q (q (w 0x11b423f84850912 0x21ac4f988850c1e 0x23dc3a581970336 0xc0c19b818906de) (w 0xdbe29e853b00aa 0xd5418483891395 0xcdc236847f06c6 0xf4c53246fb8606)) (q (w 0xc0c4988149028a 0xd54274850a8e97 0x1d2c1c484c507f2 0x1bec30a829904fa) (w 0xb5440a87f70faa 0x1d9c386872905ee 0x6b436f86e30f32 0xc0c46680650a9e))))) (q (q (q (q (w 0xae4128890d00aa 0x21ac5468901044a 0x1b7e0c489111226 0x14d401285850305) (w 0xfcc18e837f0a62 0x12742854a658912 0x5420e85fd0942 0x272c1cb8369064a)) (q (w 0x185414c827514ca 0x240436f83450912 0x5640c4886b151a 0x243429d80550606) (w 0x244c128868d1222 0x28f41b788f70d12 0x14d41d685328dbf 0x29965058362947b))) (q (q (w 0x1941878475035a 0x2a56184844294fb 0x1b7c4428a150c29 0x1b9439586fa8dbf) (w 0x153c53e81ad1202 0x243419b822500ca 0x233424288dd1222 0x62436f8a3f0912)) (q (w 0x1a34344853b00aa 0x23b236fc36f11ee 0x274443c8a8d1396 0x23c429d810d018a) (w 0xf3c1c4867d11ea 0xc24370878b0d8e 0x1b8c3b3872906c6 0x89403281ad1122)))) (q (q (q (w 0x11cc34088f30a9e 0xd3446f83451186 0x1b7c3418189066e 0xb9c0a446e186de) (w 0x224437080e91016 0x1b7c34183cf07a6 0xc741aa46e186de 0x18342c284650a62)) (q (w 0x17cc3158669072e 0x564155867b03b2 0x14f429d80550606 0x1b7c34188f10cfa) (w 0x66c37081a306de 0x19a6012837e8557 0x161450f81830c1a 0xc7429a85310752))) (q (q (w 0xd5440584f1072e 0x14ec02a830302b2 0xaac37081a311e2 0x23d443c8a8d11da) (w 0x62434088f30cfa 0x3a41b786df0d06 0x185413a85fc8dcb 0x199c372845908ba)) (q (w 0x23b4074853b0556 0x19f447a8879151a 0x1a0c0c4868111e6 0x202a22cc36f0dbe) (w 0x1a0c22c86e585ce 0x202a22cc36f0dbe 0x11641498243129e 0xdbc36f868301d2)))))) (q (q (q (q (q (w 0x1fb449a88d088b3 0x1a0c37246fb819e 0x1bea372c36f0dbe 0x17b452b46fb91e2) (w 0x1c043a2825b1456 0x1b2436187670f46 0x9f427882aa8e53 0xdac18e8615072e)) (q (w 0x1b7c34188f10606 0x2ba395c6e106de 0x21c1fa8585046e 0x230c39589cb0a62) (w 0x1ca4086805900ca 0x24d44688a310952 0x1bec40587ed0f9a 0x180c15c8a8d11da))) (q (q (w 0x23c429d81590312 0x23cc0d1867d11ea 0xdbc36f86830d02 0x1b9422c819b0dc2) (w 0x21e434987ec88b3 0x23c402a830308b2 0x11661b786df0d06 0x28941d486690029)) (q (w 0xc7446885350a62 0x237c1aa839708e2 0x199c2fe845d093e 0x21e454688ed0556) (w 0xa4c13a827904fa 0xc0c0ac81890c2a 0x1a04479853b00aa 0x1a0c33e88f511e2)))) (q (q (q (w 0x11b4370836f0dbe 0x1b7c341889108b2 0x65c44842ab86de 0x1b7c34182ab10be) (w 0x122c30a42ab86de 0x3bc08d814a86df 0x17ac294411b85ba 0x1dc422ec25d08b3)) (q (w 0x1e9438987990e06 0xea42e5453b8f56 0x11ec30a46678b9e 0xd341a2848a8cd3) (w 0x1b7e03281ac8d27 0x1eb42db46e18a9e 0x4400680fc8dcb 0x1c0e04a80ac8df7))) (q (q (w 0x184212fc25f0b75 0x73417647298d1a 0x14642a1472b8396 0x1400180fc8e8b) (w 0x24d64ed83668f5b 0x18dc4a7c9730ee1 0x139423149738a5a 0x90c5218a4e93a3)) (q (w 0x106426f846293b7 0x28ae20d8466942b 0x25342144a3f81e6 0x1d3a4a6c605061e) (w 0x24fc213474f950a 0x1943e4493f9236 0x295e27686769487 0x185253ec6050851))))) (q (q (q (q (w 0x26c43d04a858912 0x9140c282688f43 0x15414549b1839a 0xf442d54a9f80a6) (w 0x290652083629543 0x1852551c5190a81 0x1e643c34aa588fe 0x2aa63c185ba954f)) (q (w 0x15bc2158a0f0c75 0x1dc2215c5ff062a 0xd742dd463b8f32 0x1dc64c2852686bb) (w 0x21c443f89310ffd 0x285c23784289263 0x144a4c2c3570812 0x12dc2864aab898a))) (q (q (w 0x159431b4aad89be 0x164419b8546955f 0x15944b94ab18312 0x1e2c3b94973861e) (w 0x2ace34686168ee7 0x9b4135829f151d 0x1c965538724951f 0x150a10ac0950429)) (q (w 0x66c1434aa7866e 0x158c18483b4956b 0x2ae608982ac956f 0xdf255dc47714dd) (w 0x44c096407780ee 0x2afe2ba864c957b 0x150a4bbc20312ed 0x135c0a44ac18092)))) (q (q (q (w 0x18d449e85bc9587 0x2b162fc8268927b 0x24f234fc69f0001 0x67c1454ac78c3a) (w 0x2b2e04a81489593 0x263a566c29f05d9 0x604136498f85ca 0x2b461068286959f)) (q (w 0x2b4e31282e50cea 0x90c48a82090515 0x2b5e392836495ab 0x2b3648a8ad51599) (w 0xd8a523ca4704d9 0x8943e84a4d949a 0x2b6e15185fc95b3 0x522388c7130e21))) (q (q (w 0x2b76171828d0416 0x113a56fc98f1229 0x77c11b49bf937e 0x2b543b78acc95c3) (w 0xb123b7c24304d6 0x292566c24315a6 0x3fa569c047009a 0xa1a07fc1030016)) (q (w 0xb8c55a410380a2 0x25ce300897295c7 0x29b2572c46f1235 0x146429f4a6d8aee) (w 0x24fe204893e95cf 0x185a4b9c61d12e5 0x168c5014ae98912 0x1c5a575c6790cee)))))))) (q (q (q (q (q (q (q (w 0x1c5e18c838713ae 0x166c316879115d5 0x192c2f885368c5b 0x76417086768f23) (w 0xc3c47f42e19406 0x7a40c249d79196 0xf644954aeb8052 0x136026809e9257)) (q (w 0x93a04fc15715d5 0x1584318424f82b6 0xd5618183548ac3 0xcd220fc305083d) (w 0xc0419743358602 0xcc61808330865f 0x682199c3010665 0x15742d541a182b2))) (q (q (w 0x162e2ad858a8b57 0x16222c6c55b0b19 0x156c2c745898ab6 0x6160ab81848b1f) (w 0x61a0c1c1570305 0x55c4bb418782ae 0x25de2ae8aa08c63 0x62a2b9c5530ae5)) (q (w 0x5440c6418b82a2 0x9060a98240831b 0xd0218cc2f90631 0xbec19f434185f6) (w 0x16662aa8598867f 0x268228bc5570a2d 0xa4c4ed49a180da 0x2a8614a861493b7)))) (q (q (q (w 0x2692575c4810c29 0x156c4e649a58602 0x14ee303853a939b 0x25ca0ebc1d71361) (w 0x12b421549738a92 0x1a9e2ff86a68857 0x27d21e2c4db0789 0x1a7400049b18c02)) (q (w 0x634a80008d3b 0x2ca00fc6ab003d 0x1af405946958d76 0x72637481c88167) (w 0x772355c6ef03b9 0x1bcc0ff41dd8de2 0x7fe37a81fe8d77 0xe1a120c6f70481))) (q (q (w 0x1cbc1c346bd8e5a 0x1bbe39983868dd3 0xe1a378c735070d 0x1ce41e343878e6e) (w 0x1bce3b48516878f 0x17ba28bc76b0a2d 0x1e542f746f58f26 0xf1e3d783c68bdf)) (q (w 0x1bd234ac7a30d29 0x1e2c35546f58f46 0x17be3cc85ee8d57 0x7a364c7670d91) (w 0x1c4c059401f8e26 0x77638981dc8167 0x1af20ffc71303fd 0x1e7435b46bd8f36))))) (q (q (q (q (w 0x63ce80008d6f 0x1b5a374c79d0dd1 0x1e5c38d46d78f2e 0x1bce3cb86f28def) (w 0x1bba0e4c77f0391 0x1d9435f46ef8efe 0x1b463b286d08d7f 0x1cfa389c7650e39)) (q (w 0x1d943af471b8eca 0x1a763b2869c8e3b 0x1b4a378c7650de1 0x1c1c35946d38e0e) (w 0xe3e1c780148d67 0x52182c3050029 0x209400a43018602 0x1cb645880148e0f))) (q (q (w 0x52181c3030029 0xe2c00a4307860e 0xe561ca80148717 0x52397c8570029) (w 0x228400a4733915e 0x1cde45280148e6b 0x5239cc8b90029 0x22d400a473f917a)) (q (w 0x1d9645380148ebf 0x523b3c8890029 0x21c400a47699156 0x1dfe3e380148ed7) (w 0xe5a00ac7e50029 0x209c1cb40138026 0x2600483968f17 0x1e2a007c00f072d)))) (q (q (q (w 0x53438343979086 0x1cb6420872c8e0f 0x145a183c15d060d 0x554379451782aa) (w 0x1cbe40c872e8de7 0x1cd2399c83b0e65 0x20bc39b47359056 0x1ce642587388e6f)) (q (w 0x1d7a39fc84f0e7d 0x20cc3b2475f908e 0x1d9e41087668ecb 0x1daa3b4c8370ed1) (w 0x1efc3bf476b903a 0x563ed80148eff 0xf123c5ca1f0519 0x181c4da43c58c16))) (q (q (w 0x11760b3845c8f27 0x9623cac1670a59 0x27223cbc16712be 0x5943ccc23f047a) (w 0x6123cdc25704b6 0x1e761368a47004a 0x181c4bc89230f2d 0x18ec22c82588f2f)) (q (w 0x18dc3d587a50d5a 0x180c0b3854b0aca 0x1ebe2ff8aae8f47 0x193a3dfca8f050d) (w 0x1f962c587c783da 0xa22412c2030471 0xcec34b4827931e 0x20ce227844d0822)))))) (q (q (q (q (q (w 0x210e480830f1199 0x215e121817504d9 0xc12438c2b90fbd 0x192a444c99b032a) (w 0x65c2a047e58fca 0x1bfc3b985289143 0x1e8c12c85e3114b 0x15940b386070a96)) (q (w 0x2923d1c7a30bce 0x9a2107c203041e 0x75c12288a7805a 0x22ae04f813283af) (w 0x102c4e348af84e2 0x289c0d7440d881a 0x25444cf825a9163 0x179c34c48b592f2))) (q (q (w 0x189433b46998d4a 0x22e60c481a88d4b 0x75e12281d704d5 0x16da45ec5f308cd) (w 0x6a24afc5530aaa 0x26624cfc151029e 0xec432749b58952 0x272629285bc938f)) (q (w 0x27d6032830f06cd 0x2434004800f0e7d 0x20403880ae943f 0x5542948838955f) (w 0x18dc4834aed829e 0x1eba577c5530ab2 0xac1984af18c3a 0x37c0998441075e)))) (q (q (q (w 0x7d40fb865c95e7 0x6e00d852c83eb 0x8520fbc6bd0e75 0xb9c352421585c6) (w 0x2bde2ab852895eb 0x15bc1cd8a330c69 0xb9c27a86768737 0x1940d544f58c4a)) (q (w 0x6e0b4801a95f3 0x2bee1cf83a30a59 0x2bf613785f50c9d 0x15562ac85550cb5) (w 0x196a57fc3470a7d 0x154c57b4b018776 0x28ce519863695ef 0xa3a581c0310601))) (q (q (w 0x3c3994b058336 0x6ba583c0090026 0x255a584c16900c2 0x151223cc41308f2) (w 0x55c5814b0b8b36 0x154c2ab85269607 0x25c1f880aa961b 0x16741a683da961f)) (q (w 0xf6e279809707e2 0x15ca588c0130605 0x1baa3bec6f10efa 0x1502589c219043e) (w 0x1d9258ac59f0336 0x23940098009001e 0xb6e38282da91cb 0x1982382c40b0845))))) (q (q (q (q (w 0x149a330c6630bb6 0x8340ec4663929e 0x17c431485430a7e 0x2c5e329864f0afa) (w 0xcc258cc2a303ad 0x36421e843f0756 0xfc40534b1b800a 0x1a1c4f94b1d812e)) (q (w 0x28844ed8184963f 0x167c2a24b218526 0x2c9630a845b1647 0xcc2593c30906c5) (w 0x10fc1d58b298012 0x4c50f4b2b887a 0x11ec21e490d921a 0x19f44b14a1f8826))) (q (q (w 0x28d62a78a3492c7 0x9a2596c67d0d49 0x119a597c15b02ae 0xd245884b3186a6) (w 0x3c3af4b118686 0xdfa599c9050026 0xdf218fc3f5063e 0x8340d04b3580d6)) (q (w 0xc7a59bc5430a7e 0x10041be431f80e2 0x9c1bb4b3980d6 0xcd41bb4b3b86fa) (w 0x229e453826a967b 0x258a59fc93b0cb9 0x12742b049c7938e 0xd2407d84689683)))) (q (q (q (w 0x2d0e20d83048693 0x27fa5a2c61d0cb5 0x2540554b478b42 0xba433a4b498456) (w 0x2b3459045a38b46 0x7ac5274b4b8526 0x18945668b4b0c9a 0x1852566c2930cfa)) (q (w 0x17ec1374b4b88da 0x1a043074b4d813e 0x2d46243860e969f 0xf342d54b538d0e) (w 0x2b401080aa96ab 0x2d660c7828696af 0x14fc5adc2ab0a81 0x241814b5d8caa))) (q (q (w 0x10fc25e84b3016a 0xd525afc0530876 0x118602983cf08c2 0x6125b0c0bb023d) (w 0x840474b638642 0x184a010c0ab015a 0x1a0c309408f8d12 0x159430e86e496cb)) (q (w 0x2d9e26b844a8dcb 0x14e25b4c5750c95 0x11c5604b6b8ac6 0x2d8e1918b629583) (w 0xc6634887150631 0x1c561368a470309 0x197a5b6c4150881 0x5f42994b6f8baa))))))) (q (q (q (q (q (q (w 0x263c5334b718af2 0x28363028a0c96e7 0x14ca5bac6870c21 0x1a043084b778a32) (w 0x2dee28c853096f3 0x2b425bec60b1231 0x3d43fe4ad18422 0x2e0657180fc96ff)) (q (w 0x2d8e2438b630885 0x2a7c5c1c19f0e89 0x90c0818a52970b 0x2e1e07a8ac88207) (w 0xf1a5c4c5930cb5 0x24942c98339078a 0xd1c1bb43c59276 0x182c49f43c78902))) (q (q (w 0x19dc5688a02927f 0x29ba5c5c98f0cf2 0x11dc3764a6f88f6 0x2cfe59f879e8ddb) (w 0x28b25c6c7710851 0x36c5674a2d8586 0x4de09b812a971f 0x109a5c8c3fd0a21)) (q (w 0x17f224ac48f092a 0xae43d14b938a32 0x10ec017843c972b 0x9ac1238b02972f) (w 0x96a123c44104e2 0xc8c2214b9992fe 0x100c2874b9b81ba 0xd1429f4b9d8d16)))) (q (q (q (w 0x19ce2cd8672973f 0xdea5d0c1eb0305 0x13dc33c4ba3868e 0x2cec59e45a18b42) (w 0xba42d38a66967b 0xbfc17c89de85d3 0x268e34489a293bf 0x1dda533c3ef0a21)) (q (w 0x1be412d47778d5a 0x11fc4ad4ba58d5e 0x10f41d5843e92b7 0x2ea6341860e974f) (w 0x110a5d5c68d0c1d 0x14c2324bad897a 0x104c23d8baf88c6 0xf2c20c800e9763))) (q (q (w 0xdf44ba846708d2 0x11e02380510902 0x14d24bac47f1755 0x16140c14bb3865e) (w 0x2ede2c88544976b 0xbf430480cf0851 0x98c29942f985f2 0x2eee260843c9773)) (q (w 0x10f25dec3f30a15 0x7bc2c64bbf882e 0x2f0e28c85349783 0x10a25e2c4eb0a15) (w 0xaec5034b999732 0x2f1e262850a940f 0x151a288c4ed0a21 0x14243074bc98312))))) (q (q (q (q (w 0x2f36344860e9797 0x16ea4efc60713bd 0xae412c4bcf844a 0x2cdc023854297a3) (w 0x2f4e28c8047868e 0x4325eac6870c1d 0x57c29c4a5d94ba 0x2f660cc81be97af)) (q (w 0xa2a5edc41908c9 0x2e842984bdd832e 0x2f7e2fb8ba18a6a 0x6fa5f0c3fd06fd) (w 0x5e429a4be3832e 0x1a2c2ec4be58a32 0x2fa625f843a97cf 0x60a5f5c6d70319))) (q (q (w 0xa441354bed83d2 0xa440bb89d897df 0x2fc603981be93b3 0x1a141c483ed168d) (w 0x240098736968f 0x2d0a46bc8d7001e 0x2d0e234846506a6 0x1ae61a980930d71)) (q (w 0x2fce26280870255 0x183a5fac2070b55 0xc40c14bf7890a 0x14cc29881e717f3) (w 0x176432585f117f7 0x18625fec6870aea 0x14644a94619852a 0xa4c06f826c97ff)))) (q (q (q (w 0xfcc0074c018486 0xa7c0ec4c0387ce 0x3016327864b03da 0x2cce48280091665) (w 0x93e05b8261049d 0x98601680230371 0x6f23ccc79904b5 0x6f60378171045a)) (q (w 0x17dc4b0c4bd12c1 0x30265d48834980f 0x180c0a7815317a1 0x17bc3d9865e97a3) (w 0x302e0cb82868bdf 0x702606c3370899 0x1a2441a4c0f808a 0x1c1a609c9f31823))) (q (q (w 0x1fe43ec80f501b6 0x7841304c15816a 0x182c37a86dc982f 0x20c437086010812) (w 0x121423f8225105a 0x5444ec8615102e 0x1a34422815502a6 0x2124341884d0c3a)) (q (w 0xa4c54288291826 0x1ebc4a78aec8deb 0x20e42ff85490aca 0x187454288290dea) (w 0x1a0c346884d108a 0x9ac1578c131092 0x20d44f982930486 0x28dc3ec46f5982a)))))) (q (q (q (q (q (w 0xa4c37a8ad5107e 0x7a4569494f829a 0x3540ec86310e0e 0x1fe43ec87bd05ba) (w 0x9a4145883f029a 0x90c4a7826b13b6 0x1bd4529829315aa 0x6fe01181be829b)) (q (w 0x66c55146f582ea 0x25764ae844e929f 0xc24190852b1071 0x1024416848306fe) (w 0x2a8e0aa814f0bae 0x2a62569c181065d 0x5f452a4aed8d12 0x1a603486b89827))) (q (q (w 0x9c35cc3ad065d 0x2d9623f8b64982b 0x207a60cc6830c21 0x64c591414d829a) (w 0x15041e883549647 0x206c4bc8bd09837 0x2f4440d4c1d829a 0x54457c4c1f829a)) (q (w 0xd2c2a14af9829e 0x121c6044c218332 0x20d2604c54f1052 0x21143408c2397ee) (w 0x121c5a74c099812 0x2be41128829108a 0x20d25a7cc09133e 0x1ef442284011546)))) (q (q (q (w 0x6ac112882900b2 0x53c0a8899f15f2 0x1abc37f87730dba 0x187437c815502a6) (w 0x53440d860317a2 0x2a8e34688348f7b 0xc8441c8793108a 0x544243860f0876)) (q (w 0x30260a6881b02a6 0xce426d8b0106c1 0x1dec5bd86bd0612 0x15342a788390ae6) (w 0x714604882900ca 0x7162b1883d1046 0x196c34685af1089 0x11b4223860f106a))) (q (q (w 0xe8c20387bd038a 0x1abc31b84a90922 0x2d3c426861d13e2 0x1b74301815502a6) (w 0x1be415c87b10e46 0x30745e886ad0f56 0x205c416814d1036 0x20d20e2c81f052a)) (q (w 0x20b40e28615090a 0xd862cd8b5c838b 0x3062223c33717fd 0x14641b04573852a) (w 0x2be42a788450b5f 0x278c41a8573102e 0x53440d8a630dfe 0x206c37c8a628ae7))))) (q (q (q (q (w 0x1a0c54c477b829a 0x15cc3dec829106a 0x1dec357861d109a 0x1024301815502a6) (w 0x207c0e2814d1036 0x213418787bc8ae7 0x1abc4c8861d0852 0x54c53186f90e02)) (q (w 0x206c067860302aa 0x10242b98839029a 0x26620e2c1c508e2 0x7bc2c54573855e) (w 0xa54308477b8766 0x208e24488348f7b 0x153c41c85751089 0x208c4148af9061e))) (q (q (w 0x109c21484a90c96 0x1abc4f189910c36 0x298c37c86ff0e02 0x5540a9860f019e) (w 0x1ef440b86090812 0x206c0e28849103e 0x298c40d4155829a 0x3044424483d829a)) (q (w 0x193a0aac155038a 0x11c40aa4999898e 0x2be63448bf682ab 0x7144248155105a) (w 0x193c26587d882ab 0x10d45bd41c5855e 0x2c06550881e8fb3 0x31454a4c09902e)))) (q (q (q (w 0x5560aa8834952b 0x144a381c2270e05 0x306441a4c1d8796 0x30960aa860b109a) (w 0x10a4613c30916f5 0x20b408581090ac6 0x1eac0d38b4f0c6e 0x1ab441c89e31322)) (q (w 0x2f4454686ff0e02 0x206c0a781510572 0x177c2ed85d3029a 0x205c112860b109a) (w 0x55440f8c25052a 0x183c4118828951b 0x96437f89e30dc2 0x206c0a7815302a2))) (q (q (w 0x205c11285d3029a 0x19f440f8c25052a 0x182c4268a8d1092 0x25fc213415382aa) (w 0x33c2388a631047 0x714327882d0952 0x189433e8153055e 0x53440d8a8d1092)) (q (w 0x182c42685df0ba6 0xb9c3fc415382aa 0x166c5ae85f10cea 0x21340a988450d02) (w 0x54e0aa881f0c16 0x20c40aac47f1069 0x2a8c30781c582a6 0x21246088c228ba7))))))))) (q (q (q (q (q (q (q (q (w 0x89442247f9983e 0x1bfc4f1899f0ba6 0x9f43a247f98ff2 0x20a423c834717a6) (w 0x152c2a786691072 0x20c441f81a30ff2 0x19a62e9884502a6 0x54c418847b1601)) (q (w 0x1c1a334c669102e 0x2e0c51f837b064a 0x164414834717a6 0x267c0d388390a9e) (w 0x68c11289e9038a 0x206c0a7883f02a2 0x21140a98831029a 0x302437f89e30ba6))) (q (q (w 0x5360a9883102aa 0x534334883d1059 0x53e018832e829b 0x5462bd83f70ba1) (w 0x1bca0a9c2ff0a2d 0xecc5e0415585fe 0x40e1498102838b 0x215a17fc483180d)) (q (w 0x3dc03445178522 0x174e303879480d3 0x2d1a334c625138d 0x182445a46f38726) (w 0x1e562a689f48e0f 0x1172351c6050d45 0x17fc519445d8c0e 0xe6e2ff839a8ff3)))) (q (q (q (w 0x25721e2c4db0789 0x105c58d48178c16 0x19a633e86689037 0xe6a3cac4750f29) (w 0xf7c1e2439b873a 0x207e05a8a2a878b 0x1dee329877b0265 0x108a414c16d04b9)) (q (w 0x11bc187882d926a 0x53418c48318812 0x20d633f89c48633 0x109c41cc97f04ad) (w 0x192c32684a9055e 0x189c25d896e907b 0x21161d68652907f 0x53a424c2930c25))) (q (q (w 0x14aa426c5330756 0x1dde303825d0eee 0x196c34e85950dd5 0x9742f3823f047a) (w 0x215e0a685690a4a 0x17f245ac8fb160d 0x3ac22749358c4a 0x1ba43b184dc92bb)) (q (w 0xc342b3852689bb 0x108a2ebc5e90bae 0x24a44a884ad143a 0x25be33285fc8ec7) (w 0x27124bfcc1d0a19 0x1314287499f8cfa 0x177c5c449c587ee 0x248c22e45df8bca))))) (q (q (q (q (w 0x27d61218bee938f 0x2876028805508d1 0x28ae022804908d1 0x25aa12fc25f0cc1) (w 0x14ac29483a10ad2 0xd1c50a43a1829a 0x188c26c865a9467 0x2a3638f833e94c7)) (q (w 0x53426c84db12d5 0x2c0638882f69547 0x8f42294b078f56 0xfe41f7800888a7) (w 0x2d1e33f8af49637 0x2d3e3f285830c95 0x28625c4c5f70881 0x5343cd4a19829a))) (q (q (w 0x1a460a686908f37 0x1032000c14d0001 0x53434f440d829a 0x1a5e0a686968d3f) (w 0x1baa34ec14d0d39 0x53421646eb829a 0x1b9e0a686e6885b 0x20ca0e4c14d0391)) (q (w 0x5344b54833829a 0x2c4e0a68b1292d7 0x2de20a6c14d0f31 0x21345bd47998532) (w 0x2f065fe85750a32 0x1ef252dc5e114b5 0x1a743754bd18d0e 0x301e496828a97df)))) (q (q (q (w 0x1512604c5191141 0x2bac23c834704fa 0x22744cf889a9823 0x307e26d8660983b) (w 0x23a611c4811541 0x3c3b4408f88fe 0x309647880130012 0x1192614c69f070d)) (q (w 0x2112615c41b01e6 0x59c12e48458756 0x70401281ba985b 0x216c23a8858985f) (w 0x7bc0f681329863 0x28a60ac8a289867 0x29042934c358a8a 0x30de238891a9483))) (q (q (w 0x12be35e875b095d 0x28823adc17f0a71 0xd4c2a14c398522 0x63c4f54c3b8332) (w 0x27ae14a828d0512 0x142a33dc98f0cf5 0x30a261ec3b10752 0x1241aa4c3f8616)) (q (w 0x310e0b381ae9883 0x15742a080550a7d 0x1bdc19f4c458abe 0x33c08646f78e62) (w 0x3126365810c988f 0x96a2b6c56d12d5 0x26cc12c4a6994d2 0x2a3634f8a8c9367)))))) (q (q (q (q (q (w 0x151c147833714bd 0x312e017832e94bf 0x31362998bf90a61 0x73e2af855b039e) (w 0x1722627c0510341 0x13c1754c518806 0x15744504c5380a6 0x12241aa48a18abe)) (q (w 0x266c2324c5588fe 0x3166121828698af 0x18d24aac95505ed 0x295a30fc61f0956) (w 0x266c2354c5b85ce 0x1940d7446b81f2 0x6c60d885389337 0x156e2af855b0a65))) (q (q (w 0x14fc4788c550c1d 0x15742af8393033e 0x31762ae855f0a82 0x15742a08c450341) (w 0x225a0eac55f03aa 0x1a244784c5d98ba 0x228444b4c5f98ba 0x311462a853e912f)) (q (w 0x23c42af83930aba 0x225c43243938c2a 0xa4c14b81d490cb 0x1e8c43241d58726) (w 0x24240ea887f0572 0x23c4346890518be 0x6cc2a047a398ba 0x23ec2ad81d5039e)))) (q (q (q (w 0x157c2ae83930f46 0x7560af8256839f 0xe4e23a80cf0e0d 0x156e2b4856712d5) (w 0x157631a8a0f1419 0x157e0b3860704b1 0x1c1a3d1c23d04b1 0x1c12432c0cf061e)) (q (w 0x6ba382c30f0956 0xf9210fc163043e 0x3bc53f41f783ee 0x43243fc4170496) (w 0x112a44bc0eb0192 0xd9a2efc3b70bbe 0x89417b48a180ca 0x3ac076869e91e3))) (q (q (w 0x188415a863691f7 0xaec11182f6920b 0x24261ce85bc8447 0x29fe16c82d70dd5) (w 0x26aa622c4090ec5 0xdb429c49ab81ba 0x16c076810c98bb 0xec02081ac98bf)) (q (w 0xee42dd4c61867e 0x35439943b98786 0x13b45a34c6381b6 0x319653f8c1e968f) (w 0x136c22583bf1689 0x1bbc3ae84b098cf 0x1d761c284b08ddf 0x1ace1c386b300cd))))) (q (q (q (q (w 0x13b417386850cf1 0x1c1419f4c698b36 0x31ae34f871f070e 0x632636c5710c6d) (w 0x31be0d581af03e6 0x150a638c0410355 0x188431b4c738312 0x641ad87168c43)) (q (w 0x1254228810d077a 0x109c214839f186e 0x2d1c44240198812 0xd6e3ff888310f2) (w 0xe1a120c69d0481 0x3ac47d83190672 0x95a1dec2fb01da 0x31b224ac2b702d6))) (q (q (w 0x2d1c46647178576 0xdda636c88b100a 0xb0c4574c7587fa 0x31e60cf876898ef) (w 0x30a263dc385067d 0x1b9a63ec3110672 0x67c2a14beb97d6 0x15642ab86ae98ff)) (q (w 0x320636a8c6e8aaf 0x320e1db83bf0b69 0x32160b082b704ad 0xefc643c623070d) (w 0x19821dfc6610cbe 0x24c02b4c898b2a 0x54e0a986ae80af 0x86e110821b0dcd)))) (q (q (q (w 0x88625684ab0e61 0x322e47684c70fdd 0x323646184c70fcd 0x1e8a647c4c70fc1) (w 0xe043ae42b5856a 0x10a41cf83188ebb 0x7543c847a3884e 0x15d45f3868b055e)) (q (w 0xc2c19d8c7c8f23 0x31c601d8c7097cf 0x114401e80370355 0xe8c484403798e2) (w 0xa45f649098dde 0x242229bc53717db 0x1aba484c3b9091e 0x564143425384a6))) (q (q (w 0x17c1b146af82b6 0x195c0a9405f8676 0x31c62f8853082a7 0x60a41ac5a71069) (w 0x73c0ec4c7d8b06 0x26960e789a483b3 0x1e2a4eac1cf13a9 0x73c4db478b839e)) (q (w 0xb060e782c0936f 0x272a51bc1cf146d 0x73c3a549cb839e 0x27fe0e789fe8e97) (w 0x18c2316c1cf0c59 0x73c4c74631839e 0xb160e782c4931f 0x1dba170c1cf05c1))))))) (q (q (q (q (q (q (w 0x73c56f476f839e 0x209e0e7882695bf 0x3a004c1cf0011 0x73c009400f839e) (w 0x2c5e0e78b168027 0x2ca2595c1cf1655 0x73c5af4b29839e 0x2b360e78acc96bf)) (q (w 0x2e2a588c1cf1621 0x73c6024b8b839e 0x11e0e78046980b 0x2f4a5b9c1cf16e5) (w 0x73c6014bd3839e 0x2c6e0e78b1a9807 0x19ea4f5c1cf13d5 0x73c61a467b839e))) (q (q (w 0x73e0e78a28986b 0xa32514c0090ed5 0x8942de4c9181ea 0x3256568867a9927) (w 0x1d9a64bc225121d 0x85264cc0090026 0x8560cd822b0b3e 0x326e3e28b9d1131)) (q (w 0x2464ec0130e71 0x327e1f983e71806 0x28a6009800f1451 0x32860b985790a65) (w 0x21b2170c5a305c1 0x33c3ff45a3819e 0x329601d84509947 0x3272653c5e704b1)))) (q (q (q (w 0x1baa64ec009001e 0x21e2654c2b1056e 0x329c31c4cab819e 0x32b619d8450994f) (w 0x32be0ad815704d9 0x220264ac6251929 0xd141bc4cb1819e 0x32541624cb387d6)) (q (w 0x90c4fa8caf148e 0x32d611981c0992b 0x2f0a65bc5650a59 0x28b463b4cb982ee) (w 0x19fc1608942945b 0x12b424784dc9287 0x8a411781d898ef 0x21408981d89977))) (q (q (w 0x32f61608133025a 0x76265fc1771871 0x30e2660c2e305ba 0x30cc3284c3982de) (w 0x33160f386529987 0x331e27884f71849 0x1e8a664c4ed1001 0x2ffc4764ccb803a)) (q (w 0x6e602281b8999b 0x172e2cd822f0b95 0x3262667c3f91939 0xc5c6144c99801e) (w 0x334e1218bdc99a3 0x33565ee85f912a5 0x324266bc0b50ed5 0xab40ec4c91832a))))) (q (q (q (q (w 0xb14660898c99b3 0x32ee65d81c0931b 0x30fa66dc5631481 0x33045ac4c3f8622) (w 0x3d43b44b59946e 0x291c4c68cdd81de 0x90c41b851713ea 0x324066869e8a2f)) (q (w 0x337e1838952931b 0x3386214830f0031 0x338e47f898b0fdd 0x3022672c5950cb9) (w 0x28a2673cbff12ee 0x32ea674c4e309d6 0x33545ee83710492 0xfb42874cbb832e))) (q (q (w 0x284c0ec4ceb8d16 0x111c2284a139982 0x33be0fa82f699db 0x330a678c5950b6d) (w 0xa3c1718cc10582 0x2f72661c5f10bf2 0xbc412b4cf382b6 0xef61de844a99eb)) (q (w 0xc6267bc39d06bd 0x9741cf801d0a3e 0x90c3df43198852 0x55c517881c8a3f) (w 0x9ac5238b588f7f 0x7840dd4b598486 0x2474045812919f3 0x1dac1438cc1026a)))) (q (q (q (w 0x65c67dc0f501de 0x2d645ee8cfd8f7e 0x150a67fc0c50f7e 0x11141ab8c1b9836) (w 0x25dc2a04d0181ea 0x2b74681c5430e52 0x21cc32a84d71a02 0x33fc2fc8197150a)) (q (w 0x33fe06287bf16b2 0x20144b987291021 0x2a140af880d055e 0x28bc12189d904d6) (w 0x65c28f4d018ffe 0x340467f8a4b0a3f 0x1fb267fc0c50c66 0x33fc43c880b16b2))) (q (q (w 0x1ef267fc0c50f7e 0x341e4418d058d12 0x204a684c7bf16b2 0x23d2685c7ff1316) (w 0x342c68488790a2e 0x342607780148a2f 0x33040ba8c9114a6 0x3141218a4704da)) (q (w 0x3143df8a4b0fae 0x9b60628cff0a2e 0xcdc02c85651481 0x30d40e089110a2a) (w 0x240446687290a82 0xa1c17282031086 0x28dc15e818f15a2 0x27641358a47150a)))))) (q (q (q (q (q (w 0x306444242bd8486 0x29063df82bd0a2f 0x291c48986831715 0x301261ac2431316) (w 0x19fc31284c705ca 0x30d44428883165a 0x23da33fc7bf1482 0x28dc0c7828705ca)) (q (w 0xca520c24304d6 0x290443c4033838a 0x19fe26b87bf0cfe 0x3143fb8c950a3d) (w 0x9b433f8a4b09ae 0x2df4685426d818a 0x28dc0c7828705aa 0x90c13587bf16b2))) (q (q (w 0x40c684451f818a 0x5d43198a8f1a02 0x19543b78243145e 0x275c295467f8f7e) (w 0x1a244f94a4191fe 0x29062f18a41165b 0x40c00a80ef0fad 0x19fc520865f05aa)) (q (w 0x5d40af89d9150a 0x1d5c3da851f145e 0x3a448d87511246 0x3143df86550ede) (w 0x1ed428f87ed0c16 0x1dbc074891b0eae 0x195413680c50f7e 0x2a1460d451f8c16)))) (q (q (q (w 0x3d467e85f90506 0x1a7233fc4451a02 0x65c1464a4181da 0x31ac43d4c3585aa) (w 0x112c07684470672 0x254462287531236 0x30d45be87b10f66 0x3240668a8510e6)) (q (w 0x314204861d0cfe 0x147c437860b04da 0x25da136c51f1a0e 0x2f74496828d0422) (w 0x21e2223c19719aa 0x147c525851f04da 0x244c15e88f684db 0x28dc0c7828705ca))) (q (q (w 0xaf6121898b04d6 0x291c3fb898f1815 0xb960628243057a 0x21e228fc67d0f79) (w 0x1efc13682e50a2e 0xe7c377426d818a 0x330451b8c3885cb 0x3404405451785c6)) (q (w 0x19fe3df8b591a16 0x145c10181b901f9 0x90c51b818f050e 0x195468187688373) (w 0x7440ae8159001a 0x35422282670372 0x33046054b5981b6 0x261c28a8542986b))))) (q (q (q (q (w 0x202c5428805061e 0x3f44068195153e 0x90c2048445186a 0x32ca61ac16f02be) (w 0x20945fa8389066a 0x7042a286890916 0x2cbc61a4c398c2a 0x3545ac8a4f197e)) (q (w 0x288a33fc26d0cfe 0x36c1768889060e 0x6543b7851701aa 0x294c56a828b02b2) (w 0x145e12186550cfe 0x6e215ec7bf0579 0x280a133c0d504ce 0xc1414385fd031e))) (q (q (w 0x3d4660873f060e 0x210e54288428cff 0x171428a868f130e 0x18440e085450a86) (w 0x30e430848899202 0x1144c7888917a2 0x3f40818195153e 0x32fc0af816f0cfe)) (q (w 0x11142108267149e 0x36c06a82430812 0x1bec17386ae84cf 0x99e2228267109e) (w 0x1cfc527816f15bd 0xa2c0ac8195146e 0x35406d826715aa 0x90c1368517057a)))) (q (q (q (w 0x1a4c1b8835484cf 0x18540e085450d12 0x303c222842113e6 0xa7c162863115a2) (w 0x90c1358285151e 0x90c6058267145e 0xa1460b8cc084db 0x276c3d68c0b057b)) (q (w 0x108413680b501ca 0x9b61338243088a 0x4400380e5195d 0x99e133842104da) (w 0x334a136cc3f0851 0xdd4245426784ce 0x306429c86150386 0x19fe0f38cf88a2f))) (q (q (w 0x1a4e40e8cc10ffd 0xa1440e8cfb0e55 0xa0634986550502 0xa04442867f131d) (w 0xa06133881d050a 0x30ba142c0f50ffd 0x1dac357c92d040e 0x99c40e81d9050a)) (q (w 0x19fc142c2490496 0x1ffa140c281050e 0x99c140828319fa 0x19fc28f82cc8503) (w 0x39a166c2870492 0x1a4a15ec0b5057a 0x207421082bd0e56 0x98407342bd8caa)))))))) (q (q (q (q (q (q (q (w 0xa1c142826183c2 0xa0405a8421057a 0x171c347428584ce 0xa160cb8284857b) (w 0x10841668261131d 0x22140cb80b5103a 0x9861338281050a 0x4d43b5808b0251)) (q (w 0x1ffc07a80ef1982 0x9861308267103a 0x7640b88bf11835 0x1ffc07a876b0d5e) (w 0x17e440e84450503 0xa02142c2490496 0xa1c2fc824b0492 0x99c40e844504c2))) (q (q (w 0x5c40df4261832e 0x1ffc1438cc101ce 0x108405a881d050a 0x122c0168bf0837f) (w 0x99c0df428181ce 0x306414041bf84c2 0x6fa130c0b50c2a 0x1a244cc41bf832e)) (q (w 0x32ec62081c08503 0x25dc1e881d9045e 0x24b44a986150422 0xa2c12485f9051a) (w 0x20742228655050b 0x1ef2166c1bf04ce 0xb34442892d0cda 0x6fc133828b051a)))) (q (q (q (w 0x2d2c13387df032e 0x99e4ec8ce2837f 0x32fc0dc82c71095 0x1a2430841b982ee) (w 0x1ccc07a880c859b 0x36c06a84450372 0x32fc631451f84ce 0xa2c0ac8195146e)) (q (w 0x99c28f819595aa 0x2cb447f451f8486 0x3940cb86f48cff 0x19fc4ec80b50d27) (w 0x18143f7467f8842 0x111433f836e8d5f 0x334c21086010c0a 0x147e30086050a3e))) (q (q (w 0x35422281b911d9 0x90c133819504ce 0x6c416282bc832b 0x1cc017818f0386) (w 0x2d407280070dea 0x1abc4ec8177197e 0x65466986550842 0x181428f8a8513e6)) (q (w 0x28e44f9418f8c02 0x2d40dc8692832b 0x145a0d8c19513b2 0xb4448981e103da) (w 0x32fc14f82c5146e 0xa2c0ac819502ee 0x90c0d88a5315aa 0x18042228421031e))))) (q (q (q (q (w 0x5cc52a418f8c0a 0x6c63448878832b 0x18040c788830f7a 0x32d20c7c295037e) (w 0x167c2a041b980ea 0x99e52e8428837f 0x70208bc11703b1 0x1bba0c8c2290322)) (q (w 0x13ac6754229862a 0xb462c181d8857b 0x14ca28bc3ab065d 0x2774197451f8d72) (w 0x64c11381ba8cff 0x340c0cc87668d27 0x9c4562891701aa 0x1f143f08693146e))) (q (q (w 0x1a4e0c786551042 0x2e32357cc191139 0x1a4c35746fb8c0a 0x1114210836f031e) (w 0x26340768cac8d27 0xf144c883870852 0x12ac3b68775124a 0x1a9c305852d095a)) (q (w 0x226c35789f71132 0xc3c30288870812 0x222c349815f031e 0x31243ac452d831e) (w 0x1a9e08780b28d27 0x63c394852d1125 0x14b6210844506de 0x1084357c2cd06dd)))) (q (q (q (w 0x14ca296c52d088a 0x32e430889b7182a 0x1ae23b6c1770a32 0x1ae629a8533005e) (w 0x122c34484210ed9 0x10842968615132e 0x2f62296ca85088a 0x19f44cb406d80da)) (q (w 0x9140b781d88edb 0x2242444c26b04e2 0x15b2296c52d031e 0x2d2c296456d8ad6) (w 0x12dc26280128a5b 0x64c2d5853e922f 0x108a4cccc1b06aa 0x14644e547718ee2))) (q (q (w 0x63c296886c936f 0xcbc4e5452d852e 0x27762c88ae693b3 0x1d124fbc4c70fbd) (w 0x26da511c189066e 0x169c1604a3987f2 0x63c296886c94a7 0x14b61878770831f)) (q (w 0x1dc625a84c31451 0x24a412b852514e9 0xae43ac87510d5a 0x136c01d86f694bb) (w 0x1d440868c3708a2 0x33ba01dc4090d86 0x5b40a68ac585b2 0x1d343568257092a)))))) (q (q (q (q (q (w 0x10a4383870b0f62 0x320c63b4b4b8c12 0x24943c484511236 0x2d6612d86f90dfe) (w 0x114448d8c8309b9 0x1e7c3d389250f12 0x179c5ac44dd8812 0x182420484dd14ea)) (q (w 0x12ac25680cf0572 0x16da5acc18f1462 0x23ec10e83870b2e 0x1e240b6816b029a) (w 0x1eac3d3853b0d5a 0x874678459781da 0x25ac19e844a971b 0x8f45c6814d1546))) (q (q (w 0x174086433d84b6 0x2d2c361805d81da 0x2f66204830f10ca 0x187421587070075) (w 0x432607c4ab0812 0x1c041bd86c900b2 0x14942288257066e 0x1024607830914ba)) (q (w 0x18745ec8a310c12 0x1a3422345258572 0x149407488990d06 0x18745ec88c90912) (w 0xae445986831222 0x111a292c68d031e 0x226401d8c1581d2 0x2f6429286371252)))) (q (q (q (w 0x1874518842b0956 0x102465888b31222 0x1a34341860904a2 0x63a01dc18f0572) (w 0x165c26e4525819e 0x12542558317067a 0x14944d8842b0852 0x24944ac878905f2)) (q (w 0x1e7c3d287a70d5a 0x182420487af0f56 0x13760c785650572 0x2d6407484471139) (w 0x159426e861d1176 0xee34686830076 0x1e9431d88430a4d 0x182c48885650f5e))) (q (q (w 0x182401d85db0bba 0x63c15c868d0d06 0x12ac0b6833c8077 0x1a64215853b092a) (w 0x1ab449287890a4a 0x1ebc3d5879f0f4e 0x1824204860b0c3a 0x1594443818f0572)) (q (w 0xa5444c889d067b 0xee34686830076 0x22dc5ec8a851195 0x63c06789130c16) (w 0x2a144eb44dd8d06 0x96c38089910852 0x182420484dd0bce 0x137601d818f019e))))) (q (q (q (q (w 0xbc432e8197176d 0x182c2048451066e 0x14ee0cb82848a4b 0x1d0c492893b0a49) (w 0x182420489d70852 0x94c3a14525819e 0x94e3048429130e 0x147434b8b8d0dcd)) (q (w 0x1ab43c4825d1052 0x3b43a687490bd6 0x1494214825301d6 0x18242048a8513ae) (w 0x33c489860b116e 0x1a0c01d868d121e 0x63c26e82b1056e 0x8742ca835c8a3b))) (q (q (w 0x1e244b5810d08a2 0x159c3658925078a 0x1bec3a687430e92 0x102446589d70852) (w 0x1824542860b116e 0x178c487818f019e 0xe1a1aec9130c46 0x30541ae452591f6)) (q (w 0x137415b82b10a3a 0x63c01d86830d1a 0x226a1aec03b1136 0xec1ae84dd852a) (w 0x22c0f0812e8077 0x17e41438cc1026a 0x3d43998c1b185e 0x20ec0cb853b01de)))) (q (q (q (w 0x28c42548a85088a 0x63c34187ef101a 0xd76074853a8117 0x224a045c08b1125) (w 0xec47f808b052a 0xc245b5403b88e2 0x1824494839314ea 0x1d4435681d50572)) (q (w 0x22e06782b90eb2 0xc940e185c70a71 0x14e20eac07302f2 0x30a228ec179064a) (w 0xcc28e45398676 0x62019c179064a 0x1c0449286c91322 0x65c60d40198df2))) (q (q (w 0x3d4421c5190b2f 0x182c0458cec9177 0x2dae20480e90c3a 0x11145b588bb1009) (w 0x30cc2c64b6b831e 0x1ae429a8533075a 0x12a412b815f0a32 0x1f842d18a310032)) (q (w 0x146c30482510842 0x2dac44380e90572 0x210a5b5c18f0c16 0x1114421cbff00a6) (w 0x29d25b5cb6b113a 0xc242b18429141e 0x283e30485350a66 0x6412b815f0a32))))))) (q (q (q (q (q (q (w 0x182c30e85a3176f 0x146c30482510812 0x221c074818f0572 0x2dac2448aa1113a) (w 0x305656e8ce696d7 0x305260bccc113d5 0x1fec29d4c15852a 0x140414a8445182a)) (q (w 0x1fee34686831542 0x146c3048409176d 0x187430588870572 0xf144c8826c976f) (w 0x57c12b86f90e02 0x3ac0768519141e 0x168c51884ab176e 0xae430482510812))) (q (q (w 0x9b630e8887031e 0x8441098ac30895 0x1be44bb8337124a 0x6cc12b85410a86) (w 0x14645428a0f02be 0x222c40082b90812 0x187444c826d019e 0x2274561c18f0c16)) (q (w 0x1a0c01d8b6b0ff6 0x22ec40947fb8d1a 0x226c2228295150a 0x2ede14a853a9177) (w 0x226c45d884b088a 0x11c401d86830ff6 0x111441b853a8077 0xa34336892c8a77)))) (q (q (q (w 0x1f323fdc19717ba 0xcdc1bc88bb8802 0x1cc1848a5d08a2 0x33745ec88c3181e) (w 0x1a3c47b880b0c3a 0x22a415c86090812 0x3a40c78a310076 0x23cc2b28b5880e7)) (q (w 0x22a403986550d02 0x23ca039c0e90076 0x1ab434087ab0f5e 0x176c305825b11ee) (w 0xa5429d45db8bc2 0x14ec4a5880a8a77 0xae42ed829500e6 0x22440c786090076))) (q (q (w 0xec1288cab11da 0x2a7c1814073831e 0xec03988f48bb7 0x33740ea848a80e7) (w 0x1114210868f1016 0x252e66e880a83ab 0x122c5ac85630a3a 0x75432a8b7911e6)) (q (w 0xa54222842101d2 0xec45480731542 0x7543fd853a83ab 0x1da20eac03b052a) (w 0xa1c1b8824b0066 0x14c130866d1836 0x14640cb8c090ff6 0x182c47b8b79199a))))) (q (q (q (q (w 0x944222842103aa 0xa5428d803b031e 0x96a019c0731542 0xec44840738032) (w 0x3d439c40338066 0xcc47a41d581de 0x25aa019c4710076 0xdba01dc4ad0956)) (q (w 0xa543fd426186ae 0x14761fb832e86df 0xa3a29dc6091731 0xcc3de4a5d85c6) (w 0x314c19b8b6696b3 0x11140df8c1b0a86 0x22c28c8a0f0366 0x102415c8bd91126))) (q (q (w 0x33c30e860b110e 0x2d643948357031e 0x222c24489688117 0x63c0458a310952) (w 0x2d6444e8b590066 0x22c5ac88008117 0x158c2e5862c8117 0x286c29d85eb0df6)) (q (w 0xd5c06784091126 0x1ef427685af1042 0x2e422d7c18f0066 0x16bc44545cb8912) (w 0x172c0c787bd0572 0x16be045803309da 0x2004045829516f1 0x1ef444d408b8b5e)))) (q (q (q (w 0x22e04580330b5f 0xc3c37d85eb0a75 0x33c20488990aca 0x18b6276850c8b97) (w 0x227444588010912 0x226419e8a310952 0x63c15c80330b96 0xbc08a812a867b)) (q (w 0xfe4197802b1636 0x13b428787c51472 0x12a43f0889d1002 0x22644498a3104da) (w 0x63c019842106ae 0x22745b58ac284db 0x224c44584891752 0x22c5ac833d04da))) (q (q (w 0x14ec2f38bd88117 0x9b630580cf0812 0x2244019808b0b5d 0x5640dd403396b2) (w 0xdc40e0408b82ae 0x222a19ec19712a6 0xca2d7c89115d2 0x8a4213403388e2)) (q (w 0x8a630489510852 0x7622e5c31519a1 0x2113c22d044e 0x19c35886cd0d4e) (w 0x1d3415886ad1052 0x19e30484290a76 0x19c18a83170d65 0x33c11486c3021a)))))) (q (q (q (q (q (w 0x179c1298b4a80cf 0x8fc2e582538bd6 0x1b9c2b38b8c8d63 0x20a434f8697070e) (w 0x1d3415b82b10d5a 0x172c30484290a76 0x19c3c280eb0a77 0x68c20486b10452)) (q (w 0x63c06780330c66 0x1d44652810c80cf 0x109a2e5c0ed0d86 0x29fa359c42905ca) (w 0x18c29246fb8d3a 0x1c9c1af836307c2 0x102461f84290e92 0x1c74632406381d6))) (q (q (w 0xd7e17284b10b26 0x1c6c12b83e31391 0x197c53f82f105e6 0xc541af83850c46) (w 0x1ed424a8429061e 0x1d5c35689510f12 0x24fc3ac87510eaa 0x18cc3048409186e)) (q (w 0xbce0c780cf0066 0x1ac411487850a75 0x23ec3b084b08453 0x10242148427062e) (w 0x16ea258c0cf0c12 0x96c2ef8c1f05de 0x1ab4492893b0f12 0x12c43a687430e92)))) (q (q (q (w 0x8a42c983810c12 0x33c17980eb01da 0x10240c780330c66 0x62c10e81fe85df) (w 0x112c3758a7f0782 0x1ab43a986d5092a 0x1edc3d980010d3a 0x8f4129865b062e)) (q (w 0x8a42c982ef0bce 0xcc31981a30812 0x3b4075818f019e 0x29fc2f7418b85e6) (w 0xc3c21384950632 0x182421483170d3a 0x249463d844a83ff 0x23ec38f81ff0df2))) (q (q (w 0x1024214830f062e 0x3b407580cf0c12 0x1bec32f41ff8c46 0x1ab449d84951052) (w 0x18240ff874d0e86 0x188c07680eb019e 0x16541f1825e83ff 0xbbe3758a7f043a)) (q (w 0x12540b585691149 0x23ec34e874105de 0x8f4129830f062e 0xe141c181ff0bd6) (w 0xbcc07580ed0316 0x63c06786090812 0x164c15b8a688317 0x10a41cf82e506be))))) (q (q (q (q (w 0x1d443ab89510f6a 0x102461b893f0032 0x151a00cc0cf0c12 0x131c4a142f386aa) (w 0xd7e15781328633 0x17e412481bf03b1 0x95a1c0ccc1051e 0x25e44a887071996)) (q (w 0xc74638864a870b 0x18241c243c18b02 0x195c5a58ccc870b 0x24242da833705ea) (w 0x24943c485cb08a2 0xe8c3a1874912a2 0xb943778429073a 0x182c45486090812))) (q (q (w 0x94465584d909b6 0x19f434388f311ee 0x63c01986330d12 0x12c6222826085cb) (w 0xcdc25880671999 0x254449285cb08a2 0x108417284270e86 0x182c45486090812)) (q (w 0x32ac14a84d909b6 0x1a1c47988f704a2 0xcc344818f0cfa 0x5cc03a81c280cf) (w 0x18c11688ed1186 0x3b42248c170452 0x1f3403380e901d6 0x22a441b86090812)))) (q (q (q (w 0xa5426c84db0c16 0x23dc40582511956 0x1a2433e868711e6 0x22440c780330c66) (w 0x3022033c0330d12 0x1d5c3da8a630b22 0x182c45480191236 0xa540c5835d11da)) (q (w 0x20dc319818f088a 0x182c34388f31152 0xcc344867d11ee 0xcc344889100ce) (w 0xb961608b1680cf 0x168a1aec3e10ddd 0x19c12884b18f7a 0xd5c3544525831e))) (q (q (w 0x326a29dc4450842 0x12a43c84569991e 0x10a421383091436 0x177e304897912a2) (w 0xcc3de85691121 0x2c5a2b4c4d700ce 0x131c17245ef898e 0x112c19b8b230fc2)) (q (w 0x224441085df0ea2 0xd5c20487bd1132 0xcc0c7856905cb 0x15a6292860b00ce) (w 0x1ef44488a991115 0x15a603385690bbf 0x158c1ee82f50b79 0x1e2426386530a1e)))))))))) (q (q (q (w 0x195e03387bc85eb 0xabc3a482f50fc1 0x1024187826d0852 0x19c292856909ae) (w 0x221c0c786090066 0x2d5454142f59122 0x6d40c985ab07b2 0xcdc3a2853f036e)) (q (w 0x18c22841b58a32 0x254449285cb036a 0x63c30484090e86 0x19c30888870b5a) (w 0x221c17a88930d66 0x195431984090cae 0x15a426c84db0c16 0x63c30480330a4a))) (q (w 0x189c165864e80c7 0x14c00781d30e96 0x306c1a889770422 0x16040d987450a82) (w 0x12a45bd85350b06 0x111421484270612 0x6d628c86110812 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,85771705958532),(12,95044010419391737808346928526521908301798164681629718),(13,881448370804924729784841445381),(15,130868728892618215167950853),(16,62871669684270893469147278),(25,9297920179767735935061),(27,56830500705233119050761780671291883527),(29,2535563671855448907461402672087084),(35,1017931726776090792),(38,113260906021007),(43,59847953106111429574983815),(46,10330573045878212427783),(47,812120101089538250969568321543),(49,3428041691827482358682263512326217),(51,77679719387175579315527765),(52,968366839288701063),(54,905324691513966727),(57,10779868162833264507387077050116092763161315426324),(59,534852968530387162199607001220),(69,101166882300067),(71,139103322169528),(79,125355601207437),(89,130869245464505973024653331),(127,117659959279767),(129,104465887043719),(139,6420241645857810899091),(140,9224371956933029240979),(141,8191196642473344655502),(152,7564052382712138514580),(155,67405731727066671241920652),(166,419247152002633912475140212974032112369668),(167,954875284611965093),(168,9445872508951267483824),(169,68629589690348594783820115202735226930),(170,26643038307),(189,828761848849604741),(193,810742502202318980),(194,1026915284316102788),(195,1026919682631049348),(197,1884585852326638604786653478904710339846905922),(198,161631296610310),(199,6235476935654773530676),(200,8892159402078049992839),(202,1139536614974136489),(208,819750800968704134),(216,141304224186420),(218,17075286185774095950475023647796221157711961328538642786459668),(220,8892235968219517862033),(222,779215655408902277),(223,132506319184038),(226,138554573168781),(228,1806001728584532012),(231,102266125492391),(234,9297983259302731743356),(235,8412562077158187901096),(236,102266259734690),(238,130870204740245898366582796),(250,14093884496544902029359),(251,33853834064321745236099138),(255,11601985134577262204703626468414933731049912811543),(263,860283745827127432),(266,1085468127255584913),(269,14610330271413866733609),(271,10920940921525658525704),(272,119688268305299409180672066),(273,1441220607819104301),(275,837766848812695697),(276,52250997303292257036775078070266351319925335960762496370339889158),(288,19949416080169151068422148),(291,544758000333941088814342766726),(295,837771247731761301),(297,95043462222461016532348800944655111223510961041342470),(299,1387141674136010772),(303,314470926191642825358326612016),(304,1008923978503749705),(307,287228688618555570703380414472),(310,172881056715522163287716067676817388437557),(320,1139548159779242141),(322,628938224277548633086399627414),(336,1135011022027194523),(340,124258908332187),(341,13356032126),(346,11363757363134139375652),(350,9335137992517053178015),(352,1139514621251829917),(354,1139514621721690274),(358,16980385976),(359,138551150149788),(360,9335119980315284979874),(361,2576168112700828905866535981408297),(365,1801509124409081902),(368,633902378359572659780545953951),(370,2854839779249578764458157389909603383884816404),(372,1153061709319364767),(373,76774980719648479999344782),(375,4505207890708114223730585855803007493791498284),(377,71939425159275335990427782),(380,1531272257522393141),(383,1022440824767094985),(384,887298196832829572),(385,896305396087570564),(386,950348591616016516),(387,124804368744580),(396,9408979012004332454045),(399,972890232943943813),(407,954875284611965060),(408,1026932878649892996),(409,1026937276696404100),(410,1026937276964839556),(414,68312315600479230769889449),(415,1468216364308684806),(416,1468220762757849094),(420,8191327264457543311495),(426,963883583378350214),(429,824257696312033332),(430,2515298597341651348065471387213890),(431,990878239617548349),(432,17114734818),(439,1157565304249065622),(448,72844532914822791717707926),(450,4649841501463635461889897146413960515029188614),(451,15053020595190753755202),(453,923326993851793540),(455,932334193106534532),(457,15384967403578830848053),(458,986377388634980484),(459,119860593524899),(461,114861087508177387602452557),(464,32519705027659348935003224510071125509804759826468),(476,13577312602189103489072),(478,31240913386211104014563692413477289565943922614276),(479,67798375979971741657494453086925111358),(480,9445872502353862172873),(482,124826276857160326758129737),(483,118211460276420),(493,1085485721589112977),(518,262468981064678267941168398340),(527,981902380739747986),(530,12544200349672429617172),(533,309521885785468468857410125844),(534,1842030525603495980),(547,9372026954522373202070),(550,12617996333166656798742),(553,11363716813695129968693),(556,107598678076773038303895588),(558,881506399244266231986032812052),(560,122608969900183),(565,67103315980377507874783391),(572,118211795820694),(586,1387164214124453908),(593,628941247698974383220349649038),(599,32039965719555534293139522),(600,1153020471995441173),(622,138550881624188),(634,9445881522746920722591),(648,9445881507353825247391),(651,995412079304810628),(654,72846082621492610465308804),(655,69219342056131922356371588),(658,51081027056884454653599765),(662,19275996696640531701791573239889805385),(667,71335072983970160288530573),(668,17614096576439607659686152916426702852),(669,1153044655748325449),(682,1720444884563615838),(683,15237542093418975084594),(685,2292182188181463838263381710028846),(686,20771662175345689855908208085115224137),(687,11363649245956354228265),(688,1144052860663316666),(692,418462120805779408644152680533),(694,2535581007852476998544656895000622),(697,1153060607592603709),(708,1135039063399366828),(709,1080994217999302828),(710,1135039063399170220),(711,1135037413527748780),(715,8338892201600419700870),(716,1648379043718479918),(720,9445881516149314142367),(721,100067638419477),(725,1144046262788145326),(727,140749837877320),(741,125732639067887431091126279),(745,107598382910851808959569961),(747,107598567378292547061915721),(748,9445872508951536042172),(749,60150848751903525773131908),(751,17181253704),(759,633901773564549388352082952349),(780,140751985369257),(783,14020088509751603454037),(784,14020088509751603200059),(790,9445881507354093748383),(792,105015844151461),(797,3449189),(799,9482765988852080984242),(811,55314591724304939583463509),(816,1720444884026638398),(817,115154464449364470646194244),(819,1153054011731583152),(820,140204712763580),(825,1153061709118578910),(829,77078245444448234050519202),(831,626466879220458551021313228932),(840,1751936540138848260),(841,1544783052176261128),(842,126033542186047456325828627),(843,1787965337157812228),(844,37782326460230224746815508),(845,3285263),(846,1823994134176776196),(847,1842008532686258180),(848,7748447747163028619411),(849,1032474637598514425730978979908),(850,1153061709319749822),(851,8782981583767186716637715365003283),(853,128452353101016640017170444),(854,3547445),(855,1139528367697625272),(856,778596042526400647433333745192221582985100354974784847878),(857,462804624399432961022219696049981726670868),(859,3219725),(860,8449626715836416032917),(861,125732343802867218601263118),(862,14352044320389790793794),(863,3318037),(866,3449113),(868,3514649),(869,3547417),(870,3219739),(872,3318043),(873,3350811),(875,3252519),(879,10920940906132697063462),(880,10920981438529343397926),(882,2576175540341064627155385100779568),(883,1783483730447679532),(884,14499618272979467206722),(885,1819512527466643500),(886,1013430876867567764),(887,37480611536681379444654146),(888,14942340130748496445506),(889,9408974517204422500559),(890,6789217063577542893701),(891,262470492037476336092599304198),(894,118210855526472),(897,7674633757517367353480),(898,841837009926021082789779775561),(899,126033763704625420093005844),(904,3547457),(905,3318087),(906,68915560935102388437680260),(907,14020088513050675290157),(909,3318097),(914,3023177),(915,3481929),(916,16175079608),(917,139650795937950),(918,80273342496875),(919,756685010740740136),(920,14610298737421724516418),(921,1026900988382969956),(922,900800198816596040),(923,954843394345042004),(924,1134987379439861884),(927,1143994578694602878),(930,15369552038),(931,2793769),(933,68009604521225754697244822),(935,2810153),(937,3449175),(939,3514711),(941,1062975419295572101),(942,191323345494095),(943,1080944183911415920),(945,1032479776197398126353701290061),(946,963850593599782998),(947,100065357119620),(948,123155101302916),(949,810728206269186100),(950,140204712566953),(951,76773578771606326192816276),(952,9335065932723052249140),(953,3481957),(955,257522057164172478927826354196),(957,633901773527669423098173825172),(958,2271899778577775274351287710793772),(959,80274013601924),(964,3481969),(965,855785096552480918),(969,34155880916661281571020838),(970,12101519022650443767849),(971,126034354072493372836585513),(972,1148550408345911464),(973,419247152002633912475140212974033521770502),(974,68915560935102388437680265),(976,3121449),(977,3791284591385592259339281184908107224923029508),(982,117658348609669),(983,14020088513050473963580),(990,17181368489),(991,100616253898804),(995,9445872513899875238061),(1004,1062975420973654229),(1010,77380587633869427754893516),(1020,940942028867007175288410374204),(1021,9482774972959041069206),(1025,86871217586308),(1035,945889557857576023181557948438),(1037,8412688192242479177875),(1039,972895730300788883),(1041,93393799624234754296659988),(1042,1080968925809049744),(1043,77075810226508334890238102),(1044,93091568209844249846513669),(1046,19275915537287626663686616996913905672),(1048,2353017036080536666313911580565512),(1049,65969876167093161339265914265216925700),(1050,1148557008301703343),(1052,1535760461839237140),(1054,348491185633594428224532265017248030425108),(1055,1153060607526084765),(1057,8449572666042677010583),(1058,1153060606586691772),(1060,140751985369269),(1062,71335072983983906331623621),(1067,19184711032891505523332663980664266961031075053439872334348292),(1074,126034243333491482144768053),(1080,98966516506685),(1087,959367336615452819),(1092,56826302738953897734586516),(1099,10330573045879017725960),(1104,99135754527527676485861417),(1107,846777897163571333),(1109,68916889132195395157598356),(1111,564567155771016743521914953876),(1112,15975348768584749056008),(1114,1026940575633997924),(1116,10921224649951651635236),(1117,132506185244873),(1118,1130522268155822230),(1131,981901280825409620),(1138,981902380337037398),(1144,1441214007326769193),(1149,1842020080779714564),(1154,14020088509751603191861),(1156,7464233777429623072604258356969520),(1158,1144034165945630846),(1162,855785096552554646),(1163,1013431426018943123),(1164,14093884498194169839678),(1165,103367511432038939215175702),(1166,779213455781740692),(1167,7708157486397560813708492415868996),(1168,1720444882952806462),(1169,3416421),(1170,3383639),(1171,2810185),(1172,3416445),(1173,131401304367238),(1174,15973376166),(1175,66498963570875804693971084),(1176,1013432525396541492),(1177,12617996333166656643094),(1178,1148557008368713906),(1179,1153061709319864540),(1180,102762974726247580644745236),(1181,3383679),(1182,2535603292889062655211326757535792),(1183,2576153250166027710283027342082068),(1184,3121473),(1186,17114833112),(1187,3121461),(1188,9408668240539762811030),(1189,123157584470148),(1190,7221379649562506678158902086107156),(1191,130857253134511),(1192,3416405),(1193,124258102993065),(1194,169878707732528),(1195,972895731106521238),(1196,3449173),(1197,1013428127752511638),(1198,103367511432038939215151123),(1199,1657386792460812336),(1200,8302007727800893153481),(1201,140204713017532),(1202,3137857),(1203,1148557008301686972),(1205,262470492037476332793191841836),(1206,846777897163399315),(1207,9482775003198496850098),(1208,9335025395928627650708),(1209,314474553079768617940953825316),(1210,16175079639),(1211,1144046262788087982),(1212,3416373),(1213,9445872508949925167261),(1214,102762974708233182135222292),(1215,1153045214430691535),(1216,12581201904967103053844),(1217,2352977417163207235219136799080468),(1218,6896583820305423996690734640431124),(1219,19275915559573569796066474858350149652),(1220,130855172759721),(1221,9334881264245931221140),(1222,1842018981268070406),(1223,1148522920622260386),(1224,3514709),(1225,217903139613466041255649902612),(1226,17114833080),(1227,17181352105),(1228,628946083845042262299332911238),(1229,10920940906132697063460),(1230,9335052421375286984858),(1231,140204713033950),(1232,905324691983769735),(1233,1139548159779184797),(1234,9445746394416664862917),(1235,309521886338974361763887595540),(1236,1017935026519163058),(1237,8449599696438547423365),(1238,1157563659545469103),(1239,2097241),(1240,309521886043754414385807376404),(1241,10957888430329154650148),(1242,1153060605445120093),(1243,1135039062862299332),(1244,1031448573777617060),(1245,1017933926738911410),(1246,118759471087784),(1247,115759001083088888255889430),(1248,115759001083088888255889478),(1249,3449161),(1250,9445818456959444689053),(1251,1032535084037082625523725967380),(1253,9298240002969432588484),(1254,76171182140342292813521032),(1255,3449129),(1256,8302007728900404797638),(1257,15385147574505182036028),(1258,76171182104325592368906373),(1259,9298185943824139460677),(1260,623994323798635252136325742724),(1261,103366375415941),(1262,15369551983),(1263,13134550210372281212969),(1264,107598678076773038304157764),(1265,3481897),(1266,1126024165750956215),(1267,7969930299079092478085),(1268,10920981453922841731110),(1269,7010587001310781128854),(1270,9334881264245931221125),(1271,1139534965237235890),(1272,14020097521899197399100),(1273,17181368501),(1274,846777347407683732),(1275,1139534415615393844),(1276,9445818464105330745517),(1277,1153054011731607725),(1278,17181630677),(1279,77380550699847784177729740),(1280,833265998501306502),(1281,1148555905367113890),(1282,10920981455571303841800),(1283,14020088513050675388461),(1284,3514697),(1285,2695465),(1286,102762421323925919114084425),(1288,99135643847059385736527913),(1289,549700692219197857197899096214),(1290,1013430327178879174),(1291,8412616116498780954676),(1292,7748194942241508022846698342170668),(1293,1026930678417760325),(1294,999917878961823879),(1295,120960709206164),(1296,846777897297813668),(1297,15368511527),(1298,1126024165952250003),(1299,3547433),(1300,981897982156111924),(1301,999917878961578119),(1302,544749234625593171526932471956),(1303,100617461989524),(1304,563000536862466101),(1305,1013430327178879177),(1306,1080989261941514281),(1307,851279847053607069),(1309,9408830389920510238877),(1310,125909249663140),(1311,972895730301067411),(1312,14942254549157745410052),(1313,109960826789897),(1314,900812295524917382),(1315,828761849185280148),(1316,1387155418031472676),(1317,98966516178965),(1318,19275915527383199544317861489042161672),(1319,103366375415972),(1320,92368641007625),(1321,9408979019701920481437),(1322,1139536614974136484),(1323,9445881521098324426911),(1324,6896586310089920511056635331493908),(1325,1720444882952634419),(1326,6752310067929776644246),(1327,56829324592897151149932293390135394391),(1328,1950105371452784676),(1329,14093884494345342246999),(1330,89766579425510451889864712),(1331,9445746397715736682641),(1333,1153038616421261446),(1334,1085493419445952713),(1335,122060220833942),(1336,14295834808),(1337,1031448573777313925),(1338,14020088513050675347509),(1339,89464237222577360865640456),(1340,7674638263315883761806),(1341,14020088509750529458227),(1342,102762421305909871135719444),(1343,1819524075560099884),(1344,125732639067887431091535894),(1346,15101141176),(1347,1139543212849496240),(1348,9335025395925070807187),(1349,114852565098911132782731356),(1350,23576710133423741717233668),(1351,76169374120719644240347284),(1352,14564270262),(1353,14564384950),(1354,990910679572062229),(1355,963886880570155060),(1356,17181712585),(1357,936857034120347781),(1358,17181712599),(1359,896317493198864519),(1360,14497013929),(1361,2576128491667288936085707345477676),(1362,15101255864),(1363,15167963207),(1364,15200626083974682902576),(1365,9445746394416664912029),(1366,9445746396066469306525),(1367,7674750854955835465861),(1368,124252263604263),(1369,132506252411064),(1370,855785096552530095),(1371,8117504253864033755205),(1372,75564874335441879278280861),(1373,1013431976379195542),(1374,8117414171977157157012),(1375,9445872513900143747260),(1376,15167725703),(1378,115464222261428491102158895),(1379,2576175539736601708340870654853168),(1380,828762948696719495),(1381,8191210148874180280465),(1382,77078356079855239423131810),(1383,8449437547608159715461),(1384,1076461478293684399),(1385,69218825511269061470101669),(1386,828762948898250902),(1387,111527244178577625526616072),(1388,131951059410985),(1389,1017928977191755954),(1390,8191183131675536384150),(1391,77075810226509984157679766),(1392,1080961229026295973),(1393,828762948696924319),(1394,103367511432038389325045782),(1395,15973785798),(1396,140752589496504),(1397,14430052536),(1398,16980385993),(1399,1711506404651393084),(1400,14020097521898996146236),(1401,564567156693471051244407005341),(1402,9445881522747390484639),(1403,13134604256868827963428),(1404,16980386005),(1405,107598678058756989990314020),(1406,77380587498732848476881044),(1407,130857052070089),(1408,238048428654640),(1409,108312969494662),(1410,855784546461147286),(1411,209461126332464),(1412,10920940921525859852293),(1413,140203907399846),(1414,13134604256868827963460),(1415,8892262985418564313228),(1416,65894390187793823386845316),(1417,1819512527466668073),(1418,132506319249583),(1419,77380587593326033978753186),(1420,9261292448533922095272),(1421,1013429776952729733),(1422,8892262976071775912072),(1423,139104395649205),(1424,8412562074958963245224),(1426,8892299018614703702167),(1427,99139185693987378546917384),(1428,8412697195593711812805),(1429,564566552341255224669725327508),(1430,139103321907381),(1431,103366442524835),(1432,972895731106103431),(1433,1080983771162443888),(1434,7969930299079226695815),(1435,1017922379652071558),(1436,8892303531561723240583),(1437,972891882211819653),(1438,68916741666351189388239046),(1439,14056991008397483425854),(1440,1144052860663341242),(1441,8191327264454925795460),(1442,14093884498194169970782),(1443,1148557008301383839),(1444,8892267488468435869836),(1446,68916557090809215412502669),(1447,77380587633869427217891501),(1448,17181614281),(1449,139104395894985),(1450,1144046262788169902),(1451,936845489248256133),(1453,130857051938942),(1454,17114710242),(1455,4564077015301645584507787325751447),(1456,981886983952621719),(1457,66498779297098099254927508),(1458,140202833797304),(1460,9445872513900143747292),(1462,990912328840544404),(1463,14093884494345812033598),(1464,1085493419445756077),(1465,77380661434355418943291554),(1466,16980517048),(1467,15839568036),(1469,15839568068),(1470,14093884498192559169598),(1471,824251100920078376),(1472,529893954154155098527631556742),(1473,125907370434695),(1474,1031425482019979399),(1475,828762948696793223),(1476,1022438075987951764),(1477,633902377326298265033976938658),(1478,13577375657532561621039),(1479,8449437547608159789189),(1481,137454323122354),(1482,563012082606710825),(1483,990910679573217413),(1485,8117540287063193264261),(1486,9335137992517187502225),(1487,130857052004553),(1488,8449626707038980866180),(1489,972895730502500488),(1490,2474746160557239841457292339200020),(1491,972894631594926228),(1492,17114603736),(1493,16175079640),(1494,8302007727800557535380),(1495,999917878962176135),(1496,122060220833927),(1497,69219342056134121580953732),(1498,71637304344289428509073540),(1499,9371909860381366173846),(1500,8707894651363075236021),(1501,8302007727800892760212),(1502,8302034753247350726857),(1503,990910679572709523),(1504,76473450452709699627679912),(1505,15369535652),(1506,8302025743848535875743),(1507,8302034751047790600349),(1508,130857051930663),(1509,123709890953425),(1510,16980386008),(1511,13577312605488242360361),(1512,139104395649193),(1513,1031442525658202280),(1514,16980517080),(1515,129757741613093),(1517,999919528296767638),(1518,828762948696875158),(1519,8449559153044570308740),(1520,8892344072204908527752),(1521,828762948092854408),(1522,125907236102277),(1523,2150158273491421285300415744196626),(1524,9335065929974743187652),(1525,3910970977696532979718),(1526,98967322140813),(1527,262463237744553761983627837444),(1528,7416419872882549883013),(1529,8301958157414907936913),(1530,1144046262788145329),(1531,17181712597),(1532,887308094182588581),(1533,8707894651363075195048),(1534,9335137994716076212392),(1535,125907370434729),(1536,959367338091905181),(1537,1013429776953188487),(1538,77380587633858430155210914),(1539,1071957878666215574),(1540,130857253134505),(1541,855785096552530089),(1542,12618469214426132832278),(1544,1071974923109998775),(1545,1139536614974202029),(1548,17114603704),(1549,1017931176953036934),(1550,1071978769319706748),(1552,124258304204935),(1553,118210990366889),(1554,123159933731020),(1555,15839567941),(1557,999917878961954963),(1558,93091568209844249846685716),(1559,828759099802173573),(1560,954873083440341032),(1561,1067474069576982676),(1563,12618104422856248696854),(1565,124259243729031),(1566,1067476821644869837),(1568,963883583378350217),(1569,89464348029142593159110664),(1571,10330573044777358639112),(1573,954875284611965077),(1574,8707894651362471149736),(1575,819750800968704151),(1576,9445818464107209957521),(1578,1013429226996031622),(1579,67103352950426848959185046),(1580,855785096552554662),(1581,9445881521098324369567),(1582,8707894637619850805385),(1583,10330573045876064944135),(1584,807226369961993509482862608425),(1587,7748727257969816292311925057536079),(1588,1148550411231617183),(1590,1139534414205665352),(1591,89471357805394803795492870),(1593,15168225319),(1594,8892344072204908544196),(1596,1008906933053309060),(1598,76473302878739515617616004),(1599,124258102993031),(1600,118485651263122198826647558),(1602,1387137825308483604),(1603,123315119627687931564097602),(1604,14093884491595489198127),(1605,139103523545188),(1606,139103053611080),(1609,13577312604388730732585),(1611,1135039055814598697),(1612,119860593524918),(1614,1135026966690889852),(1615,9298172442926567202940),(1616,1085493419445690537),(1617,98966650396693),(1619,940927521757207821935511511076),(1620,1819512527668027438),(1621,123157382602773),(1623,101167217795220),(1624,1080962874132307989),(1625,932355636938809480),(1627,881451091183207301929778053156),(1628,125907236200617),(1630,626464157218677831915835392145),(1632,860288145685758111),(1633,42041440018426925176632527580682174612),(1634,9445872506202152607909),(1635,1148541065248735391),(1636,140202833862838),(1639,76170628652454438862200956),(1641,828762948898201750),(1643,6641507992001781465140),(1644,619027450555899340452879679642),(1645,39380732392164213492807023958786867208),(1646,1008906932516479108),(1647,7305734904839322779780),(1648,255945842735248666623579872223413935162993692173844500),(1650,115457101795695841719599151),(1651,9372026979261384868009),(1652,8302039248048468779060),(1656,111225861386506744799559727),(1657,828762948092846230),(1658,1387143323403452436),(1659,812120101274010197505650245700),(1666,139103321907369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1458329,get4 s1458329 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1458329 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ac1ec82d50291 0x6642c889990cc2 0x3a419b87450a7e 0x249449d891b0896) (w 0x224c28c81b50e86 0x221c44888010316 0x102422280630cae 0xcc0c7860904a2)) (q (w 0x1494305865500ce 0x18e1ab85690b5a 0x18e03180670bbd 0x301425a84c31931) (w 0x189435285a5106a 0x22744108891183a 0x22440c5ccc90c66 0xcc0dac7bd113a))) (q (q (w 0x193a019c06300ce 0x16944cf40638582 0x57c52c42cb89ee 0x59c187898285eb) (w 0x260421344c38c12 0xf3c1e4850e89ef 0xf541ec82ea8a4b 0x128c3a245698b52)) (q (w 0x158c22e46578426 0x261c2f584c28d53 0x19d41ea86a48987 0x8343a246a58c4a) (w 0x261a37dc5ab06aa 0x1a4c48d471d8bd6 0x112c51181aa8d27 0x1be437f892513c6)))) (q (q (q (w 0x6bc36b821a8eab 0x16442dc479198de 0x1a5c29f85630436 0xc4419b83590ca6) (w 0x24e4214844b0952 0x289c4a889250f1e 0xabc3c886dd0db6 0x1d545248257047a)) (q (w 0x3b428c86090812 0x33c032869301d6 0x59c18784c28437 0x1dcc22e43118c12) (w 0xd663a687490d5a 0x194c35689230d51 0x113c25487590ea2 0x182c3048409127e))) (q (q (w 0x10a442b845c8987 0x1ab44a889230f6a 0x1d443ab806100b6 0x102422786930eb2) (w 0x1aa630580cf0c12 0xabc3ac86ad04ad 0x59c30584c31236 0x95c2b9845c8987)) (q (w 0x1ed62ce85448eab 0x284a41acab903b1 0x66c32b48a587aa 0x195c45285aa8caf) (w 0x122444546579982 0x79c0c148a59122 0x250e2ce85ce9237 0x20a24b4c59d0b91))))) (q (q (q (q (w 0x208e30480d11046 0x208a4c0c2130945 0x182406883170e3a 0x14c463e853481a3) (w 0xc940c085348e3b 0x260e02885429047 0x2f924ccc5a70a81 0x17c438e49c9864a)) (q (w 0x109c4da845c941f 0x18244bc89511246 0x81e103894e88bb 0x29a4dac00b166d) (w 0x66c41a4a39812e 0x26042a14a59851e 0x92413a892d03b2 0x313431e8a591303))) (q (q (w 0x162c3284a698a32 0x2400787349507 0x153418847358026 0x1ed61a287b49587) (w 0x73e0ec81cf1331 0x193a4ccc2990c21 0x9f43da4b238976 0x1fb425d8a59184a)) (q (w 0x1d343568a490476 0x15ec2548641084e 0x190641b857d1982 0x2c5c31383451849) (w 0x20dc2bd86410c9e 0x30941f489688af7 0x193431387ed12f6 0x32ac0b3880b0af6)))) (q (q (q (w 0x184454c899910f2 0x29621f4c6050812 0x15f40ec457b9982 0x18a458a86530c83) (w 0x25ee32787b58be2 0x18444158299191a 0x2a6447643e987d2 0xb043f64a4987d2)) (q (w 0x2a1a52cc8370b3e 0x1fb420082c10456 0x2a6452c88370f9a 0x2dcc4454a499492) (w 0x167c16087e694b3 0x3d41aa4b4b9056 0x66c15e85450702 0x2d2c3f382bd8582))) (q (q (w 0xb243f34b4b9056 0x122c64688051696 0x222c30784450842 0x1a1c52488c507d2) (w 0x29262ce8b9e87d3 0x17425a5ca5b04b9 0x14cc1b98b5983be 0x14641b9cb7b189a)) (q (w 0x14645bd860f109a 0x1a1c5b3cbfd109b 0xfa61f485750842 0x2d666268b590a65) (w 0x2dae62681df0a65 0x2d9a5bcc6871531 0x2de442f4b678aea 0x7621f4c3e910b2)))))) (q (q (q (q (q (w 0x1ed41404b79962a 0x33c18847b5898e 0x2de2188c4090a9a 0x20ec5bcc5f10c52) (w 0x322c32786530afa 0xaf22bec6870622 0xaf616082c90b3e 0x1fbc41d8357088a)) (q (w 0xc444068c8b11da 0x1a1c4cc43118afa 0xc461f483110afb 0x293419b89f7162d) (w 0x285c40e86870812 0x27de43d860506ae 0x1a1c4fb87b51495 0x19443d854d103a))) (q (q (w 0x14144b487708f6b 0xaf43ef46498c92 0x20741ab84450ffe 0x1ed4343860f0c92) (w 0xa64394464990f2 0xfa418888790c92 0x14cc422814e8623 0x1a1c55f85f10a62)) (q (w 0x2d9c188414f8aea 0x1f72188c6870842 0xaf43ee4649898e 0xd5c222864912f6) (w 0x1a1c42f87fd1032 0xc461f4831110a6 0xd621f4cc850f35 0x244448086498a96)))) (q (q (q (w 0x2ccc32488b48ee3 0x19263b8899f0b4a 0x17c44f4834518e5 0x244448088cd121a) (w 0x19242b189630c9a 0x8a2324c74d144e 0x59c0d7803901d6 0x23bc11289e90a96)) (q (w 0x136447988ed1152 0x114426b864909b6 0x289c31984090896 0xe63a189250e9a) (w 0x109c1ac854b11e5 0x27a2324c6090812 0x19342f888f318e6 0x1d3451386490ac6))) (q (q (w 0xcdc3048409084e 0x1024213803911da 0x59c47640398c12 0x1d3415786ad04ae) (w 0x102406784270072 0x12a425d84cd0c12 0x294c5b940398622 0x19242b982568ee3)) (q (w 0x1d3435688ed02ce 0x15ce3048409084e 0x193c3dac62511ed 0xb04174880a92c7) (w 0x25a64b1883711ee 0x193c16082e91019 0x267e41d89010c4a 0x297a4fbccc11609))))) (q (q (q (q (w 0x197c0c4859105aa 0x1ec44f485b71212 0x266436e87510f0a 0x23bc112854b08ba) (w 0x17d430d88f31152 0x194c32785630be2 0x130a4ccc6330812 0x6bc261c909020e)) (q (w 0x23cc47782250a96 0x278c3c4899105f2 0xabc12b86ff0e02 0x23b431981671332) (w 0xe4188857312d2 0xbe63c285b68073 0x151201cc0cf0071 0x1a941a2861104f2))) (q (q (w 0x240444988b50b4a 0x133427b8167118a 0x15ce30484a90976 0x2262352c5a716e5) (w 0xb2442389110ee2 0x158c3da864a8ee3 0x1dcc3b8854b0a52 0x59c4b1825d0dfe)) (q (w 0x10242b9899f0c12 0x33c30585dd0bc2 0xe63f683110072 0xc6416485a714b1) (w 0x2a6441588cd12ce 0x1c6c1f142c9898e 0x109c1ce85930db2 0x324c4f485b7031a)))) (q (q (q (w 0x1e142e5835919e2 0x194c22e85630dba 0x89430586090812 0x130c21343598a96) (w 0x278c3c48991035e 0xabc12b86ff0e02 0x1824319840906b2 0x23140b3854b044a)) (q (w 0x2a64463889f1192 0xe418882c9098e 0xb2454c87e68593 0x217a01cc0cf0072) (w 0xe4164c8591532 0x29c10282368073 0x21451c4205815e 0x8de5aa81d90b56))) (q (q (w 0xd6633e868911ed 0x260222eccc10f15 0x117622e8cc10bf2 0x24ec42b44c38af6) (w 0x1d343a182530d5a 0x109c32484f701a2 0x59c30586090812 0x1d7417740d18a96)) (q (w 0x23ec34e87410ec2 0x10a2177c0eb01da 0x15ce18b8b090e8e 0x1d6417786ad0929) (w 0xe0c0ff844b047a 0x1d843ae8229151a 0x3b407588fb01a2 0x22a430586330d52))))))) (q (q (q (q (q (q (w 0x8942a5857311de 0x346204860911e6 0x13dc4a885cb0d61 0x182c3048409084e) (w 0x2bea0ffc4d909b6 0x242437787851246 0x18cc26d84d903fe 0x23bc45480d10c12)) (q (w 0x23cc2a58167044a 0xc44344835911da 0x1d4401b40d18072 0x33c06840378dba) (w 0xe601c868910be 0x16041d58bd71079 0xb42068c6090782 0x2a6447b41ff8c52))) (q (q (w 0xb466638af48453 0x2ba4177c99511ed 0x2a64168880a8707 0xe0c312829901a2) (w 0x230a068c4090452 0xd6401c80d118da 0x1604266864a81a3 0x34606780d08453)) (q (w 0xe0e32585f11899 0x19821e0ca9911e5 0x112c19b82f113ba 0x10243a189251276) (w 0x283c32744f78c16 0x1e8c2548309002e 0x102427b84270852 0x15ee45482af0a36)))) (q (q (q (w 0x1926076805b0d25 0x182c3248a990af5 0x124c34a87508af7 0x3ac49f8019089e) (w 0x22a44778019847e 0x18cc2048a990af6 0x124e305851b0c12 0xc2400b85190e39)) (q (w 0x1c044c884290f46 0x1c2c17b82d907d2 0x22a44778385870a 0x89428d86090812) (w 0x8fc07580728af7 0x1924249857b00e7 0x22a4305851b0c12 0x2daa249ca9911de))) (q (q (w 0x160c055864d0be2 0x5240a18cc10242 0x12ec61283eb012e 0x253a1f5c837099a) (w 0x160c32e81d90b22 0x193c329861b0c52 0x24ec17887cd07d6 0xfae15788370e86)) (q (w 0x2a32048c0910d75 0x3a466e8451002e 0x202c305840907d6 0x24943f688a91122) (w 0x54c04843eb8e86 0x1b3c368869b0392 0x2cc0d2810f05e2 0x225c11f80eb04ba))))) (q (q (q (q (w 0x1b2c35685cb07d6 0x1acc3a6874312a2 0x18cc20482b70562 0x894305851b0c12) (w 0x136c26b88ef1152 0xb643cd409189b2 0x1ab42e582f7190a 0x1acc3a689510e22)) (q (w 0x136c26c809102a7 0x2a6445488ef0926 0x18cc20483c1044a 0x1a4a048c60b0c12) (w 0x5241f780e91486 0x3304275809d0a1e 0x16042c1873503b2 0xa0432986270c52))) (q (q (w 0x20ac15787e7191a 0x10241c241a59186 0x227c463851b0c12 0x18240394385844a) (w 0x182c32481a5070a 0x231c44f888b100a 0xf2429f40738a36 0x160439a83cd034b)) (q (w 0x143c32985f10c4e 0xabc3f38c8d0502 0x136c26c81531186 0x2324112807309ae) (w 0x102404888c7113e 0x34430586090c66 0x1ce16483110072 0x1ca048ca550cad)))) (q (q (q (w 0x5c38e4073819e 0x13dc21487a30612 0x1924454851b0812 0x6200bc60b10be) (w 0x182c30486330812 0x182428c80168033 0x146c45488ef0032 0x146c32480190af6)) (q (w 0x217c47788a90c16 0x57c52a84c2802f 0x14642f3861b04ba 0x1a740b281a68033) (w 0x16542a08ca90312 0x41c00c865d0b22 0x195422280e901d6 0x146415782250c16))) (q (q (w 0x1b3411f86a68033 0xcfc0308719151a 0x182c00c8451021a 0x1ab451386cb0562) (w 0x2544492893b0b96 0x1fb4359874d0e86 0x182c30486330812 0x202c47788371152)) (q (w 0x54e4a886b28033 0x102400c82f70e16 0x23bc45486090c66 0x172c1f44019844a) (w 0x1acc3a689510d5a 0x102400c82d905e2 0x22a430586090c66 0x136c26c889111de)))))) (q (q (q (q (q (w 0x1a24479885f002e 0x34403986891956 0x21e200bc3110072 0x5c00cc8731532) (w 0x204200bc0170362 0x23cc60c8299168e 0x16a44a740399222 0x16042c1890d03b2)) (q (w 0x193c32986270c52 0x213c26382c1109e 0xcdc56b85b880e7 0x31343a285910ac6) (w 0x14640e5819b129e 0x310405687d481a3 0x1d142d4821307ba 0x66c4a7820701a2))) (q (q (w 0xa6403287f700e6 0x111456189010c22 0x8942a783570812 0xe601c88f7019e) (w 0x72c2d38b731125 0x23b43f7883b0632 0x2f7a039c4091586 0x56c0038b93065e)) (q (w 0xb045918c2482b7 0x1894114815b0632 0x14645ae85a70b4a 0xa645a387d682cb) (w 0x1cc30881650a76 0xe406783570842 0x193c0ff86528073 0x2dcc42940738582)))) (q (q (q (w 0x206418c81cb0b4e 0xe4435885f0fba 0x1bec029874a8073 0x150a0b2c5a90e8a) (w 0x25405385f91882 0x33040cd87cf051e 0xb041c483b30752 0x192c32787e503da)) (q (w 0x6c641d84c706ae 0x13ac28783ef0f9d 0x7642c3865283ff 0x66c52e42818582) (w 0x7fc45a82810593 0x6c42fa86270c52 0x54a0d8c83b098e 0x1a4c36184db09b2))) (q (q (w 0x224c0d880e9021a 0x23e44568065101a 0x182c3048633088a 0x253a0d8c4091586) (w 0xb04660819b02ca 0x8a4327815b169e 0x3d437d415b898e 0xb8c4a7828f0b52)) (q (w 0x19fc38e41658336 0x1c720ffc00702ae 0x16041aa8003065e 0x253c1c187450b52) (w 0x7fc03981cb0336 0x6c428c86110532 0xe41ab84450842 0x1b820d8c53b098e))))) (q (q (q (q (w 0xcdc51387450312 0x153c2148a4d0e9a 0x54c36e422980ca 0x86c0d784db09b2) (w 0x8a4184853502be 0x102403287e30fe2 0x146430586090c66 0x29520a9c2250a9e)) (q (w 0x1fca10dc583198a 0xe40d887ef02a6 0x54e06784091586 0x2cc5728497021d) (w 0x32a4368869d01d6 0x94c2b18829171a 0x24943c485cb0ca6 0x254415782b10d5a))) (q (q (w 0x9b43a687430e92 0x10242a4830f0852 0x56a059c60b0c12 0x184414c81650bea) (w 0x131c059886100e6 0x19541ab84450842 0x1ff442a881910c6 0xe40a988670a76)) (q (w 0xe606781530fba 0x2ce01c868911e5 0x24ec1e28a630d65 0x10243c2878312a2) (w 0x22c43a641538c16 0x57c057842900b2 0x31345b580850612 0x158c3e68b7b0a66)))) (q (q (q (w 0x54c5e785b707ba 0x8942a786330812 0x1fb428c88ef1152 0x102456188ed0c12) (w 0x254417a81a882a7 0x6c63ac8751144e 0xbac509817f14a9 0x128c0888209071e)) (q (w 0xf3c02a88370286 0x3a43f6880b07a6 0xd540c481b108a2 0x14fc2a0833700aa) (w 0x111428c81530b22 0x182c33e860906ae 0xd6447682250a9e 0x54e2048ac30d12))) (q (q (w 0xf7c1e285931551 0x2cc65581528363 0x1c72059c0390d12 0x1a2442f41538612) (w 0x261201cc0b30072 0x21b2059c51b0c0a 0x5c01c863306b6 0x29fc1df42098622)) (q (w 0x1a7422488fb07c2 0x1e54508821f112e 0x1024032857304ce 0x17c302860b044a) (w 0x1c9c114c30f0a9e 0x1d243658a271276 0x21f4059874d0e86 0x131c03940b390de)))))))) (q (q (q (q (q (q (q (w 0x94c2fa816484a7 0x1ffc3ef815b82b6 0x2cc43d86110532 0x20741ab84450842) (w 0x21e434486551102 0x30da059c03910a2 0x24943c68909020a 0x1e5441887211412)) (q (w 0x19430282250a9e 0x151c661886c84db 0x2ac6208bf50402 0x2540438137014e) (w 0x143c3e18ce909d6 0x1dec160826d07ba 0x20741ab8633088a 0x182c32a886f10fa))) (q (q (w 0x131c28d80c51102 0x1a243ff88791496 0x3104056413790f2 0x1d142d482130f86) (w 0x66c4a7820707ba 0x292c032825301a2 0x4dc43d86110532 0x20741ab84450166)) (q (w 0x1a2444082250a9e 0x82401c885110f2 0x253a00bc311002e 0x11744fb40398b4e) (w 0x2ce28c821b00e6 0x107a068c95504ad 0x96a060c0c1094a 0x1c2c49d897914b6)))) (q (q (q (w 0xab209bc2f70e12 0x80612489e50182 0xbca104c3090e0d 0x26604e80990426) (w 0x334a04ec47d1465 0x182c531421b8522 0xa062a485d684db 0x32ca0a8c68b02a1)) (q (w 0xbf420642e380ea 0xbd6304845285e7 0x1c12188c2fb1519 0x17fc65b43198c0a) (w 0xd6e3018a7486b3 0x22221c1c5ff1515 0x2d1c1684385965e 0xefe300876285a3))) (q (q (w 0x21921e0c2fb0ded 0xbec5f343c588ea 0xfae2d2856887d3 0x156a206c5530ad9) (w 0x82c04c44538aa6 0x82e657876e8133 0x286222ec605130d 0x257c48444938aaa)) (q (w 0xe8657b83a0892f 0x162a251c2c712d9 0xeb419883750322 0x2cbc12281d9087a) (w 0x91c00181eb030a 0x19442fd84410a5e 0x9c4265826b0bea 0xbb20c8c2c701be))))) (q (q (q (q (w 0x67c081828b01ea 0x2b34590873f0396 0x128c4f6824303ae 0x91e14982c7165e) (w 0x91c4ca8b850e7d 0x90c14989ed0946 0xa4c4ca87f6848f 0x62a123c017048e)) (q (w 0x29f20c5c8910cfa 0x62c44e4271861e 0x3543f6418b848e 0xa2c0cf82478ed2) (w 0xb144ed826b19ba 0x1a2441b880b15c6 0x5c149824313e6 0x222c5768890894b))) (q (q (w 0x14ea252c4a50977 0xb1c2f744c38d0e 0x181452683370fc2 0xd5c4498a1b0a9a) (w 0x2dda266c82100ca 0x13342ba814f04c6 0x1a1c1ab842116ea 0x53e20484c3163e)) (q (w 0x2244261c2930c29 0xd5c22284210916 0x1c9c2aa8228899b 0x11243658a271276) (w 0x1d343a1874905f6 0x18141388267149a 0x1943058409061e 0x99e59684cc8453)))) (q (q (q (w 0x13ac2d481a50a1d 0x94c32985811932 0x2084163883f098e 0x1a243f081a58a32) (w 0x22642a782291126 0x53c26682671002 0x53c1338852829f 0x53e00b818b094a)) (q (w 0x62e17782951121 0x53c0c586890bbd 0x194c31486408317 0x12ea114c2c10c9e) (w 0x16a45fa4267852a 0xa1c124892d03b2 0x2fc461781711982 0x20dc0cb844719ba))) (q (q (w 0x230c177c80b17a2 0x16ba223c6551122 0x111c252c6890f7a 0x62e0c5814f04ce) (w 0x99e43c8aed10e5 0x111e445848b1541 0x108422382ef1121 0xa5c252876d088a)) (q (w 0x227433e81b485df 0x2a84166848a836b 0x10840da8447852a 0xca0dac357088a) (w 0x6d40c544a58a92 0x167464c41b5829e 0x2e740a88a87096a 0x135c3e284030466)))))) (q (q (q (q (q (w 0x1a1c307848b05ca 0x108414a886d1132 0x15243058357088a 0x1a2424541518066) (w 0x10840a886ae8467 0x5220a8c357088a 0x14c108870309fe 0x306c3a285411582)) (q (w 0x64e28c8193012a 0x1f140c982530fc1 0x200444886890c1e 0x111414a88211126) (w 0x1084357815106ae 0x22520a8c357088a 0x11142108151088e 0x53c0c581b506ae))) (q (q (w 0x265c119861482a3 0x10842228357052e 0x53e0a7818b02a2 0x53a0a8c689135d) (w 0x164c188414f88e2 0x33045658a128317 0x6d608a81448327 0x1b6c49d89791695)) (q (w 0x94e0b382338dba 0x314149898b0fd9 0x53c23880171122 0x111e23788c285cb) (w 0x12ee3f087db1599 0x2d72266c2bf03ad 0x1eb227bc5190b4a 0x291c0c281d915c6)))) (q (q (q (w 0x28bc3df876f099a 0x31422282930486 0x61600b8251029e 0x131c16388ab15f9) (w 0x6143f044cd8d12 0x3141728017099a 0x6944004185829e 0xb1c2fa826b0526)) (q (w 0x1f820d2c6891346 0x1a2406281a513e6 0x61400b82e5029e 0x18944d184ba830b) (w 0x17f4009841e834b 0x259c3348245096a 0x304c2d382c503b2 0x189428c84f716ba))) (q (q (w 0x268c21084450fb6 0x5c0c281a50c4a 0x544172401785ca 0x5462588017802e) (w 0x5420c2ccab029d 0x53e0a781850d12 0x1114130801705de 0x5c0a782970842)) (q (w 0x5c0a78297059a 0x53e1628384802f 0xcba0a8c5a906a9 0x2f120c2c369074a) (w 0x14645fd41a587ce 0x17e412481ce848b 0x73e0cb898f050e 0x2342130c21119cd))))) (q (q (q (q (w 0xb1e00b8aed16a6 0xb36428854d10f5 0xb9645f8bf71185 0x1fa426382bd12f5) (w 0x8a215ec8d1100e 0x1f343f684cb042a 0x85615e8bf71016 0xaf63438017088a)) (q (w 0x59c4bc89230ea9 0xaf616382bc85df 0x1cdc3438bf7106d 0xaf40088007001a) (w 0x53215ec57d002e 0x181c24a825702da 0xb1e4bc89c6829b 0x23b2258caed11e5))) (q (q (w 0x1d4c60644b595da 0x19841ee87b306fa 0x16545f5425f84be 0xbc412989e904be) (w 0x181c11282b1056e 0x10440c5425f8a96 0x24ec226844f102e 0x97c12b86f9124a)) (q (w 0x16402d810700c2 0x62e305816706ae 0x1b74129897919e9 0x181c112818b035e) (w 0xbe20c5c54b02ce 0x1ec2129c54b058e 0x43c208823f0d2a 0x186c369869f0cba)))) (q (q (q (w 0x158c2b38651070e 0x2a02087c60b04a6 0x1a74163833f0822 0x165465484530e26) (w 0xabc15882f1021e 0x43e305854b044a 0xb6432c845304a5 0x43a129c22505ae)) (q (w 0x16e02d810700c2 0x97422985e719c9 0x1b6c4bc82c71276 0xac402d81af0dba) (w 0x136426d825301a2 0x121c30584cb0316 0x23bc45488f70fda 0xd5c00b8aed11a2))) (q (q (w 0x152c0b38607044a 0x18657688d080b7 0x16c030867d16a1 0x16e00b84b1096a) (w 0x41e46c8af911e5 0x1fa436e84c705dd 0x22fc3448065035e 0xb92087c16711a2)) (q (w 0x23da0c5c8c30d12 0x32a4672825395f2 0xbc429583130d3a 0x17842f385eb047e) (w 0x95c4ef8af718be 0x248c49d86c904ba 0x1b7436d86e312f2 0x181c0c58065035e))))))) (q (q (q (q (q (q (w 0x8942a5810f02ce 0x3394551425f802e 0x8f417882b18cbe 0x97412b85670bce) (w 0x25e4163893b190a 0xade0d786dd0db6 0xb964698af911d9 0x1fb436e84cb05dd)) (q (w 0x19f40328bf7035e 0x97c08781670316 0x41c02d82250a96 0x217a02dc01705ca) (w 0x21e2087c85b15f2 0x16c12fc87515f2 0x16e15e8017021e 0xba416882c10cd1))) (q (q (w 0x19f441b880b0fda 0x182c08582b6857b 0x1a2447b88ef1152 0x89430381670a96) (w 0x41c172860f128a 0x16c00b846d17aa 0x217c57688588217 0xadc0858266856f)) (q (w 0xdca02dc05b08e6 0x14645ea86870aea 0x19140168b628217 0x2d44298871d03d6) (w 0x122a133c3211372 0x2f542ba8bfd0fb2 0x86610c896a856f 0x99e28c826700c1)))) (q (q (q (w 0x2ff415b8bf71099 0x2c9a15bc6870aea 0x2d1c0ad42d1866e 0x7fc34488070fd2) (w 0x56e28c888d11a2 0x1cc059827702c9 0x2442a040738c22 0x6bc074818902be)) (q (w 0x1b0c36e810d0dc2 0x2462a780650a32 0x1b6c49d8b6f0465 0xd8c2c18c268167) (w 0x2cc26b84490326 0x1b24504810d01d2 0x182c03281af0dc6 0x3374534878a8167))) (q (q (w 0x295453981659982 0xabc17880b302be 0x202c41b8519088a 0x2ce47b87ed0f9a) (w 0x2954539864702c9 0x2cc12b815f0a66 0x132c039809112f2 0x224441b880b0fda)) (q (w 0x8940ad854f0a32 0x224415e8445002e 0xadc083815b15f2 0x5c22282670316) (w 0x99c0c5409180b6 0x16c00b809108e6 0x5c12f8017021e 0x24606b8a8880b7))))) (q (q (q (q (w 0xd2c07a806b00ad 0x2d440304057833e 0x59601684428167 0x24da0ffc32d14e6) (w 0x972119c6250f8e 0x1ab45138791047a 0x20406e813284bb 0x13ac04b8148857b)) (q (w 0xbe600b88d085df 0xa541b78cf30509 0xdce3de833f832e 0x114e2cb805312a5) (w 0x7620e4c1c905b5 0x6f466042db8406 0x1f34405883719ba 0xa1422985f9050e))) (q (q (w 0x20dc14a899514e2 0x16c0cb844505f2 0x259467242859122 0x12c61f085b485f3) (w 0xa146828af91119 0x29ca02dc05b002e 0x1fa2142c51902f2 0x254a25ac4bf098e)) (q (w 0x2f8a25dc3070606 0x12ec13d8cc102e2 0x302225fc0f501de 0x159c258426184c2) (w 0x1cc2258c26d070e 0x113c419840f0502 0x103e06b876a8503 0x54a266c6071859)))) (q (q (q (w 0xd542a783630006 0x41c2a0833707a2 0x23b428c82b70e8a 0x2cc461410786ae) (w 0x18e26580628167 0xe5c00780130601 0x8a20a9c32d064e 0x14e2297c1590336)) (q (w 0xc361b38365061a 0x3d40a8c1510a85 0x2b8c56e85f9125a 0x464045398336) (w 0xa1c01384be8a77 0x29c460d85f91712 0x65c4058cdd01ea 0x20dc3de833f052a))) (q (q (w 0x31457c84451122 0x132c3f6433f80b6 0x234219fcaf9067e 0x5c19f888d1a0a) (w 0x156e3448890867f 0x8f41d045698c1e 0x25e449182590bd6 0xabc0f881af0dba)) (q (w 0x1dec65e860702ce 0x22a403987cd05ca 0x153c0328225106e 0x1142039c8f31186) (w 0x25c420385f7154e 0x32f40cd85390c1a 0x5c22280730f9a 0x2be43f684cb106e)))))) (q (q (q (q (q (w 0xd41884073818a 0x101c19184510ed2 0x121c4b880910886 0x136426d807306ae) (w 0x132c305865509ae 0x32c0638af90fda 0xbc43c94073818a 0x151428c818905ca)) (q (w 0x24842c883370a7e 0x24cc2278817089a 0x182c00b880b00e6 0x24ec4928af911e6) (w 0x6240b3810680e7 0x217c2a786e1035e 0xb942a58c42820f 0x41e083818b04ce))) (q (q (w 0x41a0c5c10500b5 0x1cc36d87210212 0x23cc42f82250316 0x5c2228af91122) (w 0x336a039c33f00b6 0x2e2432583370612 0x15345bc85450a2a 0x72c2cf8b150c0e)) (q (w 0x132c11482e50a5e 0x1fb441b82b700ca 0x121c14c80b3021e 0x2f545ba8687090a) (w 0x31400b844500e6 0x2312039c33f00b6 0x2ce51a88c90a96 0x105c20a83970605)))) (q (q (q (w 0xd141a583230636 0x121c1be837f087a 0x2b040ac8304820f 0xdb42fb84170a86) (w 0x41c21e8443004e 0x282c1864107890e 0x143c0b383dd035e 0x135c26c815b11a6)) (q (w 0x1a2446a88a3088a 0x22fc2a788d1096a 0x5c42d88d900c2 0x1b540c68792821f) (w 0x7f4469800105e2 0x205c0ad833b1242 0x11142268933089e 0x6c408788a30c16))) (q (q (w 0x18445f80650a9e 0x5c46c885b044a 0x24ec49280cb018e 0x6bc0b388d2821f) (w 0x41408786db02b6 0x18445f80650a9e 0x236442d8225088a 0x18410a410f802e)) (q (w 0x1a1c00b882f088a 0x5c039888d021e 0x150a039c33f00b6 0x17dc1b4832318f2) (w 0x2444b881070886 0x22443f688c30996 0x43e236847315f2 0x11cc0878061117d))))) (q (q (q (q (w 0x16c062801700e6 0x18659188d680b7 0x97a039c54f1141 0x18a02dc05b002e) (w 0x189426582330d4a 0x43e08c801280c7 0x18a0adc05b04a5 0x19f457c87ed106e)) (q (w 0x5640ae8c1a80c7 0x18c448418b801a 0x182031caf902b6 0xba416582c10cd2) (w 0x201c33e8625105e 0x5c02d88dd0fd2 0x1cac412405b80c6 0x18e04980a680c3))) (q (q (w 0x56e0b384590abd 0x8563cb8a9504ad 0x10ea114c4150879 0x38c2204233882a) (w 0x4c004800f060a 0x94e2c08153072e 0x19ca12fc4350a61 0xc4c295426789c2)) (q (w 0x151a15bc54d02d2 0xb2e2d4819d06a2 0x17645fe85f11771 0xb962ba8b6916ea) (w 0xba656c8a43035d 0x762186c9fb131d 0x31412b422b8456 0xbec17e844a8623)))) (q (q (q (w 0x2bcc5a6813285f7 0xc6e2aa890a85fb 0xcfe32d81fd0b31 0x112c227803f0781) (w 0xe860cf854486db 0x14c2140c3390501 0xf0620283a9074a 0x2572202c0f5051d)) (q (w 0xa0422644118822 0x11362fb8c208503 0x2bc05580431489 0x7e0b4801e8087) (w 0x31620b4c19f0809 0x1fb2202c1970522 0x16c44882930322 0xdbc308419195f2))) (q (q (w 0x17b422e436f852a 0x59c2a6830f0eee 0x12d623f8ba888b3 0x3c00480130e59) (w 0x104c23b84628a57 0x14e61ad887c8a5f 0x2c322aac47f1799 0x1674573456d861e)) (q (w 0x11a407c880e8ae7 0x238c23f834d0af7 0x12cc594457d912a 0x2e5c1918329065a) (w 0x14bc5d88b5f0e5a 0x11fc42084131576 0x284455088628a5f 0x1bf44e18475061e))))))))) (q (q (q (q (q (q (q (q (w 0x240a2c1c7a5066e 0x218c2a482951566 0x270c31d8a110ada 0x21f22b6c30f08ea) (w 0x161e15789db0572 0x2bbc3d2856d0df9 0x180423f83370b0e 0x15b623f857b120e)) (q (w 0x315c14985830a71 0x1cb407d8a1d08d2 0x30ac2ac85530ada 0x2d0a29cc90708fe) (w 0x30ac420872d01f6 0x95c0af85348adb 0x1ab4149887d019e 0x21f41ad82b90f56))) (q (q (w 0x14ac1958aa50526 0x3e44ad8bdb0bee 0x14e447c856d101e 0x11fc615852f11aa) (w 0x238c48385590aa6 0x238c2aa857d112a 0x14ac274880e8a57 0x243a295c8ef11c6)) (q (w 0x142a297c8f50d1a 0x4a29cc4e30966 0x152c2db456d894e 0x2a7c1aa457b8aca) (w 0x150c145859d08b6 0x1540d0457d8a82 0x33820d0c5410a7e 0x102436489910eae)))) (q (q (q (w 0x9f42a0458388de 0x165e1a184628b0f 0x19453b81f3035d 0x1e40e041f382ce) (w 0x7a46264599985e 0x11f42cb41e98a66 0x2cec182459789ca 0xd0c2cb83491856)) (q (w 0xd0e272847d07ce 0xd265288a4310b1 0x2ccc1808b1118e9 0x11f400780130012) (w 0x239400b88d687cf 0x16962728a6688fb 0x16be07d80f30601 0x16d615d82b31545))) (q (q (w 0x16e60a984bd0875 0x1bb22e5c5fb174d 0xc1423145d781be 0x5c44645d98606) (w 0x84460345df911e 0x17be0e5819b0f16 0x19e42cd8b9511b1 0x201c34182e709da)) (q (w 0x1906128805b11b6 0x21d4323c68313e5 0x1a0c3de885b0c82 0x1cda320c8d111a6) (w 0x66c51b88a712da 0x90c1498103050e 0x135c5a24649905e 0x100c2e4850f0b22))))) (q (q (q (q (w 0x27c42b184a90f96 0x248c494893b02b6 0x182c36e86db12f2 0x2e5446c82b90c0e) (w 0x1ab431d815a8b93 0x158c1ad87ab0f4a 0x85c3e584030ba2 0x59c30385c9035e)) (q (w 0x2e5446c82b90c3a 0x236c5ca88d90d1a 0x1cda0adc87500b6 0x28dc0bd896d170e) (w 0x19244038ae31982 0x1fa40ad82430526 0x19432088dd105e 0x56e469854d11a2))) (q (q (w 0x33020bdc29517c5 0x1cda117cc2f045e 0x1f2c07a84bf00de 0x114c2fc8287100e) (w 0x11141ab882f032e 0x2edc0ad885b052a 0x216c3208445105e 0x3bc40345c982b6)) (q (w 0x1724222882f176e 0x56e320815b10b6 0x2eda2e4c0271399 0xb34450464186de) (w 0x21d450b887310a2 0x11642f48270859b 0x5640ae85428bd3 0x192e15c82f68c93)))) (q (q (q (w 0x14ca1cfc39f19ed 0x2ef2326c15d02ae 0x55c4dc4653898a 0x55c51e465782ba) (w 0x33c2f4465b82ba 0xc2c2b5891e8bd3 0x19a614987668cc3 0x25da2f4c4750bd1)) (q (w 0x1d142a086739752 0x150433985428cf3 0x7440ae81590b5a 0x1922339c83708fe) (w 0x7442d6868312ee 0x19a440e467f906e 0x19fc3978b950c26 0x74441b86790e66))) (q (q (w 0x442d6815902ba 0x1d9a0e8c00d000e 0x4433f81d10c32 0x306a0e8c00d000e) (w 0x340e8884b15da 0x19cc41b815d02b2 0x34244818a801b 0x5642a08673106e)) (q (w 0xe94057400d82ba 0x175a0aec32f075e 0x14941aa41d18982 0x175e07c81928a4b) (w 0xc0c309c47f08c5 0x200a30cc00d060a 0xe54612861909d2 0x1866006838b071e)))))) (q (q (q (q (q (w 0x18d2334c9cb1169 0x2e54334456b8ad6 0x19ce2c88bc88cd3 0x1a72330c4ad0cc1) (w 0x18d233fc0c9019a 0x8342d5440d881a 0x10fa106c5430a7e 0x194623468b88f6)) (q (w 0xc1c2d686688d27 0xe2c1c78301072a 0x272a334c633001a 0x1a5618083070b5a) (w 0x2fa234dc4c10875 0x19a439c847d090a 0xe3c30c83050602 0x309400683950716))) (q (q (w 0x341ca838b071e 0x1a96243843a8cd3 0xe5439a84891849 0x1a9e006838f0716) (w 0x1a9c1bd80750efd 0xc0c18086690e5e 0xe2c1c783950e6a 0x337c3b3437b801a)) (q (w 0x1842334c00d0606 0x2c642b0853f12de 0x1d9c14982430bfa 0xc0418385ad1396) (w 0xe2c1ca83050606 0x19a41bd876b001a 0xc1c59b46a78c66 0x90c31f88488d53)))) (q (q (q (w 0x11f424386a50ece 0xc0418386a70e72 0xe5439a8619060a 0x1dac006838b071e) (w 0xc0c354437b86f6 0x3f223ec00d0cd2 0x90c56f8b8b09da 0x3094323820c8c7f)) (q (w 0xe5418183070b5a 0x191e006838f0716 0x11f22aec6010ab9 0xcc397447d8c8e) (w 0x1ce4237872d172a 0xe3c30c88e5002e 0x152400683950716 0x5c34a437b86f6))) (q (q (w 0xe2c1c7861911ca 0x1cca323c00d072a 0x11f43b5864706f6 0x121434d801486f7) (w 0x1cdc00683050602 0xe2c1c78c2506f6 0x2eba00ac00d072a 0x941bc430589be)) (q (w 0x14c40f583a90306 0x3224375437b9396 0x1754296439594fe 0x223ec5e50bc6) (w 0x1a0c316452d818e 0x2ccc00480148bab 0x13841f98c030026 0x1a0c286897f0a26))))) (q (q (q (q (w 0x1ac031462d8912 0x19a61a28b3c8c8f 0x25e44948a7b0abd 0x25e44948ca68d2b) (w 0x1a9e0a7868e8d4b 0x15ca354c4850c29 0xc40b246af869a 0x60c0f58b7a82cb)) (q (w 0x1ace2bb85308d63 0x1a2a35dc4ef17b5 0x1a2e2098031005a 0x54a366c3b116f5) (w 0x2d0c2338499079e 0xf5423446cf8826 0x260c59b46d187a2 0x132425c80088da7))) (q (q (w 0x1bb61a689d08973 0x1bbe05a80bb0251 0x1ae1a5806b06f1 0x113c22883b918c1) (w 0x4ac15081328773 0xd761ef835c8543 0x1a3a37bc4df17b5 0x1bee4f98293154a)) (q (w 0x1bf628c8b5b15cd 0x134a382c52f0c1d 0x21b2389c3890722 0xf34334471b9542) (w 0x1cb629f820d0712 0x28a2397c3271759 0xfbc51447318966 0x63c43a473f87f2)))) (q (q (q (w 0x11f623e855c8e8f 0x28a23aac5930075 0x126c5c9475789ee 0x1d6610881d88937) (w 0x301a3aec7bd10d9 0x17be22d85ef12ee 0x2d0c07b80f10bb1 0x38e00180e281e3)) (q (w 0x28a207bc0f90531 0x21da2ecc3ed07ee 0x1a2402d8761953a 0x324a3b1c88310f2) (w 0x165c51447258e4a 0x165e244841312c2 0x1db643984890e35 0x2f4c28c83430419))) (q (q (w 0x2cec3b5476f868e 0xa6407d80f30a06 0x183c542895708c6 0x1db43b7872d0bee) (w 0x207404e83470b2e 0x165e43984890b5a 0x17442e781ed0eb1 0x3e455d4759853e)) (q (w 0x12143a388768edb 0x17223a3c87d08fe 0x5e42998535075a 0x1dbe5a888728b93) (w 0x2a5a3b8c0c10551 0x1dbe43b84730ede 0x1cb23bdc9510631 0x454514477f868e))))))) (q (q (q (q (q (q (w 0x150402a85248f17 0x1e3654c851915ce 0x14fc2a080551401 0x16e62dc8a2880ab) (w 0x2dc23284a10bf9 0x2f42fe4465816a 0x10f421f849d0d9e 0x2f628c841308ca)) (q (w 0xc1421e8b9719ad 0x1bb42dc84b30dee 0x2f2a182c4770826 0x118a21fc8790a0a) (w 0x73a232c47b0826 0x2a84428447783be 0xabc15e8870893b 0x19442df864e857b))) (q (q (w 0x14461ff85108b73 0xa2a19fc33f0cbd 0x1ffa327c24b01e6 0x18cc4fe868f09d2) (w 0xe2a32fc7630caa 0x2e5c50f8331016a 0xeac398438b8826 0x2ec45378b5f0716)) (q (w 0x1bb41ab865f0c26 0x104c40e8597060a 0x18cc4fe868f1102 0x103a182c6550ec6) (w 0x2d4181438b81ba 0x103e2328bb114de 0x21e2232c49d10d9 0xc1618289fd0d1a)))) (q (q (q (w 0xe02071c00b01c5 0x1e2a0dec197037a 0x12760a48145012e 0x21e2182c47b0609) (w 0x139e182888509ce 0x11ec5cb840f143d 0x12a4273840f8826 0x8442d544e7903a)) (q (w 0xc8c2d784788cbf 0xac1d7832e88f3 0x15944f082708d9f 0x1cc64918951061e) (w 0x16dc0fd83df12d5 0x1e2e11286e11142 0x207c23380bb0255 0xe8c37847918836))) (q (q (w 0x18dc31c84db14fe 0x1eac1368b450cba 0x182c37c86ad1276 0x32c29643a38c3a) (w 0xa7c0f082da8a5b 0xa4437a8a2e83c3 0x6ea16dc175032e 0xa444178a4f03c2)) (q (w 0xcd231cc197080a 0x16ac5aa806b0712 0x56c2e288bf00c2 0x3ec54f88cf0a8a) (w 0x18441c280b50e6e 0x86c0cb82910486 0x33044c7817702ea 0x784101863902de))))) (q (q (q (q (w 0x191a0b7c82f080a 0x19cc0d6417587ea 0x502148c225179e 0x924089828f009a) (w 0xfd629b83b4809b 0x32721a4c3490219 0x14de0d2840589c6 0x20e19480830769)) (q (w 0x26a231cc34b18fd 0x7b45274673883a 0x150237ac17d0a66 0x9ac13c898f0cbe) (w 0x1a823c9c2430402 0x1a86121826b04fa 0x66c4a78211051d 0xd5453687928f37))) (q (q (w 0xa3c1e8829f0026 0x2c12185190a86 0x105c2f981cd0022 0x107405f80b90836) (w 0xa7c13c826a8f27 0x292400947a38486 0xeb419787b58b1a 0xafc13185350a66)) (q (w 0x1428c8201122a 0x106c20b85f3039a 0x15023dfc41d017e 0x2e43df87a30f26) (w 0x29b41aa47938a32 0xf444bb80f30026 0x2c2a18541051e 0x17f450182a70c5e)))) (q (q (q (w 0x4428c82430f26 0x1ed23d1c1cd03a6 0x1ae429a8533075a 0x36405a891504ca) (w 0x18bc15387a30d42 0x17f415486290546 0x90c28c81cd0f26 0x66c37a81d881b3)) (q (w 0x18a606c80110a32 0x19c429985790cbd 0xa2c2fe81d904ca 0x2d405c879b051e) (w 0xf4406c80110486 0x146431485410a86 0x14cc0f6826e8d43 0xa4c56846f582fa))) (q (q (w 0x150435086f503b2 0x146400880d90c52 0x1ae456740118486 0x2b6a06cc1811046) (w 0xe4413781d9083e 0x14cc1aa86b90af2 0x18a600181811046 0x2de42dc85170a61)) (q (w 0x1e6c2d582c50aea 0x150c2a0805306a2 0x304c1218639033e 0x5c3b245178a32) (w 0x145e00885170e6e 0xb140cd8151129d 0x60441186b904de 0x90c28c85170006)))))) (q (q (q (q (q (w 0x163415f81d882a3 0x1ae419586f504de 0x208c31485350a66 0x5640cf83030302) (w 0x14642a0853f129e 0x336228bc0110486 0x169c4c780c1058a 0x304c0a889350c4a)) (q (w 0x54628b82430a32 0x6045818639065d 0xe342c689cb0a66 0x146450185fd083e) (w 0x166c0a880110486 0x18e418041518a2e 0x1bd429a802f0d72 0x44121851902fa))) (q (q (w 0x150c1498a9e858b 0x169e1218519033e 0x14c42dcc5bf13e5 0xe3c180820d0c4b) (w 0x4428c85a70606 0x54616281510a2e 0x14640a8829301b1 0x208c1aa40d98486)) (q (w 0x1e6c2a180530606 0x146406c819b0b52 0x36628b80110486 0x3442385b90a65) (w 0x146428b80d902ae 0x54632b818a81b3 0x10540a986b3001d 0x14c14782a70bfa)))) (q (q (q (w 0x764121853d06aa 0x54428c8b1516e2 0xc021c7c59d01b2 0x189228bc53514e6) (w 0x150c0cf85171606 0x5440088519071e 0x60428b438f81b2 0x150429f819f0606)) (q (w 0x3640a880110a32 0x16a600a875e8b4f 0x14d2314c5170302 0x17f40be86f50866) (w 0xa3c4bb8671131e 0x67c2a180530f36 0x4412185190c52 0x5462d380d902a2))) (q (q (w 0x5441c783210c49 0x36628c80d90b4e 0xc0c29885b90a7d 0x145c31481811606) (w 0x15020a8c5190022 0x34423864d0b72 0x54628c815102b2 0x16320acc35318fd)) (q (w 0x14cc00482bf0b3a 0xbc581832b04de 0x1d7a0bec5190602 0x14c40c086190b72) (w 0x7644dd817d0a6a 0x14fc324819b058a 0x54400882430a86 0x5f628c80d902b2))))) (q (q (q (q (w 0x66c0df86430b19 0x26ec20c81d90bfa 0x1ae4195826f0012 0xc0c0c085350a66) (w 0x5440088243058a 0xd341a3851902b2 0x2eca008c0d902fa 0x4400381570cb6)) (q (w 0x5640a8817d068e 0x211a008c51901b2 0x10644f7400d801a 0x5461fc80ac81b3) (w 0x5f608a84e30285 0x6fe2b083910b55 0x9be42e8a0511cd 0x90c52388270415))) (q (q (w 0x35406d85a8857f 0x216c00b885c858b 0x25c1f780a88643 0x17f4338828e871f) (w 0x217c5e788f28867 0x169e5c185a88a2f 0x1f0a2dcc1530a61 0x201c52584091326)) (q (w 0xc240af87eb0c4b 0x7a45b580a5125e 0x161427d85310a66 0x9cc52b81d90cee) (w 0x10cc11d85f50492 0x107c07386110072 0x121434187bd16ba 0x3c0cf80110a32)))) (q (q (q (w 0x1241a9800d08da 0x16a42d3804f00a6 0x17d63588bc28867 0x10cc245837302a6) (w 0x14c1a583530022 0x17d2219c5a90b4e 0x111c31245a78022 0x47c09887eb11a2)) (q (w 0x246c05481490612 0x19b44f2823b02be 0x19ac4b7853316d6 0x183c5ae8ba90cca) (w 0x44073841f0a32 0x169c1d783ad074a 0xd2c1a98433001e 0x16a402780530092))) (q (q (w 0x10ec26480e28093 0x2dea071c5fb0b96 0x38c147898f0b0a 0x34008804902a6) (w 0x14c219800f033e 0xd4c02986410b52 0x2f0a024c5a9001a 0x14640a985b9176a)) (q (w 0xecc1d78b7a81c7 0x4c63418848823f 0xd4e1c4838d09f1 0xb3419b85190521) (w 0x1940d1835706ca 0xb3637b8b1a8523 0x7f65be81fd1689 0x51a1b2c8390851)))))))) (q (q (q (q (q (q (w 0x13a43b644338226 0xe2e06f838a888f 0x2412264c48312c1 0x121434d44f98c06) (w 0x172e300861e8b4f 0x1d622fac4750d25 0x146433c461f83c2 0xe5e1cb83e68c4b)) (q (w 0x1a921f3c3890cd1 0x1c0de46298c06 0x6f665782be800f 0x8da15fc2fb1065) (w 0x17fc34a4237801a 0xd9630483648c87 0xa0217ec0df05f9 0x1524258428185f6))) (q (q (w 0x12c6067888285f7 0x2fb415081e70265 0x71461982a083cf 0x92c4e485a88c93) (w 0x14de29b850a8c9b 0x99a18dc31b06d9 0x143a133c6850c56 0xe1a32bc4b709c6)) (q (w 0x3ac47d82410aae 0x15640e3835b01da 0x71e47d83870aa6 0x146465c81770a3d) (w 0xe1c26c833e8483 0x22d219fcc870f02 0x22d226cc3f707da 0x15fc1da451f87f2)))) (q (q (q (w 0x2c03d408d811a 0x18741c14553800a 0x5d604381748707 0x155e26084850ba9) (w 0x2efa2acc085025d 0x168439a457f81ae 0x316c17389c50c56 0x1a14445880509da)) (q (w 0x7622d0c7e7119a 0x196e2fc82491942 0x40425f82951815 0x9c2334c0050f5a) (w 0x226a237c40908de 0x19c6434884b0c82 0x23fc28c84531135 0x1aa446d80670a92))) (q (q (w 0x19c4434890708e6 0x232c47486110a5e 0x16bc2334067950a 0x137455280668ce3) (w 0x1534621406790d2 0x143c1fc87d289bb 0x1a1639287948cf3 0x1a4e22c85eb1325)) (q (w 0x327a34ac74f0359 0x1214083843d082a 0x14fc36983ea8d37 0x28dc5c081bc8d43) (w 0x9ac3fa80050006 0xa4c42580c50e2a 0x1b7a352c7630486 0xa2c3948189192e))))) (q (q (q (q (w 0x1b2c513810d01d2 0x1534352846f0e9a 0x232c03281a311fe 0x11fc474846d00ce) (w 0x90c149848511b6 0x1d8c008889b0ec6 0x131433c46b19136 0x13b462d862b193a)) (q (w 0x1fd4341889b1026 0x54464e467989ee 0x14c2a0817d17ea 0x3154620819f009e) (w 0x19e428c889b041a 0x15dc5ac404f88fe 0x1a342018657193a 0x94403381a3009e))) (q (q (w 0x64a027c6b10a32 0x16744fd854104fa 0xfbc275868d0e52 0x272c54d832e8deb) (w 0xe241f780970dea 0x1f4c3fa8813009e 0x1464242889b1096 0x275c0b38692809f)) (q (w 0x1ac4067804f11fe 0x121447488db0812 0x232c033846d08fe 0x1d342f58a60809f) (w 0x33c0b385e908b2 0x248c4a645e988ea 0x15344cd86dd12a2 0x114107469388ea)))) (q (q (q (w 0x28dc1628ad5156a 0x28bc3e987f50246 0x212c349815f1442 0x17a43b182430526) (w 0x1a4e03382251136 0x1a9410580f91025 0x14bc3468693018a 0x1d8c42481310526)) (q (w 0x232c44d81a30bd2 0x4c647f804f00ce 0x1c540b284c10fe9 0x68c1498243145e) (w 0x236c033804f1136 0xbec489420b8262 0x1a7c2d883b70aae 0x174c1b38a111026))) (q (q (w 0x110c474830900be 0x24ec504878f143e 0x1b8c51384c11246 0x13743fa86dd0db6) (w 0x82c44180c70196 0x19445b8907044a 0x19c47f854d009e 0x31409888db1196)) (q (w 0xbec027870485f7 0x204c1fc840485f7 0x1304289850d12fe 0x4c446d87f50fa6) (w 0xac44744405809e 0x17842f3829d05e2 0x125412b8567088e 0xb1c49d8813099a)))))) (q (q (q (q (q (w 0x137436e86db12f2 0x226c45b890702ce 0x19c112854d00ca 0x2b2407a8812853b) (w 0x206c10580e10e72 0xa743b182930486 0x232c20286831226 0x13c09888db11fe)) (q (w 0x1012070c2fb1136 0x204a070c0e10a5e 0x38423988e9088e 0x232c44d813111b6) (w 0x4c644d801101c3 0x14d2105c04f0c29 0x31340c1858d064e 0x17e413a86250396))) (q (q (w 0x4c403385ad0346 0x226c02780e10416 0x1e6c0cf86248263 0x1fd443f87390417) (w 0x13c07085ad0262 0x26aa098c89b03aa 0x38409887f50982 0x18a098c813009e)) (q (w 0x13a4515834f199e 0x272c04b8a9a853b 0x1ce458d8bc7193a 0x175c2fb8085053a) (w 0x256c37b84691856 0x1f4c40980f909d2 0x226c02780e11096 0x316a14ec5ad0fea)))) (q (q (q (w 0x5443a542b18d06 0xbbc10380991882 0x9d413986250e8a 0xa742d685f90c2a) (w 0x226c02780e10fa6 0x5461aa820c8133 0x82c312827905de 0x16b428c86150f36)) (q (w 0x13c07087d3053a 0x13c5d480991136 0x1fd204cc7f51026 0x82e1498243171e) (w 0x24e4305849715c9 0x254449287891226 0x1b0c36086c70cf2 0x220c25886090bea))) (q (q (w 0x3a440981d50416 0x236c14e88e90132 0x22dc2a782250262 0x226c07088cb00ce) (w 0x2f82027c04f0e0a 0xff459d8071134a 0x14bc54c804e8133 0x264c2f5845c81c3)) (q (w 0x178424b844a8263 0x24943c784cd084e 0x1b6c513897912a2 0x16419b81af0dba) (w 0xc24303837f06ee 0x59c20484710262 0x1f4c1ff82250a96 0x22dc033848901c2))))) (w 0x131809e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1769950938648330244),(3,72844532901308143739478149),(4,119860593524869),(6,1966243),(7,119860593524871),(8,15369429173),(9,119860593524883),(10,80273342496881),(11,16979255381),(12,140749568540724),(13,881448370804924729784841445381),(15,1072086601907026440054445768709),(16,62871669684270893469147278),(25,6235476935654840655957),(27,8437774580403684574902514461474823),(28,140203101970607),(29,2535563671855448907461402672087084),(33,62871522110316105373458572),(35,1017931726776090792),(36,5172608729369079821843095201398916),(38,510088727061914897865130557584),(39,138553566232700),(42,1071980968544747697),(43,905324141086908551),(45,16980017239),(46,10330573045878212427783),(47,812120101089538250969568321543),(48,9372026958370261155984),(49,7674561686727914750087),(51,138553565610024),(52,968366839288701063),(53,936859236566179975),(54,905324691513966727),(57,99136086568921003257790505),(59,534852968530387162199607001220),(65,71334740884036637108084869),(69,101166882300067),(70,72845898136035275568423069),(71,139103322169528),(72,1139529467276009619),(76,77380144799408472089305221),(78,123709756727497),(79,125355601207437),(89,1080989268317118505),(94,567042734651289897722386210948),(96,117661972979867),(104,2287666510257906286612),(108,1139534965237276850),(112,138553565610096),(113,567042432309113992829350510724),(120,8191327264454925869188),(123,7932933216593492828311),(127,117659959279767),(129,104465887043719),(131,990909029970157716),(133,9335137994714801143976),(135,75566055071188231870718099),(139,6420241645857810899091),(140,9224371956933029240979),(141,8191196642473344655502),(143,15369609357),(152,623989786452432423117029548052),(155,314471832295522556093642702868),(166,6247244631740855176926266120110086),(167,76471347307691621823561876),(168,76775645000615510534586502),(169,1031444175731146949),(170,26643038307),(172,124259243843719),(173,8412670161343711182921),(174,64080448024510723427205252),(178,990910679572848773),(180,855784546461016199),(183,7822243745502340653140),(186,7564070381167729320071),(189,100616656683144),(190,8302021208909404094606),(193,810742502202318980),(194,954878033323925636),(195,1026919682631049348),(197,14362935459),(198,161631296610310),(199,6235476935654773530676),(200,16980287575),(201,549700692145365843257385468049),(202,1139536614974136489),(208,1071980968343355560),(210,8302025743848468717727),(216,314470925970209835031416348720),(218,8191340761509711290518),(220,8892235968219517862033),(222,828762948898046100),(223,76776087835077566113726638),(226,138554573168781),(227,37729248325352444320918935299600825099770849845252),(228,4649056922773817245740),(231,9408668240540165546146),(232,1013428127954018461),(234,9297983259302731743356),(235,8412562077158187901096),(236,102266259734690),(238,130870204740245898366582796),(240,105016045478050),(243,76170444013854373186871444),(244,8707894651362471116941),(249,89464348029153588610981929),(250,14093884496544902029359),(251,33853834064321745236099138),(254,115457101809206639326847023),(255,8449626720235536687237),(256,619038331847659695132846284983),(258,72543223797123918272233608),(259,125906363752623),(260,126037785108353633506205716),(262,1144046261915730118),(263,860283745827127432),(266,567642167764628043597491691458048284762148),(268,2150158270771006118241827769647145),(269,100617462030486),(271,10920940921525658525704),(272,119688268305299409180672066),(273,1441220607819104301),(275,837766848812695697),(276,990912329042010260),(277,8892168410377017901201),(279,4888533663192399559239826121416837),(281,990912329042010308),(283,5152326322786561964697823422324872),(288,8449563658843288051844),(290,1062975418825867432),(291,1008905832333623428),(295,837771247731761301),(297,5132036482521614609740739795910812),(299,1387141674136010772),(302,589388335605179059933716033318063645458438),(303,8707894651365222981845),(304,9372026979261921812649),(307,140203907621083),(310,1720444884026613847),(311,732933046702085125956226564104),(312,102762421305909871135760404),(320,3969998171224803875597914686913573309043097604),(322,125908376952965),(328,4103783616180771089877067695683127366669205545),(336,76170444013856571673182348),(340,124258908332187),(341,13356032126),(344,1148555359033942175),(346,11363757363134139375652),(347,107598678045244540498288645),(350,66498779202507661324034109),(351,8052963399303364421297108674592772),(352,1139514621251829917),(354,1080963426908545158),(356,824256600089026710),(357,124258706907271),(358,68010047315151562520797317),(359,138551150149788),(360,99139259899807235830259720),(361,2576168112700828905866535981408297),(365,100617462030469),(368,633902378359572659780545953951),(369,932355636939006097),(370,9445872508951536042152),(372,89469365989437036803989540),(373,76774980719648479999344782),(377,32039670540121858879045636),(378,1387155418501308469),(380,97020983046572746805329967),(382,564567156693426008650593665181),(383,1022440824767094985),(384,887298196832829572),(385,896305396087570564),(386,968391029953650740),(387,124804368744580),(390,633902378027517747959585759394),(392,1387190602873348132),(396,102763306808175503287689289),(397,4259907881402679287115581411956339709248634952),(399,972890232943943813),(400,1139528367697362984),(407,954875284611965060),(408,1026932878649892996),(409,1026937276696404100),(410,1026937276964839556),(414,68312315600479230769889449),(415,67798375979971741878909431214751973442),(416,1468220762757849094),(417,8302003220902126739618),(420,84632186827337434191282196),(425,1144037465621446861),(426,963883583378350214),(428,107599010140684363212816420),(429,1711436586065690677),(430,307043285808307049324398321730),(431,990878239617548349),(432,17114734818),(434,217903139613466045104141926420),(438,465525886210949823445562470695269825085512),(439,140200014848150),(441,117660026478742),(445,41875550212574576115367000312988893349),(448,72844532914822791717707926),(449,14020097521898996146268),(450,6936804533563708219540),(451,15053020595190753755202),(453,959353042293014580),(455,68009715098090362155139208),(457,15384967403578830848053),(458,1000371008844342418965220769836),(459,68010121102126211715899504),(461,114861087508177387602452557),(463,99135754550050072937701446),(464,130855172759687),(465,51344007512732112081928407584877281324),(476,275401535732261733577473156046282719540402250550943766),(478,31240913386211104014563692413477289565943922614276),(479,126035128930331057606770765),(480,72543998803600184572494024),(482,15385039467770274086965),(483,118211460276420),(493,1085485721589112977),(499,8412688191693260447945),(500,262470492369558262365773406226),(501,1076474122610139286),(506,4787215711312213236697871265726632),(518,517249969382001811665010535616634404945966),(519,999920077985456290),(520,12618104422856315822099),(527,981902380739747986),(530,12544200349672429617172),(533,309521885785468468857410125844),(534,1842030525603495980),(537,8191210155471250104462),(543,121510062096436),(547,1013428127954034847),(550,116011966996615),(553,8338892201600419700887),(556,250093509865237177021342490644),(558,2109620692289638961272484285153300),(560,122608969900183),(562,118759335821352),(565,67103315980377507874783391),(567,12544240881519320178708),(571,77075810226507784933122210),(572,7933059328929877647522),(574,2535568626940742411795582428004425),(585,945824577910340334819348168748),(586,1387164214124453908),(589,1126025815756857522),(590,4503200068977317244988532347510836),(593,1139511872942481555),(594,418457889344027301763229589577),(599,32039965719555534293139522),(600,1135006070466060309),(602,17114603735),(604,995412629462950021),(605,6752269528384962347140),(607,57732960156126928927121544),(609,14497013941),(612,1013427028241260745),(620,8892357587952733921380),(627,968391029953372212),(634,9445881522746920722591),(635,17114636495),(636,1711436585125765173),(648,77380661308242535956865169),(651,111230030850599947548295248),(654,72846082621492610465308804),(655,68917073734766663813963876),(658,77379554481079015668506758),(661,876630),(662,1769950940997263366),(663,141304156618864),(667,5111724359636789377063745234395260),(668,8302021240249244057759),(669,6003850754157854623380473691291652),(681,109962438271113),(682,16980386007),(683,1148541614333091997),(684,8117414164280441520273),(685,17249050806),(686,2535603290470768222057908778188873),(687,11363649245956354228265),(688,1144052860663316666),(692,16980312246),(693,114852565098911132782657613),(694,619037123143192010986097950867),(697,132506520772806),(701,111225787599531549271654441),(702,596755411251149268132520411302),(703,990910679572783251),(705,71282244885533473440121005763304013844),(707,1071980968544755863),(708,1135039063399366828),(709,1080994217999302828),(710,1135039063399170220),(711,1135037413527748780),(715,76775091548735005407117364),(716,60453080175277038141309062),(720,1085491218677219400),(721,100067638419477),(722,9445746394417134690449),(723,1013427028241186973),(724,131951194325124),(725,1144046262788145326),(727,7932987261437885997188),(730,2576175536713622981926657091674158),(732,8707894651365021622478),(740,76171182104325590422462597),(741,1711436585126027349),(746,1148541614803320991),(748,8892344073304956895284),(749,60150848751903525773131908),(751,139102583947446),(756,454910296507981865),(759,628946083513005368722824028326),(777,1013431976379171014),(780,968354193227153521),(783,9445818447611515347106),(784,14020088509751603200059),(786,8855468603404807684262),(788,15385147558008749203492),(790,1148549861476106441),(792,105015844151461),(796,124258304319623),(797,3449189),(799,348491517433478685555724420855986608291974),(800,963870936913952918),(801,126035128835757662777286697),(803,7674750845609181282439),(804,76171182140351088638009492),(805,1441220604396478512),(806,72543998690987651886293126),(807,968375087236694163),(809,8302034751047589240989),(811,9445746396065931976861),(813,72846230064824316528500898),(815,1144046262788145343),(816,7708157486397560836224291328073801),(817,115154464449364470646194244),(819,1153054011731583152),(820,529892140248844771730817859717),(824,534855084482612897072970743940),(825,1017935026518900883),(829,77078245444448234050519202),(831,1824004582758588422),(834,279807093713003214743483785257),(837,118211795525765),(840,1751936540138848260),(842,12654934835317029781512),(843,1787965337157812228),(844,37782326460230224746815508),(845,76170628661463836804677756),(846,1823994134176776196),(848,8338860675303449362591),(849,1032474637598514425730978979908),(851,42706601690908675433420501925219287188),(852,15101239480),(853,128452353101016640017170444),(854,3547445),(855,132506520838351),(856,9298172442376206778420),(857,1085493419445952708),(859,3219725),(860,8449626715836416032917),(861,986407080079646870),(862,14352044320389790793794),(863,3318037),(866,3449113),(868,3514649),(869,3547417),(870,125908914118852),(871,116561655931021),(872,1076479072627450006),(873,1017922379652071575),(875,3252519),(879,10920940906132697063462),(880,10920981438529343397926),(882,2576175540341064627155385100779568),(883,1783483730447679532),(884,14499618272979467206722),(885,1819512527466643500),(886,1013428677844287695),(887,846763051743076492),(888,14942340130748496445506),(889,9408974517204422500559),(890,4888620331387524693672751717916817),(891,1013430327178879126),(893,9372081028506374824117),(894,15973785726),(897,7674633757517367353480),(899,126033763704625420093005844),(904,3547457),(905,1135030266232430748),(906,68915560935102388437680260),(907,14020088513050675290157),(909,118759336779828),(910,76473007717332334281031812),(914,12138466566639385706537),(915,3481929),(916,16175079608),(917,139650795937950),(918,628946083918883287288063271110),(919,8449622214436684669076),(920,69288544868725441439903952752473612308),(921,1026900988382969956),(924,1134987379439861884),(927,8302016732799110881332),(930,15369552038),(931,8302012213255826374708),(933,68009604521225754697244822),(937,3449175),(938,172884213875458018691234231915361341915180),(939,9408870921766998278196),(941,1062975419295572101),(942,140749569335348),(944,1153045211745271860),(945,12080611380),(947,100065357119620),(948,123155101302916),(949,810728206269186100),(951,1153039164431343668),(952,1017931177758515355),(953,3481957),(955,257522057164172478927826354196),(957,126035128835757114900783177),(958,2271899778577775274351287710793772),(959,628946083918883287288264687817),(964,3481969),(965,18481798364631823415385916500705355946694879132684419170926633),(966,9445804948359787282646),(968,66498890040627229208240268),(970,12101519022650443767849),(971,126034354072493372836585513),(972,1148550408345911464),(974,68915560935102388437680265),(976,3121449),(982,117658348609669),(983,14020088513050473963580),(990,17181368489),(1020,940942028867007175288410374204),(1021,9482774972959041069206),(1046,19275915537287626663686616996913905672),(1050,5071072874953927396989990335668381),(1057,8449572666042677010583),(1058,1153060606586691772),(1080,98966516506685),(1087,959367336615452819),(1106,14564114504),(1111,564567155771016743521914953876),(1114,1026940575633997924),(1116,10921224649951651635236),(1117,132506185244873),(1118,1130522268155822230),(1144,1441214007326769193),(1149,1842020080779714564),(1163,1013431426018943123),(1164,14093884498194169839678),(1166,779213455781740692),(1169,3416421),(1170,3383639),(1171,2810185),(1172,3416445),(1173,131401304367238),(1174,15973376166),(1175,66498963570875804693971084),(1176,1013432525396541492),(1181,3383679),(1182,2535603292889062655211326757535792),(1184,3121473),(1185,1153054009718333616),(1186,17114833112),(1187,3121461),(1188,9408668240539762811030),(1189,123157584470148),(1191,130857253134511),(1192,3416405),(1193,124258102993065),(1195,972895731106521238),(1196,3449173),(1197,1013428127752511638),(1205,262470492037476332793191841836),(1206,846777897163399315),(1207,9482775003198496850098),(1209,314474553079768617940953825316),(1210,16175079639),(1211,1144046262788087982),(1212,3416373),(1214,102762974708233182135222292),(1218,6896583820305423996690734640431124),(1220,130855172759721),(1222,1842018981268070406),(1223,1148522920622260386),(1224,3514709),(1225,217903139613466041255649902612),(1226,17114833080),(1227,17181352105),(1229,10920940906132697063460),(1230,9335052421375286984858),(1232,905324691983769735),(1235,309521886338974361763887595540),(1237,8449599696438547423365),(1238,1157563659545469103),(1240,309521886043754414385807376404),(1241,10957888430329154650148),(1242,1017922379652071571),(1243,1135039062862299332),(1245,1017933926738911410),(1246,118759471087784),(1247,115759001083088888255889430),(1248,115759001083088888255889478),(1249,3449161),(1250,9445818456959444689053),(1253,9298240002969432588484),(1254,76171182140342292813521032),(1255,3449129),(1257,15385147574505182036028),(1258,76171182104325592368906373),(1260,623994323798635252136325742724),(1261,103366375415941),(1264,107598678076773038304157764),(1265,3481897),(1266,1126024165750956215),(1267,7969930299079092478085),(1269,7010587001310781128854),(1272,14020097521899197399100),(1273,17181368501),(1274,846777347407683732),(1276,9445818464105330745517),(1277,1153054011731607725),(1278,17181630677),(1279,77380550699847784177729740),(1280,833265998501306502),(1281,1148555905367113890),(1283,14020088513050675388461),(1284,3514697),(1286,102762421323925919114084425),(1288,99135643847059385736527913),(1289,549700692219197857197899096214),(1290,1013430327178879174),(1291,8412616116498780954676),(1293,1026930678417760325),(1295,120960709206164),(1296,846777897297813668),(1297,15368511527),(1298,1126024165952250003),(1299,3547433),(1300,981897982156111924),(1302,544749234625593171526932471956),(1303,100617461989524),(1304,563000536862466101),(1307,851279847053607069),(1309,9408830389920510238877),(1311,972895730301067411),(1312,14942254549157745410052),(1314,900812295524917382),(1315,828761849185280148),(1317,98966516178965),(1330,89766579425510451889864712),(1333,1153038616421261446),(1336,14295834808),(1340,7674638263315883761806),(1343,1819524075560099884),(1345,626473226597592430477972045996),(1346,15101141176),(1351,76169374120719644240347284),(1352,14564270262),(1353,14564384950),(1355,963886880570155060),(1356,17181712585),(1358,17181712599),(1360,14497013929),(1361,2576128491667288936085707345477676),(1365,9445746394416664912029),(1366,9445746396066469306525),(1367,7674750854955835465861),(1368,124252263604263),(1370,855785096552530095),(1371,8117504253864033755205),(1372,75564874335441879278280861),(1374,8117414171977157157012),(1376,15167725703),(1378,115464222261428491102158895),(1379,2576175539736601708340870654853168),(1380,828762948696719495),(1384,1076461478293684399),(1385,69218825511269061470101669),(1392,1080961229026295973),(1393,828762948696924319),(1395,15973785798),(1397,14430052536),(1398,16980385993),(1400,14020097521898996146236),(1404,16980386005),(1405,107598678058756989990314020),(1407,130857052070089),(1408,238048428654640),(1409,108312969494662),(1411,209461126332464),(1412,10920940921525859852293),(1413,140203907399846),(1415,8892262985418564313228),(1417,1819512527466668073),(1418,132506319249583),(1421,1013429776952729733),(1422,8892262976071775912072),(1426,8892299018614703702167),(1428,8412697195593711812805),(1429,564566552341255224669725327508),(1430,139103321907381),(1432,972895731106103431),(1433,1080983771162443888),(1434,7969930299079226695815),(1435,1017922379652071558),(1436,8892303531561723240583),(1437,972891882211819653),(1439,14056991008397483425854),(1440,1144052860663341242),(1441,8191327264454925795460),(1442,14093884498194169970782),(1444,8892267488468435869836),(1450,1144046262788169902),(1451,936845489248256133),(1452,633898146602641133520477913256),(1454,17114710242),(1456,981886983952621719),(1458,140202833797304),(1461,8707894651362471190696),(1462,990912328840544404),(1464,1085493419445756077),(1466,16980517048),(1469,15839568068),(1470,14093884498192559169598),(1471,824251100920078376),(1473,125907370434695),(1475,828762948696793223),(1476,1022438075987951764),(1478,13577375657532561621039),(1481,137454323122354),(1482,563012082606710825),(1483,990910679573217413),(1485,8117540287063193264261),(1488,8449626707038980866180),(1489,972895730502500488),(1490,2474746160557239841457292339200020),(1492,17114603736),(1493,16175079640),(1501,8302007727800892760212),(1504,76473450452709699627679912),(1505,15369535652),(1507,8302034751047790600349),(1512,139104395649193),(1514,16980517080),(1517,999919528296767638),(1518,828762948696875158),(1521,828762948092854408),(1525,3910970977696532979718),(1526,98967322140813),(1527,262463237744553761983627837444),(1528,7416419872882549883013),(1529,8301958157414907936913),(1530,1144046262788145329),(1531,17181712597),(1532,887308094182588581),(1535,125907370434729),(1536,959367338091905181),(1537,1013429776953188487),(1539,1071957878666215574),(1540,130857253134505),(1541,855785096552530089),(1544,1071974923109998775),(1548,17114603704),(1549,1017931176953036934),(1553,118210990366889),(1554,123159933731020),(1559,828759099802173573),(1560,954873083440341032),(1561,1067474069576982676),(1563,12618104422856248696854),(1565,124259243729031),(1566,1067476821644869837),(1573,954875284611965077),(1574,8707894651362471149736),(1575,819750800968704151),(1576,9445818464107209957521),(1578,1013429226996031622),(1582,8707894637619850805385),(1583,10330573045876064944135),(1587,7748727257969816292311925057536079),(1588,1148550411231617183),(1591,89471357805394803795492870),(1602,1387137825308483604),(1609,13577312604388730732585),(1612,119860593524918),(1614,1135026966690889852),(1615,9298172442926567202940),(1616,1085493419445690537),(1617,98966650396693),(1621,123157382602773),(1624,1080962874132307989),(1632,860288145685758111),(1636,140202833862838),(1646,1008906932516479108),(1650,115457101795695841719599151),(1652,8302039248048468779060),(1656,111225861386506744799559727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1458329 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23a2105c6830a21 0x5d439c41318262 0x21fc2608b9b0a6e 0x226c24488130fea) (w 0x9ce3e9804f07fe 0x236a105c4890415 0x2f0a098c13104e6 0x12241f9837f004a)) (q (w 0x13c07085ad136e 0x23fa139c13111fe 0x9cc5d081310a32 0x23fc12880670346) (w 0x44439c40678262 0x25c04281430c8e 0x12dc27e8c9d0326 0x1f4c0ea83ff0a6e))) (q (q (w 0x19c192831d1026 0x122444d8a991096 0x1fd409888ff009e 0x4c61498a8480cf) (w 0x13c44d80670ec6 0x2cec338837680cf 0x83464f85f703ab 0x212c1a3809d0686)) (q (w 0x16b402784891136 0x19e03384b501c2 0x236c3fa84c10d35 0x13c44d81310962) (w 0x129a033c067018a 0x133a070c115096e 0x4c609781430932 0x9ce0cb833d0af9)))) (q (q (q (w 0x276214ec06711e9 0x83459b83890006 0x12a445742c78a32 0x18ac278867685df) (w 0x1b3c0b982a085f7 0x14643248b7b0a66 0xbbe15782ee869f 0x172a1fec4e901e1)) (q (w 0x1c644c886e90f52 0xf4179834104e2 0x2c2450883e107be 0x1e142de86df021a) (w 0x89436186dd0e46 0x18142a687310aca 0x7da01ec065061e 0x109418c83b7095a))) (q (q (w 0x28244c887951422 0x7a0fbc30f0eea 0x1cf435b800100fe 0x1e2a000c39b07ca) (w 0x18142b286610c42 0x1e14504830f0a9a 0xc643b987a71246 0x7e23a87751322)) (q (w 0x163a03fc40b06b9 0x1f0a0f7c1ef0766 0x21fc5cd876b00ae 0x120c3ff87df0982) (w 0x1c5c5518b4480af 0xb5c49483bf1276 0x1b943c2878305b2 0x18742a585ff0af6))))) (q (q (q (q (w 0x18821a0c4090c16 0xece15982d7160e 0x14542c888b90a81 0x18ec3c485290af6) (w 0x1eac3d287a7144e 0x17fc2a58a0702c6 0x24b21dbc61d0aca 0x1dac09c8169033e)) (q (w 0x4e615782bd025e 0xafc225803f0319 0x289c4928b090dbe 0x4e457887ab0f3e) (w 0x24c4248808710da 0x1f0c28584af1546 0x21bc64983dd073a 0x12a4242857f0c16))) (q (q (w 0x21dc2a581b10ffe 0x1b5c2c8887509ce 0xedc43e85950dce 0x17fc2b282250766) (w 0x3b40c6403f8ec6 0xaf636b860b057e 0x16d41cf833b0319 0x2c2436f8af1057a)) (q (w 0x289c49489251386 0x1e3c3c287830f0e 0x165437386d7007e 0xedc2a5886f10fa) (w 0x17fc2b282250766 0x21d427388770ec6 0x24a41788af0807f 0xfc2bd86e50f0a)))) (q (q (q (w 0x182c3b182250a96 0xfe43a84e710ee 0x21cc54280570531 0x21d40d1803f031b) (w 0xfe44288790fbe 0x21e40c6c4730319 0x139c43b81a3007e 0x155c3ff403f90ea)) (q (w 0x21d401f88790fbe 0xaf62428ba8807f 0x104434e80d318bd 0x1bac28586bf09ae) (w 0x24943c48b0919e2 0x63430586cb144e 0xf743d5879f0f4e 0xc14563838310ee))) (q (q (w 0xaf444283b70766 0x21f424287df0982 0x17fc2a581a310de 0x21d411287630aca) (w 0xafe1a58b3481a7 0xfe01f80d310f1 0x16f43c389c30f29 0x34e3b185650a96)) (q (w 0x2140f881170ed5 0x4cc21680350102 0xacc15d8697025a 0x12a41108387055e) (w 0x1fe4062801b0192 0x24a439886a30632 0x21f440e89511246 0x15942ff854b10de)))))) (q (q (q (q (q (w 0x108a00dc4750ec6 0x7c4c882b30076 0xbcc28a85270eea 0x1042c881fb0a8e) (w 0x28442bd8189066e 0x1e1458486df043e 0x17fc2a586dd0e46 0x11d403282250aca)) (q (w 0x1cc400d8a4a803f 0xf7c3e18475003e 0x21cc50b80d307c2 0x152c28d886f10fa) (w 0x6e11287630bfe 0x21dc16987550681 0x142c442859709ae 0x16b4437887d0c5a))) (q (q (w 0x8943b185650a96 0x6c24484a906ae 0xacc15d88790083 0x1fe435185dd0bc6) (w 0x15941ee85ff0a4e 0x152c49187631252 0x10630580408193 0x18741db83b30706)) (q (w 0x1dac48b862d110a 0xdfc1a587c300e2 0x21e424483e706ee 0x32418483c710ee) (w 0x8942ff85ad0a36 0x15941ee801b0842 0x165a038c7631252 0x108454b8879096a)))) (q (q (q (w 0x1cec1f140c986ae 0x21f425584ad0d7a 0x15ec1dd835710de 0x3243ef80710f0a) (w 0x8943b1803f0036 0xee4076867e81a7 0x182c4ac871f084e 0x1e9421686eb0812)) (q (w 0xecc1c18b8d10ee 0x21f44428597076e 0x15942ff854b10de 0x6c1ab82250ec6) (w 0x6c2448ba9007e 0x1e140698879007e 0x1f7c03886dd0ea2 0x1c601f801b0192))) (q (q (w 0x185c14c82b10ffd 0x24f4442861b0d06 0x21e42ff81a3158e 0x1d8c2b2854b044a) (w 0x3b63058c6681a7 0xedc1d9804110ed 0x22142cb83ff0c3a 0x34c254862d0f86)) (q (w 0x1c406488790912 0x89401f801b06ae 0x1d8c2b285ff0b5a 0x21cc24488788037) (w 0x17641868674807f 0xd842cd82670be2 0x2204020c68d103a 0x22040d187990036))))) (q (q (q (q (w 0xc6410c40718036 0x289c4a886df043e 0x1942a687b70f62 0x1b8c10f40c988ea) (w 0x263416c896b0b06 0xcfc32e826d0892 0x16440c480c9168a 0x17fc2a6853f0a86)) (q (w 0xcec19b861d00ca 0x1b2c47d810c8193 0x26140fb874d056e 0x146c437887d131a) (w 0x11d403285ff0036 0xe1c3bd87b081a7 0x32428a80d3067e 0x11d400d886f10fa))) (q (q (w 0x12b42ae40c98676 0x3340e340d38ade 0x249418c898508a2 0x1c8c39089511252) (w 0x17fc43780c91422 0x34c1ab851b142e 0x182c30e84750812 0x2844493844a8193)) (q (w 0x182c064833909b6 0x11d44ba88770812 0x22145fb8875142e 0x220428d868d00e2) (w 0xcc2038c3570036 0x8cc02980510e8a 0xffc1fc873f02fa 0xc24284c10a16)))) (q (q (q (w 0x8a439f40c98126 0x1214064850b0716 0xca422140c98982 0x34e1c5876b019b) (w 0x85c5fa813905ed 0x1c4406980930156 0xfe40438b7d0f6e 0x155c67484eb110a)) (q (w 0x135c43687630b5a 0x1ffc24284c10afe 0x3243ff40d38f86 0x3263ef80d30f86) (w 0x1d4c0d68a230895 0x2df43db87b3144e 0x16c414840d38c16 0x273c3c4865d0c6e))) (q (q (w 0x1c3c49d89291386 0xbdc384870b0e1a 0x153c11288750c02 0x2f0a08bc7630c3a) (w 0x6240af874505a2 0x270c4e781ad1336 0xc2c416413980ca 0x33942da803b07c2)) (q (w 0xacc15d81390f66 0x182c0d880d3022e 0x1804437887d0c3a 0x89443a84090ec6) (w 0x1942a7801b10f6 0x13143ab40d390e6 0xac4315873f0a1e 0x21c43e187ff09da))))))) (q (q (q (q (q (q (w 0x8943b1870d05ee 0x4e4341801b10f6 0x21cc2a780d3110a 0x3242228a9710da) (w 0x34e00d887b044a 0x31342c684d71879 0x189419b81cb0896 0x15aa08bc5190e8a)) (q (w 0xacc2da85930076 0xbdc672865d1232 0x1c343d287b30446 0x5f6305861d0c02) (w 0x12743a5892b15cd 0x6b624486530292 0x13ac22583370419 0x9e40e3c1ad09ae))) (q (q (w 0x146408b863904fa 0x1f7c3ff817d0ea6 0x2a145d488850c16 0x89443d80d30912) (w 0x21bc43e81a30036 0x21b43b185ad0c66 0x21d42048445152e 0x2a1442140d38192)) (q (w 0x1224550417d852a 0x5f443d854910e6 0x63c0bec81d0c82 0x32443a80d310a2) (w 0x326222887d10da 0x21b202bc05710d9 0x111438d874702fa 0x2dac0f4804281a7)))) (q (q (q (w 0x158c3e183dd0a66 0x21ec11285b70b76 0x10e428854f0036 0xcdc0c486950895) (w 0x2b9c2a0860b0cb2 0x1e1c02185910dfa 0x89406485190272 0x1224236801b10f6)) (q (w 0x214401f80650a9e 0x121443a840901a6 0xd541c4874a807f 0x2b9c2a0819f04fa) (w 0x1e1c3ef80430b22 0x8941ab854f0272 0x214400d887b0a32 0x13f418e83f482fb))) (q (q (w 0x6b43a585630a06 0x150401d827d0c6a 0x21f42c8859315ce 0x21ec28c863910de) (w 0x187450388510036 0x10320c7c7630c02 0x9b45a284db0076 0x1e943d98a07031e)) (q (w 0x1874307886f10fa 0x180416b82d90c16 0x21cc02b88750fbe 0x2ea444287ff02fa) (w 0x1d8c436803f0c2a 0x324069844505aa 0x45c13e81c6831f 0x10243ef818f0ea6))))) (q (q (q (q (w 0x21cc02b863910ea 0x16b4222863302fa 0x14643b1886d05aa 0x22143ff860b0c2a) (w 0x214400d887b1752 0xfe064803f01a6 0x34c01f818d152d 0x11143b7403f888a)) (q (w 0x15e01f88810d1a 0xfc440868d0eb9 0x34e118822a8193 0x158c2c88b3f0c41) (w 0x100c06985d10b9e 0xa6c15982d70f86 0xfc440868d103a 0x1d8c300860b0c3a))) (q (q (w 0x195c37a8a28822f 0x143c25489b11496 0x20742b185771262 0x21d420487ff0a32) (w 0x1d8c30e868d17ee 0x100c020888500ae 0x100c5ac803f1102 0xfc44080c90d1a)) (q (w 0x250c51440578a32 0x2d642bc8577046a 0x4ca0bec5190cae 0x2dec12281e91896) (w 0xfdc21f878d0b82 0x2c5402b87df02fa 0x45c038887b0a32 0x2fdc44288750ffe)))) (q (q (q (w 0x1a3422287630082 0x324428803f1102 0x1a3400c886d06ae 0x21da00cc03f1102) (w 0x1d8201fc01912ea 0xcac5e140418032 0xd345098a2902fe 0x3c4573894f0dee)) (q (w 0x1ffc2c884e901ee 0x146414c87870086 0x153c3ef86150272 0x11fc40e8851044a) (w 0x21cc23a803f1102 0x1a0c442830510ea 0x1c6c00c88770082 0x10e00c887708fe))) (q (q (w 0x10c43d801b08c9 0x21dc01f888108fe 0xd5c2cb401b8032 0x220402086830036) (w 0x21e400c8877007e 0xdbc22d8bfe8033 0xfe0b88bf08037 0x106311848f0925)) (q (w 0x317403c80270eb5 0x6ec5f1822d03ca 0x2ffc02981cf02e6 0x280c4f24043832e) (w 0x1304285405783b2 0x326315867680e3 0xcc2078ccc11125 0x45e21e8441090e)))))) (q (q (q (q (q (w 0x5c627184eb1169 0x5f627984ef1169 0x21c0bfc17111d9 0x9340938ab8831b) (w 0x764399862f0232 0x25c04a8093116a 0x20404380851076 0x3d44494119831a)) (q (w 0x51c0a481110e66 0x3c40c680810232 0x23b2078c83b010a 0x20ec0ec82a701c2) (w 0x23b208cc13f012a 0xf0c01d4147922e 0xbdc48c865d03ea 0x1eac3cf87111276))) (q (q (w 0x25ac672877c8077 0x63648c865d0786 0x63e4b5821d0ef9 0x63c26d83bd186d) (w 0xbdc00e895b11c2 0x1ecc38887070ea6 0xd6c0c687b70f62 0xbd412d85ed0076)) (q (w 0x23b430488ad11f2 0x1df200eca31095a 0xbdc1ad83c30b66 0x1c2c3d589190cba) (w 0x1be44bc86ad1276 0xec00e82568077 0x22b447c8a31095a 0x11c45ed88e0803b)))) (q (q (q (w 0x256c470403b88da 0x23b401d801d0c16 0x240447f861b055e 0x28ec4ce810f025e) (w 0x123408c81db028e 0xb5408880f1116a 0x2e4062813f012e 0x35400c80d711a6)) (q (w 0xed41ba83328077 0xa7c05781d903da 0xfe4097850b03c2 0x35c01d88ed122e) (w 0x25c08880f11076 0x4aa01dc13f012a 0x3c404b803b028e 0xf2c45a403b8222))) (q (q (w 0x78424c80ab074e 0x2e641d81290256 0x5f4098801711c1 0x234c0a180f102e2) (w 0x35426288ec81ab 0x3c40a180b9024a 0x23b41fc817081ab 0x35409781e10156)) (q (w 0xec0a180b901ae 0xee08880f11076 0xec05cc0ef1125 0x50404b81468077) (w 0xd92087c11101ab 0xfa43788a7f02c2 0x112c6338b7d0636 0x102430589251276))))) (q (q (q (q (w 0xd6c55b84288233 0x218408c879f0e86 0x12ac4498289052a 0x11c4204861d1462) (w 0x2384480839907f2 0x23b427484ed02e2 0x31406b80b711a6 0x23fc301810f0256)) (q (w 0x25451b82c10032 0x2e40a2814109ae 0x3c4456883b11f2 0xabc01d81110162) (w 0x1bbc06a812e812b 0x3c4088803b012a 0x39c61985888077 0x23b426283f9076a))) (q (q (w 0x1ccc07881750666 0x18cc12884210076 0xa8204ac17f0b5a 0x1314199808d01ce) (w 0x23b40b8840302ea 0x1ccc078809511fa 0x18cc12884210076 0x238427488ec8077)) (q (w 0xee01d88ff002e 0xa1c5ee804304c1 0x2cc42d44043832e 0x2e625e80cc812b) (w 0x2cca066cc6706d9 0x138c07040d5834a 0x5141eb814081af 0x3ec07985a881c3)))) (q (q (q (w 0x3ee26087f281e7 0x1de0cf853d00ed 0x48403d80f501c1 0x25c58780ad16ae) (w 0x171c4e640e187e2 0x1ae42ef83750386 0x2f0c2998439075a 0x43e30886150a32)) (q (w 0x1844088c68d1121 0x223420483648243 0x11b406283090872 0x2c62a41258572) (w 0x224460c820d01ce 0x2242095c6150a32 0xe240958131890a 0x226c09081251396))) (q (q (w 0x57c30a888f0a32 0x43c0bb8019005a 0x223c087817700b6 0x39c0058c1a821f) (w 0x122435c802d0366 0x48609885191122 0x2cdc1e8836b06a9 0x7ac00581a10a62)) (q (w 0xb40c180e70396 0x26d407341258a32 0x2f0c35c802f06d6 0x4c428c8121024a) (w 0x99454886b881cf 0x4c428c844501ce 0x39c549888e81cf 0x1ae432487e081cf)))))))) (q (q (q (q (q (q (q (w 0xffc2848355081e 0xe3c057820d0a06 0x20040cc81b70f8a 0x183c410868f0c4a) (w 0x79465081c50396 0x14640ca81730a66 0x2242090c615052e 0x48609081259752)) (q (w 0x2f0c29983270b19 0xe8c447412b8a32 0x26b43d5840f140e 0x93c12b8b930d5a) (w 0x12cc20a843d018a 0x226444a8821110e 0x25dc0e9859102be 0x6cc3a285190a82))) (q (q (w 0xae4301860f0d1e 0x187430a82970032 0x4c6092889d1136 0x4fe1ad894704ad) (w 0x16e43978563018a 0xae430e81311932 0x64307889b0d1e 0x57c092889d052e)) (q (w 0x6cc2a0874507a2 0x94a098c5190c2a 0x24464c85b90762 0x223c61d8015017a) (w 0x15041e8813100b6 0x208428c81b30e8a 0xa1444c8615052e 0x5405b85fc817b)))) (q (q (q (w 0x223c61d8413143e 0x4ac31e864500b6 0x146414280bd0a66 0x48430a82970c1e) (w 0x156c2c640b79132 0x14645e18533075a 0x223a05ec1210c1e 0x281c40083a307fa)) (q (w 0x187412b86ad0f56 0x15a444d868f0572 0x5e40d985410b22 0x168c30480bd02be) (w 0x49444e80b7111a 0x208444385191132 0xa5c00c860f112a 0x2de30781110c2a))) (q (q (w 0x26f205ec1830255 0x98c0994121816e 0xeb45e18265024b 0x4ae0e2858d0762) (w 0x1b3c08a81a51931 0x456099812d023e 0xcbc64c83450d41 0x98c08a84c5096e)) (q (w 0x14c4299803104ca 0x45630a80b70a32 0x18942d58c4f07d5 0x45409581cb0342) (w 0x1a0c30a80b70a32 0x48440087e10c1e 0x1b4c17541159122 0xd44165809b09d6))))) (q (q (q (q (w 0x10f43b384151932 0x130439789ab0afe 0x1a0c40087e101be 0x2dc30785191122) (w 0x183c0888121022a 0x192c4a0835a8137 0x183c2ad809a816f 0x121423f85de8137)) (q (w 0x2af2088c09b1122 0x1f842cf81d9146e 0x39c34688210f1a 0x14644008b710e52) (w 0x1ca414c809b08fe 0x1542e741159122 0x326425b87e08243 0xeac569412b8762))) (q (q (w 0x167409585310a66 0xa6408a85050242 0x1a3404d84850912 0x45628c88910e52) (w 0x3132090c0310a39 0x163419785330302 0x6741aa83891396 0x6842a0853f0396)) (q (w 0x1b3c092412b8a32 0x1f842b185310a66 0x89409c87870b6e 0x22642a7846d0a32) (w 0x4ac2c888a510a6 0x1214244847f022a 0x26c30880e71122 0xdc12e41258222)))) (q (q (q (w 0x264c3a689510bc2 0x14cc184815f0852 0xa62098c4090a62 0x1f12092c611024a) (w 0xcbc0f28027015e 0x7141d889cb0b1a 0x225400c85a30262 0x19444d888d0c02)) (q (w 0x14ca098c8990a9e 0x158c262853115a6 0x4e43c385b70fc2 0x4942828131044a) (w 0x153c447846d0a32 0x164445288531132 0x122423f81150256 0x44404d8891090a))) (q (q (w 0x84c0298148824b 0x25dc400865f18aa 0x1a0c28082c707a2 0x44408a812b024a) (w 0x2244242847f0912 0xd3c3f041158136 0x17240878241024b 0x44428c860d0a0e)) (q (w 0x2244242847f0912 0x492087c1150136 0x168c15c86990952 0x18444cb80e70032) (w 0x44444d846d021e 0x2244242888d0912 0x2d12073c1150136 0xce426d85911382)))))) (q (q (q (q (q (w 0x12ac3bc86e90f1a 0x28c42a884a9095a 0x227400c860b0066 0x16b43468361132e) (w 0x102408a81a301ce 0x121423f888d111e 0x146428d8891114a 0x26c2368895110e)) (q (w 0x9ca04dc1111136 0x1ef42e2808b0cb6 0x22e28c8b15052a 0x1b32073c4a10ac1) (w 0x14640ff89d5065a 0x146451285a9021f 0x45622983728223 0x18ac27b80e30025))) (q (q (w 0x72c28c8a25037e 0x2f600880bd039a 0x2524278860d0191 0x10745c940e385ce) (w 0x2fc4f541258c56 0x16144c780570306 0x4c18e8b7b1786 0x146427b8039024a)) (q (w 0x313205fc24b0022 0x183433b41258b1a 0x17ec22b84550512 0xe402b8a03131e) (w 0xe402b412b8a32 0x5062408ba28263 0x2ffc08a801b0bdd 0x146414a81971542)))) (q (q (q (w 0x50e13e86d08037 0x5160088bd11781 0x2c0c125841b1725 0x2a820a3c51902b2) (w 0x13c40da408b8116 0xe24001815082c3 0x2f0c4e581eb0306 0x1e920a8c51916f6)) (q (w 0x8941ad854f0272 0x230c47a861d02e7 0x11fc47b885f11e6 0x179c4d9417588da) (w 0xae411281731336 0x5ce00c86030a9e 0x187412b89470c6d 0x244465882b902ef))) (q (q (w 0x5e600c860311b2 0x5de15c80cf02ed 0x5f630188bf119a 0x187431b87a11335) (w 0x11d446e82b9044a 0x180c0be81730a9e 0x13c0bc8019009e 0x60c34580250282)) (q (w 0x158c5e1815f03d6 0x21aa0b9c01116f6 0x180c0b9885b02ee 0x5d4307868f009e) (w 0x1a2c0af85630032 0x7ac0c180250282 0x13e5e1801116f6 0x15541e080a90f99))))) (q (q (q (q (w 0x764103894f0426 0x24313841913ca 0x2fb400685190b02 0x7ac0c180250282) (w 0xd345e1801116f6 0x17ec22f828e8283 0xe402b898f0556 0x14640a0804f0caa)) (q (w 0x2dec5e181eb001a 0x19ac13e8468809f 0x150c095860f0c2a 0x1f32095c5190a7e) (w 0x50c30a414188fe 0x2d541ec80a90282 0x66c570812b041a 0x9402785430a7e))) (q (q (w 0x2f0c5f681eb0306 0x34008851916f6 0x4ae0e58124809f 0x244b780d912ee) (w 0x9f43a2834d08be 0x1464307861504ee 0x202a0a0c0f30022 0x5042c3414388fe)) (q (w 0x3e419581430c2a 0x506027851901e6 0x36606c86f70d1d 0x1f320a1c32b0011) (w 0x7342b08689015e 0xeb42fe8b6b189a 0xcbc03d81850836 0x54c36781430b52)))) (q (q (q (w 0x183c30a827501b2 0x504027801102b2 0xd345ae854115fe 0x1b8206cc5190a7e) (w 0x894032854f14ca 0x11fc42f88f31186 0x62419b80d908da 0x146457f85410a7e)) (q (w 0x145a06cc04f0612 0x109415c840b06ba 0x1c8c4a887070852 0x153c06786091152) (w 0x1fa0a1c8f310be 0x1c1c21484250572 0x62437086dd12a2 0x1cc1b183370a86))) (q (q (w 0x153c09c87870286 0x89430480cf00ca 0x217c47988d11186 0x11fc240847b1152) (w 0x25da039c51908da 0x51c0e588bd0cca 0x4428c8533189a 0x1aec405407f8c1e)) (q (w 0x72c4bb4143984a 0x1a245d48125041a 0x1b4403f83ad0286 0x3642c880730c1e) (w 0x14ac02783090282 0x4400c8519088a 0x2ac03b404f8136 0x107c002807393b2))))))) (q (q (q (q (q (q (w 0xe441ec81110bfa 0x2d540df8b8304ea 0x7944bb86250b56 0x71409281cb039a) (w 0x4430a85190d12 0x16c34740778c1e 0xeb403b407f91be 0xf64088807280ef)) (q (w 0x2d540df8b830712 0x7344bb86250b56 0x31340f480310396 0x1a2403b8b6b0a66) (w 0x44307851900fe 0x1de2f3835a80e7 0x1ea4299825b0ac6 0x1d344c8815f0d5a))) (q (q (w 0x33c204842906ca 0x36615c860308e2 0x54c3f681611015 0x23d446f80d911a2) (w 0x251427b86830cda 0x4400c851900e6 0x1a2409540738c1e 0xc0c05f807f12ee)) (q (w 0x14c1aa831d064a 0x1cc13e874507a2 0x183c00680110a32 0x4c40a840738c2a) (w 0xe341d4841f06fe 0x3428c89cb021e 0x7ac0c18025000a 0x2fe5e1801116f6)))) (q (q (q (w 0x43e02d868911bd 0x19cc5c984a10a15 0x364403412b883a 0xc0c09580128263) (w 0xc74192834506d2 0x2762009c00d0a32 0x17f4088841f000a 0xe4409281cd0ac2)) (q (w 0x1fc00983550712 0x14fc5ae819f04ea 0x2fc18480730a82 0x14643078615021e) (w 0x52409840138022 0x15842fe828304fe 0x49400281cd083e 0xf4c1e78309065e))) (q (q (w 0x31540a883890722 0x4400c84850912 0x14642a0819f0a7e 0x2e4c0e6856080e7) (w 0xe241c8842f024a 0x14642438a6b02a2 0x7ac1a98a12817f 0x2dec5e189cb0fda)) (q (w 0x202c05f848b06d6 0x1a3c308827d04ea 0x44009800d00e6 0x15040cf853f129e) (w 0xf4462a40738a32 0x52449787b8817f 0x9fc05486110a0e 0x2e4c0f282750506))))) (q (q (q (q (w 0x9c0df841f0a66 0x312c0e680050062 0xf341ec812513b2 0x66c1c4839107aa) (w 0x1b3c28c8543041a 0x1224242801102a2 0x31341d68124804f 0x54401389770396)) (q (w 0x9e00885190912 0x5441b882050f99 0x4940e283ad0752 0x14644bb81cb189a) (w 0x234421785fc8153 0xc240e680d9037e 0x9d41c489cb024a 0x2a42a1820d0336))) (q (q (w 0x1cc013868f0c22 0x6414e80130a32 0x2f42d440278022 0x364468832713aa) (w 0x4400c85190612 0x1e1c2db4073853a 0x158c461854f0272 0x1cc5bd8bc306f6)) (q (w 0x164400885191706 0x2a6479885f044a 0xc20f848706a9 0x60c1c68057000a) (w 0x2dec5e189cb03d6 0x13dc00680110a32 0x38c40540578072 0x1cc245805302a6)))) (q (q (q (w 0x2a429e805706d6 0x2d7427b801308da 0x12202bc519004e 0x2c00189d9071a) (w 0x14645ae84f7017e 0x322005c489090a 0x244ec404989c2 0xeac1d2850e80e7)) (q (w 0x19dc50185850a62 0x1eea054c683001a 0x28420f8553014e 0x13fc33784ed0bfa) (w 0x124039811f0152 0x150c5c1827504f2 0x122460c86830016 0x2d7401c8057090a))) (q (q (w 0x4c28c802709ee 0xd8a005c09b009e 0x1b74391826f1446 0x21742a780650726) (w 0x280c158402791ce 0x272c0a885850072 0x2024013830916f6 0x121424488cf1182)) (q (w 0x146400588df0572 0x11b400680110032 0xa7404d804f0026 0x312c26381328017) (w 0x9c15788450fd6 0x230446783090d9e 0x131c1af8256804f 0x6bc36e87eb12f2)))))) (q (q (q (q (q (w 0x1c740af8bed005a 0x1942a780271786 0x122446788c1019e 0x217446f8225090a) (w 0x2c02d810f11ce 0x1464027801308da 0x2e04d80110032 0xb94085825f0289)) (q (w 0x1464343857517aa 0x79c3f640138022 0xc02013c5190a66 0x924154819f0186) (w 0xe658a81d90702 0x337401c8579004d 0x10e421a842f065a 0x4c28c880b106e))) (q (q (w 0x12e2013c4850022 0x1fb43e682a1163a 0x15e45f6802d004a 0x9c5bd8bc31742) (w 0x146400884851016 0x32ac12b40258026 0x18741ad87ab0d5a 0x6447b88d10572)) (q (w 0xe630e813e804f 0xae440a88071946 0xf4c2b940498032 0x13e25b84330012) (w 0x135402bc62f0401 0x146427d804f059e 0x292c01c404f8022 0x1fa400c82b90fee)))) (q (q (q (w 0x124660804f0542 0xb40ec802708fe 0x15e40ab815f17da 0x2f0c5d086b30ac6) (w 0x2c541b0801116f6 0x94009829d0a32 0x14cc0908b58804f 0x14142e0878c8073)) (q (w 0x15a024c68d08fe 0xf542a1800904f2 0x143c3c68525059e 0xc00885190542) (w 0x312c36787290026 0x7640248577065e 0x4434680390af2 0x11fc244818b162a))) (q (q (w 0x18bc24d40498a32 0x27941518128809f 0x124027841f09aa 0xcbc12480050ee2) (w 0x15e42bb81d91896 0x1a34367818b0072 0x2c54008848908fe 0x28c201cc0130a32)) (q (w 0x364468404988da 0x4c14e80390612 0x9428c80110032 0x9401c88df004e) (w 0x15e41504057804e 0x572039c5330d72 0x2fe401881df148a 0x120436787cd00e6))))) (q (q (q (q (w 0x124254805702b2 0x9c01c88d10fda 0x14640088019004a 0x2d0a012c013053a) (w 0xc40a385af01ce 0x7342bc85310a66 0x3092013c51906c2 0x7642bb82491376)) (q (w 0x443578027189a 0x20dc0098519162a 0xb3a013c0251756 0x2794156849f0326) (w 0x924660811d0c5e 0x1da40ff87708073 0xf3c1e9811b0296 0x9f43e68039184a))) (q (q (w 0x9242a0853f02d2 0x76466085770b7e 0x20dc28c8b15189a 0xe8c18840398022) (w 0x150420a8591087a 0x67c5c18351001e 0xc9c3f6857f0ed2 0x57c01880d911a2)) (q (w 0x15e429885330612 0x1854301803903b6 0x202c47788a90c1e 0xd8447b802711be) (w 0x4c14e82b90a32 0x945d580110032 0x8ec21885fc8063 0x57c06c825911a2)))) (q (q (q (w 0x2d0429885330612 0x1eac35681cd0af2 0x180c47b84a913e2 0x38201cc29d0572) (w 0x13c61284d3068a 0x16fc2e382490a7e 0x31340ec8cc10aee 0x202c01887cd0072)) (q (w 0x2eac41b802711be 0x2c5400980250c1e 0x6428c800b06c2 0x1932005c09b0022) (w 0x3400d80430c72 0x2c14a8c090116 0x5ea005c5190136 0xf441b88bf508ee))) (q (q (w 0x344a98541067a 0xc1a008c197052a 0x77c395806d01de 0x17e46058197007e) (w 0x1eb419a82e28027 0x340098cc10472 0x302c33685ab0712 0x61a009c5f915a2)) (q (w 0x1cac00dc00d0d4e 0x268418380ef016a 0x19b40098c2f0376 0x2a14538819715a2) (w 0x302c61183730f7a 0xa5455080110bf2 0x80c0e7801a8027 0x5ec0e080b503be))))))))) (q (q (q (q (q (q (q (w 0xd2c1b886690976 0x17e460580131312 0x2a1461183730022 0xa540068aa10f7a) (w 0x116c08a4011832e 0xa1c009c5f912a6 0x65c14a87fb0cda 0xa3200dc7bd1542)) (q (w 0x65c14a82870026 0xb409440139542 0x19440bd84d10052 0x1a3c03782a50b16) (w 0x78403082ed0e56 0x184c23580f3185e 0x2a840cb800d08f6 0xf541c883890f7a))) (q (q (w 0x2f742fb85f10cbe 0x8444bb89530bf2 0x2c008801b0026 0x77c5414025852a) (w 0x1fc0a78269086e 0x9e006848b0d1e 0x102422e85491021 0x20344048805061e)) (q (w 0x3140af81df1982 0x11b40b7838504d2 0x78401384850a2a 0x17c42fc8025001a) (w 0x197c1c4897712a6 0x2a84009801b0422 0x2c00887bd052a 0x11bc580874c8053)))) (q (q (q (w 0x12ec3778a4b100a 0x61c0bd80450146 0xb543d680610e56 0x4c00681e1042e) (w 0x1a2403380190572 0x1ee2016c0110f7a 0xc1c011806f025a 0x3d40778135097e)) (q (w 0xa542fc8bdd005a 0x141c009800d03c2 0xb600887bd1542 0xb4018c15b117d) (w 0xb60088aa1090a 0x23ac2b2861d016d 0x4c16a802d11ce 0x1ef43448067042e))) (q (q (w 0x1f3a016c0190022 0x1fbc09a8cc10ab2 0x17e45ee802d101a 0x4c00681e1052a) (w 0x4455087bd0a0e 0x7840138029005b 0x2a843de8295001a 0x17e42f8865f0712)) (q (w 0x4c108897712a6 0x9400580110036 0x61c14f8384804b 0x3bc05a872b03b2) (w 0x6ec0e080450976 0x65c0068025185e 0x25dc4a985f917ba 0x4400d80130422))))) (q (q (q (q (w 0x1fa00dc2950016 0x27d43de8025805a 0x340f080fd016a 0x92013c0110026) (w 0x33042ed8023148e 0x3401380ef097e 0x4c029845b0f7a 0x9614a80111542)) (q (w 0x20544028973100d 0x1ac408b8811101a 0x2ac25181270d1e 0xabc12882950042) (w 0x2d4395818704d6 0x1664181815f01de 0x340128c2f0376 0x4c3de8197052a))) (q (q (w 0xf4c1e483890bee 0x44550845b06aa 0x8b403c402180a6 0x65c14a817b0376) (w 0x122c2208713123a 0xd541c48aa10662 0x1eb418180b50022 0x306416f82e716c2)) (q (w 0xe44010867b132a 0x116c2f885f706aa 0x301c496846100a6 0x4c00d89890a82) (w 0xa540cb80111542 0x11f2008c00d0016 0x224200dc5650a92 0x129444740218022)))) (q (q (q (w 0x121423f88a5111a 0x224c44a846d0042 0x9600888990016 0xebc18184170669) (w 0xdf41bf80af0056 0x9e226807507fe 0x168c50d84750851 0x222c44980190c0e)) (q (w 0x11cc02e814c8053 0xd9c1ee80708057 0x110c140830909ae 0x3140658109020a) (w 0x223c30584730056 0xa444684130982 0x221c4458549171a 0x642038893112a))) (q (q (w 0x25dc02a402d8fc2 0xffc013870306fa 0x1e243e2802d00ea 0x24944ac89c30c76) (w 0x1e9c40086cb0d5a 0xd6c3d5879f0f4a 0x226c30e85650572 0xa5c344889d0032)) (q (w 0x17dc30a860f1752 0x22640058893001a 0x9e0108011004a 0xebc48b857f0669) (w 0xffc55780af0606 0x314238897c805b 0x326417f8bf3111a 0x15408985f101ae)))))) (q (q (q (q (q (w 0xd1415f802d044e 0xd1c447837f0612 0x1f8403a83ff06fa 0xffc381837d12ee) (w 0x20044ac87c500ea 0x3432a8af10f4a 0x224c2ff8027004a 0x6415c88990016)) (q (w 0x84576889b052e 0x2ea444e402d8022 0x440108025005a 0xa2016c0250c2a) (w 0x643038a1b13c2 0x2eec3f040399126 0x326201fc25b018a 0x12f4259888f0dda))) (q (q (w 0xc2412a843b0056 0xfc2f585270a52 0x1e245c68039111a 0x1b2c35689590c76) (w 0xd6c3d587a50f4e 0x226c30e85650572 0x183c5d48689113a 0x185414b80190c0e)) (q (w 0x9c016888b0a92 0x224c44c80250042 0x2c0088887112a 0xc243318af08023) (w 0xbf4221889d055e 0x1f8440080df0baa 0x224c2ff85650a96 0x1f82010c85306ae)))) (q (q (q (w 0x224424280210982 0x2ac42db40218532 0x270c3c486e11422 0x1eac3d287a7144e) (w 0xc2417e82af0f5e 0x1304447844308e6 0x214c2a581d101be 0x1f841ab88930aca)) (q (w 0x2c1128891090a 0x178c28a829910a6 0x2c44c80110042 0x2e6c2bf80148043) (w 0x41c20a8c02804b 0x37c2608025087a 0x224414c87e1090e 0x4444c80211116))) (q (q (w 0x226c57c88908043 0xfe455540218042 0x1f842d28aad1932 0x22443e2888f08fe) (w 0x24bc2a98204804f 0x142c09984e90586 0xb61fc8087098a 0x1bb423485f70da5)) (q (w 0x326201cc34d09ca 0xf74392402d805a 0x137c19b850b1422 0xe401684b7142a) (w 0x159401e80c50fc2 0x1f1401386891136 0x11d400c889108fe 0x221c4458a1b0bd2))))) (q (q (q (q (w 0x44429854b112a 0x223400588931132 0x1f82013c88f0042 0x1141d786190f22) (w 0x32641be83c71676 0x27401c84fd0a06 0x17dc1a3846708c6 0x224424080470c1e)) (q (w 0x2264008888f004e 0x774584807c804f 0x281c0b187ab144e 0x1af44b586b50576) (w 0xd041d985930b2a 0x11c4302854b0c3a 0x12ac2568565044a 0x112a016c017053a))) (q (q (w 0x16419b821f1546 0xc2418a837f06ee 0x289c49289590846 0xf743d5879f0f4a) (w 0x2b1c1c183b30b2a 0x2ea444e83410c16 0x221c00d888b114a 0x1024302854b112a)) (q (w 0x224400588930aca 0xe600b829d044a 0x143a01fc54b0d09 0x222c01f83dd1992) (w 0xb444e86831532 0x11c444880390952 0x9c00b829d0aca 0x22544438021111a)))) (q (q (q (w 0x214c44c800b1126 0x31417740218022 0x24a439886a30ff2 0x159400f87e11246) (w 0x18142a58895110e 0x17a400c8475061e 0xf7c1f088531126 0x226c04785de803f)) (q (w 0x10840058891003e 0x177c0478890803f 0x159401f40278842 0x224c00f80271136) (w 0x224200fc8530016 0x4400f888b150a 0x6200fc0211132 0x1aa44484027972a))) (q (q (w 0x7e010801f111a 0x26443b987a90ff1 0xc3c23780218e92 0x11fc42c885d0a92) (w 0x269a016c5650912 0xae430185ed0bca 0x11d401082708073 0x862b28549061e)) (q (w 0x1ab43d4807704b5 0xae4301874d1322 0x21ac15887fc807f 0x15941ad8af10c36) (w 0xc6a021cb950572 0x142c43584d718ce 0x1ff425484ab0baa 0x1cb2023c4711462))))))) (q (q (q (q (q (q (w 0x12d459d8a3f060e 0x10ac023885d068e 0x17842f383ff057e 0x249449d825b0f82) (w 0x10c3d5879f0d5a 0xb401c802110b2 0xae43018421019e 0x1ff2016cb950aca)) (q (w 0x9442c4039888e 0x7f434e802b006a 0x2e5442a8863072a 0x178412b816d092a) (w 0xae412d823d047e 0x2e3401540438c06 0x142c1ff88590a92 0x159415c804309ae))) (q (q (w 0x13045ca885510c6 0x21ac2ab87fc8087 0x1f0401c885d0086 0x1b2c356893b0f12) (w 0x2e543d5879f0f4e 0x2ea44354039890a 0x2e5415c803915e2 0xfe45944039890a)) (q (w 0x290453f404387de 0x142c26b8b7d089e 0x11cc1ac816b0086 0x215443188590a92) (w 0x24ec492860b0612 0x1f043d2863b0f3e 0x10e5ca82b915e2 0x10c01283ff057d)))) (q (q (q (w 0x105415e886b0f82 0x10f4221885d080e 0x31406580c7143e 0x216c24284c10072) (w 0x3a016cb95005a 0xbfc40680d7034a 0x9431c85f10bee 0x2b02007c4c1090a)) (q (w 0x1f3c0b480630bf2 0x240426b813705aa 0x15fc00a8557178e 0xebc40684c1090a) (w 0x10f419880c5074a 0x89430185a7172e 0xae400784c1090a 0x2b0411b8540801f))) (q (q (w 0x3d40b482c905ba 0x562fb85fb033e 0x2e458d81710a15 0x15fc00a873301ba) (w 0x1f3c2ab84c1090a 0x3e007880d082a 0x25ac53f82f90c95 0x321200ac6f10c3a)) (q (w 0x8f400a8a07128e 0x6c41108155174a 0x240400ac61d0c16 0x180c2a7880d0baa) (w 0x89447c88ad0572 0x12ac2568409019e 0x5c2012c4711462 0x142c406803b063e))))) (q (q (q (q (w 0x9601288c507fe 0x3cc5a1803b1019 0xb342854039801a 0xe440684e901f2) (w 0x3c469802511c2 0xfbc1f388c4804b 0x131451888b508ea 0x1f3c01284a9096e)) (q (w 0x52012c00f11a6 0x12b411282b90c06 0x147a00ac4090956 0x13b428782fb07de) (w 0x54480868305ce 0x238425487cf101a 0x11fc51888c50166 0x33c012846d0912))) (q (q (w 0x23e4430800f11a6 0x44005802d115a 0x59438a400f803e 0x121460084c101be) (w 0x25ca00ac2430526 0x28bc135815f055e 0x2b22012c2430526 0x94016c2c516fe)) (q (w 0x2164430824310d6 0x5442d8293150a 0xb6121802c804b 0xc31f84a91459) (w 0x6c0168715000a 0x1a0c5b2885d0812 0x216442d8c31004a 0x2a14006824310c2)))) (q (q (q (w 0xba200dc0150526 0x23c438689cf041e 0xabc51b8ab505aa 0x9ac3ce815f013e) (w 0x2cc0068243145e 0xd22012c293150a 0x83c403880508ea 0xb60628123146e)) (q (w 0x27c31880a505d1 0xb451081d702be 0x23c438689cf0d8a 0xb616a80b3001a) (w 0x27c31880a50f75 0xb41578a2103ae 0xb1408180150526 0x3d402580e9008a))) (q (q (w 0x6c01282c51592 0x641498243150a 0x4400f800b001e 0x5624284c2801f) (w 0x1f9c3f4830f06b1 0x6a436e89230fde 0x2a3c0af82870312 0x90c1498633145e)) (q (w 0x1024010401b844a 0x1fac3f3802182b6 0x11d401e40258fde 0x18cc37d8024805b) (w 0x2cc00a801b018a 0x2c0078293150a 0x9600f89db055e 0x2d943f780210fd5)))))) (q (q (q (q (q (w 0x3144ed82af004a 0x543f380b30036 0x3c00f8293150a 0x11bc01640218016) (w 0x1f8c3f787f10fd2 0x62436f86dd12a2 0x8407280b50516 0x5400d80c50fce)) (q (w 0x3c00580b3044a 0x7c1498a850486 0x5600780110fba 0x1f7400c8b950fdd) (w 0x5400780110016 0x562f488c0801f 0x6e19088e1119e 0x2cb400c805b153a))) (q (q (w 0x2bb400f80110016 0x2be400780670d12 0x2362007c00f00ce 0x2bb446485e915f2) (w 0x2322010c01911fa 0x219c47e80190bd2 0xcdc305844a804b 0x142c1bb891109ae)) (q (w 0x204425483ff0416 0x24944c884270fa2 0xd9437c87010612 0x1024658847104ae) (w 0x236447e81670c0e 0x19c00c82b90912 0xfcc0ea402d8042 0xd0c39683970bee)))) (q (q (q (w 0x239c1a3809d096a 0x23640128489005a 0x352012c867001a 0x13243e883ff0a72) (w 0xdfc1ff87d0805b 0x16a419184430046 0xb42fb84170c72 0xb6242881101f6)) (q (w 0x27c40208afb095d 0x1dcc3d58c67043e 0x1ab4492893b13c6 0xe630586f90dfe) (w 0xdc0f9821f17dd 0x110c18487970dba 0x95c06280cb018e 0x24443058039056a))) (q (q (w 0x59c30389031166 0x11cc20382b90842 0xde032841311ce 0xe60b389790429) (w 0x121401b82b11021 0x190a01bc0fb0be6 0x1ea01ec0390952 0xebc05580af0126)) (q (w 0x2e5c4088331074a 0xba424280fb0876 0x59c36e899b042e 0x219c05988c911fa) (w 0xb405988c9006e 0x219c0108067004a 0xe201bc8fd0032 0xb4059803701f6))))) (q (q (q (w 0x19c01284850572 0x219c47e80190042 0x25b45c385a88043 0x965718a3713b6) (w 0x90c00687f31022 0x92010c0210526 0x361218293001a 0x44005800f0041)) (q (w 0x86479800f803e 0x2445cb80f30129 0x12043bf40258996 0x1f9c2f487ee805b) (w 0x104c23d8024806f 0xe633e84f4804b 0x363f6800d1015 0x9e42f88ed004e))) (q (q (w 0x237c57585e91185 0x23b401388f5002e 0x9e006801910be 0x3400c8b9510bd) (w 0x23b40108011003e 0x1fb2020c00f0016 0x23d402d88df004a 0x3401388d10082)) (w 0x3c0058021003e 0xd8022 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,178144952901663326102283624454911217503564306055006545574891683846),(3,72844532901308143739478149),(4,119860593524869),(5,229),(6,1966264),(7,1966305),(8,1966249),(9,109963914961065),(10,64684910501922991736528937),(11,16979255381),(12,1474612),(13,626466576546281789593043517493),(14,93804306273003612945032023758379995934052440688033095817275736084),(15,1966262),(16,1966192),(18,9335133483419397709981),(20,102767107283361084518080594),(21,419274401176634167214271959880496964812820),(22,76775645009629307463172297),(24,8412670170696002494548),(25,6235476935654840655957),(27,8412616103304641290281),(28,1148557007630295199),(29,4624941558950696396677753244131381),(30,8458299659199629899992081759641641),(31,1535796199658266644),(38,510088727061914897865130557584),(45,16980017239),(47,812120101089538250969568321543),(49,7674561686727914750087),(51,16913277052),(52,968366839288701063),(53,936859236566179975),(65,71334740884036637108084869),(70,72845898136035275568423069),(76,77380144799408472089305221),(95,1076484020563927174),(96,117661972979867),(102,34897165191588469885527861671137484410467102851144),(104,2287666510257906286612),(105,1085469776657268881),(107,9224385467181551575197),(118,945889557857643573877366472783),(120,8412431456273702166628),(123,7932933216593492828311),(127,117659959279767),(140,169911101392742110135970005113797859897929318825152427817013772306),(180,855784546461016199),(184,8412728730136951906404),(190,628937620404673393810716663844),(200,16980287575),(201,549700692145365843257385468049),(218,8191340761509711290518),(220,8892235968219517862033),(222,828762948898046100),(228,4649056922773817245740),(236,102266259734690),(240,105016045478050),(247,138554371768461),(249,89464348029153588610981929),(251,485943991422426614562152604570717117554708),(260,126037785108353633506205716),(269,100617462030486),(271,10920940921525658525704),(272,119688268305299409180672066),(279,4888533663192399559239826121416837),(291,1008905832333623428),(299,1387141674136010772),(307,140203907621083),(334,2064508),(336,76170444013856571673182348),(341,13356032126),(351,972891882211385479),(365,100617462030469),(368,633902378359572659780545953951),(385,896305396087570564),(387,124804368744580),(400,1139528367697362984),(409,1026937276696404100),(426,963883583378350214),(429,1711436586065690677),(432,17114734818),(434,217903139613466045104141926420),(448,72844532914822791717707926),(461,114861087508177387602452557),(464,130855172759687),(465,51344007512732112081928407584877281324),(482,15385039467770274086965),(483,118211460276420),(493,1085485721589112977),(527,981902380739747986),(556,250093509865237177021342490644),(560,122608969900183),(567,12544240881519320178708),(572,7933059328929877647522),(604,995412629462950021),(605,6752269528384962347140),(620,8892357587952733921380),(636,1711436585125765173),(658,77379554481079015668506758),(662,1769950940997263366),(663,141304156618864),(669,6003850754157854623380473691291652),(687,11363649245956354228265),(694,619037123143192010986097950867),(720,1085491218677219400),(721,100067638419477),(749,60150848751903525773131908),(751,139102583947446),(756,454910296507981865),(783,9445818447611515347106),(788,15385147558008749203492),(800,963870936913952918),(807,968375087236694163),(811,9445746396065931976861),(819,1153054011731583152),(840,1751936540138848260),(843,1787965337157812228),(846,1823994134176776196),(853,128452353101016640017170444),(854,3547445),(861,986407080079646870),(868,3514649),(869,3547417),(873,1017922379652071575),(889,9408974517204422500559),(906,68915560935102388437680260),(915,3481929),(916,16175079608),(947,100065357119620),(948,123155101302916),(953,3481957),(955,257522057164172478927826354196),(970,12101519022650443767849),(971,126034354072493372836585513),(990,17181368489),(1050,5071072874953927396989990335668381),(1087,959367336615452819),(1114,1026940575633997924),(1117,132506185244873),(1170,3383639),(1172,3416445),(1181,3383679),(1189,123157584470148),(1195,972895731106521238),(1210,16175079639),(1212,3416373),(1222,1842018981268070406),(1223,1148522920622260386),(1224,3514709),(1227,17181352105),(1229,10920940906132697063460),(1247,115759001083088888255889430),(1250,9445818456959444689053),(1257,15385147574505182036028),(1261,103366375415941),(1265,3481897),(1266,1126024165750956215),(1267,7969930299079092478085),(1273,17181368501),(1276,9445818464105330745517),(1277,1153054011731607725),(1278,17181630677),(1279,77380550699847784177729740),(1280,833265998501306502),(1286,102762421323925919114084425),(1288,99135643847059385736527913),(1293,1026930678417760325),(1299,3547433),(1304,563000536862466101),(1307,851279847053607069),(1311,972895730301067411),(1340,7674638263315883761806),(1356,17181712585),(1367,7674750854955835465861),(1370,855785096552530095),(1376,15167725703),(1378,115464222261428491102158895),(1380,828762948696719495),(1393,828762948696924319),(1398,16980385993),(1413,140203907399846),(1415,8892262985418564313228),(1417,1819512527466668073),(1426,8892299018614703702167),(1429,564566552341255224669725327508),(1432,972895731106103431),(1436,8892303531561723240583),(1437,972891882211819653),(1442,14093884498194169970782),(1444,8892267488468435869836),(1462,990912328840544404),(1466,16980517048),(1476,1022438075987951764),(1482,563012082606710825),(1490,2474746160557239841457292339200020),(1493,16175079640),(1514,16980517080),(1525,3910970977696532979718),(1529,8301958157414907936913),(1531,17181712597),(1544,1071974923109998775),(1554,123159933731020),(1576,9445818464107209957521),(1578,1013429226996031622),(1583,10330573045876064944135),(1588,1148550411231617183),(1591,89471357805394803795492870),(1612,119860593524918),(1632,860288145685758111),(1646,1008906932516479108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1458329 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xb424085f712ad 0xe446885e91186 0x1fb4405802501ee 0x237c00c885f11da) (w 0x2e5447a829300b6 0x217c00682930032 0x7c007802111da 0x1da2006c00b0022)) (q (w 0x1f3459c84011676 0x230c1a38481147e 0x8c03d400f8bd2 0x2cac04483fb015e) (w 0xf6c1c08b31184a 0x85c0c480f90d76 0x266c0d587cd1016 0x1534032803d0dba))) (q (q (w 0x68c0b3883706ae 0x27f429782b90826 0x234423d8bd50b5a 0x224400588ed001e) (w 0x170c1e34011801a 0x4446184791822 0x3400788d113fa 0x2c4768891106e)) (q (w 0x4645d88c2801f 0x2142e6853d0701 0x2abc0578cdd03de 0x3b4110401f906e) (w 0x2c41c086970556 0x22a441b830319ba 0x332010c40911de 0x64c15584d70c16)))) (q (q (q (w 0x1a0417040238702 0x4ec228860b11ee 0x4bc151802301d2 0x44c0108081014e) (w 0xcdc00f823101a6 0x224441b800b06f2 0x12ac254840911de 0x1ac00b829d095a)) (q (w 0x72200fc8c3001a 0x3440d386ab03f2 0x13e41ad8b130c3a 0x1ad4637807d0a42) (w 0x3ac34e86910db2 0x202c00f8059021a 0x278c36487ab18be 0xc2418b89251276))) (q (q (w 0x1c0435687ed095a 0xd943e686f90dfe 0x33c23882571462 0x5c14e84090572) (w 0x4447788a911a2 0x23b40b3800f11be 0x279a00bc00d0016 0x1f3415f87690646)) (q (w 0x121c40587ed10fe 0x344618011002e 0x14b43bb40119122 0x150c36a823d0a2a) (w 0x17c19b8c6f17d6 0x6240f984731422 0x15340b380650356 0x317c075853a802f))))) (q (q (q (q (w 0x2e242a1401f821a 0x20458783550972 0x31c29d80350ed2 0xc24189801f018a) (w 0x85c0c4887f002e 0x266c0d5821f1016 0x224436186dd0e46 0xd5c0b388ef1152)) (q (w 0x19446f84730a9a 0x8c404b8a78802f 0x20404182a1184a 0xe040f180ac803f) (w 0x67c0498ac100c6 0x202c00f876919ba 0xd6c20b84150ac6 0x179c0628b890882))) (q (q (w 0x157c12b84a90612 0x25e449486290f2e 0x59c1288837002e 0xa7415c87cd0a9a) (w 0x23b42f488d10322 0x3c46f800d1122 0x2db200fc0110016 0x12a41848c25018a)) (q (w 0x1e5c1f883fb04ae 0x5c00f89790c52 0x64414e82b90fda 0x15343e685e911a2) (w 0x3400788df0022 0x3e00588ed02ce 0x1a407c80070975 0x193c41b880b0f9a)))) (q (q (q (w 0x1f32003c295032e 0xa540cb88c30372 0x3c42f8891001a 0x202c1178cdc8023) (w 0x190400883570026 0xa540cb8837000e 0x34448800f10be 0xb6c4a5821a800f)) (q (w 0x170c05687cc801f 0x67c022804b0a8a 0x1c5405a87690bb6 0xa4c12188370016) (w 0x1c00c800f13e6 0x1fb2008c00d1122 0x2c9407e401381b6 0x1fb451b819b15c6))) (q (q (w 0x44002800313b6 0x641498243106e 0x460068891000e 0x6f45648013048d) (w 0xe82009c2430526 0x1c5405a87690bb6 0x1fb200bc243106e 0x276c0f08ab5146e)) (q (w 0x4c00885c5002e 0xa4c12189f3001e 0x20dc44880070032 0x27fa003c00d0016) (w 0x3e62a838907da 0x233a008c7290019 0x5447040138062 0x135c4df8b44802b)))))) (q (q (q (q (q (w 0x17dc06b8009138a 0x150c2c8859d0be2 0x3a004c60b0a8a 0x1d42007c68d017e) (w 0x149422884a913a6 0x182c2048009066e 0x3a407e8013002a 0x9f430e8003000a)) (q (w 0x27cc00c80110572 0x2c006868d17ee 0x2a6200bc00d12ea 0x11b45d5401f8d1a) (w 0x5e006801f002e 0x4a010c9750019 0x2fdc0058021006e 0x3434689f30032))) (q (q (w 0x122404c87b88043 0x3434680170042 0x7e00f800c802f 0xc00289750201) (w 0x5e00680170043 0x5c30085ff11a5 0x343468bf70016 0x16c00a8018802f)) (q (w 0x25d401082930026 0x5c0338b7515da 0x343468bf70016 0x8414a8320802f) (w 0x1a345fb8b7512ea 0x102400487dc8047 0x11b4007885d01fa 0x3a4005860f12ea)))) (q (q (q (w 0x216c13e8003000a 0x19c14a868d17ee 0x4400680170046 0x32004c00d0042) (w 0x2c2c43540118042 0x183c3de827d001e 0x1a3400580230c22 0x440048003001a)) (q (w 0x24042f488cc802f 0x16c0078b0b0043 0x2a6413e8013002a 0x2c308860f12ea) (w 0x64004800317ee 0x34346801113e6 0x844354003802e 0x15140288a008013))) (q (q (w 0x4627f84610b9e 0x199c1f685050ad9 0x1d9c50080bb0b9e 0x14c007401780a2) (w 0x4400b8544801f 0xcc29183648023 0xa414c82b9007e 0x224c44a80190b46)) (q (w 0x5e50d84710812 0x1314046813d1069 0x35c64c83f7138a 0x167c00b87e1146e) (w 0xccc00780110b3a 0x17dc308860f1532 0x208400185f10bf2 0x223444780ff0016))))) (q (q (q (q (w 0x1a345fb85df00ce 0x1b4a008c007001a 0x2a640078017052e 0x2fdc446800b0c1e) (w 0x1ca4033800d0d1a 0x223c2ef8011001a 0x1c006868d17ee 0x46003800d12ea)) (q (w 0x33c40684591009 0xc1c0b480218ffa 0x18cc00785430a2a 0xa544f980190006) (w 0x11b413e827b04ee 0x25d454c80130c1e 0x2c006868d17ee 0x6402d801a8007))) (q (q (w 0x3bc28a80208037 0x19c00780030a86 0x2a6423680130036 0xa5413e860f12ea) (w 0x27cc00c8bf70016 0x44394800d0d1a 0x1a001c007001a 0x22007c00d0e52)) (q (w 0x17842f38ac518d2 0x1ab4015825b0ffa 0x1d3438586c30f62 0x218442c846f078a) (w 0x182442e886310aa 0x263a008c2b9019e 0x19d445a84d913f2 0x99c37985e90be2)))) (q (q (q (w 0x242d083610b36 0x1a344f980190016 0x187c0974009801a 0x7420180850182) (w 0xb5466081db0f9e 0x12a430e82b9019e 0x764068a310956 0x2d1404682090f61)) (q (w 0x143c2c884d702e2 0x5c40da402193f6 0x462011c3f709b2 0xd6c5d2879f047e) (w 0xed44f285630a2a 0x1401782a3083e 0x3c401d8bf3025e 0x66c0ec8113009a))) (q (q (w 0x135c27581710702 0x8c28786570042 0x22b447c880d003a 0x102415c80cf0c12) (w 0x187401b860b0caa 0x28c425684ab0952 0x4400a84710012 0x6c03380130032)) (q (w 0x27cc001800f052a 0x2c006868d17ee 0x16446284003800e 0x158c2b883a30f92) (w 0x231c44f817d04ae 0x195400185e902ce 0xae400880150012 0x6c30480cf00ce))))))) (q (q (q (q (w 0x645fb800b0026 0x34003868d13e6 0x1a3454c800f052a 0x1c4ba800d000e) (w 0x7c4154003801a 0x206441d882f0bd2 0x6400782950006 0x1a345fb800b13e6)) (q (w 0x1a001c007001a 0x5c0334005803e 0x25d4446888f0bbe 0x1c006868d17ee) (w 0x1ca4001800b000a 0x2004c007001a 0x28443ca80eb0672 0x1ea462f810d043e))) (q (q (w 0x26443658a270e4e 0x11bc0fb874d0e92 0x623a80650a9a 0x26343a0839b07c9) (w 0x28443ca805f0672 0x264439387730f52 0x3e2a684750e92 0x21c5a48a370265)) (q (w 0x12a428784eb1932 0x100c32b800f141a 0x208444385ad0f8a 0x2004062840908ea) (w 0x225444980010fc2 0x177c03385ad110e 0x265c4ba8853111e 0x144458a1b0012)))) (w 0x2fdc001888d0016 0x3800d0d1a 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h27 h28 h32 h64 h76 h115 h116 h122 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u15 := (R u32 (R u16 (R u12 Z783 12) 16) 32)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1458329 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3965 u15 15) u27 27),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1156 85),Z2056,(R u57 Z2952 57)⟩,⟨⟨Z284,Z4046,Z284,Z284⟩,Z1379,(R u124 Z2257 124),(R u124 Z3295 124)⟩,⟨⟨(R Z562 u76 76),Z4147,(R Z562 u76 76),(R Z562 u76 76)⟩,(R u101 (R u65 Z1692 65) 101),Z2467,Z3569⟩,⟨Z929,(R u37 Z1873 37),Z2796,Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3986 u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1195,Z2117,(R u57 Z3112 57)⟩,⟨⟨(R Z352 u69 69),Z4080,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1481 85),(R u101 Z2316 101),Z3328⟩,⟨Z706,Z1752,Z2553,Z3652⟩,⟨Z983,(R u37 Z1911 37),Z2840,Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4007,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1256 u27 27),(R Z2168 u122 122),Z3192⟩,⟨⟨(R u65 Z450 65),Z4104,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1536,Z2368,Z3432⟩,⟨(R Z771 u80 80),(R Z1791 u51 51),(R (R (R u115 Z2642 115) u116 116) u123 123),Z3696⟩,⟨(R Z1040 u116 116),(R u37 Z1971 37),Z2888,(R Z3900 u8 8)⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4026,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1317,Z2214,(R Z3235 u64 64)⟩,⟨⟨Z505,Z4125,Z505,Z505⟩,Z1595,Z2411,Z3512⟩,⟨Z894,Z1840,(R u101 (R u85 Z2746 85) 101),Z3749⟩,⟨(R u85 Z1104 85),Z2023,(R u57 Z2922 57),(R (R Z3945 u14 14) u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3971 u15 15),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1166 85),(R u57 Z2067 57),(R u57 Z2956 57)⟩,⟨⟨Z289,(R Z4052 u27 27),Z289,Z289⟩,(R Z1390 u123 123),(R u124 Z2266 124),(R u124 Z3302 124)⟩,⟨⟨(R u16 (R u12 Z576 12) 16),Z4159,(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,Z1712,Z2475,Z3614⟩,⟨Z936,(R u101 Z1889 101),Z2801,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3993,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1215,Z2141,(R u121 Z3138 121)⟩,⟨⟨Z402,(R Z4085 u48 48),Z402,Z402⟩,(R u85 Z1490 85),Z2329,Z3337⟩,⟨(R Z718 u80 80),Z1756,Z2563,Z3658⟩,⟨(R Z1011 u28 28),(R u101 Z1934 101),(R u115 Z2851 115),Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4013,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1274 121),Z2188,Z3204⟩,⟨⟨(R u12 Z463 12),Z4110,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1546,Z2373,Z3437⟩,⟨(R Z775 u80 80),Z1800,Z2659,Z3712⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R Z2906 u116 116),(R Z3906 u8 8)⟩⟩,⟨⟨⟨Z173,Z4032,Z173,Z173⟩,(R Z1336 u122 122),(R Z2221 u123 123),Z3241⟩,⟨⟨Z512,Z4131,Z512,Z512⟩,Z1599,Z2415,Z3522⟩,⟨Z899,Z1845,Z2766,Z3769⟩,⟨(R u85 Z1108 85),Z2043,(R u57 Z2926 57),(R Z3950 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3977 u15 15),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1170 85),(R u57 Z2080 57),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u15 15),(R (R Z4056 u27 27) u48 48),(R (R (R Z322 u5 5) u8 8) u15 15),(R (R (R Z322 u5 5) u8 8) u15 15)⟩,Z1422,(R u37 Z2281 37),Z3317⟩,⟨⟨Z645,Z4164,Z645,Z645⟩,Z1727,(R Z2486 u80 80),Z3619⟩,⟨Z968,(R u101 Z1895 101),Z2806,Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3997,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1224,Z2148,Z3155⟩,⟨⟨Z406,Z4093,Z406,Z406⟩,(R u32 Z1501 32),(R (R Z2353 u14 14) u48 48),Z3352⟩,⟨Z722,Z1761,(R (R Z2588 u116 116) u122 122),Z3665⟩,⟨Z1016,(R u101 Z1939 101),Z2862,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4017,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1288,Z2194,(R Z3209 u122 122)⟩,⟨⟨Z479,(R Z4115 u48 48),Z479,Z479⟩,(R Z1550 u96 96),Z2377,Z3447⟩,⟨(R u21 (R u1 Z842 1) 21),(R u115 Z1810 115),(R (R Z2669 u51 51) u60 60),Z3718⟩,⟨(R u85 Z1065 85),(R u101 Z1996 101),(R Z2911 u116 116),(R Z3914 u8 8)⟩⟩,⟨⟨⟨Z180,Z4037,Z180,Z180⟩,(R Z1340 u122 122),(R u12 Z2227 12),Z3252⟩,⟨⟨Z551,(R Z4136 u48 48),Z551,Z551⟩,(R u32 (R u16 Z1609 16) 32),Z2424,Z3534⟩,⟨Z921,Z1853,Z2771,Z3778⟩,⟨Z1129,Z2047,(R u121 Z2939 121),(R Z3955 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3982,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z1187 32),(R u121 Z2102 121),(R u124 (R (R Z3104 u116 116) u122 122) 124)⟩,⟨⟨Z343,(R Z4061 u27 27),Z343,Z343⟩,(R (R Z1441 u76 76) u96 96),(R u101 Z2304 101),Z3322⟩,⟨Z651,Z1735,(R u121 (R u115 Z2516 115) 121),Z3644⟩,⟨(R u115 Z972 115),Z1905,(R Z2829 u51 51),Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4001,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1232 u96 96),Z2158,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z441 65),Z4100,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u32 Z1513 32),Z2362,Z3386⟩,⟨Z766,Z1770,(R (R Z2593 u116 116) u122 122),Z3680⟩,⟨Z1036,(R u37 Z1960 37),Z2882,(R (R Z3896 u8 8) u14 14)⟩⟩,⟨⟨⟨Z141,Z4022,Z141,Z141⟩,(R Z1310 u28 28),Z2201,Z3231⟩,⟨⟨Z495,Z4120,Z495,Z495⟩,(R u32 Z1562 32),Z2394,Z3505⟩,⟨(R u85 (R u65 Z868 65) 85),Z1819,(R u37 (R u21 Z2720 21) 37),Z3724⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2000 101),(R u57 Z2918 57),(R Z3941 u14 14)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4041 u48 48),(R Z189 u76 76),(R Z189 u76 76)⟩,Z1372,Z2251,(R Z3262 u123 123)⟩,⟨⟨Z557,Z4142,Z557,Z557⟩,(R u37 (R u1 Z1666 1) 37),Z2429,Z3563⟩,⟨Z925,(R Z1867 u116 116),Z2792,Z3794⟩,⟨(R u21 Z1140 21),Z2052,(R u121 Z2943 121),(R Z3961 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3968 u15 15),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1157 85),Z2057,(R u57 Z2953 57)⟩,⟨⟨Z286,Z4048,Z286,Z286⟩,Z1381,Z2260,(R u124 Z3296 124)⟩,⟨⟨(R Z563 u76 76),Z4154,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u101 (R u65 Z1698 65) 101),Z2469,Z3570⟩,⟨Z930,(R u37 Z1875 37),Z2797,Z3826⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3989,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1197 32),Z2138,(R u57 Z3117 57)⟩,⟨⟨Z391,Z4081,Z391,Z391⟩,(R u85 Z1482 85),(R u101 Z2317 101),Z3331⟩,⟨Z714,Z1753,Z2554,Z3653⟩,⟨Z989,(R u37 Z1913 37),Z2841,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4008,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u121 Z1265 121),(R Z2169 u122 122),Z3193⟩,⟨⟨Z455,(R Z4105 u48 48),Z455,Z455⟩,Z1543,Z2369,Z3433⟩,⟨(R Z772 u80 80),Z1796,(R (R (R u115 Z2644 115) u116 116) u123 123),Z3707⟩,⟨(R Z1041 u116 116),(R u37 Z1972 37),Z2893,(R Z3901 u8 8)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4028,(R u12 Z156 12),(R u12 Z156 12)⟩,Z1325,(R Z2217 u123 123),(R Z3236 u64 64)⟩,⟨⟨(R Z506 u76 76),Z4127,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1596,Z2412,Z3514⟩,⟨Z896,Z1842,Z2753,Z3752⟩,⟨(R u85 Z1105 85),(R (R Z2033 u8 8) u48 48),(R u57 Z2923 57),(R Z3947 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3972 u15 15) u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1167 85),(R u57 Z2070 57),(R u57 Z3011 57)⟩,⟨⟨Z290,(R Z4053 u27 27),Z290,Z290⟩,(R Z1391 u123 123),(R Z2271 u76 76),Z3304⟩,⟨⟨(R u16 (R u12 Z583 12) 16),Z4160,(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,Z1723,(R Z2483 u80 80),Z3615⟩,⟨(R (R Z960 u27 27) u51 51),(R u101 Z1890 101),Z2802,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3994,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1218,Z2142,(R u121 Z3143 121)⟩,⟨⟨(R Z403 u80 80),(R Z4086 u48 48),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u85 Z1493 85),Z2335,Z3338⟩,⟨(R Z719 u80 80),Z1757,Z2565,Z3660⟩,⟨(R Z1013 u28 28),(R u101 Z1936 101),Z2856,Z3879⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4014,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1277 121),Z2191,(R Z3205 u122 122)⟩,⟨⟨(R u12 Z473 12),Z4112,(R u12 Z473 12),(R u12 Z473 12)⟩,(R Z1547 u96 96),Z2374,Z3439⟩,⟨Z776,(R u115 Z1801 115),Z2660,Z3713⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R Z2907 u116 116),(R Z3907 u8 8)⟩⟩,⟨⟨⟨Z174,Z4033,Z174,Z174⟩,(R Z1337 u122 122),(R Z2222 u123 123),Z3245⟩,⟨⟨(R u12 Z516 12),Z4132,(R u12 Z516 12),(R u12 Z516 12)⟩,(R Z1601 u96 96),Z2417,Z3524⟩,⟨Z901,Z1846,Z2767,Z3773⟩,⟨(R u85 Z1109 85),Z2044,(R u57 Z2927 57),(R Z3951 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3979 u15 15),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1171 85),(R u121 Z2093 121),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z331,(R Z4057 u27 27),Z331,Z331⟩,(R u124 Z1424 124),(R u37 Z2285 37),Z3318⟩,⟨⟨Z647,Z4167,Z647,Z647⟩,Z1728,(R Z2487 u80 80),Z3620⟩,⟨(R u115 Z969 115),(R u101 Z1896 101),Z2814,Z3835⟩⟩,⟨⟨⟨Z87,Z3998,Z87,Z87⟩,Z1227,Z2152,Z3158⟩,⟨⟨Z429,Z4095,Z429,Z429⟩,(R u32 Z1504 32),Z2356,Z3359⟩,⟨(R Z723 u80 80),Z1762,(R (R Z2589 u116 116) u122 122),Z3666⟩,⟨Z1017,(R u101 Z1941 101),Z2863,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4018 u27 27),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1293,Z2195,(R Z3210 u122 122)⟩,⟨⟨(R Z484 u14 14),Z4116,(R Z484 u14 14),(R Z484 u14 14)⟩,(R Z1552 u96 96),Z2379,Z3449⟩,⟨(R u21 (R u1 Z847 1) 21),(R u115 Z1811 115),(R u37 (R u21 Z2710 21) 37),Z3719⟩,⟨(R u85 Z1066 85),(R u101 Z1997 101),(R u57 Z2914 57),(R Z3916 u8 8)⟩⟩,⟨⟨⟨Z183,Z4038,Z183,Z183⟩,Z1368,(R u12 Z2232 12),(R Z3258 u123 123)⟩,⟨⟨Z554,(R Z4137 u48 48),Z554,Z554⟩,(R u32 (R u16 Z1614 16) 32),Z2426,Z3538⟩,⟨Z922,Z1855,Z2776,Z3780⟩,⟨(R u21 Z1130 21),Z2048,(R u121 Z2940 121),(R Z3957 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3983,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1189,(R u121 Z2106 121),Z3105⟩,⟨⟨Z344,(R Z4063 u27 27),Z344,Z344⟩,Z1447,(R u101 Z2307 101),Z3324⟩,⟨Z656,Z1749,Z2541,Z3645⟩,⟨(R u115 Z980 115),(R u37 Z1906 37),(R u115 Z2837 115),Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4002,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1235,(R Z2164 u122 122),Z3183⟩,⟨⟨(R u65 Z443 65),Z4101,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1515 32),Z2365,Z3403⟩,⟨Z768,Z1774,(R u115 Z2636 115),Z3689⟩,⟨(R Z1037 u116 116),(R u37 Z1961 37),(R Z2884 u64 64),(R (R Z3897 u8 8) u15 15)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4023,(R u12 Z149 12),(R u12 Z149 12)⟩,(R Z1311 u28 28),Z2205,(R Z3232 u64 64)⟩,⟨⟨Z502,Z4122,Z502,Z502⟩,(R (R Z1579 u15 15) u27 27),Z2399,Z3508⟩,⟨(R u85 (R u65 Z873 65) 85),Z1822,(R u101 (R u85 Z2736 85) 101),Z3742⟩,⟨Z1076,Z2009,(R u57 Z2919 57),(R Z3942 u14 14)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4042,(R Z191 u76 76),(R Z191 u76 76)⟩,Z1373,(R u124 Z2252 124),(R Z3263 u123 123)⟩,⟨⟨Z558,Z4143,Z558,Z558⟩,(R u37 (R u1 Z1672 1) 37),Z2462,Z3564⟩,⟨Z926,(R Z1868 u116 116),Z2793,Z3810⟩,⟨(R u21 Z1142 21),Z2053,(R u121 Z2944 121),(R Z3962 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3969 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1158 85),Z2058,(R u57 Z2954 57)⟩,⟨⟨Z287,Z4049,Z287,Z287⟩,Z1384,(R u124 Z2261 124),Z3298⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z4155,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,(R u101 (R u65 Z1703 65) 101),Z2472,Z3610⟩,⟨Z932,(R u37 Z1879 37),Z2798,Z3827⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3990,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z1200 32),Z2139,(R u121 Z3132 121)⟩,⟨⟨(R Z400 u80 80),Z4082,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u85 Z1487 85),(R u101 Z2320 101),Z3333⟩,⟨Z716,Z1754,Z2560,Z3654⟩,⟨Z992,(R u101 Z1932 101),(R u115 Z2849 115),Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4009,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1268 121),Z2170,Z3198⟩,⟨⟨Z459,Z4106,Z459,Z459⟩,Z1544,Z2370,Z3434⟩,⟨(R Z773 u80 80),(R u115 Z1797 115),(R (R (R u115 Z2645 115) u116 116) u123 123),Z3708⟩,⟨(R u21 Z1045 21),(R u37 Z1974 37),Z2894,(R (R Z3902 u8 8) u27 27)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4029,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1328,(R Z2219 u123 123),Z3239⟩,⟨⟨(R Z507 u76 76),Z4128,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1597,Z2413,Z3515⟩,⟨Z897,Z1843,Z2764,Z3756⟩,⟨(R u85 Z1106 85),(R (R Z2035 u8 8) u48 48),(R u57 Z2924 57),(R Z3948 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3973 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1168 85),(R u57 Z2074 57),(R u124 Z3097 124)⟩,⟨⟨Z293,(R Z4054 u27 27),Z293,Z293⟩,(R Z1392 u123 123),Z2276,(R u124 Z3307 124)⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4161,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,Z1724,(R Z2484 u80 80),Z3616⟩,⟨(R (R Z962 u27 27) u51 51),(R u101 Z1891 101),Z2803,Z3831⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3995,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1220,Z2143,(R u121 Z3144 121)⟩,⟨⟨(R Z404 u80 80),Z4087,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1496,Z2346,Z3339⟩,⟨(R Z720 u80 80),Z1758,Z2567,Z3661⟩,⟨(R Z1014 u28 28),(R u101 Z1937 101),Z2859,Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4015,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1280 121),Z2192,(R Z3206 u122 122)⟩,⟨⟨(R u12 Z474 12),Z4113,(R u12 Z474 12),(R u12 Z474 12)⟩,(R Z1548 u96 96),Z2375,Z3443⟩,⟨Z830,(R u115 Z1808 115),Z2663,Z3715⟩,⟨(R u85 Z1062 85),(R u101 Z1987 101),(R Z2908 u116 116),(R (R Z3909 u8 8) u48 48)⟩⟩,⟨⟨⟨Z177,(R Z4034 u27 27),Z177,Z177⟩,(R Z1338 u122 122),Z2223,Z3246⟩,⟨⟨(R u12 Z521 12),(R Z4133 u48 48),(R u12 Z521 12),(R u12 Z521 12)⟩,(R Z1603 u96 96),Z2418,Z3525⟩,⟨Z903,Z1848,Z2768,Z3775⟩,⟨(R u85 Z1111 85),Z2045,(R u57 Z2928 57),(R (R Z3952 u14 14) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3980 u15 15),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1180,(R u121 Z2096 121),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩,⟨⟨Z334,(R Z4059 u27 27),Z334,Z334⟩,(R u124 Z1429 124),(R u37 Z2287 37),Z3319⟩,⟨Z648,Z1729,Z2488,Z3632⟩,⟨Z970,(R u101 Z1898 101),Z2815,Z3837⟩⟩,⟨⟨⟨Z88,(R Z3999 u48 48),Z88,Z88⟩,(R Z1229 u96 96),Z2154,(R Z3179 u64 64)⟩,⟨⟨(R u65 Z434 65),Z4096,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1507,Z2358,Z3372⟩,⟨Z762,Z1763,(R (R Z2591 u116 116) u122 122),Z3668⟩,⟨Z1020,Z1957,(R Z2880 u64 64),Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1296,Z2197,Z3211⟩,⟨⟨Z491,Z4118,Z491,Z491⟩,Z1553,Z2380,Z3500⟩,⟨(R u21 (R u1 Z849 1) 21),Z1813,(R u37 (R u21 Z2716 21) 37),Z3721⟩,⟨(R u85 Z1068 85),(R u101 Z1998 101),(R u57 Z2915 57),(R Z3917 u8 8)⟩⟩,⟨⟨⟨Z186,Z4039,Z186,Z186⟩,Z1369,(R u12 Z2238 12),(R Z3259 u123 123)⟩,⟨⟨Z555,(R Z4139 u48 48),Z555,Z555⟩,(R u32 (R u16 Z1620 16) 32),Z2427,Z3543⟩,⟨Z923,Z1859,Z2790,Z3782⟩,⟨(R u21 Z1131 21),Z2050,(R u121 Z2941 121),(R Z3959 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3984,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z1191 32),(R u121 Z2109 121),(R u57 Z3106 57)⟩,⟨⟨Z346,(R Z4064 u27 27),Z346,Z346⟩,(R u21 Z1452 21),(R u101 Z2310 101),Z3325⟩,⟨Z660,Z1750,Z2548,Z3649⟩,⟨(R u115 Z981 115),(R u37 Z1907 37),(R u115 Z2838 115),Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4005,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1242 57),(R Z2166 u122 122),Z3186⟩,⟨⟨(R u65 Z446 65),Z4102,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1532,Z2366,Z3410⟩,⟨Z769,Z1783,(R u115 Z2639 115),Z3690⟩,⟨(R Z1038 u116 116),(R u37 Z1969 37),(R Z2885 u64 64),(R Z3898 u8 8)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4024,(R u12 Z150 12),(R u12 Z150 12)⟩,(R Z1312 u28 28),Z2207,(R Z3233 u64 64)⟩,⟨⟨Z503,Z4123,Z503,Z503⟩,Z1591,(R (R Z2406 u15 15) u48 48),Z3509⟩,⟨(R u85 (R u65 Z875 65) 85),Z1825,(R u101 (R u85 Z2742 85) 101),Z3746⟩,⟨Z1102,Z2011,(R u57 Z2920 57),(R Z3943 u14 14)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u14 14),Z4044,(R (R (R Z269 u5 5) u8 8) u14 14),(R (R (R Z269 u5 5) u8 8) u14 14)⟩,Z1375,Z2254,(R u124 Z3291 124)⟩,⟨⟨(R Z560 u76 76),Z4144,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u37 (R u1 Z1677 1) 37),Z2464,Z3566⟩,⟨Z927,(R Z1869 u116 116),Z2794,Z3816⟩,⟨(R u21 Z1144 21),Z2054,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3963 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3970 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1159 85),Z2064,(R u57 Z2955 57)⟩,⟨⟨Z288,(R Z4051 u27 27),Z288,Z288⟩,(R Z1389 u123 123),(R u124 Z2263 124),(R u124 Z3301 124)⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z4158,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,(R u101 (R u65 Z1704 65) 101),Z2473,Z3613⟩,⟨Z934,(R u37 (R Z1888 u5 5) 37),Z2799,Z3828⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3992,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1214,Z2140,(R u121 Z3137 121)⟩,⟨⟨(R Z401 u80 80),Z4084,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u85 Z1488 85),Z2325,Z3335⟩,⟨Z717,Z1755,Z2562,Z3656⟩,⟨(R Z1010 u28 28),(R u101 Z1933 101),(R u115 Z2850 115),Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4010,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1271 121),Z2171,Z3199⟩,⟨⟨(R u12 Z462 12),Z4108,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1545,Z2371,Z3436⟩,⟨(R Z774 u80 80),(R u115 Z1799 115),(R (R u115 Z2646 115) u123 123),Z3710⟩,⟨(R u21 Z1057 21),Z1983,Z2900,(R Z3905 u8 8)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4030,(R Z164 u8 8),(R Z164 u8 8)⟩,Z1331,(R Z2220 u123 123),Z3240⟩,⟨⟨(R Z509 u76 76),Z4129,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1598,Z2414,Z3521⟩,⟨Z898,Z1844,Z2765,Z3763⟩,⟨(R u85 Z1107 85),Z2042,(R u57 Z2925 57),(R Z3949 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3975 u15 15),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1169 85),(R u57 Z2076 57),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩,⟨⟨(R Z298 u69 69),(R Z4055 u27 27),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1393 u123 123),(R u37 Z2278 37),(R Z3314 u96 96)⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z4163,(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,Z1726,(R Z2485 u80 80),Z3617⟩,⟨Z967,(R u101 Z1894 101),Z2804,Z3832⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3996,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1221,Z2145,(R u121 Z3150 121)⟩,⟨⟨(R Z405 u80 80),Z4088,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1500,(R (R Z2351 u14 14) u48 48),Z3341⟩,⟨(R Z721 u80 80),Z1760,Z2586,Z3663⟩,⟨(R Z1015 u28 28),(R u101 Z1938 101),Z2860,Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4016,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1282,Z2193,(R Z3207 u122 122)⟩,⟨⟨(R u12 Z475 12),Z4114,(R u12 Z475 12),(R u12 Z475 12)⟩,(R Z1549 u96 96),Z2376,Z3446⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,Z2666,Z3716⟩,⟨(R u85 Z1064 85),(R u101 Z1995 101),(R Z2910 u116 116),(R Z3910 u8 8)⟩⟩,⟨⟨⟨Z179,Z4036,Z179,Z179⟩,(R Z1339 u122 122),Z2225,Z3251⟩,⟨⟨Z550,(R Z4135 u48 48),Z550,Z550⟩,(R u32 Z1608 32),Z2421,Z3531⟩,⟨Z920,Z1849,Z2770,Z3776⟩,⟨(R u85 Z1112 85),Z2046,(R u57 Z2929 57),(R Z3953 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3981,Z35,Z35⟩,Z1182,(R u121 Z2100 121),(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩,⟨⟨Z335,(R Z4060 u27 27),Z335,Z335⟩,(R u124 Z1435 124),(R u37 Z2291 37),Z3321⟩,⟨Z650,Z1732,(R Z2511 u51 51),Z3635⟩,⟨(R u115 Z971 115),(R u101 (R Z1904 u69 69) 101),Z2816,Z3854⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4000 u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1230 u96 96),Z2156,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z440 65),Z4099,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u32 Z1511 32),Z2359,Z3373⟩,⟨Z763,Z1765,(R Z2592 u122 122),Z3670⟩,⟨Z1023,(R u37 Z1959 37),(R Z2881 u64 64),Z3886⟩⟩,⟨⟨⟨Z139,Z4021,Z139,Z139⟩,(R Z1309 u28 28),Z2200,Z3225⟩,⟨⟨Z492,Z4119,Z492,Z492⟩,(R u32 Z1557 32),Z2382,Z3501⟩,⟨(R u85 (R u65 Z862 65) 85),Z1818,(R u37 (R u21 Z2719 21) 37),Z3722⟩,⟨(R u85 Z1069 85),(R u101 Z1999 101),(R u57 Z2917 57),(R (R Z3940 u14 14) u15 15)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4040,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1370,Z2250,(R Z3260 u123 123)⟩,⟨⟨Z556,(R Z4140 u48 48),Z556,Z556⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2428,Z3560⟩,⟨Z924,(R Z1865 u116 116),Z2791,Z3783⟩,⟨(R u21 Z1133 21),Z2051,(R u121 Z2942 121),(R Z3960 u14 14)⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z3985 u27 27),Z61,Z61⟩,(R u32 Z1193 32),Z2112,(R u57 Z3111 57)⟩,⟨⟨(R Z349 u69 69),Z4079,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1475 85),(R u101 Z2313 101),Z3327⟩,⟨(R Z670 u69 69),Z1751,Z2551,Z3651⟩,⟨(R u115 Z982 115),(R u37 Z1910 37),(R u115 Z2839 115),Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4006,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1245 57),(R Z2167 u122 122),Z3187⟩,⟨⟨(R u65 Z447 65),Z4103,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1533,Z2367,Z3418⟩,⟨Z770,(R Z1788 u51 51),(R (R (R u115 Z2641 115) u116 116) u123 123),Z3694⟩,⟨(R Z1039 u116 116),(R u37 Z1970 37),Z2887,(R Z3899 u8 8)⟩⟩,⟨⟨⟨Z151,(R Z4025 u48 48),Z151,Z151⟩,(R Z1314 u28 28),Z2211,(R Z3234 u64 64)⟩,⟨⟨Z504,(R Z4124 u48 48),Z504,Z504⟩,Z1592,Z2409,Z3510⟩,⟨Z883,Z1839,(R u101 (R u85 Z2745 85) 101),Z3747⟩,⟨(R u85 Z1103 85),Z2017,(R u57 Z2921 57),(R Z3944 u14 14)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u14 14),Z4045,(R (R (R Z271 u5 5) u8 8) u14 14),(R (R (R Z271 u5 5) u8 8) u14 14)⟩,Z1378,(R u124 Z2255 124),Z3293⟩,⟨⟨(R Z561 u76 76),Z4146,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u37 (R u1 Z1678 1) 37),Z2466,Z3568⟩,⟨Z928,(R Z1870 u116 116),Z2795,Z3823⟩,⟨Z1154,Z2055,(R u57 Z2951 57),(R Z3964 u15 15)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
