import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2505768 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449600047) (lf 51682885648454) (lf 811059)) (node (lf 25840603766799) (lf 1432213954964602910) (lf 139103322218653) (lf 9408965512754617893054)) (node (lf 1777813) (lf 44535120453701) (lf 1859683) (lf 3342663)) (node (lf 10805813393) (lf 16040714383) (lf 62129722466349) (lf 123155906297886))) (node (node (lf 11074084997) (lf 11879702673) (lf 15101272279) (lf 16443547861)) (node (lf 44532435656713) (lf 2105505) (lf 53332690001951) (lf 3260675)) (node (lf 33537319477269) (lf 647245) (lf 9003074085041038983332) (lf 3342687)) (node (lf 1368103) (lf 101553901350691461298487312) (lf 1135039063399170220) (lf 123158724870216))) (node (node (lf 4765048839) (lf 4026826772) (lf 14967070931) (lf 17114816699)) (node (lf 1220629) (lf 125908377215173) (lf 140202833862871) (lf 3244321)) (node (lf 34636831121435) (lf 6241755149) (lf 62129454243941) (lf 3252619)) (node (lf 483373) (lf 8855378520966094717072) (lf 140203907735759) (lf 125359358771296))) (node (node (lf 9731907717) (lf 4094009373) (lf 68725718556749) (lf 9445872513899808129212)) (node (lf 47830836371475) (lf 56630687948871) (lf 1843297) (lf 3277117)) (node (lf 8191210140627843072142) (lf 6375989319) (lf 925801) (lf 138548129792016)) (node (lf 15906250925) (lf 46734814781461) (lf 508967238012370992) (lf 15906250925)))) (node (node (node (lf 1204357) (lf 12819226791) (lf 423386199232135190) (lf 2056437)) (node (lf 96217938927759) (lf 17114325167) (lf 139103053652125) (lf 141304358904033)) (node (lf 1269787) (lf 468418346611163204) (lf 15436906723) (lf 3260747)) (node (lf 15100813469) (lf 62128917192783) (lf 13429734148748914294828) (lf 138549069316126))) (node (node (lf 13221601413) (lf 16174686381) (lf 14564368585) (lf 2056315)) (node (lf 2951695242168969035784) (lf 55530505183301) (lf 69825364451415) (lf 3178761)) (node (lf 2213753419977885646860) (lf 1695949) (lf 56631493189671) (lf 3309923)) (node (lf 1324114368627269638) (lf 132506252353743) (lf 62129856897103) (lf 138551887888456))) (node (node (lf 13355835527) (lf 4228341811) (lf 53332555817045) (lf 68727731888189)) (node (lf 5704491029) (lf 117111747289221) (lf 140202833862815) (lf 3227943)) (node (lf 52229017165847) (lf 14027432077) (lf 62129454243913) (lf 3277179)) (node (lf 1532077) (lf 6107603027) (lf 140203773452463) (lf 139653010145376))) (node (node (lf 900799099506311300) (lf 11658900734477227884572) (lf 105181121517887267174711324) (lf 69827243663455)) (node (lf 14429642899) (lf 12027736550504854511622) (lf 53332622934096) (lf 3244351)) (node (lf 53328528793617) (lf 6375989263) (lf 128108608659657) (lf 109961632350236)) (node (lf 12684992653) (lf 46734747664404) (lf 141303419314385) (lf 12684992653)))) (node (node (node (lf 1409359877) (lf 16040452239) (lf 9076798002144061571222) (lf 2023651)) (node (lf 927837190414786694) (lf 1564861) (lf 9298167940976811278492) (lf 17249050865)) (node (lf 87421711769747) (lf 128106595147973) (lf 486445941139456036) (lf 3211601)) (node (lf 368677) (lf 62128917192781) (lf 132507057823949) (lf 1753174))) (node (node (lf 7231862348606289805445) (lf 12483715218) (lf 8255152219) (lf 8523833435)) (node (lf 7674638256168252850312) (lf 55531042086981) (lf 52232641437727) (lf 3178773)) (node (lf 6936696433977169445004) (lf 1679437) (lf 468430992672604198) (lf 3309933)) (node (lf 2617548809) (lf 132505178579145) (lf 69826438291535) (lf 131955623329876))) (node (node (lf 1122313) (lf 4501284810151336230938) (lf 51133398294557) (lf 68727664771132)) (node (lf 14295408787) (lf 1026937276964839556) (lf 140202699579599) (lf 3244331)) (node (lf 34636696838159) (lf 15906611405) (lf 7047274569) (lf 86871082516496)) (node (lf 4094042157) (lf 14430150867) (lf 1144046262788145326) (lf 139653278580836))) (node (node (lf 86321394720901) (lf 16980091053) (lf 139103053766869) (lf 69826371108926)) (node (lf 118208171532435) (lf 118210990497927) (lf 53332622835744) (lf 3178821)) (node (lf 10805829789) (lf 14966989007) (lf 128108541542600) (lf 125354795368476)) (node (lf 1433647) (lf 9003002018649834406084) (lf 8892402629997261095088) (lf 1433647)))) (node (node (node (lf 4630814725) (lf 3288702993) (lf 123709622509781) (lf 1859795)) (node (lf 26939175854089) (lf 17248542881) (lf 69825498701915) (lf 3187075)) (node (lf 981886983818403986) (lf 8560226109437932765320) (lf 9003074085041039229092) (lf 3277149)) (node (lf 6778363941) (lf 62128917192721) (lf 132507057627309) (lf 1966192))) (node (node (lf 4764803079) (lf 4093943829) (lf 8255135771) (lf 17114833147)) (node (lf 3422740499) (lf 11953940565911115702276) (lf 123710025195735) (lf 3244315)) (node (lf 8117414155484147122316) (lf 6241755205) (lf 9076843046387410583718) (lf 3244399)) (node (lf 57177155076104) (lf 132505178579089) (lf 13503584176538181550126) (lf 126458199326806))) (node (node (lf 9740205138888510980100) (lf 16845856923) (lf 53332555767837) (lf 139104127525053)) (node (lf 14295408773) (lf 43435608825863) (lf 9371954918371161194702) (lf 3178801)) (node (lf 7010483411371519295630) (lf 1695823) (lf 7047258185) (lf 117657408552976)) (node (lf 7315365933) (lf 14430134419) (lf 62129722499121) (lf 138554572243056))) (node (node (lf 112710479126669) (lf 69823216607263) (lf 139103322218709) (lf 9445881521099734106302)) (node (lf 14563860617) (lf 963883583378350214) (lf 9445746397716005191840) (lf 3293509)) (node (lf 1319071) (lf 16040714439) (lf 62129722662989) (lf 139648446742556)) (node (lf 7449485359) (lf 9003002017000365523092) (lf 1007715) (lf 7449485359))))) (node (node (node (node (lf 155653) (lf 4058562945784431820814) (lf 51682885648406) (lf 679987)) (node (lf 9961593105863934074886) (lf 12819325087) (lf 139103053717709) (lf 141304359002353)) (node (lf 1777825) (lf 40136939708425) (lf 6913040483) (lf 3162443)) (node (lf 1319069) (lf 1712209) (lf 68726792429645) (lf 125354929586206))) (node (node (lf 13221568645) (lf 16174686383) (lf 14564384969) (lf 17114783975)) (node (lf 2951623176328392572936) (lf 1153025970829394080) (lf 69825498701903) (lf 3293443)) (node (lf 51129505521685) (lf 745549) (lf 1892455) (lf 3162467)) (node (lf 3154436103) (lf 123709085573321) (lf 1135037413527748780) (lf 125357748158536))) (node (node (lf 10134560903) (lf 4228358203) (lf 14967070875) (lf 2072701)) (node (lf 1946329107) (lf 117111478853765) (lf 123710025162911) (lf 3293473)) (node (lf 52229017165851) (lf 14027432133) (lf 7047274597) (lf 3162491)) (node (lf 483375) (lf 8855446076609906966672) (lf 140203907735727) (lf 126458870415456))) (node (node (lf 110510650499205) (lf 8389107757) (lf 68725718556701) (lf 9335178535360133824700)) (node (lf 47830836371463) (lf 56630687883271) (lf 53332690051153) (lf 3326269)) (node (lf 1318945) (lf 7449731143) (lf 7584161865) (lf 139647641436176)) (node (lf 12684992677) (lf 51132995510293) (lf 508966138500743216) (lf 12684992677)))) (node (node (node (lf 1204359) (lf 16040452263) (lf 122609976533143) (lf 2007267)) (node (lf 113810124972175) (lf 17114325151) (lf 9298167940976811344076) (lf 17249067249)) (node (lf 50031738740763) (lf 468414498119122952) (lf 1876069) (lf 3293515)) (node (lf 1319057) (lf 53331750412305) (lf 13429788193594314162220) (lf 139648580960286))) (node (node (lf 11074183301) (lf 16174686353) (lf 15101272265) (lf 8523849851)) (node (lf 6493974569610265067656) (lf 55531042054213) (lf 52232909938719) (lf 3211529)) (node (lf 103914386186381) (lf 1794253) (lf 61029808136231) (lf 3342691)) (node (lf 11678310534) (lf 123709085573265) (lf 62129856897071) (lf 139651399532616))) (node (node (lf 11208417415) (lf 4228341787) (lf 68725987057755) (lf 68726792364093)) (node (lf 5704425477) (lf 125908377182341) (lf 140202699612375) (lf 3326247)) (node (lf 52231030448159) (lf 14832738501) (lf 7584161895) (lf 3309947)) (node (lf 12483674284) (lf 5704933395) (lf 140203773255855) (lf 126459138850916))) (node (node (lf 1155085) (lf 12685107357) (lf 123709890978005) (lf 69827176546398)) (node (lf 10671546503) (lf 118211393167559) (lf 436900847076114464) (lf 3277119)) (node (lf 53328528777233) (lf 7449731087) (lf 132506789404873) (lf 116558702215196)) (node (lf 15906349229) (lf 50583239688212) (lf 132506789224625) (lf 15906349229)))) (node (node (node (lf 4630585349) (lf 1450033) (lf 9076770979996205891734) (lf 2023635)) (node (lf 927837191354310790) (lf 1564849) (lf 9298167940976408625308) (lf 17249050849)) (node (lf 102815008792731) (lf 128107132035271) (lf 468429893160960036) (lf 3293521)) (node (lf 303109) (lf 62128917192777) (lf 132507057823917) (lf 1835104))) (node (node (lf 1105927) (lf 4094058533) (lf 6241869851) (lf 8523833403)) (node (lf 7674638256168252833928) (lf 55531042021381) (lf 69825364418591) (lf 3211543)) (node (lf 8117288054694580748428) (lf 5436448837) (lf 495453140528185382) (lf 3342701)) (node (lf 3288653833) (lf 114912724066449) (lf 69826438291503) (lf 138552693194836))) (node (node (lf 4899020807) (lf 12819341499) (lf 68725718605853) (lf 563017030879117372)) (node (lf 117108525670547) (lf 1630279) (lf 122609976598687) (lf 3260715)) (node (lf 2287540397372235497486) (lf 14832738445) (lf 7584161893) (lf 1179664)) (node (lf 7315267629) (lf 14698586323) (lf 1144045712428351662) (lf 131956831289446))) (node (node (lf 95117487743109) (lf 16980091037) (lf 121510733455517) (lf 141304358756543)) (node (lf 118208171532423) (lf 127007083520135) (lf 53332488618016) (lf 3195205)) (node (lf 88521357631633) (lf 16040730831) (lf 131957033582792) (lf 126454307012636)) (node (lf 3288719399) (lf 8117540287063797563540) (lf 9445818464107209818288) (lf 3288719399)))) (node (node (node (lf 2508919334607006007301) (lf 7583703085) (lf 119311441764553) (lf 9224480056518695862450)) (node (lf 44531361898505) (lf 1548465) (lf 53332690034719) (lf 3195139)) (node (lf 981886983952621714) (lf 8560262138234951729288) (lf 8707908163813707907236) (lf 3342685)) (node (lf 125905692565637) (lf 101553901350691461298487368) (lf 139104127590605) (lf 2064508))) (node (node (lf 4764852231) (lf 4026941476) (lf 4501428942933745877018) (lf 16980599003)) (node (lf 10403094675) (lf 117111747322053) (lf 140202833862875) (lf 3326235)) (node (lf 8117414157133615890572) (lf 7315497029) (lf 9076870068535266164902) (lf 3285391)) (node (lf 57177826181128) (lf 132506252353737) (lf 140203907735783) (lf 131955757547606))) (node (node (lf 9731907719) (lf 1548349) (lf 68725987057741) (lf 9445872513900345131228)) (node (lf 117108525670533) (lf 56630687899719) (lf 8265145767599913156766) (lf 3244337)) (node (lf 8191075032088930599054) (lf 5436465223) (lf 860261) (lf 123154966773776)) (node (lf 3984766962290204639244) (lf 1744981) (lf 508967238281003088) (lf 139654083887216))) (node (node (lf 112711552966797) (lf 1432179320012783646) (lf 123709890928797) (lf 9445881521099733975230)) (node (lf 1777815) (lf 1035941177416278150) (lf 9445746397716005126304) (lf 3342661)) (node (lf 15100813471) (lf 13893165199) (lf 62129722662957) (lf 1294366)) (node (lf 4228243495) (lf 9003002018649834291348) (lf 1007699) (lf 4228243495))))) (node (node (node (node (lf 141838207991812) (lf 12819243183) (lf 47834259308566) (lf 67076786634802)) (node (lf 87420906365063) (lf 17114325179) (lf 121510330736797) (lf 141304359002337)) (node (lf 1777801) (lf 44535120453641) (lf 194620404039779) (lf 3195211)) (node (lf 15100813469) (lf 53331750412361) (lf 68726792429613) (lf 126454441230366))) (node (node (lf 10000375941) (lf 132503030849681) (lf 123709622493385) (lf 17114783959)) (node (lf 2951695233922430500872) (lf 1613893) (lf 53332689936415) (lf 3326211)) (node (lf 51131384602653) (lf 745551) (lf 61029808365639) (lf 3195235)) (node (lf 6912598055) (lf 132505178595529) (lf 1957999) (lf 126457259802696))) (node (node (lf 11208302727) (lf 4094124059) (lf 9224371956933029675162) (lf 68727732019293)) (node (lf 5704425491) (lf 125907571875973) (lf 140202833862863) (lf 3326241)) (node (lf 18144022421519) (lf 14832771277) (lf 57731273498697) (lf 3187075)) (node (lf 163831125229612) (lf 1728595) (lf 132507191861423) (lf 131956428636256))) (node (node (lf 13490004101) (lf 8389107741) (lf 105180088500219139439820828) (lf 9445872510601273245884)) (node (lf 1252017190627065862) (lf 12027664488512367419398) (lf 53332689952801) (lf 3162431)) (node (lf 18144022470673) (lf 5302181903) (lf 860233) (lf 86871887822876)) (node (lf 11611185293) (lf 50583239802948) (lf 132507192107185) (lf 11611185293)))) (node (node (node (lf 9798992004) (lf 12819226767) (lf 9076798002144061571270) (lf 2007251)) (node (lf 113811198713999) (lf 140200551866527) (lf 8265136760400524181660) (lf 17249067233)) (node (lf 10404368998033204142098) (lf 468418346611163144) (lf 59930430971973) (lf 3342667)) (node (lf 1843361) (lf 53331750395977) (lf 13429788191944442740780) (lf 1638472))) (node (node (lf 13221666949) (lf 483379) (lf 1794139) (lf 8389615707)) (node (lf 7674566190327676371080) (lf 46734143692805) (lf 69825364451359) (lf 3244301)) (node (lf 121508719730843) (lf 1794255) (lf 495453140528414790) (lf 3178861)) (node (lf 15436406918) (lf 132505178595473) (lf 69826572574799) (lf 125358553464916))) (node (node (lf 13355901063) (lf 8254906427) (lf 53332555816989) (lf 68727664902236)) (node (lf 10182981046450943836164) (lf 954875284611965060) (lf 122610245099679) (lf 3162411)) (node (lf 17044242358287) (lf 15906480325) (lf 7047274569) (lf 3342715)) (node (lf 1417261) (lf 6107619411) (lf 1144046262788341966) (lf 131956697071716))) (node (node (lf 24740957888517) (lf 16980091067) (lf 139103322218715) (lf 69827176546366)) (node (lf 14429708439) (lf 113812943986823) (lf 53332622934048) (lf 3326271)) (node (lf 1297054836638056464) (lf 4058707078566841466894) (lf 132506789388489) (lf 117658213859356)) (node (lf 15906218125) (lf 121510330785941) (lf 9445818464107210014928) (lf 15906218125)))) (node (node (node (lf 2483200005) (lf 3288719377) (lf 9076798002144061472918) (lf 2056419)) (node (lf 1187857) (lf 1564833) (lf 1826911) (lf 17248952545)) (node (lf 120407194837147) (lf 8560262142083443769540) (lf 486445941139210276) (lf 3342673)) (node (lf 827429) (lf 53331750363153) (lf 139104396091597) (lf 1867876))) (node (node (lf 1543577607) (lf 4094058517) (lf 6376087635) (lf 8255135803)) (node (lf 1543675923) (lf 11953868503918762827780) (lf 69825364353055) (lf 3277079)) (node (lf 8117414157133615939732) (lf 6241787981) (lf 9076870068535266394310) (lf 3162479)) (node (lf 3288637449) (lf 132506252353741) (lf 13503521126143398363182) (lf 123159664394326))) (node (node (lf 4899020805) (lf 12819325083) (lf 53332555767885) (lf 68726725247036)) (node (lf 10537312389) (lf 47834058006599) (lf 140202699579551) (lf 3309867)) (node (lf 3468267126628559306766) (lf 15906480269) (lf 62129454227529) (lf 109960827043856)) (node (lf 4094009381) (lf 14295916691) (lf 1974385) (lf 138553901154406))) (node (node (lf 112709673787525) (lf 1564735) (lf 139103053766813) (lf 140203773386943)) (node (lf 963857191810515078) (lf 127008023109831) (lf 9445746397716005191888) (lf 3227973)) (node (lf 10805829789) (lf 14027448463) (lf 1941613) (lf 131951865233436)) (node (lf 4228259887) (lf 9003002018649834406036) (lf 9445818464106941382832) (lf 4228259887)))) (node (node (node (lf 9463472261) (lf 7583703057) (lf 14564384981) (lf 16980549861)) (node (lf 18143082815497) (lf 2105533) (lf 53332690001999) (lf 3227907)) (node (lf 1286173) (lf 8560262142083443769480) (lf 9003056068993060733092) (lf 3211615)) (node (lf 11544076420) (lf 101553310987325458780586000) (lf 139104127590573) (lf 2080894))) (node (node (lf 2617434119) (lf 4026941460) (lf 14967087323) (lf 16980598971)) (node (lf 12013707411) (lf 125907840344261) (lf 123710025195679) (lf 3178785)) (node (lf 1302559) (lf 5167947789) (lf 9076870067985174806694) (lf 3309935)) (node (lf 57177826164744) (lf 132505178546321) (lf 132507192058063) (lf 138552827412566))) (node (node (lf 110510650499207) (lf 4094124061) (lf 53332555702301) (lf 9445872513900345131196)) (node (lf 954848892909928580) (lf 47833655336967) (lf 9371954918371161129118) (lf 3178813)) (node (lf 8191210140627843104918) (lf 6376005711) (lf 7047258185) (lf 125353990062096)) (node (lf 11879686309) (lf 51132995625029) (lf 508967238281003056) (lf 139654889193596))) (node (node (lf 918828891648401540) (lf 1432213954964701230) (lf 139103322218701) (lf 9445881521099197104318)) (node (lf 1319061) (lf 1035945575865442438) (lf 9445746397715736690848) (lf 3211591)) (node (lf 10805829777) (lf 16040845519) (lf 68727060930637) (lf 109961766567966)) (node (lf 3154436111) (lf 1761367) (lf 1007667) (lf 3154436111))))) (node (node (node (node (lf 1106053) (lf 11879702671) (lf 51682885550102) (lf 2023669)) (node (lf 96216999387271) (lf 12819226783) (lf 139103053717661) (lf 17249067261)) (node (lf 972865490509791368) (lf 44535120437257) (lf 15504023779) (lf 3244363)) (node (lf 10805813393) (lf 62127843434569) (lf 13429788193594314358860) (lf 131951999451166))) (node (node (lf 11074117765) (lf 11879686289) (lf 15101272277) (lf 16577781975)) (node (lf 2951695242168969052172) (lf 46734412161093) (lf 69825498701855) (lf 3350935)) (node (lf 51131384569877) (lf 181425459019852) (lf 61029808365607) (lf 3228003)) (node (lf 6912532487) (lf 114912858284177) (lf 69826572574823) (lf 131954818023496))) (node (node (lf 13355786375) (lf 8254890043) (lf 1810525) (lf 68727732019261)) (node (lf 1946329093) (lf 125908377247941) (lf 123710025097375) (lf 3211559)) (node (lf 34636831121431) (lf 15906513101) (lf 7584161895) (lf 3219847)) (node (lf 1433773) (lf 5839167571) (lf 140203773452495) (lf 138553498501216))) (node (node (lf 13490069641) (lf 68723570745373) (lf 105181121531399715726917660) (lf 2089087)) (node (lf 10671546515) (lf 12027736546106405347334) (lf 53332555735073) (lf 3211583)) (node (lf 53328528793629) (lf 7449862223) (lf 132506789404901) (lf 1277980)) (node (lf 15906218149) (lf 50583239802900) (lf 132507057856721) (lf 15906218149)))) (node (node (node (lf 1089541) (lf 16040583343) (lf 8191327264458147414166) (lf 2056439)) (node (lf 113810124955783) (lf 140200551768223) (lf 9298167940976811344028) (lf 141304224686305)) (node (lf 10404369013426366930962) (lf 468418346611146760) (lf 486445941139456068) (lf 3178833)) (node (lf 1351717) (lf 62127843418185) (lf 139104396091621) (lf 1736788))) (node (node (lf 13221798021) (lf 417811) (lf 6376104027) (lf 8389615675)) (node (lf 7674638256168252850316) (lf 55530236715013) (lf 69825364418639) (lf 3244303)) (node (lf 121506572181645) (lf 14631420108) (lf 495453140528414758) (lf 3244397)) (node (lf 3288653861) (lf 123709085556937) (lf 69826572574767) (lf 126458065109076))) (node (node (lf 13356032135) (lf 8254873627) (lf 68725718605909) (lf 68727664902204)) (node (lf 10537312403) (lf 1026932878649892996) (lf 140202699612319) (lf 3195179)) (node (lf 34636696870935) (lf 13758931085) (lf 860263) (lf 85771570872336)) (node (lf 3288703013) (lf 5839151123) (lf 1080995317645164718) (lf 138553766936676))) (node (node (lf 9887797121271134789636) (lf 12684992669) (lf 123709890977949) (lf 69827176415294)) (node (lf 14429642887) (lf 127008023060679) (lf 436900847076114464) (lf 3350935)) (node (lf 1297089471455658000) (lf 14027448519) (lf 131957033582820) (lf 123155772080156)) (node (lf 8707709976289488437388) (lf 121510330671253) (lf 9445818464107210014896) (lf 8707709976289488437388)))) (node (node (node (lf 4630683653) (lf 7583703087) (lf 9076798001593970114710) (lf 2056403)) (node (lf 9346855575561) (lf 2105535) (lf 53332690034775) (lf 3162371)) (node (lf 120407194820755) (lf 7969930299079227113608) (lf 9003074085041039229124) (lf 3178845)) (node (lf 6778298373) (lf 62127843385361) (lf 139104396091565) (lf 1884262))) (node (node (lf 2617319431) (lf 3422855189) (lf 8255168603) (lf 13946306041455445753914)) (node (lf 3422724115) (lf 11953940561512800755716) (lf 105785658228184424664121374) (lf 3326231)) (node (lf 8117414157133615939724) (lf 7315529805) (lf 9076870068535266394278) (lf 3211631)) (node (lf 57177826181156) (lf 123709085556881) (lf 13503584177088541343790) (lf 125358687682646))) (node (node (lf 4899086345) (lf 12550824091) (lf 68725987057749) (lf 141304224653533)) (node (lf 14295474325) (lf 56630151028807) (lf 140202699514015) (lf 3326251)) (node (lf 122606352326811) (lf 8707854109071898083468) (lf 7584161893) (lf 116557896908816)) (node (lf 7315234853) (lf 14698602707) (lf 62129856946257) (lf 139653412798566))) (node (node (lf 95118293082253) (lf 69823216705567) (lf 123709890928845) (lf 9445881521099734106334)) (node (lf 1237141) (lf 127008023044231) (lf 8302034753247350751392) (lf 3260741)) (node (lf 10805829777) (lf 14966972615) (lf 68727060930661) (lf 138548935098396)) (node (lf 3288719375) (lf 9002984002601856041108) (lf 9445818463007429755056) (lf 3288719375)))) (node (node (node (lf 10000343173) (lf 11216124826914795126800) (lf 123709622509769) (lf 16980549845)) (node (lf 26940249612297) (lf 2105521) (lf 69825498701911) (lf 3252619)) (node (lf 33537319477275) (lf 8560262142083443753096) (lf 9003074083391570215076) (lf 3318163)) (node (lf 15302230181) (lf 101553901283135817486237712) (lf 1080994217999302828) (lf 116561655005256))) (node (node (lf 4764917767) (lf 3355738132) (lf 14832853147) (lf 17114816731)) (node (lf 10403111059) (lf 112713432342661) (lf 123710025162959) (lf 3211553)) (node (lf 18144022454295) (lf 7315628109) (lf 1908841) (lf 3342703)) (node (lf 385069) (lf 8855446076609906966728) (lf 132507192058031) (lf 139652339056726))) (node (node (lf 13490004103) (lf 8389107771) (lf 68725987057693) (lf 9445872513900345000124)) (node (lf 1237015) (lf 56629748359175) (lf 9371950412022486253726) (lf 3244349)) (node (lf 8191210140627843104910) (lf 7449747535) (lf 7584161865) (lf 131951059927056)) (node (lf 11879686285) (lf 51132995624981) (lf 4169459615997977296944) (lf 11879686285))) (node (node (lf 918828892453707908) (lf 1432213954964701214) (lf 123709890863261) (lf 9445881518900173848766)) (node (lf 1220745) (lf 1646665) (lf 9445746396616225063072) (lf 3227975)) (node (lf 123705863954577) (lf 14966972559) (lf 68727060930605) (lf 117658348077086)) (node (lf 7449468967) (lf 47834326425623) (lf 811091) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10023efc2db0801 0x1f8e17087e1893a 0x1f963cb85470f31 0x100a3f3c62b0cdd) (w 0x17ec1f247e9878e 0x155428a47eb8c9a 0x72a2aac5770556 0x19ba142c2850512)) (q (w 0x1a3427f47ed8bf6 0x199430486608fdf 0x1894268840c8cc3 0x1fc616d84068ccb) (w 0x146e28d860b0a41 0x19da290c5a70cd9 0xb3a3f9c6130c2e 0xfc41fa858f005a))) (q (q (w 0xf4c30f863b0cb6 0x1fde30184028feb 0xfce1fd860d07e5 0x187c32d861707e9) (w 0x187c31c865a87f7 0x1fee1e383e68ff3 0x3b43fec6250821 0x39c075800c8fff)) (q (w 0x103c30984149003 0x105625f82eb081f 0x72a401c60f0cb5 0x14b2402c283050e) (w 0x1a1c32f48078a06 0x5e43c048098c72 0x1a3427c480b831a 0x203e2a385e0901b)))) (q (q (q (w 0x104a408c5ff0a25 0x17ec335481385de 0xfc240bc401102b 0x18e432e48198576) (w 0x2076178840e9037 0x207e3c684290f1d 0xfca359c6b301c9 0x5c40ad48218576)) (q (w 0x20961dd84fe9047 0x1c2a413c58f0cc1 0x71419386d50e3e 0xd941b588169053) (w 0x205e2e185ee86d7 0x1b5e0e286a70dad 0x72a415c6010a25 0x13543ff482d8c7a))) (q (q (w 0x20be0b881068fff 0x20c618d83430639 0x198235bc6a70d6d 0x1982419c4890b2a) (w 0x61408348358aea 0x20e6261840e906f 0x17ba41dc6310cdd 0x180c1f4483d8b1e)) (q (w 0x1b5636a81c4907f 0x210607780e90019 0x2082421c45f0ca1 0xb0428e4845890a) (w 0x2126301823c908f 0x1a72425c6390ced 0x14368884d8e82 0x14740f385a0909f))))) (q (q (q (q (w 0x213438348518a2e 0x1c1a426c327000a 0x17e428848538e82 0x215e24f840090ab) (w 0x216608a84750889 0x1a9242dc59b0a2d 0x17fc28746a58d4e 0x18a433746a787ca)) (q (w 0x6540db485d84ea 0x2186315864c90bf 0x218e22c80c907cd 0x21960ca855d0a25) (w 0x1e62433c25b0545 0x17b2434c7950aee 0x17b42d185f503c2 0x21b632081ca90d7))) (q (q (w 0xf92437c39909e1 0x1a7400248718556 0x180c1f3469d8d3e 0xd1c2d1469f847e) (w 0x5722d1c5ef0bea 0x96c32848738226 0x1e54155878c90eb 0x21e619d864c90ef)) (q (w 0x21ee1c985630619 0x71243ec113026d 0x15d4326484f909e 0x1b4636881c490ff) (w 0x22061f385fb0c99 0x1942383c707064d 0x22161f288838bf6 0x18fc26781150889)))) (q (q (q (w 0x222641f823e910f 0x222e1c983990ea9 0x19ba446c0710275 0x11541f2488f8bfa) (w 0x1a6434b80049123 0x1a66088815c8d2f 0x13b2449c45907cd 0x18e433c489588b2)) (q (w 0x22661e38856912f 0x4d244dc4590ecd 0x17f4328489d8222 0xfca450c23d113f) (w 0x18405648a38596 0x229e24383f4914b 0x95e12c82570c35 0x9662bf82630c9d))) (q (q (w 0x462452c0711149 0x22a60b0815f01ce 0xfca455c5af0cd5 0xf441fb48ad854a) (w 0x22c63008510915f 0xd1c2f748b3847e 0x17fc29648b58bea 0x2c245cc405116f)) (q (w 0x169c33548bb8112 0x22fe23183e6917b 0x4ea460c5070a71 0x12fc20648c380ee) (w 0xf5c25c840c918b 0x9ac13781ca918f 0x1bce3a386f284d7 0x23262d885b31051)))))) (q (q (q (q (q (w 0x14b2465c5ff0a61 0xebc27f48cd8bf2 0x18ac33548cf88fa 0x234e1d484fc91a3) (w 0x23561d484bf09f9 0x235e25c846f09f1 0x14f246cc5770c9d 0x111c1f948db85a6)) (q (w 0x237e1cb830e91bb 0x18ac32848e180ae 0x2396152851291c7 0x1e92473c1130269) (w 0x6aa474c5650a9e 0x1972025c2090096 0x11c29c48eb8b1e 0x23be29e857291db))) (q (q (w 0xc3a478c6230a71 0xd1c27f48f3854a 0x1a96352800491eb 0xc3a47bc4b9081d) (w 0x156c3e648f980ae 0xb6c29948fb8ac2 0x23fe281852e91fb 0x1ff2480c2f30639)) (q (w 0x1c07a47fd8982 0x169c2ee40098012 0x240e281853081eb 0x18a4331490585b6) (w 0x21b433c49078aea 0x1d5c10e87b09213 0xeec2b5831c9217 0x243e23c83f4921b)))) (q (q (q (w 0x2446138826d0395 0x14d245fc0c9117d 0x18ac33649138a0e 0x2436179890c922b) (w 0x19fc33d85c310d9 0xc9c42986f490db 0x15843d34853856e 0x185428f49178aca)) (q (w 0x19fa48dc65b1233 0x105233ec67d0c1e 0x18844234415883e 0x211e0c088a48cff) (w 0x246a452c5451209 0x12bc1b549058c3a 0x1a8e351800486d7 0x1234dc69b0009))) (q (q (w 0x1b340e240058d42 0x1b3636781c48d43 0xc9a0e2c6d30389 0x1c1419346cf8e06) (w 0x1c0e38483268da7 0xc9a382c70b064d 0x1c9c28243278e1a 0x1c2e39585048e13)) (q (w 0x1412386c7250a09 0x1c8c28247258e52 0x1c8e3a486368a0b 0x18da393c74d0c6d) (w 0x1d0c31b47298e96 0x1b963a286e48c6f 0x1a82395c7450e69 0x1d1436746a18e8a))))) (q (q (q (q (w 0x14163a285048d9f 0x1a6a31bc7450c6d 0x1d1c366469b8e8e 0x1b4e3a386d28d9b) (w 0x1b22386c7470e19 0x1d0437a46c98e82 0x1bfe3a086fe8deb 0x1bda384c7410e11)) (q (w 0x1cec00246f78e76 0x71639d81c4800b 0x1b0a381c73b0e05 0x1c7c37c46c38e3e) (w 0x1c4e38f87128df3 0x1c12351c71f0d45 0x1bbc37647058e3e 0x1aee37786ba8ddb))) (q (q (w 0x1b8a365c6ef0d95 0x1bbc36246e38dde 0x1bbe19587f48d8b 0x22ca38fc56311c1) (w 0x65428a4735832a 0x654415823a8e77 0x1d0e02f890c8e83 0x1e8a3a2c2c30019)) (q (w 0x213a3a3c5650ab6 0x64c3a4c22f045a 0xc7a3a5c241047a 0x1d361dd856d0582) (w 0x167c3fac1eb0cbd 0xfcc1a686171057 0x11e41fd861f07ea 0xf3c16e869c87f7)))) (q (q (q (w 0x196a459c403080e 0xfc41a6882b9056 0x157c1cb85e291c3 0x246e0ca823a921b) (w 0x246a48ec2a507f1 0x193246cc8d90bfa 0x213248fc5110bf2 0xc3a490c3cb0792)) (q (w 0x20fc11e49238726 0x197c0f0882c907f 0x69c427482d8cc2 0x18e433d484f834a) (w 0x89c11081ca924b 0x24a624c883a924f 0x24ae1c48391064d 0x13b2496c6170825))) (q (q (w 0xf5c42c492f8936 0x1d4a42cc63b099a 0x61c3b34931924e 0x1cc42c649338ea6) (w 0xf241f349358e0a 0x24e622483e4926f 0x112449dc49909d9 0x24fe3128924927b)) (q (w 0xa024a0c4471069 0x1dea13fc27f0386 0x24ba140c79d0516 0xd442cf492f8892) (w 0x2140b049438cba 0x1354145893e928b 0x113449d49478d0e 0x25261a7807e9277))))))) (q (q (q (q (q (q (w 0x197a4a5c2ed062d 0xbac332494d86a2 0x25462418818929f 0x2492483c9070cd5) (w 0xa2c15149538d0e 0x255e1c884f292ab 0x176a4acc2770cdd 0x3cc40e495b8b4e)) (q (w 0x207613a82a281e7 0x25761a78029059d 0x19424afc4d3081d 0x7e433649618c5e) (w 0x7e4338496383ea 0x1a1c40d496583ea 0x1b3c396858a92cf 0x2556345895492d3))) (q (q (w 0x1b6610f86a10db1 0x1c3a4b5c0170a29 0xbbc206470f8d9e 0x74c2c5496d8c4e) (w 0xad435286fa92df 0x106c2084971802e 0x1a0c425497387a2 0x25de341893e92eb)) (q (w 0x1a9a4bcc1d10ca9 0x14c24bdc5830562 0x7cc47f497d807e 0x140c288497f83f2) (w 0x260e1b3852c9303 0xf44be498586c2 0x261e26a878892fb 0x25ba15ac3330569)))) (q (q (q (w 0x261c3ee4989866e 0x143e281850e930f 0x25aa4c5c10f02a9 0xe143834197832e) (w 0x2636348879892d7 0xcfc28a498f8f36 0x1b5c39949918672 0x1f6a4cac96f1327)) (q (w 0x1f724cbc6870d22 0x265e4cb87d90d16 0x14d24ccc5bb0cf9 0x16ec2b5899b85de) (w 0x267e1e883f8933b 0x19aa4d0c4d50ef5 0x128c27889a386be 0x16140e8864e934b))) (q (q (w 0x26864d0879c934f 0x18124d4c3850619 0x7dc4c549ab8a06 0x161442a89a69317) (w 0x25e60e9897890ab 0x269e1e8841b1025 0x26b63cc822b0ea5 0x19b24d7c7390b69)) (q (w 0xd2c24849b18c66 0x165c40d49b387ee 0x1d3c2438760936b 0xccc19b87ea936f) (w 0x21b411482a29373 0x26ee345828b02ea 0x26f638287310b11 0x1cfc2da49bf83b2))))) (q (q (q (q (w 0x270e31686509383 0x21b24e2c3c907c9 0x24224e3c68b050a 0x1a2c1148223050a) (w 0x272628185129213 0x24242b585bb1169 0x25b245ac68b0b76 0x19724b6c41b07a2)) (q (w 0x165c32e49cb8c7a 0xfdc1a5832e939b 0x126438249cf87ea 0x126438349d18946) (w 0xf2449c49d38946 0x1eac26a877c9273 0x8a411181ca93ab 0x2766169841693af))) (q (q (w 0x1a9a4edc4570f35 0xcba4eec4570aee 0x18b432649df85d6 0x20c4168831a93c3) (w 0x14d410581aa93c7 0xef418e49e58a72 0x8c18a405d80ba 0xb4418a49e7863a)) (q (w 0x83e10785ce93d3 0xc5a4f5c93f1096 0xecc18b49ed8086 0x32031c063057e) (w 0x1e409d42bf87b2 0x165424187f893df 0x21d631488748b2b 0x260a4f8c50d07c9)))) (q (q (q (w 0x2614278498385ae 0x27ce02082e4930b 0x162415b86f90e61 0xf9c0ec801713eb) (w 0x160c15887ea93ef 0xd7c1ad852c8b07 0x2ba4c2c98513f3 0x10324fdc0b1003a)) (q (w 0x18944ce49fd8996 0x1a042d2852e933b 0x27fe32886290bf2 0x46a500c37905f5) (w 0xe4c2744a03817e 0x124c195848e940b 0x2c400e807e891f 0x1fc0594493815e))) (q (q (w 0xe8c27e4a0780ce 0x56c10680909413 0x4bc03f409182ba 0x2c40ef802506a6) (w 0x1254200407f815a 0x77e23c83f2825f 0x24221a9c58f0cb5 0xbea505c6230b76)) (q (w 0x1144764a0d808e 0x23b622f84ec808b 0x13c2507c687112d 0x2240ac4a118726) (w 0x285602f800c9427 0x285e2d482d70a59 0xada50cc5a70ce1 0x20a250dc6970de2)))))) (q (q (q (q (q (w 0x19bc1b185af0c66 0x1f7a50ec4010ce2 0x141c28c48cb9196 0x28861e88412943f) (w 0x2022511c3830be5 0x1772512c273090e 0x28a62d28a278426 0xdb2515c5ad0cd5)) (q (w 0x16b416a836b86d6 0x109416083f086db 0x28be1dd85f6945b 0xfaa518c2650ca1) (w 0x15042884a338556 0xeec27e45418a06 0xf9a51bc41f146b 0xfd221ac42f086a))) (q (q (w 0x19f251cc3f1005a 0x5a44374a3b8b86 0x28fe25384f0947b 0x290631185bb0ced) (w 0x290e1e8841d0ffd 0x104a4e4c1951391 0x79c0ce4a458c4e 0x29261398660948f)) (q (w 0x197a409c6271025 0xb041fb4a4b84e6 0x170426b867c949b 0x187c2438662949f) (w 0x27a64f389e894a3 0x187431c82710cb9 0x187c4874a538b3a 0x4ec00e8106921f)))) (q (q (q (w 0xeac27e401d81aa 0x10441bb841294ab 0xfd41a583f694af 0x26ce4d983f494b3) (w 0xfca52dc2f50cc9 0x5fc27e4a5d88ee 0x1034026841094bf 0x19dc107867a94c3)) (q (w 0x29363108a4c841f 0x106c4a8c61f12a1 0x35c4534a6387a2 0xf4420e88a78c3e) (w 0xa86150810694cb 0xd4a179c2f30635 0x23d433043538c3a 0x1a4c0c684f891eb))) (q (q (w 0x29a606e810694cf 0x272a535c3af09ed 0x8142f949cb8b1e 0x29b61ea8a4c840b) (w 0x2892475c61d11d5 0x63427e4a258c3e 0xdc41b9867c94df 0xfc430b865a94e3)) (q (w 0x29ce30f8343068e 0x137a53ac065062d 0x132452f44df82f6 0x297e1eb8a608993) (w 0xc5a53bc3d91025 0x3bc207805f06e2 0x59c25084ec94f3 0x29c653885f294f7))))) (q (q (q (q (w 0x104253ec22b0165 0x291c28b4a7f87ae 0x291e30686190a3a 0x209a536c0d114d9) (w 0x1a0c32d4a818d1e 0x2a0e30e86390b1e 0x2a1623c861f07e1 0x672543c32b09b9)) (q (w 0xd341684a8983ca 0xafa545c31513ce 0x189c207841105ee 0x33c06a800c857f) (w 0x2a3e3118534951b 0x2a4619f842f064d 0x14ea4d3c627134d 0x67229dc5bb0c46))) (q (q (w 0x152450b4a93805e 0x9cc34886608a93 0x31406586a4942f 0x221622b8884952b) (w 0xcba08cc2550231 0x72a12ac3a3075e 0x1d2411e425384a6 0x18941eb89fc8747)) (q (w 0x20be075882e8e93 0x210a08cc11902b5 0x1942421c62b04ca 0x5a427849fd84c6) (w 0x230254cc395152f 0x23ec2a787d305de 0x1972460c53f122e 0x2a6e305861504e6)))) (q (q (q (w 0x173a40cc4771031 0xb9a108c2110702 0xaac289438186b6 0x205640a8402953b) (w 0x2a7e2dd8623112d 0x266a35bc6b71255 0xcec184499b8a0e 0x169424a867c9543)) (q (w 0x18ac24f88bc9547 0x18ac24f866a954b 0x1fee22b87fa954f 0xc9a554c30109d1) (w 0x10ac4124aab8dda 0x20d612d8834904b 0xd561aa81ed0b3d 0x1b824abc45512ad))) (q (q (w 0x2ab613482b70dee 0x2442456c0c11159 0xdc427f4aaf8b86 0x2ace31886049563) (w 0x215a55ac33508d1 0x26964d2835b0bf6 0x29da4a0c25b1281 0xdcc2e94a7781d2)) (q (w 0xb3255bc5ef0bee 0x108c4094ab9805e 0x23d623e88f49027 0x2572419c2731065) (w 0xfd409d83f30c42 0x26262ec89889577 0x2a7a529c68714a5 0x10a45364a9f8d06)))))))) (q (q (q (q (q (q (q (w 0x29de2118a7694db 0x1d32419c6911065 0x10ac3a1474d884a 0x240e2a189028e87) (w 0x29ca516c6211459 0x18744e54a73868a 0x1bbe23886ee9397 0x160a4c0c5431301)) (q (w 0x1584460458388c2 0x22d631188b49183 0x21524f5c62513d5 0x12bc1b64855839e) (w 0x25ee230897a86db 0xdb24dcc4611371 0x156c3e5436d870e 0x115419347cb8a9e))) (q (q (w 0x150c4e44abd8892 0x21c44a0873a8a87 0x4ea55fc5590e82 0x2b06330835586aa) (w 0x1ce4368857b0b6d 0x2b16342884a9587 0x2ae2563c34d0cc1 0xb6c2964ab98696)) (q (w 0x2472565c5031593 0x2b362008309078a 0x169c202803d0a65 0x1c14352872505ba) (w 0x2b3e2ff836d064e 0x109423d818909fd 0x942568c6950776 0x42e31a810b02a2)))) (q (q (q (w 0x376005800701b9 0xf92569c71d096d 0x286c56ac327089e 0x21e41f24ad78d4a) (w 0x12843df4ad988c2 0x127c3c54adb894e 0x19ec56dcadb0efe 0x2b7630b8613092a)) (q (w 0x2b7e3a8816b0ec9 0x2b7c0b381690e9d 0xe641ca87a695bf 0x2ac655884f895c3) (w 0x2b8e0f981ff0bc1 0x24d2572c5fb1455 0x2b9e2ed85e103a6 0x4d410681e904a5))) (q (q (w 0x8360ae88230266 0x10e0218047081d 0x144419d857b1051 0xbbc46340478a26) (w 0x12a433542538c4e 0x1c0417348238c62 0x12a42578828918f 0xedc1d5832e95d3)) (q (w 0x20ac2ce865a95d7 0x13c419a84ec95db 0x2bc621e84da95df 0x1c62579c3851051) (w 0x2ad655a8af58e06 0x266a57bc43d09b9 0x20c0aa499b8ad2 0x2bee54a832695f3))))) (q (q (q (q (w 0x2724288833b0b15 0x17c257ec1950a06 0x1aa20eec1e703ba 0x1ae44c545f18d2e) (w 0x262e351869d0daa 0x178257fc4af0ce1 0x127c3384b018726 0xa8a391c6050e46)) (q (w 0x55c09d4b03830e 0xd2c56341398272 0x2b1e0ca823e82af 0x13fa557caaf141d) (w 0x2aa582c18d0842 0x2c1e030892700e6 0x7ae0f581e10545 0x2c2625782d50801))) (q (q (w 0xb6c16e8a950e15 0x1ace34d86b29617 0x2c3624e84970e0d 0x118e23180c91141) (w 0xfca587c2a71099 0xb0c06c8b118852 0x15560ca85549627 0x14f246dc1a111b5)) (q (w 0x2a4c28b4b158356 0x159c29b4b178a32 0x2c660ca81bc8a6f 0x2c6e38386ff05cd) (w 0x13ca290c62b0a41 0x15fc4144b1d82d6 0x2c8612f86d4963f 0x231a591c6230cf1)))) (q (q (q (w 0xf3c30248c78d4a 0x283e3118a0e964b 0xb601680bb0019 0x2ee0c08a8d020d) (w 0x11e430f83d11471 0x239647283f8964f 0x1442594c23907d5 0x213a595c1d503b2)) (q (w 0x1c02596c22d045e 0xaac4e44b2f8d4a 0x2cce0c981bc9663 0x162465c2db1195) (w 0x113c32645f18be2 0x3b42074b358c5a 0x104c5068106966f 0x15dc0ca8540941b))) (q (q (w 0x2cee315864e9673 0x90259ec44b1191 0x127c2744b3f831e 0x20a25a1c3931683) (w 0xbea2bcc57b0af2 0x8b411d4b458092 0x128c2d8866a968f 0x1c3e38783a09693)) (q (w 0x2d2e0d382e31205 0x198a5a6c1fb0375 0x10bc3264b4f84e6 0x97c3274b518c5a) (w 0x16bc3684b538c5e 0x2d5e31588bc96ab 0x2d662f081d30bb5 0x434128492b9256)))))) (q (q (q (q (q (w 0x2d6e1168250821b 0x176a5aec3350bc5 0x2d7e2be864d066a 0x2b625b0c5a70a65) (w 0x8c1f94b63878e 0x2d96014813a8047 0x14ba5b3c2ab0e81 0x169c45e8b698bf2)) (q (w 0x2db603380b096d7 0x2dbe0fd82010a5d 0x56a408c2ab1021 0xbc418b4b718092) (w 0x2dd6065869c96e7 0x6ea5bbc3630bc1 0x2de617380390082 0x2dee1b3835d0bc1))) (q (q (w 0x1c045bc838116ed 0x1fa4200803f0d4a 0xd842024b77878e 0x240c1b185b696f3) (w 0x25bc4c081af11fe 0x240e4bf87330e7e 0x25be37d82b715a9 0x10044bfc36311a1)) (q (w 0x1c642334ad5895e 0x188c4254b7d8e06 0xc942334b7f8b76 0x2e0e1c084009703) (w 0xf925c2c44f1385 0x7cc0d44b878562 0x6e25c4c1b9037a 0x18a43354b8b8082)))) (q (q (q (w 0x1b2c5c44b8d8cc6 0x1ca63948604971f 0x2e4600983031435 0x231a5c9c11302b1) (w 0x7143704b95917a 0xd8c41446e184d2 0x9bc4364b9791a2 0x2d8c193486d9376)) (q (w 0x26ee25484af0c56 0xd9c363852d1711 0x6f40f988290d9a 0x8045cb4b998372) (w 0xd4a5cbc8d10fce 0x2e3c3854b9b8c72 0x14ea5c7c1b90a52 0x1f243e187c50ad2))) (q (q (w 0x213229dc7c10f42 0xe725cec2ad05aa 0x141c478439d843a 0x69441448f18ad2) (w 0x91c3024b9f85c2 0x1e9c47887d29743 0x540de48f18f9a 0xd8c2ed4ba38022)) (q (w 0x8543684ba586b6 0x6440e88240974f 0x256631989589753 0x2eae5d489650da1) (w 0x19bc1b18631064d 0x2cac5c84bad8ce2 0x8fc12081bd0c02 0x2eb413c86d10322))))) (q (q (q (q (w 0x6f25d5c9591756 0x208c4294baf83a6 0x2ec616d82e10b4e 0x14543a081d904d1) (w 0x8ec13c888e9767 0x2ed636f82690da2 0xa9c5ce8b0b1565 0x2ace06283c70556)) (q (w 0xc524c4c9890379 0x2ede21583bb0ada 0x1cd412081d90b15 0xce45d54bb9832a) (w 0x1a9434e83e707d2 0x1fa41e38401007e 0xf1c200803f0d66 0x2a043cc4bab8fd2))) (q (q (w 0x90c3684a818f2a 0x1814455866f0e12 0x1e5430e865f0c52 0x64412d8a811762) (w 0x8bc11f823d032a 0x111c34984011756 0xf1c1f383e90672 0x1b1c45e81a89157)) (q (w 0x7440f986cd1502 0x6e42fe822d04b6 0x4c11f8241037a 0xfc45581930566) (w 0x111c1f487e90802 0x21da455c3c707ce 0x2ec60c681070856 0xb842958823064d)))) (q (q (q (w 0x2ec40288b890372 0x1d025ddc50b0562 0x25061f2873b1282 0x1a4c1e381951776) (w 0x1da45db87749777 0x9cc2408a80977b 0x256c5dec795177a 0xc84199833b118e)) (q (w 0xb4c1528ab3056e 0x1bec06280cb0192 0x9cc3b3495b952a 0x19c2540ca811567) (w 0x256436882790b5e 0x256c1f284471502 0x1a740648191046e 0x32c34d86c71776))) (q (q (w 0xfc0608a95018a 0x1fa406f83c70802 0xc0c16d8b88977f 0x2ef41908b949783) (w 0x256c2fe8bc1056e 0x1bec06482d3054a 0x32c34d86c71776 0xfc0608a95018a)) (q (w 0x1fa406f83c70802 0x208c19f846692b7 0x6dc0d4852b01ea 0x25645da81bf0436) (w 0x256c1f284471502 0x37c3598bbb177e 0x1a7406480c10c86 0x1a6c3638a950e36))))))) (q (q (q (q (q (q (w 0xf1c200803f0196 0x22ae45580c50fd2 0x2afa4adc0a70be1 0x8bc5d54a818556) (w 0xfa40ca82b3047e 0x22ac3c94abf878e 0x113c12f8b969157 0x1004117823d0f36)) (q (w 0xf1c1f383e90672 0x23442288268972b 0x1b745c4852b173e 0x2ea436886a10d92) (w 0x6e40de822d03e6 0x64c009823f0482 0xce43f48401007e 0x2e5e1e383e707d2))) (q (q (w 0x8bc11f81911729 0x10ea5cacb971756 0x53c1b18707089e 0x18ac3f388d115b2) (w 0x31434e86b30f36 0x100401f8b950196 0x22ae45587e9078e 0x1b445cf86c91711)) (q (w 0x51c2784b958372 0x214a5dacbad06b6 0x19ba5ddc7e30fbe 0x9a25dec6330486) (w 0x2ef422b8abd0dc6 0x2efc16a8aac977f 0x2eac117823d177a 0x218c20081930322)))) (q (q (q (w 0x115c55f845507d2 0x2eaa556c3c707ce 0x2ab411f822f172e 0x11545da8abc955b) (w 0x51c1998bac957f 0x2afc1f284ed09d2 0x32c0628a950d66 0xf1c200803f155a)) (q (w 0x1e62455c8ab0fd2 0x1e7443b8aad9736 0x6ec0ff85de957f 0x141c54745df842e) (w 0x1e6a547c5670b76 0x1b442ef8997157e 0x113c302858d045a 0x2e7418087250862))) (q (q (w 0x286c39982ff05b6 0x1a9434e86a31722 0xf1c0c981950322 0x2dda2efc339088e) (w 0x85c22881b7173e 0x192c2c586d104d2 0x2f0450d87351656 0x1a6c39986df0d8e)) (q (w 0xfa419c86a50d3a 0xf1c200803f07ce 0x8b430082410fd2 0x113c1344abf847e) (w 0x1a845ca86dd08a2 0x6e40de8ba903e6 0x9041168abf0026 0xfa419c85df047e))))) (q (q (q (q (w 0xf1c200803f07ce 0xb5415b45df8fd2 0x1c5c38c86cf0dee 0x1c9236ec33908ce) (w 0xb5416d86f78e0a 0x1bc417085048e33 0x181438c82b710a6 0x1b7619c86dd0c92)) (q (w 0x177402c839b014d 0x20243ce4abf8376 0x113c3cd87950c3a 0x96c22383c70dba) (w 0x1c643828728972f 0x1c94302472985aa 0x1bc437c82e10c6e 0x97439482b710a6))) (q (q (w 0x6545cb88bf08a2 0xc117823f047a 0xf9c1f483390bbe 0x114645583c70802) (w 0x1b422efc1851049 0x163231bc21b042e 0x113c3834b97867e 0x8645d34b9b88c2)) (q (w 0x1f0424087708433 0x1e842408768973f 0x2eae0b78af8974f 0x6e25d6cbb10f25) (w 0x1b4410c81f30be2 0x97c5a34bb18d3a 0x91c4d581a8968f 0x17c45c449ab8386)))) (q (q (q (w 0x2e061908b80976b 0xcd418780571755 0x93c23381c3049a 0x2efe38d84310e4e) (w 0x2f0e0fd81fd02a9 0x6dc0fb81f502a9 0x9f457c4bc59786 0x10cc0874af9978a)) (q (w 0x2e2402b816f15f2 0x2efc302822d046e 0xb5416d8b0b1736 0x1ba454a83c70802) (w 0x1a7436086b90d5e 0x324065869b0d8e 0x51c1014bbf87c6 0x6ec2f88081157e))) (q (q (w 0x5525e3c69b0d56 0x8640fb81f502de 0x1b043688bc703ef 0x2f1e34e86ad00de) (w 0xe6e1cd80a3043d 0x6d41cd839d0bb5 0x42c1288147157e 0x14a42928bc70386)) (q (w 0x1bc21884330c0a 0x1b6c35684670b1a 0x231c34d86ab0d3a 0x29a085c03f1702) (w 0x17c40408203028e 0x14940fb80818376 0x213c368810f0c0a 0x1a7436086b90e4e)))))) (q (q (q (q (q (w 0x256c0dd439b807e 0x944294814d027e 0x2921cec03f0c0a 0x20a052c16f028a) (w 0x6c405281550152 0xe742fc824f0a5e 0x231c34e86c10d5e 0x6ea041c1c3007e)) (q (w 0x29c30285f10a52 0x20c0a38151049a 0xfc46385e30b6e 0x8745d540838386) (w 0x14bc127824d0b6e 0x942054c1c30c0a 0x94209fc147027e 0x4fc0518151029a))) (q (q (w 0x17e429285db043e 0x20c0d781b50152 0xcd4041c39b0386 0x42c1918341067e) (w 0x1c540c882370472 0x1b04357873f0e66 0x2e04463869d0db6 0x28e05a803f0e36)) (q (w 0x2a64278bb1036d 0x42e2f0858703b5 0x42a04ec0a1013a 0x2740aa80970136) (w 0x6f40db85f10a56 0x8640b78af8812f 0x6fc13e80970137 0x1ba411682350152)))) (q (q (q (w 0x231c34e86c10d5e 0x8641218154812f 0x17c40db809f0132 0x8ec3028b8f0a52) (w 0x119c2188433012e 0x25e5c088c70d3a 0x43c054809b03b5 0x1abc374822d046a)) (q (w 0x26e34e86c10d72 0x7443028529036d 0x55204ec2690e4e 0x6dc04cc09f0132) (w 0x18145c785290be2 0x27e1238243048a 0xcfc04d823b013a 0x28c04b83230682))) (q (q (w 0x1c6c3598b81118e 0x2d434e86df0e66 0x2945e14097807e 0x1b0404081b10147) (w 0x5bc4c540818d3a 0x1b44040821903ea 0x1bc302862f021e 0x1ae43568191046e)) (q (w 0x20605a869d0d82 0x58c34488250f19 0x6a45e1853b11e2 0x8640db8b770342) (w 0x1ae435982d3021e 0x2e242f8879d0d3a 0x100401f869b0d8e 0x2045a387e9078e))))) (q (q (q (q (w 0xd6c1b182e10e4a 0x25c230844f1736 0x1acc54a8447177e 0x2d406586a30d3a) (w 0x1fa41e38401007e 0x28c0dd40818192 0x10e431a86d103ee 0x64411b806f0c0a)) (q (w 0x2c2c1538bc1173a 0x3241e383030602 0x1a7436086ad0d66 0xfc065869b0d8e) (w 0x1954041406f816a 0x1cfc0c882370472 0x1a7436d86c10d5e 0x20e05a803f118e))) (q (q (w 0x1b7c05482630139 0x8ec04f80978d3a 0xcf446380830136 0xc8419183330676) (w 0x2041f2806f1436 0xfc06586b3152a 0x1fa41e38401016a 0x90c5d5406f8192)) (q (w 0x2ecc02b84330386 0x2e6c5c4899108ce 0xb6c155887116ce 0x1b0435783c705aa) (w 0x2e02040c1950dbe 0x27243a088c70c96 0x32c06483e30e76 0x2eb2041ca950e36)))) (q (q (q (w 0x142c5c4809b80a2 0xf9406080df032a 0x1a6c36380810106 0x1acc34e8a950e36) (w 0x22ac03780c90196 0x1fa405a8401007e 0x6f204ec3c708a2 0x260405481d30136)) (q (w 0x30406f81950a16 0x1b1c040808307ca 0x1a7454a871b0d36 0x1bc06480cb0d66) (w 0x2d4200803f1156 0x2741e384510fd2 0x6e404c85f08107 0x26ac121824510be))) (q (q (w 0x204041822d0476 0x1c6c363806f032a 0x2a54359869d0d36 0x2d445580c90196) (w 0xf1c200803f08a2 0x176c10f406f8fd2 0xc9c36581a88103 0x1952041c2d505b6)) (q (w 0x2b5c1f280998676 0xf9204dc69d1736 0x2e8411e409d9552 0x1c645ce822f0e52) (w 0x2a541f4809f878e 0xf1c2248455157a 0x100401f809d05aa 0x272051c3c70fd2))))))))) (q (q (q (q (q (q (q (q (w 0xf1c20080a308ae 0x286c5c88b32813b 0x18145dd87248147 0x6443718269048e) (w 0x8f411f86fb0df2 0xe001822f056e 0x6e411681f31729 0x28c0c98ba9047e)) (q (w 0xf8c0018a1b1722 0xf1c200803f10c6 0x1154224809d0fd2 0x6dc5e281a88007) (w 0x28e1168237021e 0x1c9c127824d02a9 0x1c8a051c0a30c0a 0x6f40d482370386))) (q (q (w 0x51c0b485f10376 0x1ae400286b30146 0x2d434d86c70d3a 0x1f8c1b183650e4a) (w 0x100401f80b50d46 0x8dc10c8bb48147 0x1a6c363869d045a 0x2e5c0b48080814b)) (q (w 0x9340e081c302aa 0x2943028727049e 0x1a7436d87330d66 0x28c05a86a30e4a) (w 0x1f8c1ad836306ca 0xfa40658a95157a 0xfc43184490006 0x2743f483c70802)))) (q (q (q (w 0x286c19984e88007 0xf9c1f280b50196 0xf1c200803f0006 0x22ac037809d0fd2) (w 0xd6c199896e8007 0xf9427480cb152a 0x274001845707ce 0xf1c3f48401007e)) (q (w 0x9a2001c06f1156 0x8bc116869d0dbe 0x90422b82b303b2 0xf9c1f48735047e) (w 0x2ed2040c19510c6 0x7642c585e1043a 0x1d041ad836305aa 0xf8c55e873b1392))) (q (q (w 0x1b1c54a873308aa 0x20406580c50d36 0xf1c20087e9007e 0x240c5c4409d832a) (w 0x170433c40a3837a 0x1974303832f050a 0x1d9c3cc8ab31066 0x7343ce879b0c72)) (q (w 0x260457e842d0aea 0x13ac1ad8381064e 0x1acc05185f102d2 0x1b1c3998701032a) (w 0x22ac4cb803f0d36 0x32c0628a9510c6 0x10043f4803f0102 0x2741f282b110e2))))) (q (q (q (q (w 0x28e00183c700de 0xe042f889891301 0x21c405184e90732 0x3140658195013a) (w 0x20454a87330e02 0x100401f806f0006 0x2e1204ec7e9078e 0xe04054832704be)) (q (w 0x21c4274858506b6 0x27422b8583123e 0x32c54a80c50e02 0x1fa4200803f0102) (w 0xc03783c7032a 0x1a1434187c48007 0x20616e809e80df 0x1e5455686830f31))) (q (q (w 0x96c59f8904813b 0x2e7204fc58f104e 0x2a52051c2a705ba 0x28c193840501c6) (w 0x29606283c7054e 0x292085c42b1469 0x177a052c4b10956 0x5ec3b2413f8902)) (q (w 0x1e4c085813f028b 0xe45c5413f8f1a 0x2a540718405029b 0xf1c25884ab064e) (w 0xaac158813f02a3 0x1e640648195092a 0x1be1e3806f1282 0x1a745a58b7f0f2d)))) (q (q (q (w 0x1a0c4a082b1161a 0x1bc3cc8495078e 0x6e2037c0c50196 0x534202803d006a) (w 0x18ec1d4832e827f 0x1e8c5d3835309f6 0x5120a6c68f0216 0xa9c3c9814d030a)) (q (w 0x26445c341458662 0x27c3ca414d864e 0x1f3455687da82ab 0x2743e841858fb2) (w 0xa940c2879b013e 0xf1c1f383e9088e 0x2acc40d409d932e 0x1e543ce861d0b1e))) (q (q (w 0x1e644cb879b0192 0x1a440aa409d813a 0x111c152879b0f32 0x209a0aac3e707d2) (w 0x1dca0c2c7951566 0x14042838a9b12fa 0x101409f818f0a3e 0xc9c42980a3152a)) (q (w 0x6145cf861d0b1e 0x31406580c9078e 0x111c1f28145054a 0x3241e38691030a) (w 0x12bc0aa879b0f32 0x27424f84b30952 0x1cba04ec495078e 0xacc1178bb90d3a)))))) (q (q (q (q (q (w 0xf9c1f4823f1322 0x1bc3cd4145832a 0x65409f81450f3a 0x1be1e38003013a) (w 0x1bc25484af0299 0x65409f8145152a 0x1be00183c7013a 0x2765be833f16b9)) (q (w 0x147c013c0271511 0x2dec217809c828b 0x2040718404813b 0x64c11788530d4a) (w 0xc9c1e38241047a 0x1e5430e865e8103 0x1e6c3ce814d8c72 0x111c258808104b6))) (q (q (w 0x213c29740818672 0x644300822f045a 0x90411e87970326 0x19f412d86230b4a) (w 0xa043ce814d12a6 0x111c040879b092a 0x1a1c34987c88103 0x1f7434687c682ab)) (q (w 0xfa421a808102aa 0x532040c3c707ce 0x1e7455987670902 0x3243cd81550f26) (w 0x1a1c3ce40818102 0xa8c2ba8a26829b 0x1dec559817912ce 0x1a1c140867d0b4a)))) (q (q (q (w 0x12543ce87950c3a 0x20425088630f36 0x2060378003078e 0x1a9405180530619) (w 0x169c3848605045e 0x1e341568ae70cd2 0x299c27d842b0706 0xc9c38387931016)) (q (w 0x12cc24f8495078e 0x9020aac4af0952 0x1e4a0c2c19104c2 0x111c19c81550d26) (w 0x127c1e383e707d2 0x55603780810006 0x181410b863315d1 0xf40c882370376))) (q (q (w 0x2a54202813f00a6 0x214c56783270146 0x32c25784a9078e 0x10ac53341af818a) (w 0x1e4c3b3878d0902 0x127c24a81af054e 0x45419741af8192 0x1a4c27d81350756)) (q (w 0x1dec55987670ea6 0x274198821d0f26 0x6bc1f2844716fa 0x55406080c91016) (w 0x12cc24f8495078e 0x20400184af0952 0x1a92040c79b00de 0xacc548809d845e))))) (q (q (q (q (w 0xf9c1f48735047e 0x1acc2024155832a 0x8bc1b081af8962 0xfa411f81550566) (w 0x2a20aac195078e 0x18142bd81c3845a 0xc9c2818981086e 0x1acc2028361118e)) (q (w 0x32c15582b102a2 0x4fc0aa8a95018a 0x119a0edc3c7032a 0xf944c8842f161a) (w 0x2a5434e871b03b6 0x55406480cb018a 0x1bc0408195027e 0x2c8a037c003078e))) (q (q (w 0x6bc19340818b76 0x8bc50d86a5173a 0x232429941af878e 0x1c7407081a5096e) (w 0x1b4c41486a50e12 0xc320edc3270e0e 0x1c2c15b85330362 0x6c410141f78df6)) (q (w 0x69429941b1836a 0xc3415b86f10a0a 0x1bb436b827f0362 0xd9c25784b103ee) (w 0x10140ed835d06d2 0x97c32486dd0c0a 0x6bc11f823d0322 0xf9c2308457117e)))) (q (q (q (w 0x6be1e383e9086a 0x6ec10b82150741 0x14c38881a3061a 0x214c369882905ba) (w 0x18dc2c4864e8347 0xadc37c86f50e62 0xd401e830d0376 0x68c1b0835d080a)) (q (w 0x6442fe822d0466 0x1be439241b1827e 0xf41868533056e 0x10141ae8367006a) (w 0x192436e81a30c0a 0x6440d8823d04be 0x115c45f81af027e 0xfa421a83e708c2))) (q (q (w 0x2e545cc41a3878e 0x1804116826303e6 0x8fc12081b9037a 0x68c00081930026) (w 0xf9c1f4843508c2 0x2f0420241a3878e 0xcec0a88a1b0d66 0x8d42fe83e30ca6)) (q (w 0x8dc09f869b0d8e 0x6be06280cb078e 0x5445cd86b316f1 0x32c1e3813f0d3a) (w 0xf940d8c461018a 0x68c1e38237035e 0x2c2c21b8604835f 0x29435984050146))))))) (q (q (q (q (q (q (w 0x28e1e380c50196 0x188c28385bb0a6d 0x7de11c865483b7 0x10140fe8149014d) (w 0x2e2417381b700b2 0x98c36a80a91762 0x12dc0fb823b04be 0x1b1c34b86a90d46)) (q (w 0x25c46340598d36 0x26c202823904be 0xcf402c84a10d66 0xc8419183330676) (w 0x1c844dd80a3056e 0x22fc54a86fb0e02 0xf1c0d780c50196 0x2b4a02cc1a307c6))) (q (q (w 0x32c42986d3014a 0x19ec3118796812f 0x162432a409b8502 0x1cc4302862f0c6e) (w 0x1bc437c86f50a0a 0xc340dd8533056e 0xd9c2028035007a 0x32c04b836106ba)) (q (w 0x4fc11c819107c6 0x238c5c28099078e 0xf8c02c813f0472 0x1bc0d183c7035e) (w 0x21ec2c440978006 0x1c1416e80530e62 0x125c32a833b10a6 0x64411c8097093a)))) (q (q (q (w 0x32c1f18059027e 0xf1c001806f0346 0x12c4072840480b3 0x1419386b506c2) (w 0x31406583c7152a 0xb74029830a800b 0x1624384872e812f 0x7d40b781528147)) (q (w 0x18bc414810f042a 0xec0dd87090c0a 0x101401c804105c6 0xc9c36286bb01c6) (w 0x69c1718b608077 0x181432787090b12 0x1c7401d84b70c56 0x2e6c38286d30e62))) (q (q (w 0x11842178457078e 0x1814051864e8077 0x1e4c344809a8147 0x26e3cc80a30c52) (w 0x1ae4368827f0219 0x191430287090dd2 0x14cc04d85db042e 0xd401e879d0376)) (q (w 0xd9c25784b1080a 0x1401d836106ba 0x11840d881910472 0x1641f28457085e) (w 0x12540d180c5035e 0xf1c03788bf0006 0x18142c281c28077 0x101446385031302))))) (q (q (q (q (w 0x1acc4388325086e 0x3140a881b1000a 0x25ec09f81550196 0xc1e3803b032a) (w 0x159c28b400380de 0xee2ce819c800b 0x1aca002c5070009 0x85c2f1403d816a)) (q (w 0x193a02cc5db0b72 0xa3c51d406f8bfa 0x23c08c81608137 0x1c4018408f81d6) (w 0x19442fe823a8147 0x176c2d2867c814b 0x2a62bb8514814f 0xf2086c0890155))) (q (q (w 0xde433b410f8196 0x83208cc2fd06ee 0x18b421d41518222 0x5562d585e082a7) (w 0x2c3a073c0e702a1 0x16bc3364151855a 0x101401a830a82df 0x75c11d403585ba)) (q (w 0x6be19a83088347 0x17ca0d8c9d70545 0x169c46641c38b8a 0x13fc26f84f483eb) (w 0x196c194832b068e 0x15f458f41f79056 0x11bc23f832e83fb 0x8362fc80468407)))) (q (q (q (w 0x146a10ac04d16e1 0x123210cc591057a 0xbb4197421f887a 0x9161698400846f) (w 0x91e0b082110d01 0xc5a127c019107d 0x113c414425186f6 0x264c2c4426988c2)) (q (w 0x5b436186d484fb 0xa36146887284ff 0x13fa158cb8309d1 0xb8442642e7876a) (w 0x75437042e385c6 0x135c19741d58486 0x15d439d4301899e 0x294c14243038cc2))) (q (q (w 0x21ea195c67b064b 0xdf4492433580ae 0xb8a19ec6390cf2 0x20b2171c8571046) (w 0x884113863d1286 0x1d2a1a0c2a3124e 0x20d439a4365830a 0x165c14243698482)) (q (w 0xe6e0f1819c8703 0xe7654f83811035 0xc2a1d0c5bd0bd9 0x9c40ab442f85a6) (w 0x14640178a93059a 0x18742c785670a2e 0x16b410644318a0e 0x2564338866f0b5e)))))) (q (q (q (q (q (w 0x145c01d851c841b 0xe042f7403b8c3a 0xe0650585bb153e 0xf9c1588a950e01) (w 0x182c29a42b1878e 0xa8c32f85e50c0e 0x13c413a862902c6 0xd8c1ad8aff0cd6)) (q (w 0x115422486611636 0xb4c01f82b1088e 0xf1c24f88570fd2 0xcbc1d285f68563) (w 0x145c31d89d7057a 0xcbc2c783a08867 0xeec23e846d0f2a 0x1e4c2ad818d104a))) (q (q (w 0x10c43a343a18a7e 0x14fc15883a08863 0xac61ed80030862 0x24443b885bf1079) (w 0xe86139853f0ab6 0x163c21ac55b0f81 0x14fc2fa85ef0776 0x10e62df8910886f)) (q (w 0xa6c1d08863086e 0xc21883c70562 0x15843cc42b187b6 0xac600182b10743) (w 0x23ac4e586150865 0x1f0a219c58f0c3a 0x275c3b98a2f10c6 0x163c219826d04e6)))) (q (q (q (w 0x14fc3e585610fa6 0xc1e382b10f4a 0x10de2ad87d08563 0x14fc21884330702) (w 0x11462b087da8863 0x249419e843d065d 0x202440d8351064a 0x23ec30e84510c46)) (q (w 0x163c3e844318862 0x24442df855b0bde 0x9b429f89d70702 0x119e2e48a0e8703) (w 0x23ec22883251222 0xe061ed84310702 0x9b448889d7102d 0x15843e9858f11d6))) (q (q (w 0x1f5c31c853f0f96 0x159400182b10702 0x15844c642b18006 0x10c62b087d28703) (w 0xac615883810005 0xac6158854f0005 0x2444138828508cd 0x10ce2b684328703)) (q (w 0x17ba0d8c8050361 0x272c4eb44398872 0x119e15e885a88a3 0x22ea240c5970395) (w 0x159c50f4225844a 0x12c601f803c8957 0x12de32d83471055 0x8ea26fc05310f5))))) (q (q (q (q (w 0x35444644fb8322 0x41c015851c8a0b 0x252228ec065058a 0x107c12945258052) (w 0x14ae313899a84a7 0x86229ac419164d 0x74c4ca42198ada 0x3d62a380f48a6f)) (q (w 0x23a29dc55d1661 0xa2c436408f8016 0x20e16e80828b07 0x2e422a2c5451595) (w 0x62c58345878072 0x118e13284628b17 0x39a047c32d011d 0x1a2c2c140e7819e))) (q (q (w 0xe3c02a884c8b07 0x198431e84808b3b 0x11b40fb44818cbe 0x7642ee41f78c76) (w 0xc242ce830a8b6f 0x253440d430b8ac6 0x16fe08a815c8b3b 0x1d9a2e2c3930ee9)) (q (w 0x3243b445c98192 0x17c62ad87828bbf 0x141c25581e3162d 0xda60ca836883c7) (w 0x77a0d4c0370351 0x19fc212803b0056 0xae28385690582 0x292231ac3ab09ed)))) (q (q (q (w 0xe044044645890e 0xa8c110882c8ca7 0x18e43fa87f88cd3 0x175c5c646858c3e) (w 0x4fc35946a98aea 0x1ab62ad87348d57 0x582357c1931711 0x11f419746b58116)) (q (w 0x15a433f46b988da 0x120c197467f8a0e 0x18c421d46bb88e2 0x1b52362c4a9079a) (w 0xc02363c25d04c2 0x188c32989530906 0x1dec30f879d0502 0x1b6e116823c8d97))) (q (q (w 0x176a36ec0d31139 0xb1c19746df8abe 0x1ba615287408dc7 0x20544598363135d) (w 0x1bc415c46ed880e 0x100c10087ec8e03 0x1002376c6ed102a 0x12a41e686ed0962)) (q (w 0x1a5c35880cc8963 0x17842c08b54819b 0x1c1c31b838f0bc6 0x1a7407188b28b03) (w 0x13c449d896a81c7 0x1174414463795de 0x34406c800c8d2f 0x87402b81ba8d63)))))))) (q (q (q (q (q (q (q (w 0xf3445985808ddb 0x21c05547118806 0xa6c29283c1010f 0x2bb4542802b1222) (w 0x18ec1e981f70cbe 0x13fc5588a73065e 0x3fc07e800d0d26 0x109c23c861f07fa)) (q (w 0xae06b80d901a2 0x1a4c1fd8ab10dc5 0x243c1e981df08f2 0x1e4c015818d084e) (w 0x3f612d87408057 0x2ac437783b5065d 0x109c23c882509fe 0xa6e0c681df8d1e))) (q (q (w 0x22c448d402b8056 0x1f042ba83fb832a 0x2472347c3530cb6 0xda43a087158182) (w 0x4fc42647198c3e 0x5c15484b11612 0x1d041208603045e 0x12c62b281951236)) (q (w 0x1c6e3a088ad0481 0x6c238ec6d71381 0x197c330863d0b2e 0xae01587928363) (w 0x12aa390c2b10f1d 0xac39044ab8c3a 0x90411789708057 0x11c41e983f08e47)))) (q (q (q (w 0xe041ce47258c3e 0x2024238832e873b 0x196451184ea8e4f 0xa942874729888e) (w 0x1fe41f887950aea 0x143e30f87291506 0x11c432c8a7109b5 0x184c28744db8cfa)) (q (w 0xa144eb85c3155e 0x143e138826d1222 0x15d432cc1951301 0x143c47589670f2a) (w 0x1d9c25081670a9e 0x289431c861f0ef6 0xc0404d450f8f2e 0x165430f87271222))) (q (q (w 0x143c04dc28b149e 0x5641bf84d88a1f 0x159c0f1415982ba 0x5d40d841e38b1e) (w 0x2c5226cc61f090e 0x18541b8836f011e 0x165c32e85f30c1e 0x5e41518805050e)) (q (w 0x3041b447278b7a 0x1cbe2a187948e53 0xfe439fc2a50f2e 0x136c3098a830202) (w 0xa144eb85c3155e 0xff4138826d1222 0xa8a26dc61f09c2 0x259c2cb82850206))))) (q (q (q (q (w 0x1d4c1ca881e8207 0x2b7c33e849509d6 0xa14081822b0bca 0x20244b384470b2e) (w 0x289430f82b109b6 0xe743cc41038f32 0x1cea081c61f0206 0x17fc47244db8e2a)) (q (w 0xa1455744eb878a 0xe643ae45e584e2 0xfe405e82308e2b 0x7cc36c40bd8c36) (w 0x186e12d865c8463 0x1e9630f84871495 0x19663e086590f85 0x187c38c86170d1d))) (q (q (w 0x1f4e152873a8d1f 0x198430b857507f2 0x304347825b0cbe 0xfc2347c61f06d2) (w 0x30404f47d78c2e 0x70a04fc61f07f2 0x70e136891113ae 0x293a240c9110901)) (q (w 0x10a44a847f58516 0x1f7c2ff8ac89017 0x20b655188b8902f 0x1fbe213818d0fdd) (w 0x11e430f8639096e 0x7dc539832e896f 0x187c213818d09fe 0x16c04341f788f2)))) (q (q (q (w 0xf040688927001a 0xfd4292826d1222 0x1e945768a2d1472 0x18ec1e987250cbe) (w 0x13fc539861f065e 0x21e2138479031a 0x1496213818d1561 0x14940fb483588f2)) (q (w 0x2cac4b441f788f2 0x150c48d89810552 0x14962818559032a 0x143c04dc09b0205) (w 0xe742ea87c30207 0x260c561483d8c3e 0x151445287df03fe 0x8b400b89710d3a))) (q (q (w 0x246c1208603016e 0xcec2ba896704b6 0x6545a585430a22 0x2de33382b10a06) (w 0x20f405b81030f81 0x187c1ce88e90baa 0x136613984d8816f 0x180c1e685b10a49)) (q (w 0x1e342a2c7df0a8a 0x1754321879d093e 0x30c06380e2907b 0x13b431b844706d2) (w 0x21743d2463782ce 0x62c55987670546 0x18dc3d2c9ad0ea6 0x2b6c3bd85d51532)))))) (q (q (q (q (q (w 0x1e342ad879d07fa 0xe544d687268c6f 0x11c424184e9065e 0x12c412d81b1088e) (w 0x187c26c879702f2 0x1e7424f813d0baa 0x6c631b883d0f1a 0x12a4193809d0a49)) (q (w 0x2d2c2a2833b055e 0xd643e186590a86 0x1a3c35d87c90056 0x190c0d884350f42) (w 0xae3ca80b70baa 0xfd408383d51429 0x25c42238302813b 0x2de1588aef09da))) (q (q (w 0x175430f839d0205 0x2dc4b880fc8207 0x13ac201813f016a 0x13b422383690182) (w 0x156c30f82b115de 0x40c3ce40b7832a 0x10a4589809c81fb 0x37c0b1861f013b)) (q (w 0xda406084eb0806 0x40e0ca855b0c3e 0x17543d281670ef5 0x40c2438adf012a) (w 0x40e17f849f016e 0x22c04486bb0901 0x1d4c1de80670162 0x187c3b3816b135a)))) (q (q (q (w 0x2dc26c81630baa 0x3f408182ff093e 0xae3c987950056 0x78c28785d50135) (w 0x1e742c7861f1036 0x58c4548ade8137 0xdd41d6837109e2 0x1b8c32281c30706)) (q (w 0x18f430b858f013e 0x19bc13a88270c76 0x26c24f83530c52 0x11c40e1832e813f) (w 0x11442f940b78906 0x23ac314866b0b4a 0x2de24f858f016e 0x2be05781e90925))) (q (q (w 0x111c2748383016d 0xac04d849f013e 0xfec3ca402b8f26 0x6da04dc8fb04b6) (w 0x26a04fc1bd0352 0x1c643ca409b8aea 0x26c32d861704b6 0x26e01588fb0c3e)) (q (w 0x236493808d0925 0x244414285cb0cf9 0x7c402340b784e2 0x246c4888601045a) (w 0x2dc3e887db032a 0x127424b825b065e 0x124a023c495093e 0x135c1bf8adf124e))))) (q (q (q (q (w 0x9c41368163016e 0x1fdc06386aa81fb 0x59c1208603045e 0x1f443bc81951236) (w 0x3f612d832f01fa 0x5c09f81470d65 0x180c447822f0fee 0x1d040ca891b0482)) (q (w 0x9b404689108207 0x1f3438a808d84e2 0xe0c07e832f0206 0x11c27684e902c6) (w 0x121c238848304b6 0xac47d809b088e 0x26e0c58668808f 0x19c07ec2930161))) (q (q (w 0xda20d4c3410116 0x185c0d8c61f09b6 0x198432f87d10aea 0x320e1c61f1012) (w 0x3fc16783f707aa 0x184033805b020a 0x7ac1458adf0166 0x206c2cf81e103da)) (q (w 0x1e2a082c1630c3e 0x59c3b187ab0352 0x1de419783990726 0x58c1c181050fb6) (w 0x41630f84ed09d2 0x1a9415a80c30b89 0x2c34193813f0dea 0x14440cb83330bfe)))) (q (q (q (w 0x12740ca86ad0e76 0x5e41514197892e 0x65c3c141a98516 0x167c0f081a90942) (w 0x23ec158881b0aea 0xd0402880fc83c3 0x1764045817d037a 0x6541cc81970ec6)) (q (w 0x1f443ed832f15b6 0xac41fe838303c2 0xa040f540fd91f6 0x7860b1881b0b3e) (w 0x5ac3b182810681 0x13cc0b181e10ef2 0x187c08284a101fa 0x120c2388487088e))) (q (q (w 0x13ca07ec8fb0386 0x1ab409084ed032e 0x26c3ae410587f6 0x6c424f87cd10de) (w 0x9d430b86610aea 0x18a424f88fb0cde 0xfc20cbc61f0cbe 0x167c0ab83f90202)) (q (w 0x9d40cb816303d6 0x185c330849f0cde 0x3f430f865f0c52 0x167a080c02b008e) (w 0x284498419783d6 0x2861098195037a 0x2843e683410e29 0xa8c0cb865d0c7a))))))) (q (q (q (q (q (q (w 0x65428840a182c6 0x1f341c88a1c832f 0x15d42cf81cd032e 0x1fb431485f90cba) (w 0x65e24f866f1252 0x13a40cb82750141 0x111c241849f09da 0x3f447d861f0202)) (q (w 0xc5a023c02b008e 0x10a403383c5048a 0xac3cc40a19016 0x40621483f081fb) (w 0xa1416088970c26 0x187c2ee85a50f1a 0x1fe42ba86851422 0x2c4c50341978ac2))) (q (q (w 0x6c63a9878d0316 0x84c3fc859b0d0a 0xe0c5088197023a 0x1e7455984f10732) (w 0x1694192867c832f 0x2ba0e1c5610bb6 0x844057c92702fa 0x1d4c3bd826d0cfa)) (q (w 0xe0c1cc82810d96 0x125408e84a10386 0x1e743fc85750b36 0x11c07e81971566) (w 0x2dc19741978056 0x73627684950387 0x1d8c136808b015d 0xe640e68adb065e)))) (q (q (q (w 0xff427684f30706 0x111c24384710906 0x1002057c0fd032e 0x180c3fb874b007e) (w 0x178c11e818503f2 0x65e27381230bb6 0xe4c0d8c9310361 0x5ac0cb84e90706)) (q (w 0x2acc3fc85750d0a 0x736136827304b6 0x12842728281014d 0x1fe42ba81cd092a) (w 0x1e743fc859b0ac2 0x2bc40468750814f 0x121c1c180b709ae 0x125427486bb0906))) (q (q (w 0xff40b581670386 0x120c238844702c6 0xdc445440b79566 0x1e2c044808d050e) (w 0x24440b581670ec6 0x2dc3bc832f04da 0x29c24384710906 0x3f40578163008e)) (q (w 0x177410981a8811b 0x1dec145867d0b4a 0x158427684a1092a 0x19c18b40a78f32) (w 0xddc1608429015f 0xff457887510efa 0x13a41c1816702d6 0xe4c1808447092a))))) (q (q (q (q (w 0x2de223849509d2 0xc941518a290cf9 0x206c2cd8575016e 0x58c30f86390cbe) (w 0x18e432f84870ece 0x29c3cc85610c3e 0x11c40d85750056 0x187c31c865f088e)) (q (w 0xe4c479408d811a 0x236046879c814f 0x2de2148067063d 0x1d4c3c682c70141) (w 0x93413d40fd8362 0x3f20d4ca19117a 0x13c41c184ed088e 0x9cc24f886f1422))) (q (q (w 0x3f63cc827104da 0x28aa0d8c1671565 0x61411e89350bfa 0x11740918197089a) (w 0xe0c5b64197893e 0x65c5a184e90f1a 0x5ac3a989310112 0x1dec5598163093e)) (q (w 0x2444136825b0c86 0x1e642b087990362 0x11c04680fd0a16 0x17ec3ef40fd8056) (w 0xb0408041b1917a 0x26c3af8ae10203 0x185c314866f04ea 0x13b427884470cbe)))) (q (q (q (w 0x23407e849f0c3e 0x1d520e1c02b008e 0x197c30b81010136 0x18a433782750c3e) (w 0x13b443784470cbe 0x11c30f81c31422 0x26e07e808d093e 0x70e30f87d70cbd)) (q (w 0xb4c52683c510ad 0x19c045831700fe 0x19bc109881c839b 0x197c2ba86290bc6) (w 0xe4c5a184470cc2 0x7343bd41e1893e 0xe0c1cc81670ea6 0x120c2748767065e))) (q (q (w 0x1c940e18447090e 0xac440f878d0582 0x15840f08163093e 0xac3cc81630c3e) (w 0x26c07e808d008e 0x2362148a4c808f 0x2c2023c0470f25 0x10a44ae409b853e)) (q (w 0x294430b88a707f2 0x35c0c183550276 0x3f613984870c3e 0x12c2053c051014d) (w 0x151406180c701c6 0x1cc4383855b1772 0x2bbc27889a50e0a 0x38a0e1c93b093e)))))) (q (q (q (w 0xad2071c8b301c2 0x2ee43a081cd818e 0xcdc4d1896883c3 0x98456386ad0bfa) (w 0x7a657a846883c7 0x7ae2708691008d 0x2ee409381c303c1 0x1c1438387310dea)) (q (w 0x190c3e68997134a 0x9020e1c44d0562 0x7360ca8741039a 0x1ab204dc0850135) (w 0x73412d81270d52 0xac43ce87070dea 0x1a1c22388fb0c3e 0x70c50883890f2a))) (q (q (w 0x113457784e1008e 0x7ac47d84f109da 0x13a436281e2824f 0x40c0928121023e) (w 0x11c32187cd132e 0x49c0f588fb09c2 0x49409182408207 0x246c39187408247)) (q (w 0x10ec35b41c3832a 0x180c11787f701ca 0x48408f8ac70bfa 0x217c0de80370386) (w 0x4141c883930bb2 0x4740ca812309d2 0x7ac47d82b102ce 0xde3ca8103024e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6980034645),(2,9003096605238333579460),(4,117658348609669),(14,66498889919009148548333701),(17,8117540287059636330629),(19,1351821),(21,9445872508951200440407),(22,108312298430598),(26,3837314625584044212231),(27,76472970765242960108511261),(29,9335097462319832662148),(30,135120634614169604),(33,999917878961578119),(34,9076843046387410083975),(35,1153060607861891159),(37,12819161239),(44,906210194089666828644727259214),(46,72846340893919642727358599),(49,7969916788280344584325),(55,68726724984883),(63,66800826099900788803485832),(64,9445881521099398504638),(65,27204041017111690512547879),(67,77380587588827383965851854),(70,1031441426750709908),(71,8191286701821508419719),(72,549707643026093256057979797638),(75,468422194901843975),(76,563000536124137532),(77,77681158476437948933931143),(78,73752592523262044146942100),(79,10847153945780777500708),(80,5131977055052314879617986575712343),(81,59243416400319521383055493),(82,68725651243044),(83,7268634220319900180553),(84,4612194982366663966756),(87,7969930299079227113617),(91,8560248631284561641617),(93,7969700587457127448710),(94,5071211541165059928804789669363898),(102,3099179116718851145732),(110,116558702747783),(113,14647138180724011819012),(115,8191345248616664244371),(121,8191327264457543114887),(122,572019282331623472),(126,1139542662422634653),(128,9003042553245503996105),(133,9445818456959444656288),(134,53199193144132843315757192),(135,382822462544584710),(140,633902378359595182179548192902),(151,122601385640006),(156,67405731857672160349945996),(159,468422195505561607),(162,9003074083391570215053),(166,17249050750),(168,27203967239142594794635270),(169,4612109407376003186714),(170,4169432591649823129647),(171,1153060606586691772),(172,5152286702359477369278495146066070),(183,572024230469156911),(194,3020136468),(203,172884047721941212602959004186618158653469),(209,59927410655277),(212,96114288641321130665558046),(215,3837341644433029382212),(216,4685981958111276752969),(225,31435797930627402845093894),(226,220455974060076),(234,4575076290594685100060),(237,1148550411634647206),(238,8892402627796626940069),(239,1139543211977121952),(244,37480131907821365579317276),(245,1139543211170865239),(250,4686026999605779816518),(251,633902076238793720267974295765),(254,37783101318059662709833774),(257,123709890871453),(258,77380144857966262831538351),(262,2576145825548438615454523144306719),(263,633902378359595187678180262094),(266,8191250673024489439367),(268,1085493418036633764),(271,8265145769249046364316),(274,72845455265533977341075592),(280,4132331908230315040784),(283,981896882443313287),(291,42374213577184149730500987348122329238),(295,382838956158517253),(296,65289669037080275546398856),(297,1040455223679312073),(298,123709689569481),(299,9076897086833086128283),(300,68727664943149),(308,37782363340203724858834988),(309,12685000861),(318,33853944789819433645621292),(319,17531121683043431871643664),(320,12818825246),(322,17114325164),(326,77077212197062438848536726),(333,139104395993301),(336,1157543861557559432),(344,16979255381),(351,8523395679932774531204),(369,2576138397605823842787032280743940),(371,77380144799410672119685280),(377,70126220906298579530875015),(389,279801652587458148042591584262),(402,140204712960191),(403,224306412503116),(405,77380661434362020241383646),(410,508960089106333713),(414,9445881522749001294014),(425,9445872513900143747292),(434,270241268355989510),(436,9445872497398274367508),(437,38387453479846891496267846),(438,572019280922140745),(448,140204712976573),(461,12684927108),(464,1966185),(465,2213816478618603274244),(505,990910679573102740),(519,999917878962077846),(522,1013428127551529110),(535,896273505350877192),(536,131956831232102),(537,9445872508951535886524),(539,139653278580841),(540,633901773564598946642567602352),(552,9445872508951535780017),(561,8389304349),(563,76473561146694288360972489),(576,9445872510601608790190),(583,1135030266232471708),(597,9335137998565105508516),(603,77380661434356521475252437),(612,77380661308242536426627217),(623,508960089106333703),(637,4026941485),(642,8117414157133615865989),(653,1062977070777794724),(654,4949482416688578074037550645952645),(656,572025879736934462),(661,1071983720276877513),(666,1139534415213011077),(667,37480832969660160073408558),(669,56631627522121),(672,508966138433806372),(673,6913040452),(676,508963389319012425),(682,563012082606973001),(700,34156176249234388490338350),(704,980486898678226526699266842682),(705,9408947495606255083677),(707,3689691127350883926025),(709,837764648178663557),(714,9445881522748665798861),(718,77380661434362020106969276),(721,633901471333153050184327233708),(731,4169459613796068098093),(735,67103463518288104782012566),(740,10469679125),(751,900805693085909013),(754,1148557009711145149),(760,125354929627166),(781,9445872513900345131069),(794,68010268698602297288294545),(809,1148557009576845532),(816,1153060608667254972),(818,9408812373322977894598),(830,1153061708313116862),(831,1040457422299799716),(843,240188478467435059386320781341),(844,67102393472023290916814995),(845,216055242866692),(846,218254266122244),(847,50583239426068),(848,213858904293420),(849,222652312633348),(850,224851335888900),(851,3984965149814021595204),(855,10847153945778092818437),(856,14295408774),(858,67103020796430335752716433),(860,139103322218702),(861,139103053717710),(865,3318049),(866,572007736318550042),(867,222105442828317),(868,3252519),(870,216057927548972),(871,213861052039244),(872,217707194990636),(873,216060075294796),(874,222105241501740),(875,224854020571180),(876,4132331908230449299472),(877,4027015188),(878,66498779238544706425299091),(879,508967238280806473),(880,4575067281746162974748),(881,1031444175731146949),(882,3187007),(884,108308875485244),(886,508963937396768785),(887,77380587593325485431103688),(889,3219781),(890,3252549),(891,3763586205431351590988),(892,3318085),(895,3252551),(896,14315123807345938309124),(897,220458121805900),(898,222657145061452),(899,217709342736460),(900,218259904036963),(901,224307217989731),(902,216060880781411),(903,33853465129440271045066768),(904,21103786602890693259310673818433011716),(905,3318097),(909,66498890031568349148184612),(910,33854018585804027250196524),(911,62127306473489),(912,16980279383),(914,1139531116745236676),(916,9445872497401294291045),(917,3187055),(919,15301664836),(922,59380608049172),(925,59380608049220),(927,15436906693),(928,57181383196732),(929,1085494518890438791),(930,959377234770149510),(931,15302459497),(932,1148538315999994054),(933,270241269362622470),(934,8892362091552025682056),(997,15436906601),(1001,108309143945317),(1007,463922444504809545),(1008,436896998114320454),(1009,463924093772251215),(1010,16108011625),(1011,69827377741886),(1012,51682885672982),(1013,563009333223923780),(1014,69825297276990),(1015,1148541614803296464),(1016,463922444504735766),(1017,1153061708313116883),(1018,1153061708514320543),(1019,51682885394454),(1020,9445881522748330311893),(1021,563003285574426644),(1022,9408852906269715611798),(1023,1148536666665402527),(1024,10671546500),(1025,9445872512251077689564),(1026,12819202207),(1027,495453140528439366),(1030,9408852909568586088608),(1031,508967237945262128),(1032,3837377677628765970468),(1033,1040449725517078678),(1034,572017632124526614),(1035,4058752127208505663561),(1036,73752777004220180550230217),(1039,14563311688),(1040,8117540287063462060180),(1041,69826371084375),(1042,9445818456959310438560),(1043,9445872508951536042172),(1044,3320765255823988736044),(1045,633901773896676373164203933900),(1046,5192928265382676990855906528378902),(1047,7969709598504874213511),(1048,8560262140434176327816),(1049,139104395829405),(1050,1153060607929000143),(1051,8302007697010540576904),(1052,8302007728899599098006),(1053,69825297342526),(1056,14429642884),(1057,69827377766429),(1058,7969952819276588228756),(1059,936835043887792261),(1060,5570527252),(1061,9445881522749001547998),(1063,3800290512154428325892),(1064,623995533130310267332200071364),(1065,30226466255621554296102916),(1066,563007134804353069),(1067,572010484829143110),(1068,1139531116677685405),(1071,57181383032870),(1072,69827377856604),(1073,53332018872349),(1074,55531914469444),(1075,1153025970023956541),(1076,131956697178221),(1077,633901471333153050184327495884),(1082,138001393885276),(1083,125357748035653),(1084,563017029805252677),(1085,508960089106333704),(1086,66497856896837421320347788),(1087,130300517498972),(1088,563009333223923732),(1089,68725651431484),(1090,563003285440069692),(1091,9408830389920510238877),(1092,46733807878164),(1093,900799097895395409),(1096,436895898602676292),(1097,436895898602283028),(1098,436900846605959197),(1100,572010484829167686),(1101,85768417288277),(1103,68725651243059),(1104,68725651243028),(1105,8449599696438547349637),(1111,9002984003701568995476),(1114,1148550411634450633),(1115,495453140528291910),(1118,572024230469492830),(1120,1108017464158240873),(1121,66497856833787026402869393),(1122,74357239914028594649227462),(1124,38387490413869084560539692),(1125,3837386689776091471910),(1127,77380587521266241387438240),(1128,69827377872990),(1129,77380144799411771631329440),(1130,77380144799408473029337248),(1131,77379554476576516559077533),(1132,68727060865084),(1133,9076870067985173766183),(1134,972894630654935133),(1135,4169432575156343152648),(1136,348491185633614272747359012979740235178194),(1137,69827377725500),(1139,66497856896837421320347796),(1140,15436677225),(1141,9445872513900143747260),(1142,563003286043754525),(1143,609139043659283615058012717222),(1146,77380587521266241387331744),(1147,8302021240249378193558),(1148,468418346611146769),(1150,4058752127208035786790),(1151,495453140528439334),(1152,70126220906302428157116551),(1154,77380587570812985120686244),(1155,626471412470813050467133530206),(1156,1148553161084879025),(1157,1080980468465827889),(1158,508966136420106257),(1159,9335065929974743187604),(1160,16980091054),(1161,9076870068535266418886),(1162,69827377872958),(1163,16107765865),(1164,9261364533069014925476),(1165,6778486834),(1167,4612172464368527310884),(1168,3136320334185749331972),(1169,4169432588350818648072),(1171,12483698833),(1172,69825498669118),(1173,123314603060305974304391213),(1174,9261373529272213880982),(1175,436899197338517535),(1177,10804756496),(1178,37480722248671019093557292),(1179,50583642480660),(1180,53332421550148),(1182,572010485097603104),(1183,9445881522747390746814),(1186,67102393472023290447011975),(1187,140204712845471),(1189,65289669037080275546341511),(1191,9408812373322977894601),(1194,9408924948467973095583),(1195,508960089911697440),(1196,69825297080351),(1199,7969961827575153287318),(1200,68725651243067),(1201,69827176046639),(1202,69825296998447),(1203,1148557009576886460),(1204,37480832969667857997201452),(1206,1040453574143418569),(1209,9076798001594171465878),(1210,9408979023553701462238),(1211,9408979020803647135934),(1212,68725651152941),(1215,572025878461669447),(1216,59380540940324),(1218,3837386691975785865248),(1219,9298163434072474353694),(1222,17249050736),(1223,17247993968),(1224,468429892825489444),(1227,141295700902000),(1228,9445881516150925017278),(1230,9408924972110828986569),(1231,9003002018100078477460),(1232,122609975935006),(1234,4685909891720273322016),(1235,1040449725718405270),(1236,3837359659931050491912),(1238,11879186448),(1240,69826370846779),(1241,5111771402567281864138860839272596),(1242,77380661434358721370620077),(1243,8154420226473410658320),(1244,68725181653069),(1246,33853944789827131569438764),(1247,33853944789827131569438781),(1249,68725651497020),(1250,50583642480708),(1251,1148553161084747948),(1254,77380587633871627650302125),(1255,73752518749803148616515732),(1256,1824027674583752780),(1257,1783495277937418316),(1258,8228216240753963761694),(1259,16174760113),(1260,9076798001593969721415),(1261,138544975421525),(1262,37783101295547713162223684),(1263,981902929958609095),(1264,68726725247067),(1265,574473094970082794893887996036),(1266,9076843046387410583686),(1267,8560262142083443769477),(1268,574473094970082798742581878982),(1269,633902378470248625024578281678),(1270,65289669010057028514799751),(1271,66498484090639526938181777),(1272,4021863141561068068946),(1273,12027664488512367419431),(1274,277331515718200808123054522372),(1275,18611402971251436539972530031500501053),(1276,468430992672694351),(1277,7674638256168252850309),(1278,68727664771117),(1279,42374132388109497791028127430919815206),(1280,1076486768202145926),(1281,981886983952621719),(1282,508960090515800137),(1284,77379554490087314904653984),(1285,140203907670193),(1286,40878426359450087458638502489129926804),(1288,508960090515644448),(1289,57430433512784046031290513),(1290,110510717608068),(1291,1139543212715376797),(1292,572019281996005438),(1293,30225949719762040749342724),(1296,9076770979996407218326),(1302,8449622216635707965641),(1304,68727664771101),(1305,454914145604149268),(1307,77380144799411771564171424),(1308,9003002018649834406021),(1310,508960090515300369),(1311,572010484358971423),(1312,9445881521099398504670),(1313,140202162692255),(1314,8523368657784919343254),(1315,1044961021792911492),(1318,8449581680390569533588),(1322,77379554490087314904318097),(1323,9076770979996205965462),(1324,9002984002601856114836),(1325,9408879927867479834831),(1326,8302007727800557535380),(1327,9076798003793396162695),(1328,9076798002144061571207),(1329,1139528917520589001),(1330,139102651064477),(1331,1139534415682830552),(1332,534854175943384601704778498180),(1333,68010268698602297154412704),(1334,125908377215123),(1335,1153045214564909264),(1337,9445872495206566863053),(1338,7969930299079227113605),(1339,127008023060627),(1340,65289927291497307614773383),(1341,436899747228540957),(1342,8892267480221159096456),(1343,9076798003793396162710),(1344,9445872431976057290825),(1347,9371954918370355814558),(1349,586853704731496090487578239174),(1350,10537312390),(1351,1148550411634647238),(1354,224855832305670),(1355,436900846270406673),(1356,436900845800644625),(1358,3837377684775725768740),(1360,4021858626415561875526),(1361,1153061705090981983),(1362,4686036006804967399511),(1363,572025879535558743),(1365,175378145067084),(1368,9445746396616225054880),(1369,16980090908),(1370,307037240588872628475169177628),(1371,633902075796053850299794063534),(1372,995412079304810661),(1373,4462664967283387205360403575185556),(1374,1837521980522930254),(1376,5192923328738667914020240177209492),(1378,9408979023553500029150),(1380,4058752127208774099017),(1382,40545916528959928319303275651009159238),(1384,1085491219550249117),(1386,572025877991931983),(1388,563017029335531597),(1389,1144031963700273247),(1390,77379148612163800453095519),(1391,711654512695975969),(1392,1080973868241920017),(1393,508963937866604583),(1394,572019281391935567),(1395,2515298598550983041090666382344268),(1396,38386900045993434027507756),(1397,123709689569425),(1399,53332622811168),(1400,8265145769249180598430),(1401,240187571441019956135555612716),(1403,9371954918371362455710),(1405,3320796782122099712006),(1408,4169459613798484222000),(1409,9445588753034396278929),(1410,1153045214430683344),(1412,572004986935435337),(1414,1783478785128718412),(1416,990909029500354708),(1417,120960574890117),(1420,57181383032840),(1421,30830929165428868883472390),(1422,436899746758762513),(1424,1819522973028433964),(1426,549493036447842323),(1428,414377899526168613),(1430,463898802118778884),(1431,179771359150084),(1434,68726725238869),(1435,999917878962077855),(1436,68727060881509),(1437,69827377856572),(1438,2576175538225075449395465706487852),(1440,572010485164728400),(1442,1035941177416278159),(1443,8389091364),(1444,572024229798355023),(1446,468408999084417032),(1447,9335178535360133824669),(1448,68726725271643),(1449,8389492795),(1451,572025879736934494),(1452,508967238012370989),(1453,549473243426676762),(1455,4612235519711716900941),(1457,563017029469773901),(1458,66498188942734347585355909),(1460,554003234286264358),(1461,4685981958661636603942),(1463,468430992672546863),(1465,65289927296000907107434631),(1466,1787975782719700998),(1474,68725584339004),(1481,57430876234641815261855886),(1485,1783494178157273166),(1489,57177826041861),(1490,508966138500735047),(1492,3288702996),(1495,490949537008222216),(1499,8892362091551220351172),(1502,69825297096763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2505768,get4 s2505768 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2505768 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c072c49f0299 0x1d9a01bc03709c2 0xde01b81eb01fa 0x3f61c8845d09d1) (w 0x6a2081c9a509e1 0x4165b58a1903f6 0x195c1608b130075 0xc5a01dc5070a2e)) (q (w 0x1c94006811f846e 0x2c4c53680670142 0x1eac3b182c10852 0x2e8c0ec81288143) (w 0x1b5410d806d01ea 0x18cc070814f05c6 0x41440a81a50bf6 0x169c5b58a19117a))) (q (q (w 0xe2438186eb0e0a 0x1b6276844d09e2 0x1004201803f1635 0x404508878c81c3) (w 0x28403680e1078a 0x28441cc83890d0e 0x111c2268383131a 0x1b630f84ed09e2)) (q (w 0x48618480550571 0x24d2091c39310f6 0xb6c02c85b9037e 0x1b4c37887370246) (w 0x48e1c98ae70d9e 0x27ea036c0e500d9 0x3417e837b053e 0x29b4033809b062e)))) (q (q (q (w 0x1d8c0bc82c10852 0x49e3438adb0f56 0x1d8c2b482c1016d 0x2de34381270f56) (w 0x2da093c569063d 0x282094c3830732 0x265c50883990d0e 0x2861c184470c86)) (q (w 0x11c2788393131d 0x2720a6c64309c2 0x1dd43d380d70306 0x1dca04ec0df0c3e) (w 0xfcc0a7c56901ae 0x1e341608429062a 0xb4c0a6809d117a 0xf3431884010806))) (q (q (w 0xe0c0508103156a 0x190c27684f1088e 0xdc0f5806d0562 0x13ca04ec4e1008e) (w 0xac41fe81e90252 0x190c4cb8497093a 0x125c4cb8123093e 0x1b404e849f093a)) (q (w 0x138402382b10c86 0x2bba036c0370a16 0x35c1f9409d81ca 0x11c04e806c8143) (w 0xb0401d406d89c2 0x14fc30f89170862 0x1b401dc54f0d22 0x1b601b84e1008e))))) (q (q (q (q (w 0x190c04ec125032d 0x5b2072c39309d2 0x1c4434e89590d82 0x1c7c184805507fe) (w 0x7a419c80971246 0x25e1c983cd079e 0x1b9413d82490c09 0x5b435f86bd0e1a)) (q (w 0x141c2b94103828e 0x15d40c7851f0a36 0x23e42f181bd054a 0x48e17f821d00ae) (w 0x4964ac80e30b01 0x1afc3668bbd0481 0x154092816d007a 0x248c2d7821b036a))) (q (q (w 0xcfc19c85db0bc6 0x100c20082dd03d2 0xe4c274836d012e 0x40a01ec6430562) (w 0x18c449488230402 0x25c2018123007a 0x1e741b681b101ca 0x190c4c6839309d2)) (q (w 0xdc285861f0562 0x11c348868700da 0x127c3ce403d89c2 0x13840238687007a) (w 0x13844c68046807b 0x3961d3832e812f 0x37c15041038766 0xb4c006840701b2)))) (q (q (q (w 0x1c9408183170136 0xb042148a6d00ce 0x1a1c3d587630f16 0x9d408481588137) (w 0x38421689290d8a 0x13841fe84e90712 0x8f2092c40301be 0x1c1410080c10d8e)) (q (w 0x2b943f6866b07ee 0x180c2fd83c5079a 0x10a416080fd0c3e 0x208c55581048253) (w 0x492082c5a70fc6 0x291c2b48785013a 0x58c2858b130202 0x27616080fd02ce))) (q (q (w 0x4941c180af0ea1 0x41404e844709d2 0x10a4094840105a6 0x3f404d878d0582) (w 0x25c0b1861f0c86 0x11c3438037007a 0x1b40b3816b09c2 0x10a439281028137)) (q (w 0x2dc3d587630582 0xff40b5809b093e 0x1a1c01e806d006e 0x282036c4e1008e) (w 0x1de41608429090e 0x35c3b3409b8f56 0x27621482c107e6 0x1dcc42b85fb1179)))))) (q (q (q (q (q (w 0xc7c18b856905a6 0x26dc35d8067074e 0xb04321809d090e 0x53c523409d8852) (w 0x169c589810107e6 0x87427485e1088e 0xb04214809d0732 0x26c04b861f0f1a)) (q (w 0x1384023868700da 0x26c24f8037007a 0x1384023868700da 0x11a01ec03d006e) (w 0xdc01e84e10076 0xee1608b10806f 0xc3201ec2790ce1 0x1bd458640478242))) (q (q (w 0xa6c015406d808e 0x10a4050402b8d22 0xde01b8792812f 0x291a04dc4b703ed) (w 0xf4c443409d81b2 0xff4349809a8143 0x21a04dc02b006e 0xdc04d8693106a)) (q (w 0x2d4066402b8056 0xe540b584f0806f 0x26e41d820c810f 0x2a72057c43f0915) (w 0x14b205ac1950aba 0x16f448940b78a9e 0x40e306840c81fb 0x772082c84907cd)))) (q (q (q (w 0x71c19483b10ba6 0x2e6c22980cc8243 0xfc2092c69d0e0e 0x18d204ec3f3013a) (w 0x158c5804129898e 0x1f3c3a687a8829b 0x10020a7c7c70f66 0x5664fc835d0bfe)) (q (w 0x65e2bb85570bb9 0x19820d4c46d14cd 0x10320dac59704e2 0xde42f941bf85d6) (w 0x12fc20f81be839b 0xb4c2d288ee837f 0x4d4012807c83bb 0x9e40b74025826e))) (q (q (w 0x107c25f8a0880fb 0x78630e8122826b 0x189c20686190a79 0x7a63128ac483c7) (w 0x203a0f5c36f065d 0x1e640f8c5a7043a 0x23543ce87970ea6 0x1a4c27e83830d72)) (q (w 0x173a0fbc421031a 0xa441b9860d136a 0x7a420682850512 0x7dc3498625127e) (w 0x63434984fd03d6 0x7a6236847d0842 0x7a60f484bf0d71 0x1e343a986ed0f31))))) (q (q (q (q (w 0x78c4f281a10a7e 0x103c1b9861901de 0x12fc17a84fd081a 0x7a431386b911aa) (w 0x7a6210818d0d26 0x1eb4482818f0379 0x1ec448585631632 0xed41a3834300ae)) (q (w 0x2c143cf832f0eae 0x108427c84b91562 0x1e520fbc693031a 0x1e642e4836903c2) (w 0x23d41da856504e6 0x2ac4197878d0ea6 0x13e425c8b050706 0x7dc349818d0842))) (q (q (w 0xcba0f4c1e903c3 0x12e40f0820d876e 0x63458284f91562 0x7861ed86930842) (w 0xcba108c3ab0d71 0x10840c684fd097e 0x8de236847d0d26 0x7841ed821103d1)) (q (w 0x7a20f0c1e1046e 0x11e435c84bf14aa 0x7a6210818d0d26 0x7dc0ef8a730781) (w 0x13e455884b9041a 0x1a4c0f081e9160a 0x200a0efc421031a 0x12e40d441e18c0e)))) (q (q (q (w 0x40e30381028353 0x77c4678135065d 0x1a4c0c684210352 0x77e307892c8353) (w 0x103c209844109b9 0x28623980a083d3 0x13e547804f03b5 0x1e420fbc26309f5)) (q (w 0xe5c091420d8e42 0x1b5c399858c8423 0x18bc31681fc846f 0xf3425487de848b) (w 0x9362c784aa8493 0x6ba138c42109f9 0x1a0c47541af8672 0x11fc53542898c72))) (q (q (w 0xad61b088288537 0xf9a16ec0c516e9 0xc0606282e38796 0x103c048837b02b5) (w 0x13a40a584f28123 0xc0e25284e88297 0x9c634684c104e1 0x1faa18ac41d0819)) (q (w 0x14b2199c2a70afa 0x27821a0c52f13e6 0x11ec1f943558896 0xdfe23584f886d3) (w 0x3b441c43918972 0x118419943958842 0x1c1c37f83408667 0xeae22b84e8873b))))))) (q (q (q (q (q (q (w 0xeb620b80fb0819 0x178a1eac0c111b9 0x7ec57443f9843a 0xfee299852116be) (w 0xffe1e68b510801 0xe4c201c49709d1 0xda621383688827 0x2982216c4bf14c1)) (q (w 0x63440644318972 0x6740108318886b 0x214428b81e7068e 0x7f4133864e8043) (w 0x3641fb41e78dae 0xc6644f891a84cf 0xf92220cadb09d9 0x116c279445d9022))) (q (q (w 0xdd40554461871a 0x29fa234c1870166 0x11dc0f5446d899a 0x11e627c84fd08d6) (w 0x12142398469065d 0x1214239832e88fb 0x189c17a88c4890f 0x124e235832e8917)) (q (w 0x46a173c47705cd 0x5c407344ab887e 0x12c60b384ec81cf 0x49638381251385) (w 0x99a25bc4b914fd 0x11cc1fa42678586 0x1366152854288e7 0xbf21b4c0d706d1)))) (q (q (q (w 0x49e0038065024e 0x136e22b89b909e5 0x1396194832d0921 0x41a273c2c714b9) (w 0x16b413444eb81aa 0xe9c128884684d3 0xc9419e425180ca 0x255c4c2839c864b)) (q (w 0x17b411185d2867b 0x3d40e78540873b 0xe742fb41cf8af6 0x158c10d85e2873b) (w 0x88c488845089f7 0x1b8c2c8800488a3 0x1d2452f82fa8a1f 0x14b631082ce8a4b))) (q (q (w 0xbe218ac3d10629 0x13ca17cca8f009e 0xa74098453d82d2 0x56e042815a8a83) (w 0xdcc1b787f30cc9 0x114634884508a8b 0xc9200bc01710a5 0x129c25843258c4a)) (q (w 0x1a1c312832a8963 0x155e0b388948657 0x14e2192c6870649 0xbbc28385690416) (w 0x82e2e685d10c4e 0x285229cc05f062d 0x24f419e457b80ca 0x16361948a86867b))))) (q (q (q (q (w 0x2c0a2c8c62512e9 0x13442c8422b8456 0xa9c44845918b82 0x19ac1b183088b2f) (w 0xba21b1c4a3070a 0xba6184830f0072 0x167e251838509d1 0x25122dcc625138d)) (q (w 0xbdc52245bd8516 0x17160c1849085ef 0x29f2011c0d90045 0x35c41b45cb8316) (w 0x174631384108b9b 0xb61f8802d0889 0x884493826b10f9 0x83e31f820e8443))) (q (q (w 0x16522e9c68b1331 0xd3c16645958d06 0xd6c0ac45d98052 0xf341e7830a82b3) (w 0x249c1418b928617 0x5141ab428382e6 0xd6e2418662828b 0x54a1e7c2ab0d4d)) (q (w 0xc7a0a9c3c9089e 0x2ae412643b18762 0x2bca126c58f000a 0x2bbc27684f10896) (w 0x218419b8aa08bbb 0x80446841af835e 0x57a316c7e70bef 0x1a2c3fa46358226)))) (q (q (q (w 0x162e0e4858a8c6f 0x119a282c1810a09 0x188408044678c3a 0x18f621288188203) (w 0x3f2138c18d04e1 0xf5c21840fd8ace 0x151626885448863 0xd6a2e6c4270b99)) (q (w 0x1a44219435b8c3e 0x120634884808867 0x1172322c0ef0019 0x61c110445d8556) (w 0x276310809c8443 0x160232bca571419 0x158c09145818ac6 0x2b410380928247))) (q (q (w 0xe8400140ad8166 0xe861528bb6840f 0x42e34a818d0215 0x5e1f2801707cd) (w 0x2e1459a89f71389 0xc8e1e38323089e 0x10041f282d30741 0x42c4128495088e)) (q (w 0x81c1e38695031a 0xe843e580028743 0xc8c28689c48ac7 0xc8e001844f166a) (w 0x111c00b89f110c1 0x12cc2f8817b09ee 0x2b545b180e1092a 0xf1c00183230c56)))))) (q (q (q (q (q (w 0x81c1dd85d505fe 0x10ac2b185230742 0x3862ad87ce802f 0xd44169812f09e9) (w 0x1a2443585ed1516 0x38400b84370b76 0xf1c15883db0856 0x81c1dd80030a7e)) (q (w 0x181200bc5630742 0x15943c640e18dee 0x5e0018017025f 0x7f40f3846510c1) (w 0x1b3c38b83270c56 0x79e22b865082f7 0x8042eb835f0e39 0x1f9c46884e91192))) (q (q (w 0x163c48c88ea840f 0x2982191c61d0d22 0x1eba1d0c6250982 0x25fa1e3c2b10056) (w 0xd74468436186c2 0x1284278435d86be 0x14ca1afc39902d2 0x16fa100c1fb0402)) (q (w 0xdfa215c4cf02e2 0x194275437f897a 0xa6e14d89de886f 0x45608a846f0889) (w 0x113e1e9846b1459 0x141c33f82c10041 0xf2c0a840218c42 0x11961f583e70792)))) (q (q (q (w 0x108407483d90ff9 0x11be24f862c87b3 0x14ba275c3990a79 0x26a227ac5ab034a) (w 0xb241f944f785aa 0x143630486768593 0x103c17880670175 0x486090819c8177)) (q (w 0xc9a05dc4230175 0x7e4299415982b2 0xcdc326453383e6 0x5b219bc45b09d2) (w 0x6f229ec6cf0d7a 0x13ea009c0130032 0x15a401045638afe 0x15fe24c81fc8043))) (q (q (w 0x83a1a1c34307e5 0x107c14d420f865a 0xdee1bd8b448537 0xd241df8371011d) (w 0x21402d80b10156 0x2c626288d2811f 0xd2623584bb0869 0xcba19cc33910f1)) (q (w 0xe421dfc431085a 0x18fc33d43918832 0x11643d9442d8c46 0x9ac110810c8863) (w 0x4ac509826a821b 0x5bc4de417382e6 0x1f9c33683671052 0x17b6143826a8b57))))) (q (q (q (q (w 0x249c11388050c69 0x7d60fa88bc8be3 0x14d431ac0d10019 0xbda29ac3d1121e) (w 0x132c10742f781de 0x196622b83e68c9b 0x20141438593156d 0x12f408a42878526)) (q (w 0xa4e12f8960822b 0x6260c4847b09f1 0xc6225ec4470631 0xcec4fa466188be) (w 0x192c3e983f28cd3 0x14e4006466f888e 0x14e62118a7705de 0x19c621b8a15020d))) (q (q (w 0x2c9233dc4771041 0xbbc4f3467f845e 0x10f427f46838ad6 0x109433d468589fa) (w 0x81c0a08152884b 0x1f9c5de84ed066e 0x21840ec862b094e 0x2d4c414414188ae)) (q (w 0x81e310899e82a7 0x88c4eb826b11cd 0x9e4414422382ea 0x117c3b5467b84ee) (w 0x7c006468f88ae 0xf1e1e387b8803f 0x9ea354c45b1679 0x1f9c355c6cd0dce)))) (q (q (q (w 0x133e26785be8d5b 0x19ba2dfc4bb0859 0x65448f87350182 0x12f40ca871a8cdf) (w 0x2d42ff83e8897b 0x12ae2558130816b 0x43a05ac2ab0169 0x1fec3cd403f807e)) (q (w 0x2bc098410f8562 0xcbc24382c8815f 0x1ace22584e88593 0xafa0a9c25902a5) (w 0x3a415f46b78c8a 0x3b44af46b78d6e 0x11ce1e984728d73 0x57a022c0451201))) (q (q (w 0x279a0afc089051e 0x1344425428f84aa 0x2b843af46c18b8e 0x1ace24b86b28d8b) (w 0x122623a8489065d 0x1c02363c6bb0ca5 0x68c32746cb8d9e 0xf2441441a384c6)) (q (w 0x1b3e312820e8c9f 0x11c430f802d07e9 0x1b8c1f8402d8c76 0x85610a82fc8c77) (w 0x134433283791095 0x127427446658c4a 0x117c53d43898712 0x17cc314887e8dcb)))))))) (q (q (q (q (q (q (q (w 0x2bec23246e78cee 0x1bc606b88448ddb 0xa2c26a80f10d31 0x135c35a469982ea) (w 0x182430b83f689af 0x115c0a088e28def 0x1c0617586b88283 0xa3a381c2eb14f1)) (q (w 0x25942f0428f84a6 0x26fc430470d8b5e 0x18ac22b81af03ce 0x272388c4a30932) (w 0x19e204ec4290582 0x1492102c5c3040a 0x68a196c32d0996 0x182448c41a38c06))) (q (q (w 0x143e310850e8a4b 0x170e2d789630bc1 0x3d20dac6910369 0xe4c2b140f583ae) (w 0xc3a0bdc82902f6 0x10120ebc339071e 0x80418580e10172 0x65c18283070d3a)) (q (w 0x5bc2e1858116be 0x18ac2b285af12c6 0x2e602a805306da 0x1b5c39d870b0cfd) (w 0x2d7c1c785a709f6 0x16040bd869d0672 0x18ac2b280b903fa 0x2e602a805306da)))) (q (q (q (w 0x71407186eb04f5 0x18b418285630da2 0xf3425484010fce 0x151205cc0550172) (w 0x269a0bdc2710d1a 0x108419641c581de 0x158410e81bc8403 0x12d4256867a84f7)) (q (w 0x32c1278240860b 0x6840ee851a849f 0x15d42f0830d0c16 0x8440dd82a5031e) (w 0x237c13d890d072e 0xbfc2ea821d00ae 0x236c18641a18abe 0x35405141dd8376))) (q (q (w 0x9ee0c882408147 0x28dc12a82530d9d 0x18ea185c4c109fa 0x29d429c438f8c42) (w 0x135459b439785de 0x78c0258680879b 0x103430b840f0b8e 0x253a025c2ef0c4e)) (q (w 0x147a0f1c3d10836 0xfcc30c80d90736 0x364451439b87e2 0xbc44f68a20880b) (w 0x12a458986348953 0xaec212863d0c0e 0xebe1e8841f075e 0x107c20a88f7065d))))) (q (q (q (q (w 0x34400680ef05e2 0xfca068c3af1626 0xfd430383bf0e8a 0x107c1d783d101a2) (w 0x29fc05f8444877f 0x6fc1df832f0972 0x3441fa86070c12 0x2fe1e8841f075e)) (q (w 0x11ac19780e90829 0x7a068c0bf08ee 0x7e1f783170086 0x7c1fb82c30c89) (w 0x277c20a84bf0206 0xf4420f832f04aa 0x34405f847708d6 0x10e13280a4803f))) (q (q (w 0x189431f84cb0ced 0x6dc0e98b3a817f 0x832068c19104c6 0xac43cd41038056) (w 0x74e2ae845c837f 0x72413784ab0275 0xebe0c88bae8393 0x130413883450869)) (q (w 0x105c0768a02877f 0x3bc083425784ae 0x16221f7c05f0846 0x170c2bf433f867e) (w 0x2d4c0ca833e87ef 0x23219fc1c1168e 0xa2c004408d81ae 0x7b401844158542)))) (q (q (q (w 0x1a020f6c19b0a3e 0x1e4208cc119082a 0x27f41fd44158056 0x10242d3862b168e) (w 0xf143c887970f36 0x6342e243fb87a2 0x1e741fd80df020e 0xf4c2d0851f031e)) (q (w 0x188430c81ed088e 0xb4c29f8799082a 0x184c30b83d10232 0xbb4358800d0076) (w 0xca418b837906ee 0x10a418f856d0ad2 0x4661608a6d0af6 0x1e740fa8add0f25))) (q (q (w 0x5e414a8af10cfa 0xfb408383d10542 0x10c3ea42958852 0x111c3cc82950ee6) (w 0x6740e385cf031e 0x120c23b83510a3e 0xb4c2b6853f090a 0xf4417e804d024e)) (q (w 0xb0418b831f0ad2 0xcbc310857b0852 0x186453683d30232 0x8f4037879a8087) (w 0x1d9c132879a809b 0x136060804d00df 0x132093c45f0ca9 0x51404b85750b36)))))) (q (q (q (q (q (w 0x46419780430076 0xf4c30c82c10c42 0x13613288a08087 0xd14248411988be) (w 0x72614c81c8828b 0x125c24c86810f7d 0x7f4004843b100a 0x178c0848ae30c8e)) (q (w 0x8743388131036e 0x1e6412d84290306 0x14fc5a38753014a 0x1812004c027031e) (w 0x178459685270c8e 0x2940db82630bc6 0x1f0c3e2875b043a 0x63c007853f0012))) (q (q (w 0x201434087dc8013 0x1f1c1af87891682 0x243de87d90ec2 0x184c0f685a10a3e) (w 0xe0c2bd83c50c2e 0x9540a283ed088e 0xdc41d3837306b2 0x1884160861910a2)) (q (w 0xcbc1d2836f0042 0x10c53683d3068a 0xa5c340400987a2 0x3e2748adb0cee) (w 0x67433b81c90d01 0x169c28f879d004e 0x8742f185e10aea 0x3c3e187c50eb6)))) (q (q (q (w 0x14fc004800d105e 0xdbc1b888510042 0xcbc1d28373074e 0x111c1f68345028a) (w 0x184c21482c10c42 0x15ec1e886190c2e 0xf4c02182550706 0x180427a400994da)) (q (w 0x9940c2823d0e96 0x3e3e187c50ede 0x64c30084f50745 0x86120823d0322) (w 0x7f2013c21702a9 0x392084c64b0806 0x874414874f0662 0x9c08485e30d66))) (q (q (w 0x97c131876d0fc6 0xe0c1e2802104ca 0x3c08c87730eea 0x1e2407585bc81cb) (w 0x59c24a87dd0ec2 0x13a45a0816302d6 0x113434b415589e6 0x9c12e815502d7)) (q (w 0x1f1c0c287e30042 0x1ef43ec87d50eee 0x15b42b4803301ca 0x25c00680c10a7e) (w 0x24589803b013a 0xe0c1e883c50582 0x29b41e9804304aa 0xc6c23381ea8013))))) (q (q (q (q (w 0xe6c1ad403b8c32 0x188419786bb068e 0x1e7204ec3d30c2e 0x8742f086870b4e) (w 0xac1e387bb0eb2 0x7c43ac40e587a2 0x1e7401583c70f76 0xf4430980e51096)) (q (w 0x1eec1fc875881cb 0xdc407241558056 0x15a404e8373074e 0x2401d853f0ada) (w 0xe0c2bd84290582 0x2653683d30086 0x17844b385a70f7d 0x15d4010821d04b6))) (q (q (w 0xf1c0aa87bb0eb2 0xd141e184e50056 0x4643de40218706 0x178a01dc7b50eda) (w 0xe6410e80270212 0x1dcc3ba874f0712 0x10e450811904be 0x1d843bb83991639)) (q (w 0x1f1a021c0430fb2 0xec021800f801e 0x8418b82ed0d76 0x47a010c033088e) (w 0xb04227847704aa 0x29b4006805f0202 0x1884214800904ce 0x2761d3894a8087)))) (q (q (q (w 0x12843c481190ec9 0x3960b1817709da 0x12618b804900fd 0x1dcc3ba802704fd) (w 0x228408c825f04c6 0x1e24075815a80ff 0x10f421f84a100fe 0xe0c0a284f309d2)) (q (w 0xec00780e50092 0x8404a809d0d76 0xcc22380c10852 0x15a4179400f80be) (w 0x1aec21e81448043 0xbc4381840f062e 0xee02f842901de 0x293401d87e5001d))) (q (q (w 0x34021805f0042 0x1884214826714da 0xb04004808d0202 0xee50a831e801f) (w 0x13cc0b1821515bd 0x53c026876e8087 0x10fc23882f10086 0xcbc010831b087a)) (q (w 0xf6c17f850b00be 0x111c52680c1011a 0xeec08083450706 0x15b401d83a5077a) (w 0x3c536862104ce 0x3416084290012 0x29b4214800904ce 0xf4c19740098c42))))))) (q (q (q (q (q (q (w 0xb8445b8400801f 0x1a92010c49d0b52 0x17dc494403b8072 0x1cc44de86a113a2) (w 0x192c2c4859f0e5a 0x12625389588087 0x10a026c48513dd 0x218419b824303b2)) (q (w 0x18ac3f381e708ae 0x1fe1c983aa8087 0xc22046c3930dbd 0x2c8204ac2a7071a) (w 0xc3c1e580110d46 0x26f4153838d15b2 0x218416f81d908ca 0x128c22b81e70e22))) (q (q (w 0x276315854d0932 0x39625684b5064d 0x1b342fc86fd0681 0x2da2075c9b10cda) (w 0x277a080c96303e6 0x2ba084c31306ae 0x2be24785d90696 0xf2c01c80cb165d)) (q (w 0x2541f5892305d2 0xe61c982a70b2e 0xcf204ac2dd08c9 0x2ca422e411f8b4e) (w 0x25a42fc8362828b 0xcba0a7c5150a26 0x5dc04741558b36 0x2ac042811a811f)))) (q (q (q (w 0x181c0d0411b826e 0x1bd402341238246 0xdaa0adc7070e1e 0x7261ae85b1095e) (w 0xea0f5c4a70fcd 0x4618783090022 0x1e3a01dc4571101 0x10c43bb41ed93b6)) (q (w 0x226c3c741f18d1e 0x1e6c430879c842b 0x2be057813a84ff 0x1e3c14ac0170f21) (w 0x111c51842998f26 0xbb62ae84bc8583 0xbce2f985a50cd9 0x247a17ec1770d69))) (q (q (w 0x10b410743138aee 0xc5a107c6250b72 0x1b1219ec34d068e 0x11643b443419116) (w 0x280434043478f3e 0xd5e24f87e68697 0x1e4c3bd84eb0ea5 0x1dbc0b2875a86b7)) (q (w 0xa0b2cadf0f02 0x151c001435f8ac2 0x2cc1ba809286d7 0x62c0e382270b16) (w 0xed4582409380c2 0x238432d41c788fe 0x1e54004878c844f 0x49e132812686eb))))) (q (q (q (q (w 0x17d21c4ca770019 0x16ec17c8a0b06de 0xbe62b3868b151e 0x1d02121c2431361) (w 0xaac05a83df028a 0xb44ef41459502 0xb617883d114c6 0x2cc21f8345065d)) (q (w 0xa7c09d813108d2 0x7ba059c071053a 0xa1415141318452 0x10840bd41ef8d16) (w 0xa7e1b3871c82f7 0x167200ac015006d 0x40c3c840378c72 0x132c268832e8207))) (q (q (w 0x2ac03b880486cf 0x16c042828302c2 0x6041398505001a 0x198a02dc0ed01ce) (w 0x3fc08d40ab8a4a 0x4dc0678a8d0226 0x1e413982210272 0x21640c084d3065e)) (q (w 0x1c0202dc10300b6 0x189432640cf8846 0x36e06d82c881cf 0x1b02089c3290a1d) (w 0x108c381411b8c46 0x886312832c8273 0x12a094c17f0251 0x10a4133404b89a2)))) (q (q (q (w 0x28e03080a282ff 0xefa133c41f0615 0x187412642838842 0xb2631c832a849b) (w 0x14d2185c54b09e9 0x1894100432b884e 0xcb621183968403 0x24a013c54b004d)) (q (w 0x15641e74093800e 0xe66038847c872f 0x5ca1cdc1750be1 0x7e408041738bda) (w 0x83e142820e8203 0x422086c17d0219 0xb840e441098622 0x7262a9831282fb))) (q (q (w 0x12f2113c61f044d 0x175410842e18cde 0x48e2ea81228423 0xc4613183af1675) (w 0xc4e2d98b6f0cd9 0x28ca0d5c2090355 0x115c22e88850472 0x215411842098556)) (q (w 0x4fa118c1bd0372 0x70e11d81c30c06 0x1a7a11dc5c31051 0x6542a183dd07c2) (w 0x185c1bd82568747 0x5840ae86090c2a 0x189426a84cf048e 0x1e320b8c17101da)))))) (q (q (q (q (q (w 0x95e3c887970fe2 0xb3c302850b0e11 0x1b441a78029078a 0x96c12f813b1576) (w 0x6c02885cc859f 0x8d4119806b01be 0x96c167813b0fee 0xa9406b847b084e)) (q (w 0x2e4187401b86d2 0xa9400d8b3b0bae 0x6c40c6801706d2 0x1e3448b825911a2) (w 0x1e6c346879d0c56 0x6e34a87990d26 0x2cec328845303f9 0x38c00d876700de))) (q (q (w 0x9dc2d682590da2 0x12cc3f388d104f2 0xa643cc877b0c56 0x1e443c6879b0f3a) (w 0x1a34349869509c2 0x1ae12c86d08037 0x38c00080550d5d 0x18c403540df8d92)) (q (w 0x18b425980df0b02 0x12cc4ac81030f36 0xff42af836d0ef6 0xac3cf406b8f1a) (w 0x169c46881b10f52 0x1ac3bd84b306d6 0x1ae2bb82e08057 0xdcc02289e70019)))) (q (q (q (w 0x14ac2b485070416 0xc5a022c2ef0c4e 0x156c03540e3874a 0x6c630b82468277) (w 0x82e24282c707e5 0x14b2119c2cb115d 0x2bdc1fa83f30046 0xdec0b040238b1a)) (q (w 0x15b41d84247881e 0x29dc02242cb857a 0xb3e2ad885e808b 0x85c0cb81ff10bd) (w 0x1ce0398092832f 0xad2049c25f0db5 0x19b440388d116de 0xad631585031192))) (q (q (w 0x6662c281990a21 0x17920e6c36f0399 0x1a7a144c2890c4a 0xd3e0ca80c908b2) (w 0x1bf4298832105c9 0x1a6c2ff884f1436 0x64c43183eb05c6 0x414130825d0d3e)) (q (w 0x17d2130c54f0192 0x932171c5c10a8a 0x163c21c88270866 0x1fe2126c4510ace) (w 0xb2435d84cb02aa 0x9b405e4155864a 0x20ac3fc865f069a 0x1b1a05ec61f0c72))))) (q (q (q (q (w 0x1432136c61f0236 0xa0c19742e58c0e 0xa2c039436981ce 0xcbc1e085bf041e) (w 0x108413882830d6e 0xda2107c4c102f6 0x804197427182f6 0x18fc197417b82f6)) (q (w 0xb9c1a4832e8403 0x17ca145c427031a 0x109c53743498b32 0xcba1b5c4c506d3) (w 0xea4249436d85ce 0x6341b482e709f2 0xe441b64369884e 0xcba1b6c41911aa))) (q (q (w 0xcba1b7c37f098e 0x63446a88d7038e 0x13fc1a8832e838f 0x4d620f81350d0a) (w 0x1e421a8c60d13b1 0x421c8c78f0006 0x16a008c0c507c6 0x1d9c3a9877b0912)) (q (w 0x96c06080ae874f 0xa942ec888507d6 0xe1418140af88ae 0x9c634682708607) (w 0x5dc21584d7065d 0x253c24a89ea82ef 0x1e6c1e284ed0d0e 0x1dec231886302ce)))) (q (q (q (w 0xe163b38793042a 0x18740738037065d 0xe42192c687064a 0xe5c3ca43a98fca) (w 0xe5e3c6845710d2 0xdc26584890919 0xe0430e82c90ca6 0x1e5201bc6870236)) (q (w 0x2acc3c683250a76 0x137a1d5c4950aae 0x5143ca42df85be 0x1a1c3c682c9028b) (w 0x27a21d5c3ab0ac2 0xca417583730846 0xb244f5884b0ade 0xc7a164c6870c4a))) (q (q (w 0x55c03383b30ade 0x1a1c5598753064a 0x1a1c073832f0846 0x12542688557147a) (w 0x251c3bd83ab0592 0x1e6415887910f2e 0xc0c24d86ec82af 0x115c03f833305be)) (q (w 0xac60ab878d0f36 0x39c19783b30159 0x2cc162825100e2 0x3a407780f7001a) (w 0x61c03380bb0f2a 0x1e6c1c2835b1672 0x108c09e815703da 0xaf45b940e78562))))))))) (q (q (q (q (q (q (q (q (w 0x1e41d98795015a 0x1d4c4998b3900ce 0x155c211879b070a 0x13442658a3d065e) (w 0x4f40ab80e7092a 0x5c43b340798562 0xa043cd877b08c6 0x39e03c81570cce)) (q (w 0x5e407681b10ffd 0x199c14086250ef6 0x39c33389a10846 0x1e643cb83a900f2) (w 0xa5413880798f26 0x1ca4560407980f2 0xd3c3b381830912 0xdc34387950236))) (q (q (w 0x1e4c2b080790702 0x91412f8b5a806f 0x1040dd821703fa 0x25402c805310f6) (w 0x50c38287070e7a 0xccc181814b0936 0x15841c984f300fe 0x340cd80a2812b)) (q (w 0x58404480850396 0x1dec34c80ed051a 0x6843a980950502 0x199c3c68397015e) (w 0x1e4c0f681830a46 0x118c3b380790c46 0xd6a042c0370f36 0x1adc1e6832f00c6)))) (q (q (q (w 0xbbc21187490096 0xdc3c981ed010a 0x27743ca404b80f2 0xe0c19682a5057a) (w 0x1fc274832f0f1a 0x12c24a84d10996 0x1e4c01b879b03da 0x27ba01bc56100f2)) (q (w 0xb64186404b8302 0x79a031c38700a6 0x1e62042c25f0c5e 0x99c1074037806e) (w 0xdc03c868d031a 0xde3cc835f0f22 0x185c31f848b065d 0xde01b878e80f3))) (q (q (w 0x65c2bb8ba502a5 0x32c0098888812b 0x20cc3b340138326 0x12542658557065e) (w 0xdc3c889770b22 0x28e3c9879b037e 0x282c04088750545 0x19a418189bc81cf)) (q (w 0x1954052833b0322 0x115c1278885170a 0x26842c1876681ef 0x46e31286670ef6) (w 0xc1c02b816d09e5 0xec33483ea8287 0x28c4d0403b88ae 0xdc3cd89770cce))))) (q (q (q (q (w 0xce42c385308147 0xf9c1f585fb0bfe 0x6dc0dd89ff0472 0x4c042884f059e) (w 0x174c3cb84570602 0x28c3128793006e 0xfac183803a82af 0x6dc0dd80f70472)) (q (w 0x4c042884f059e 0x268401dc4570602 0x125422b84e90f2e 0x39c01b85d50cce) (w 0x1a2c24a84ed02c6 0x55c3c98457006e 0x12240da40e78146 0x1e541a785b90ece))) (q (q (w 0x55e01b85910512 0xa0441985570ecd 0x55c24a84cb065e 0xdc3cd85910cce) (w 0x39c0b8c79302af 0x164c03b81308303 0x5a43ca818f0ea6 0x213c27982cf036e)) (q (w 0x1e5c00980850076 0x9bc22b83010baa 0x542009c4630ece 0x126c18481dd00a6) (w 0x13a4169878d094a 0x18541c183ad133a 0x16ec52086e70fe6 0x16e414082290026)))) (q (q (q (w 0xdc33383010d16 0xd22009c4570c4a 0x13a41c182851212 0x19cc24a8625006e) (w 0x132c268832f0cea 0x6043c984570026 0x13c0d5401381ce 0x4c3c8403b83b6)) (q (w 0x55c05140138006 0x292027c0030f22 0x644027845704c6 0x5ea009c0130f26) (w 0x1a24141818d04ce 0xa0c03c404f806e 0x1a242608a410842 0x13e3c88037009e))) (q (q (w 0x1e5a009c0130006 0xddc10040538a9e 0x174c45a8a8f0102 0xec3c687950d16) (w 0x159401b80530f2a 0x4e00980798ab6 0x1a2c07b818310cd 0xdc2ea87670236)) (q (w 0x6e2040c0130426 0x2b641f282390b0e 0x2da429985ff0cb2 0x7cc22b83010a5e) (w 0xe2c38240e783f2 0x5a426d84f3125e 0x3dc07386d50db2 0xdc2ea87970236)))))) (q (q (q (q (q (w 0xa4c009897908c6 0x5c405140e788ae 0x140c1d186048147 0x1a7c32382350f2e) (w 0x39c0ca891f014a 0x1e44051879308ae 0x1e42052c0530006 0x202051c0030146)) (q (w 0x1e44231803b0a16 0xdc05280030146 0x17bc2b5878c8077 0x65448f85750d16) (w 0x16ec10987950412 0x4c0518457014a 0x1e43c9803b006e 0x4c00b804e8027))) (q (q (w 0x5e0ca81c28027 0xd2a009c0130f1d 0xf44312831514c2 0xb42064037883a) (w 0xf443128a6306ce 0x1a1c332402d8836 0xee1e8879b083a 0x13e3ea88070f9d)) (q (w 0x1adc52d86bb1471 0x1e630f83d1083a 0x1ada040c68704d9 0x26f45a940a3883a) (w 0xec17d40a58382 0x189420e8a61062a 0x150201dc01307a2 0x26cc50180290306)))) (q (q (q (w 0x19f430486410dee 0x3406c8a43006e 0xde4110841101d2 0xf4420e8a6105f6) (w 0x1d4a014c625062a 0x162c3cc878d066a 0x341698029050a 0x1074530841101d2)) (q (w 0x4c18a837b07a2 0x1e4c01d86430c4a 0x13c43485da8053 0x1cc14286810b4a) (w 0x1e641c183450786 0x1942b78609063e 0x24589817f0586 0x230401481e3005a))) (q (q (w 0xb4c07481ad001a 0x107418a841114c2 0x4c1e886251486 0xb631082328053) (w 0x245c3cc806b0f29 0xb403c879b006f 0x25b420e86b701b2 0xb8a014c0130052)) (q (w 0x273a01dc2fb0ae2 0x16ec52d82e5017e 0x1a2c4e382290076 0x3a400680d9005a) (w 0x107418a841114c2 0xa400983d10c4a 0x1e5c40387948077 0x1a2c0bf82e50b4a))))) (q (q (q (q (w 0x1f2c16980e9001a 0x244b98a61081a 0x189401d841b12da 0xa6009802907a2) (w 0xf441d0832b0f35 0xee00980290832 0x1e6403786890311 0xb43ca806b05da)) (q (w 0xe841ec800d01b2 0xa4321841907a2 0x1e342b2803b0026 0xa60148013003e) (w 0x12a01dc155044d 0x1a1c01d404b81ae 0xf4431c85950906 0x55428480bc8077))) (q (q (w 0x165424186870102 0x81a027c3d10c4a 0x13c3ec40798dc6 0xcbc24a80131422) (w 0x13e01484d10996 0xfcc12d86e90f9d 0x121c06b804b00f2 0x2a640b387610eee)) (q (w 0x199c20e803b130e 0x1344265832f092a 0x15940148013009e 0x96c37487cc809f) (w 0x35c025807907e6 0xd042238775083a 0x284427884ed11da 0x132c19784950026)))) (q (q (q (w 0x159417f802909a2 0x1e401b404b809e 0x132c268848701ae 0x107402782ff0052) (w 0x111c1c740378026 0xe4c03584e90ee2 0x28143c340798eea 0x1e2040c16708be)) (q (w 0x4c1e8841d006e 0x12c04084cb09a2 0x125426a8565009e 0x16543cd40378052) (w 0xa426884cb065e 0x9aa025c0370026 0x2aec1a68609040a 0x35c0c183f314b2))) (q (q (w 0x10743b3804f8d16 0xcbc00983d10c4a 0x23b417f84d10996 0x13b422384f10706) (w 0x12c01b8029092a 0x35c1a1804e8097 0x59c3b3404f890a 0x199c20e804f1342)) (q (w 0xcbc00983d10c4a 0xbfc01484d10996 0x13043c9804b006e 0x44c3a340378052) (w 0xec3cd404b91d2 0x1344265832f083a 0x1da203cc0130052 0x296406080d70232))))))) (q (q (q (q (q (q (w 0xf4409d87a30c42 0xa426884cb065e 0xdc3cc8013083a 0x236447687708103) (w 0xcbc20e86f1092a 0x2401484d10996 0x4ec3b840bd8026 0x2437880bd04ca)) (q (w 0xcbc20e87990102 0x4c01484d10996 0x13c4768768817b 0xcbc24a83d10c4a) (w 0xdc01484d10996 0x2f605e8013083a 0x1bc403784bd0f29 0xec03c80bd0012))) (q (q (w 0x1344265832f083a 0x1f2a03cc0130052 0x1e640258009116a 0xcbc00980790ac2) (w 0x12e01484d10996 0x59c3b4804f0101 0x189433389d50f52 0x107401d803707a2)) (q (w 0xa426884cb065e 0x1d431a40378026 0xbc420580ad020e 0x2b7c03383b3062e) (w 0x107401b82bb0de2 0x132c19784d50026 0x12c0b1802909a2 0xa601484c10f26)))) (q (q (q (w 0x82443089fd1379 0xde24c84a30c56 0xee3cd805b0ea5 0x932025c0290f39) (w 0xfa2027c79b131e 0x248419383e50022 0xc3c19882d700aa 0xa9416689390612)) (q (w 0xbe28c8517005e 0x92c24c84490875 0x24d449086331362 0xc3c15382ad046e) (w 0x14042a4852f0366 0x2345ac8575005e 0xb7c2d38027029a 0x18743cb83930a16))) (q (q (w 0x1e3402585730f32 0xfdc03f40278f36 0x167c3cc862b0726 0xbe22b808510c2) (w 0x9e02580270f1a 0x1e5c3ca88770a85 0x16e12186e080ab 0x232013c02700a9)) (q (w 0x64404f4075920e 0x160441486c90436 0x112422a80750b5a 0x124274870d088e) (w 0x14f203ac393094e 0x9d427980391252 0xd6426982fd088e 0x1dec1d3803b01da))))) (q (q (q (q (w 0xff43a9827300ea 0x12c08e80270a46 0x48c30e86430726 0xbc3cd403b8726) (w 0x1e343cc804b0076 0x17e41b18abc805f 0x2d443281d30022 0xe4c3ca8877032a)) (q (w 0x53a008c02f0096 0x145449c874103b2 0x65415581d31322 0x12c00887cd0412) (w 0x8ea008c78d005e 0x17ec1e4803904ba 0x614431859f020a 0x1d9c1c984590192))) (q (q (w 0x148c1fe80290f3a 0x1e343cc8011004e 0xbcc1b883ac8023 0x185c3148275039a) (w 0x197415184890c1e 0x11442c7861d104e 0x17543cd898f04e6 0x17fc18940278306)) (q (w 0x10c01b809d0b2e 0x14ec013862b08ae 0x9e2ea879700aa 0x1e6c027898f0289) (w 0xd44002402f8baa 0x15d424a871101da 0x10c057877b0f2a 0x115c0a0820910c2)))) (q (q (q (w 0x9c313802f0c86 0x442ea84e10306 0x65422e40058096 0xb5c2fc80b6804f) (w 0x1e32017cb490b62 0xde10a8005800a 0xa940c7825b0645 0x1a7c082879b0073)) (q (w 0x17243ca846307d6 0x1401b80270ece 0xe43d440278022 0xfac34f81050f46) (w 0xd1c2ef834f08c6 0x4400280270ed2 0x8f40ea823e800b 0x1be415c83628023))) (q (q (w 0x246c3988193137a 0x2d4c12f833f168e 0x116c31581c1045a 0x183c08a40278896) (w 0x9ea01bc3d7096e 0x6415c403984c6 0x1b740b981328033 0xee0ba80d30222)) (q (w 0xdb2021c5af04d1 0x1a540e3404f8d2a 0xa7400e40558842 0x130c07686b709f2) (w 0x1b4200ec18d0842 0xcba03ac25f04c6 0xbbc147407988da 0xb606c802c80ff)))))) (q (q (q (q (q (w 0xb2c10c80650241 0xe944f440818ada 0x2162b5832901fa 0x2360d281010375) (w 0x20a204ec275048d 0xa44461409f8676 0x154446540ad850a 0x18dc2438222815f)) (q (w 0xedc3f740b592aa 0x12ec57540b788ee 0xfd205ec4f909fe 0x234c197400f801e) (w 0x2fe173837f06de 0x1b2064cb2d1235 0x7442db406d89c6 0x16b4251866a81a7))) (q (q (w 0x85c5a6816e81b3 0x2d1c2bb801881cf 0x1bfc36a815305d2 0x126424f84570dea) (w 0x284427989d313a2 0x66315839308c2 0x3a604983d50525 0x3de16d882d0fe1)) (q (w 0x1b4a07ec44b0825 0x1cac35f80590afa 0xb5402340598d7a 0x1afc37980590642) (w 0x2ea407a824080b3 0x16c3a540d381a6 0x34e2d380d281eb 0x1aac3f3829f1229)))) (q (q (q (w 0x51c0a487e68203 0x10c49b8828820b 0x1b5c07288d10b5a 0x8b407040e58126) (w 0x18ac3f385ab096a 0xc1402188d081c3 0x2e141ef80e104ee 0x18ac12c88e31676)) (q (w 0x18c32786048087 0x1d411a82dd0e12 0x1f4072804304be 0x1554199862b04b2) (w 0x39c57486ac8087 0x18ac12c80b903ae 0x12e025879080c7 0x2cea03ec4b9065d))) (q (q (w 0x1e3a05cc2630b0a 0xa43c54005800a 0x65411840e18efe 0x16cc13c891481cb) (w 0x40e081879a81cf 0xc22089c5030331 0x2661c6845b0132 0x45631581a310ad)) (q (w 0xb3c0ff81fb1229 0xa4a08dc62b12c6 0x5b2013c565004e 0x1afc2038057020a) (w 0x1c74366836109ee 0x127c55380270bba 0x1594001846f1086 0x11bc01386d4820b))))) (q (q (q (q (w 0x20a2013c5650006 0x56c0528057011a 0xad2046c565035e 0x9c0468195168e) (w 0x9240be81af0e0a 0x9e16d85650006 0x9f402383ff02b1 0x1b5c37d82db0006)) (q (w 0x9942508142808f 0x264184830d09d2 0x1b0c023838d08b6 0x11e16d85650daa) (w 0x1b400a81a71195 0xa4c5a3845b08be 0xb6c2b280030126 0x23f455180ae802b))) (q (q (w 0x45402b815a80db 0x6bc01381130622 0x1594001824902fa 0x129c01e400385b6) (w 0x8b412e823c804f 0x1f4401487b6807b 0x23626c83f080af 0x1be40758321056d)) (q (w 0x19aa04cc6d50d56 0x2962d981a516d2 0x3ae2d380d301e9 0x1e3a01bc0370535) (w 0x22f200fc791003e 0x14845af8259060a 0x3d631585a70a8e 0x150c4c08929013d)))) (q (q (q (w 0x2d1c08086ab1692 0x18ac0ca811b0172 0x7dc2fe8258813f 0xc644c880168203) (w 0x24200bc55b032a 0x322048c11101e2 0x634027405b80b6 0x3c60d4879a8193)) (q (w 0x2fe0c68695017d 0x44620e83d10ba1 0x504087803f0fd1 0x1e3c44c879b093e) (w 0x33c03c403f841a 0x1e4a03cc42301da 0xdc457b410f8dca 0x25b41618b13062e))) (q (q (w 0x1941c4411385de 0x1fe03f83888237 0x942ba81e50a31 0x1aa412d8861026e) (w 0x234404980390e96 0x1e6c1398432804b 0x60c1f780c1004a 0x2942b6805d0066)) (q (w 0xbc4077840f092a 0xd4c0f840258846 0x3740b282a109de 0x38454b87628243) (w 0x1e5a070c02907fa 0x77c09080e1004a 0x17400484950b1a 0x18443038af70706)))))))) (q (q (q (q (q (q (w 0xdc426e844303d2 0xa402f856d063a 0x108c17880ef081e 0x58c0608670804b) (w 0x155c08f80110ece 0x1dec3c785290bfa 0x2945ab88bd1432 0x2c1fe81f516d6)) (q (w 0xbc4077840f092a 0x12c17f87990846 0x24012879707fa 0x219c3a540118f26) (w 0x1e6c3f3803904ea 0x17ac2f38af7142e 0xb4418b81390bd2 0xfbc06080d713c6))) (q (q (w 0x17c01980070306 0x3bc20784950b1a 0x44014842305e2 0x22bc152872e804b) (w 0x186a02ec4230073 0xd942ba879b131e 0x1d9c0ca89811086 0x181c02e80c10f2a)) (q (w 0x77c01987931442 0x103c24a80a50022 0xce21182f101de 0x7a427781e103e1) (w 0xa840b183830bce 0x29a410f83170272 0xcc4f182d101ba 0x2c3c980a5004a)))) (q (q (q (w 0x163424a805f000e 0x108c17880ef081e 0x12c2ea80110052 0xc6a005c79707fa) (w 0x44005856f0e7e 0x2e211805f05e2 0x5043cd8ab30865 0x474004877b0f1e)) (q (w 0x1d9c25385568023 0x24008877b0f1e 0xc5c03288408023 0x181c17583a514ae) (w 0x1ac404b88af090e 0x38a012c42307a2 0x11d4244805113be 0x14dc4198a17037a))) (q (q (w 0x943c781410f36 0x1dec02485d50846 0x1ac445740258aea 0xd3c3cd878f0c3e) (w 0xcec01287671086 0x150c4c080a5054a 0x1dec3ca84a7032a 0x213a008c4230022)) (q (w 0x32c0628a951256 0x9c07a855701d6 0x2dac0fa80410b4e 0x9625388bd0c62) (w 0x1ac4004861f0071 0x3d43cd80250f1e 0x443cc877b0092 0x1e5c1fe804b0846))))) (q (q (q (q (w 0xb42005c7930016 0x16341be81390a56 0x3bc0e282bf03d2 0xbbc3138423000e) (w 0xc6c2448b64800f 0x15e2008c56b010a 0xa944e286a706b2 0xc4223848904f2)) (q (w 0x1c4282809b033e 0x1e543a9819500e6 0x443cc8045147a 0x1d9c559818301aa) (w 0x1240a085570f36 0x1dec3c9878f094e 0x3408982ef0c4e 0x2c003811b14ee))) (q (q (w 0xff402580290846 0x209416087668017 0x2c0c680550d2a 0x1dec07a87968023) (w 0x1e6c31580110f32 0xff4025800b0352 0x1e5443487d2804b 0x18ac0088045065a)) (q (w 0x954014842301e2 0x12c005802504a6 0x46029800b87fa 0x1f043c18169147d) (w 0xef4162875d00ae 0x46c341831b0706 0x29dc1778007001a 0x108c01483fd0022)))) (q (q (q (w 0x15843cc855b0a7e 0x1d0c03f40078016 0xeec25f8135073a 0x108c0c6810b0d2a) (w 0x14fc2b08799000e 0xcba003c0290016 0x1c06788591066 0x57414b82868017)) (q (w 0x1474079800d022e 0xcbc3038611099a 0xa4040856d00f2 0x33c0bc80ed0846) (w 0x298c1974011800e 0x1d9c1a7878f0e4a 0x1c06784230016 0x2c04f879a8017))) (q (q (w 0x1e543cb8543054a 0x442ea8007027a 0x1ec084400b8f26 0x18540ef819d08ce) (w 0x166c15e86630156 0x10dc42c8489065e 0x5e4076842304e6 0x9630e8007019e)) (q (w 0xdd435d861f0119 0x33c21182ff07a2 0xc4c04c4027800e 0xfac2fd85ff0002) (w 0x224c13080d3007a 0x943b382150b92 0x1c09e83fd0a16 0x1e3c17f87990b4e)))))) (q (q (q (q (q (w 0xc2c02d4001804e 0x73c159834f11fe 0x43ca85430a06 0x169c3cd80270f1e) (w 0x24400640018f32 0x125421b80f30176 0x44218b570ece 0x2c3cc87970f26)) (q (w 0x1c0bc80ed0846 0x7b2000c3fd0096 0xf9c3b38447169e 0x3043c9878f10c6) (w 0xf142bd8107067a 0x269c03c81df0c1a 0x189c53b82ef1026 0x5e407684230002))) (q (q (w 0x130c01b4001800e 0x3c4231801e8017 0x41ca800b0ece 0x5e4076842307fa) (w 0x443e54001800e 0x20c2005c5610f32 0x29dc17780790af6 0x108c29f800b0c4e)) (q (w 0x612000c001000e 0x111c0b583f50182 0x299430f87670962 0x1e014879d07a2) (w 0x1a002c0010009 0x1240528005083a 0x1e6c3c9802f094e 0x1e34014879d01e2)))) (q (q (q (w 0x1e3bd87970002 0x394354827d04fd 0x12407a86430622 0x2a64468879701ce) (w 0x18ac3bd84a7066e 0x1e34014879d000e 0x15c42d1400b8002 0x210401680b300e6)) (q (w 0x26b40058051020e 0x60c06b85a50ea6 0x129c3b388d11532 0x190c000878d1086) (w 0x1e7400380f50f32 0x2e3cb877b0052 0x1e6400580c90f25 0xa43ce800701ea))) (q (q (w 0x1d9a005c7970ef6 0x14231879300aa 0x107400540118f1e 0x1c07a87990022) (w 0x1e5c014879d0ef6 0x201430789cc800f 0x1a4412384110522 0xee407f82248017)) (q (w 0xcbc3a983f50902 0x125426980870d76 0x1e3434886ef0016 0xf440bc80ed0002) (w 0x2e53287670c3e 0x1ac408380a7115d 0x84c10e8753011e 0x2c3cc85a7029a))))) (q (q (q (q (w 0x1e4c0028a650c3e 0xa43ce80f10f36 0x3b43cb80010f1a 0x1ae2005c00702f2) (w 0x22bc19782a5085e 0x144303847314b2 0x1d9c06b81070cae 0x1e34014879d1086)) (q (w 0x1c0bc80ed0002 0x1e6200fc3d10016 0x91c34a82750a42 0x1e4c1ca84c308f2) (w 0xa43ce8001003e 0x1c0bc80ed0f2e 0x274290401f8016 0x443c987990986))) (q (q (w 0x4005801f000a 0x3b43cb80290f3a 0x1e4a003c00702f2 0x1c210841d000a) (w 0x4440118106800f 0xbdc358862714ae 0x1a2005c41d07a2 0x36c243800d0076)) (q (w 0x7e17a86b8801b 0xcba00ec2030039 0x3b4313846d003e 0x111c258877a8047) (w 0x1ac452c83f50046 0x299430f82f70ece 0x1e4c002841d07a2 0x1e7400380f10f36)))) (q (q (w 0x96c11540238052 0x2cc09d84bd0f32 0x210401680610f2a 0x1d4c49980d70016) (w 0x2a6420e876704ea 0x1442181eb094e 0xa43ce800709c2 0x1dec01180010f1a)) (q (w 0x8c02780108017 0x1f40514011831a 0x1e54358802d09ce 0xf4403582f70916) (w 0x1e642108023000e 0x258022 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761481),(1,4686036006255211503689),(2,118211727917153),(3,15436800104),(4,15369674953),(5,118208104038497),(6,36225844413038070092136253654744244358),(7,73752592536779443186270356),(8,132506252402792),(9,2089172),(10,309516143350985857165450240023),(11,4612140929824145866812),(12,172884213875440686321905959408123349663776),(13,1157548813655277726),(14,8523409190181296922781),(15,1040450275608486047),(16,4169432591650964299855),(17,14429421672),(18,123709488275560),(20,2089175),(21,900806795416445015),(26,3837314625584044212231),(31,963886877013450839),(33,314474553079782138086490185759),(35,20771459319060794318548373370913013804),(38,64382863906313925882445969),(44,3222629204272082800884379453593181970808569929),(49,2576175538829575207649983435587614),(53,7969952775290217103461),(54,633902376145346312359803166758),(55,16912711741),(58,217711691407406),(65,27204041017111690512547879),(73,8389091348),(74,309521886228275905465592414279),(79,4686036006255077367838),(80,1148538315798208669),(84,4612194982366663966756),(86,77077138428100542385520785),(87,463922444504735782),(88,77380661380305078804144288),(90,631422265675335461708145860756),(91,1148541614333468817),(92,69827377799213),(94,77380661308244735986761873),(95,1085491219751674015),(102,3099179116718851145732),(104,572025879132479526),(108,572024230469443663),(111,119989724978938122053689375),(114,37783064402059563125309448),(116,972894630654746683),(123,633902376145346312359803166742),(126,4612194978517702336585),(128,8389533741),(129,1753212),(130,314474553042879639991171489836),(134,66497893664223128965972104),(135,1008875041846452253),(138,4686035998007800414253),(140,68725986533396),(146,8032143711632740490763832771264516),(147,68726725287965),(148,8302025743848468373649),(151,1638505),(157,972894625889919077),(159,468422195505561607),(165,436899746759041055),(175,77077212143019243320066193),(187,77076548127786034296701073),(203,563012082808430639),(228,563012082607030308),(247,9408924948467973193888),(251,8389017645),(261,8449581680390233628820),(264,9003042494414315921425),(299,1035945575461928982),(309,12685000861),(320,12818825246),(325,9445881516150522290382),(329,8389361723),(332,14363033696),(368,7969952775289881559141),(379,1040450275608510599),(380,9408924972111030304968),(411,563017030140936269),(426,68726725288027),(427,572025878663061566),(430,69827377635407),(436,1153054010859307221),(437,9445881507353623920847),(442,14295007304),(447,77379554476576516424859807),(456,14363033704),(460,66801010639403517983391877),(461,8191151593282797183118),(514,1031445275444158597),(544,9371909846632638414880),(561,8389304349),(566,9076784491345179041942),(567,572025878663061551),(574,66801010639403517983424648),(606,7969952775289613099068),(612,77380661308242536426627217),(670,27203708975696370756452368),(741,1085481869137510536),(790,69827377741871),(816,563005485268566045),(830,1153061708313116862),(846,218254266122244),(869,30226466282644251840389124),(872,217707194990636),(873,216060075294796),(874,222105241501740),(899,217709342736460),(905,3318097),(928,57181383196732),(1007,463922444504809545),(1008,436896998114320454),(1011,69827377741886),(1024,10671546500),(1035,4058752127208505663561),(1039,14563311688),(1044,3320765255823988736044),(1057,69827377766429),(1089,68725651431484),(1128,69827377872990),(1132,68727060865084),(1165,6778486834),(1238,11879186448),(1278,68727664771117),(1282,508960090515800137),(1288,508960090515644448),(1356,436900845800644625),(1362,4686036006804967399511),(1380,4058752127208774099017),(1382,40545916528959928319303275651009159238),(1384,1085491219550249117),(1397,123709689569425),(1412,572004986935435337),(1436,68727060881509),(1443,8389091364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2505768 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1e6401280430f1d 0x1dec00587930022 0xa43ce80070a46 0x2e01180010f1a) (w 0xbdc06b800d020d 0xf443b3846d003e 0x40028843083a 0xa43ce80070c4e)) (q (w 0x2c0bc80ed0046 0x742318766800b 0x1084012801f0f1e 0x8c00580050f26) (w 0x6000812f000e 0x40a002c427017d 0x4fc06640078002 0x904301822f055e))) (q (q (w 0x2e0ca891b0e82 0x82a006c0b10515 0x1a74092401181ae 0x27f42258082803b) (w 0xc082811501a2 0xe7a00fc46f0c56 0x1104389835d02d2 0x192c09e86d50296)) (q (w 0x2e4170809f168e 0xdd440f8195002e 0xd5c24f8337003e 0x1e441ed879308de) (w 0x1c31586670002 0x7dc3018b08803f 0x37c39c86d10b6a 0x9dc468862d0006)))) (q (q (q (w 0x1bc25e40038fce 0xc3c6837515a2 0xda400284950ef6 0x190c00f84270d2a) (w 0x1e640008791000e 0x180c0fb80468007 0x1f7c05781ff002a 0x1e44003881704ae)) (q (w 0xbe43cb83750f26 0x24001879d0002 0x7da002c7990f2a 0x16940238ac90c02) (w 0x3dc33e81a5002a 0x1254250828100da 0x2417c8797000a 0x1e44003879506ea))) (q (q (w 0x1e64001879d0d16 0x172a002c0010f26 0x26b403381ef00ee 0x13b41c181690ea6) (w 0x2d43bd84a109d2 0x1bc325818301ae 0x207c00b82e104b6 0x1c32183db0f1a)) (q (w 0xc3ce87990f22 0x5600280010f26 0x7bc056807708f9 0x2c06b825b0546) (w 0x1a2c3c883db0ece 0x543cc80030f3a 0x1443a9818b135a 0x140ca8b4701ca))))) (q (q (q (q (w 0x2a6408780070002 0x1e4c3c880070942 0x2d200bc0150002 0x5e412d806f01ae) (w 0x7c330800a803f 0x1400a80170ef6 0x1c32183db0f26 0x1e743cc80010f22)) (q (w 0x109c00640058006 0x1e743458005031a 0x1c1a001c7990006 0x2b3416d82d501be) (w 0x3f4502844708b6 0x1e541ba86210726 0x35c3c984a10006 0x1e44003810f0ece))) (q (q (w 0x37c03a40058002 0x2ce446c8197103e 0xf6c25080050276 0x1e4c0018791000e) (w 0x14f400c40058002 0x127c55280d9066e 0x404315884308de 0x84369400b81fa)) (q (w 0x117c0b686bf00b2 0xe4c5028a1108b6 0xe64202400d81fa 0x22c400839b00c2) (w 0x284008832f02ee 0x7436580348023 0x30c06388830afa 0x1bc08c845f024e)))) (q (q (q (w 0x127407e86430ece 0x1884108800b001a 0xc00283750f2a 0x1e443c983db000e) (w 0x3ec0bb40158002 0x5e06b8179009a 0x4b409580f90219 0x9ac044815f02c2)) (q (w 0x125400a8011002e 0x2c3ce8281001a 0xdd431082110ea6 0x1e4400383db0f2a) (w 0x5e400087930006 0x20a2002c0050ef6 0x192404a85ff0fc2 0x207c1aa85110552))) (q (q (w 0x65c05481c9168e 0x65409d88d90aee 0x1e441ed8793000a 0x400380030202) (w 0xcbc575836a800b 0x1e7405e80b708d6 0x43c8802b0036 0x3a005c427031a)) (q (w 0x30422382c70252 0x109c049829301d2 0xdfc575400d8c42 0x18c3ce868d0992) (w 0x1d4c005813d001a 0xdd400486210422 0x634213806b0f2a 0x1c3c88003000a)))))) (q (w 0x41c8800107b6 0x156c2b283748007 0x43c840038006 0x4001803e800b) (w 0xc009879d000a 0x180010532 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h44 h58 h59 h64 h76 h92 h96 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u90 := (R u96 (R u92 (R u76 Z1432 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u26 := (R (R (R Z4034 u27 27) u90 90) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u60 := (R (R (R Z4062 u27 27) u91 91) u124 124)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2505768 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1144 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2927 57)⟩,⟨Z308,(R (R Z1578 u27 27) u32 32),Z2371,Z3263⟩,⟨(R u92 (R u76 Z607 76) 92),Z1819,Z2488,Z3651⟩,⟨(R u76 Z814 76),(R u101 Z2000 101),Z2769,Z3972⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1216 96),(R u76 Z2256 76),(R u121 Z2980 121)⟩,⟨Z371,(R u96 (R u92 Z1651 92) 96),Z2389,Z3323⟩,⟨Z683,(R u37 Z1873 37),Z2593,Z3757⟩,⟨Z936,Z2035,(R Z2803 u117 117),Z4105⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),(R u101 Z2313 101),(R u121 Z3144 121)⟩,⟨Z459,Z1752,Z2414,Z3471⟩,⟨Z727,(R u37 Z1914 37),Z2648,Z3854⟩,⟨(R u21 Z1046 21),Z2060,Z2840,Z4133⟩⟩,⟨⟨(R u76 Z178 76),(R u26 Z1517 26),Z2346,Z3208⟩,⟨Z525,Z1782,Z2435,Z3602⟩,⟨Z775,(R u37 Z1969 37),(R u60 (R u20 Z2665 20) 60),Z3916⟩,⟨(R u85 Z1106 85),Z2126,(R (R Z2884 u64 64) u184 184),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1166 85),(R (R Z2196 u59 59) u171 171),(R u121 Z2931 121)⟩,⟨Z334,(R u96 Z1588 96),Z2375,Z3298⟩,⟨Z618,(R (R Z1839 u44 44) u164 164),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3666⟩,⟨(R u96 Z819 96),Z2019,(R Z2776 u53 53),Z3979⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1223 96),(R u76 Z2264 76),Z3105⟩,⟨(R Z379 u136 136),Z1724,Z2394,Z3351⟩,⟨(R Z692 u142 142),(R u101 Z1889 101),Z2610,Z3773⟩,⟨(R (R Z962 u17 17) u27 27),Z2045,Z2812,Z4112⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1458 21),Z2330,Z3168⟩,⟨(R u26 Z478 26),Z1756,Z2418,Z3501⟩,⟨Z731,(R u101 Z1935 101),Z2653,Z3870⟩,⟨(R u85 Z1062 85),(R u57 Z2070 57),Z2850,Z4140⟩⟩,⟨⟨(R Z190 u84 84),(R Z1524 u32 32),Z2354,Z3225⟩,⟨(R u76 Z542 76),(R Z1791 u33 33),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3609⟩,⟨Z786,(R u37 Z1973 37),Z2676,Z3949⟩,⟨(R u85 Z1110 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2902,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1171 85),Z2219,(R u121 Z2936 121)⟩,⟨(R Z349 u69 69),(R u96 (R u92 Z1633 92) 96),Z2379,(R u96 Z3305 96)⟩,⟨Z645,Z1847,(R (R Z2563 u58 58) u178 178),Z3690⟩,⟨(R u26 (R u20 Z894 20) 26),Z2025,Z2791,(R (R Z4055 u27 27) u91 91)⟩⟩,⟨⟨Z87,(R (R (R Z1282 u81 81) u90 90) u91 91),(R u37 Z2284 37),(R u57 Z3117 57)⟩,⟨Z404,Z1729,Z2400,Z3412⟩,⟨Z718,Z1905,(R (R Z2618 u59 59) u179 179),Z3816⟩,⟨(R u20 Z992 20),Z2049,Z2823,Z4120⟩⟩,⟨⟨Z141,(R Z1470 u157 157),Z2336,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z489 76),(R Z1763 u97 97),Z2425,Z3521⟩,⟨Z741,(R u101 Z1939 101),(R u20 Z2657 20),Z3897⟩,⟨(R u21 Z1078 21),(R u121 Z2093 121),(R Z2856 u117 117),Z4147⟩⟩,⟨⟨Z284,(R u96 Z1541 96),Z2361,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z551,Z1800,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3632⟩,⟨(R u76 Z804 76),(R u101 Z1986 101),(R (R Z2697 u84 84) u124 124),Z3953⟩,⟨Z1129,Z2164,Z2908,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u20 Z1194 20),Z2250,(R u121 Z2942 121)⟩,⟨Z359,(R u96 Z1642 96),Z2385,Z3318⟩,⟨(R Z669 u69 69),Z1867,Z2589,Z3746⟩,⟨(R u26 Z901 26),Z2031,Z2795,(R (R Z4061 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z92 1),(R u26 Z1305 26),(R u37 Z2296 37),(R u121 Z3132 121)⟩,⟨(R u1 Z420 1),(R Z1737 u33 33),Z2409,Z3445⟩,⟨Z722,(R u37 Z1910 37),Z2644,Z3821⟩,⟨(R (R (R u20 Z1013 20) u28 28) u148 148),Z2053,(R Z2832 u53 53),Z4126⟩⟩,⟨⟨(R Z163 u12 12),(R u85 Z1493 85),Z2342,Z3204⟩,⟨(R u76 Z500 76),Z1772,Z2429,Z3545⟩,⟨Z771,Z1958,(R u60 Z2661 60),Z3908⟩,⟨(R u21 Z1085 21),(R u121 Z2106 121),Z2875,Z4163⟩⟩,⟨⟨Z288,Z1573,Z2367,Z3259⟩,⟨(R u76 Z600 76),(R Z1813 u97 97),Z2484,Z3639⟩,⟨(R u96 (R u76 Z809 76) 96),(R u101 Z1996 101),Z2765,Z3960⟩,⟨(R u21 Z1133 21),Z2168,(R u57 Z2923 57),(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1154 u151 151),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z2928 57)⟩,⟨(R Z323 u5 5),(R u96 Z1582 96),Z2372,Z3292⟩,⟨(R u92 (R u76 Z610 76) 92),Z1822,(R u57 Z2490 57),Z3661⟩,⟨(R u96 (R u76 Z815 76) 96),Z2011,Z2770,Z3973⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1217 96),(R u76 Z2258 76),(R u121 Z3036 121)⟩,⟨(R Z375 u136 136),(R u96 Z1656 96),Z2390,Z3325⟩,⟨Z684,(R u37 Z1875 37),Z2594,Z3765⟩,⟨(R u20 Z942 20),Z2042,(R Z2804 u117 117),Z4106⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1449 21),(R u101 Z2317 101),Z3158⟩,⟨(R u26 Z465 26),Z1753,Z2415,Z3473⟩,⟨Z728,(R u101 Z1932 101),(R u60 Z2649 60),Z3865⟩,⟨(R u21 Z1050 21),Z2061,Z2841,Z4134⟩⟩,⟨⟨Z180,(R u26 Z1518 26),Z2348,Z3209⟩,⟨Z530,Z1785,Z2437,Z3604⟩,⟨Z777,(R u37 Z1970 37),(R u20 Z2666 20),Z3917⟩,⟨(R u85 Z1107 85),Z2135,(R (R Z2885 u64 64) u184 184),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1168 85),Z2214,(R u121 Z2932 121)⟩,⟨Z335,(R u96 Z1589 96),Z2376,(R u96 Z3299 96)⟩,⟨Z634,(R (R Z1842 u44 44) u164 164),Z2541,Z3668⟩,⟨(R u96 (R u76 Z820 76) 96),Z2020,(R Z2777 u53 53),Z3980⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1228 96),(R u76 Z2267 76),(R u57 Z3106 57)⟩,⟨Z400,Z1726,Z2395,Z3352⟩,⟨Z705,(R u101 Z1891 101),Z2613,Z3774⟩,⟨(R (R (R Z983 u81 81) u84 84) u91 91),Z2046,Z2813,Z4113⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1461 21),Z2332,Z3178⟩,⟨(R u26 Z479 26),Z1758,Z2420,Z3506⟩,⟨Z734,(R u101 Z1936 101),(R u20 Z2654 20),Z3871⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2074 57),Z2852,Z4141⟩⟩,⟨⟨Z247,(R u96 Z1529 96),Z2356,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z543 76),Z1796,(R (R Z2457 u44 44) u176 176),Z3610⟩,⟨Z792,(R u37 Z1974 37),Z2679,Z3950⟩,⟨(R u85 Z1111 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2904,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1182,Z2220,(R u121 Z2937 121)⟩,⟨(R Z352 u69 69),(R u96 (R u92 Z1637 92) 96),Z2381,(R u96 Z3306 96)⟩,⟨Z647,Z1850,(R (R Z2565 u58 58) u178 178),Z3694⟩,⟨(R u26 (R u20 Z897 20) 26),Z2028,Z2792,(R (R Z4056 u27 27) u91 91)⟩⟩,⟨⟨Z88,(R u26 Z1293 26),(R u37 Z2285 37),(R u57 Z3118 57)⟩,⟨Z405,Z1732,Z2401,Z3424⟩,⟨Z719,(R u37 Z1906 37),(R (R Z2619 u59 59) u179 179),Z3817⟩,⟨(R u20 Z995 20),Z2050,Z2824,Z4122⟩⟩,⟨⟨(R u20 Z151 20),(R u85 Z1475 85),Z2339,(R (R Z3183 u58 58) u190 190)⟩,⟨Z492,Z1765,Z2426,Z3522⟩,⟨(R Z745 u143 143),(R u101 Z1940 101),(R u60 Z2658 60),(R (R Z3902 u27 27) u91 91)⟩,⟨(R u21 Z1080 21),(R u121 Z2096 121),(R Z2858 u117 117),Z4150⟩⟩,⟨⟨Z285,(R u96 Z1542 96),Z2362,Z3247⟩,⟨Z556,Z1801,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3633⟩,⟨Z805,(R u101 Z1987 101),(R (R Z2698 u84 84) u124 124),Z3954⟩,⟨(R u21 Z1130 21),Z2165,Z2909,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u20 Z1195 20),Z2251,(R u121 Z2945 121)⟩,⟨Z360,(R u96 (R u92 Z1643 92) 96),Z2386,Z3319⟩,⟨(R Z670 u69 69),Z1868,Z2590,Z3749⟩,⟨Z928,Z2032,Z2796,(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z101 1),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R Z2299 u173 173),(R u121 Z3137 121)⟩,⟨(R u65 Z437 65),Z1749,Z2411,Z3449⟩,⟨Z723,(R u37 Z1911 37),Z2645,Z3823⟩,⟨(R (R (R u20 Z1014 20) u28 28) u148 148),Z2054,Z2837,Z4129⟩⟩,⟨⟨(R u76 Z172 76),Z1500,Z2343,Z3205⟩,⟨Z503,Z1773,Z2430,Z3547⟩,⟨Z772,(R u37 Z1959 37),(R u60 (R u20 Z2662 20) 60),Z3909⟩,⟨(R Z1102 u150 150),Z2117,(R (R Z2880 u64 64) u184 184),Z4164⟩⟩,⟨⟨Z293,(R (R Z1574 u27 27) u32 32),Z2368,Z3260⟩,⟨(R u92 (R u76 Z601 76) 92),(R Z1814 u97 97),Z2485,Z3641⟩,⟨(R u76 Z810 76),(R u101 Z1997 101),Z2766,(R (R Z3965 u27 27) u91 91)⟩,⟨(R u21 Z1140 21),Z2169,(R u57 Z2924 57),(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1157 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z331,(R u96 Z1583 96),Z2373,Z3293⟩,⟨(R u92 (R u76 Z611 76) 92),Z1825,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3663⟩,⟨(R u76 Z816 76),Z2016,Z2771,Z3974⟩⟩,⟨⟨(R u65 Z66 65),Z1218,Z2260,(R u121 Z3037 121)⟩,⟨(R Z376 u136 136),Z1712,Z2391,Z3327⟩,⟨Z687,(R u37 Z1879 37),Z2606,Z3767⟩,⟨(R u20 Z943 20),Z2043,Z2806,Z4107⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1455 21),Z2325,Z3166⟩,⟨(R u26 Z469 26),Z1754,Z2416,Z3475⟩,⟨Z729,(R u101 Z1933 101),Z2650,Z3866⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2064,Z2842,Z4137⟩⟩,⟨⟨(R u76 Z182 76),(R u26 Z1519 26),Z2351,Z3210⟩,⟨(R (R Z533 u12 12) u27 27),(R Z1787 u33 33),Z2444,Z3606⟩,⟨Z779,(R u37 Z1971 37),(R u60 (R u20 Z2667 20) 60),Z3940⟩,⟨(R u85 Z1108 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2889,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1169 85),Z2217,(R u121 Z2933 121)⟩,⟨Z336,Z1595,Z2377,(R u96 Z3300 96)⟩,⟨(R Z640 u5 5),(R (R Z1843 u44 44) u164 164),Z2553,Z3670⟩,⟨(R u96 (R u76 Z822 76) 96),Z2022,(R Z2778 u53 53),(R (R Z4053 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z70 65),(R u57 (R u26 Z1242 26) 57),Z2276,(R u57 Z3111 57)⟩,⟨Z401,Z1727,Z2398,Z3375⟩,⟨Z707,(R u101 Z1895 101),(R (R Z2615 u59 59) u179 179),Z3810⟩,⟨(R (R (R Z986 u81 81) u84 84) u91 91),Z2047,Z2814,Z4116⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1462 21),Z2333,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z481 u12 12),(R Z1760 u97 97),Z2421,Z3517⟩,⟨Z735,(R u101 Z1937 101),(R u60 Z2655 60),Z3872⟩,⟨Z1076,(R u57 Z2076 57),(R Z2853 u117 117),Z4144⟩⟩,⟨⟨Z264,(R u96 Z1530 96),Z2358,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z545 76),Z1798,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3612⟩,⟨(R (R Z798 u12 12) u32 32),(R Z1983 u167 167),Z2685,Z3951⟩,⟨(R u85 Z1112 85),Z2150,Z2906,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u20 Z1188 20),Z2221,(R u121 Z2939 121)⟩,⟨Z353,(R u96 (R u92 Z1638 92) 96),Z2382,(R u96 Z3310 96)⟩,⟨Z648,Z1865,(R (R Z2567 u58 58) u178 178),Z3696⟩,⟨(R u26 (R u20 Z898 20) 26),Z2029,Z2793,(R (R Z4057 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z90 1),(R u26 Z1294 26),(R u37 Z2287 37),(R u57 Z3124 57)⟩,⟨(R u1 Z408 1),(R Z1734 u33 33),Z2402,Z3427⟩,⟨Z720,(R u37 Z1907 37),Z2641,Z3818⟩,⟨(R u20 Z1001 20),Z2051,(R Z2829 u53 53),Z4124⟩⟩,⟨⟨(R u20 Z157 20),(R u85 Z1487 85),Z2340,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z496 76),Z1770,Z2427,Z3524⟩,⟨(R Z748 u143 143),(R u101 Z1941 101),Z2659,Z3906⟩,⟨(R u21 Z1081 21),(R u121 Z2100 121),Z2859,Z4152⟩⟩,⟨⟨Z286,Z1553,Z2365,Z3257⟩,⟨(R Z564 u91 91),Z1808,Z2482,Z3635⟩,⟨(R u96 Z806 96),(R u101 Z1988 101),Z2753,Z3957⟩,⟨(R u21 Z1131 21),Z2166,Z2910,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u20 Z1201 20),(R u76 Z2253 76),(R u121 Z2977 121)⟩,⟨Z364,(R u96 (R u92 Z1645 92) 96),Z2387,Z3321⟩,⟨Z671,Z1869,Z2591,Z3752⟩,⟨(R (R (R Z930 u81 81) u84 84) u90 90),Z2033,Z2797,(R (R Z4064 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R u101 Z2304 101),(R u121 Z3138 121)⟩,⟨(R u65 Z440 65),Z1750,Z2412,Z3469⟩,⟨Z724,(R u37 Z1912 37),Z2646,Z3824⟩,⟨(R (R (R u20 Z1015 20) u28 28) u148 148),Z2056,Z2838,Z4131⟩⟩,⟨⟨Z174,(R u26 Z1506 26),Z2344,Z3206⟩,⟨(R Z510 u90 90),Z1774,Z2432,Z3598⟩,⟨Z773,(R u37 Z1960 37),(R u20 Z2663 20),Z3910⟩,⟨(R u85 Z1103 85),Z2122,(R (R Z2881 u64 64) u184 184),Z4167⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1575 u27 27) u32 32),Z2369,Z3261⟩,⟨(R u92 (R u76 Z603 76) 92),(R Z1817 u97 97),Z2486,Z3644⟩,⟨(R u96 Z811 96),(R u101 Z1998 101),Z2767,Z3969⟩,⟨(R u21 Z1141 21),Z2170,(R u57 Z2925 57),(R u21 Z1141 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1158 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2930 121)⟩,⟨Z332,(R u96 Z1587 96),Z2374,(R u96 Z3294 96)⟩,⟨(R u76 Z613 76),Z1831,(R u121 Z2516 121),Z3665⟩,⟨(R u96 Z817 96),Z2017,(R Z2774 u53 53),Z3977⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1222 96),(R u76 Z2262 76),(R u121 Z3039 121)⟩,⟨(R Z377 u136 136),Z1723,Z2392,Z3328⟩,⟨Z690,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2607,Z3769⟩,⟨(R u20 Z946 20),Z2044,Z2811,Z4110⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1456 21),Z2329,Z3167⟩,⟨(R u26 Z476 26),Z1755,Z2417,Z3500⟩,⟨Z730,(R u101 Z1934 101),(R u60 Z2652 60),Z3868⟩,⟨(R u85 Z1060 85),(R u57 Z2067 57),Z2849,Z4139⟩⟩,⟨⟨(R u76 Z185 76),Z1520,Z2353,Z3211⟩,⟨(R u76 Z539 76),(R Z1788 u33 33),Z2450,Z3608⟩,⟨Z781,(R u37 Z1972 37),Z2674,(R (R Z3945 u27 27) u91 91)⟩,⟨(R u85 Z1109 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2897,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1170 85),Z2218,(R u121 Z2935 121)⟩,⟨Z344,Z1599,Z2378,Z3304⟩,⟨(R Z643 u5 5),(R (R Z1844 u44 44) u164 164),(R (R Z2562 u58 58) u178 178),Z3689⟩,⟨Z883,Z2023,Z2790,(R (R Z4054 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 (R u26 Z1245 26) 57),(R u37 Z2278 37),(R u57 Z3112 57)⟩,⟨Z403,Z1728,Z2399,Z3385⟩,⟨Z715,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2616 u59 59) u179 179),Z3813⟩,⟨(R u20 Z990 20),Z2048,Z2815,Z4117⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1467 21),Z2335,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z486 76),(R Z1761 u97 97),Z2424,Z3519⟩,⟨Z736,(R u101 Z1938 101),(R u60 (R u20 Z2656 20) 60),Z3896⟩,⟨(R u21 Z1077 21),(R u57 Z2080 57),(R Z2855 u117 117),Z4146⟩⟩,⟨⟨(R Z272 u5 5),(R u96 Z1540 96),Z2359,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z547 76),Z1799,(R (R Z2459 u64 64) u176 176),Z3613⟩,⟨(R (R Z803 u12 12) u32 32),(R u101 Z1985 101),(R (R Z2695 u84 84) u124 124),Z3952⟩,⟨Z1128,Z2161,Z2907,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u20 Z1189 20),Z2222,(R u121 Z2940 121)⟩,⟨Z354,(R u96 (R u92 Z1639 92) 96),Z2383,Z3317⟩,⟨Z657,Z1866,Z2588,Z3742⟩,⟨(R u20 Z899 20),Z2030,Z2794,(R (R Z4058 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z91 1),(R u26 Z1296 26),(R u37 Z2290 37),(R Z3129 u53 53)⟩,⟨(R u1 Z414 1),(R Z1735 u33 33),Z2406,Z3430⟩,⟨Z721,(R u37 Z1908 37),Z2642,Z3820⟩,⟨(R (R (R u20 Z1011 20) u28 28) u148 148),Z2052,(R Z2830 u53 53),Z4125⟩⟩,⟨⟨(R u20 Z160 20),(R u85 Z1490 85),Z2341,Z3198⟩,⟨(R u76 Z498 76),Z1771,Z2428,Z3525⟩,⟨Z754,Z1957,(R u20 Z2660 20),Z3907⟩,⟨(R u21 Z1083 21),(R u121 Z2102 121),Z2862,Z4153⟩⟩,⟨⟨Z287,Z1569,Z2366,Z3258⟩,⟨(R u92 (R u76 Z594 76) 92),Z1811,Z2483,Z3637⟩,⟨(R u76 Z808 76),(R u101 Z1995 101),Z2764,Z3959⟩,⟨(R u21 Z1132 21),Z2167,Z2911,(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1206 u32 32),Z2254,(R u121 Z2978 121)⟩,⟨Z370,(R u96 (R u92 Z1650 92) 96),Z2388,Z3322⟩,⟨Z674,Z1870,Z2592,Z3756⟩,⟨(R (R (R Z931 u81 81) u84 84) u90 90),Z2034,(R Z2802 u117 117),Z4103⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u101 Z2311 101),(R u121 Z3143 121)⟩,⟨(R u65 Z443 65),Z1751,Z2413,Z3470⟩,⟨Z725,(R u37 Z1913 37),Z2647,Z3825⟩,⟨(R u21 Z1044 21),Z2058,Z2839,Z4132⟩⟩,⟨⟨(R u76 Z176 76),(R u26 Z1507 26),Z2345,Z3207⟩,⟨Z512,Z1775,Z2434,Z3601⟩,⟨Z774,(R u37 Z1961 37),(R u60 Z2664 60),Z3914⟩,⟨(R u85 Z1105 85),Z2124,(R Z2882 u184 184),(R u85 Z1105 85)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1576 u27 27) u32 32),Z2370,Z3262⟩,⟨(R u92 (R u76 Z605 76) 92),Z1818,Z2487,Z3645⟩,⟨Z812,(R u101 Z1999 101),Z2768,Z3971⟩,⟨(R u21 Z1142 21),Z2185,(R u57 Z2926 57),(R u21 Z1142 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
