import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2613472 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1638472) (lf 57349) (lf 57349)) (lf 16040468655) (lf 14027448519) (lf 8121131061)) (node (lf 87420906365063) (lf 9002839869819446395028) (lf 9224371956933029675162) (lf 141304358756543)) (node (lf 121508719730843) (lf 139100906021021) (lf 1099008067021586628) (lf 3457327)) (node (lf 56628540203047) (lf 9445602264933595545760) (lf 15906480301) (lf 3449251))) (node (node (node (lf 11074117765) (lf 136353804124246) (lf 11074117765) (lf 11074117765)) (lf 35737416572945) (lf 123709085573321) (lf 7986798647)) (node (lf 12013723795) (lf 855785096552530086) (lf 123709890863261) (lf 141304358772929)) (node (lf 122608365592719) (lf 35738356244535) (lf 1071984270166999206) (lf 3408193)) (node (lf 26940786663461) (lf 12027736550504854511622) (lf 140203907735727) (lf 3539327))) (node (node (lf 13356032135) (lf 132503030833297) (lf 1522266157846519826) (lf 16980598971)) (node (lf 5838725143) (lf 1116998273120780468) (lf 123710025195735) (lf 3293443)) (node (lf 4362346513) (lf 106115691372719) (lf 16712016103) (lf 3178845)) (node (lf 8560118009301034107016) (lf 110514274869385) (lf 141303419363565) (lf 109961766567966))) (node (node (lf 756683911430455428) (lf 12148170899) (lf 712777) (lf 9445872513900345131196)) (node (lf 2214780937) (lf 33539064504349) (lf 1843297) (lf 3490079)) (node (lf 1315075283132653572) (lf 1441187619047702576) (lf 136905372803241) (lf 3309933)) (node (lf 12684992677) (lf 7315628109) (lf 1007715) (lf 1490998)))) (node (node (node (node (lf 1204357) (lf 131954818023496) (lf 1204357) (lf 1204357)) (lf 12819226767) (lf 14966972615) (lf 16712114357)) (node (lf 927837190414786694) (lf 11437260579116744491030) (lf 68725718605853) (lf 1153061709118423230)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 1099008066618687652) (lf 3424565)) (node (lf 100617059377319) (lf 13758963909) (lf 69826572574823) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 136354475212896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 91882494582086001678942224) (lf 123709085573265) (lf 140754200461544)) (node (lf 1220629) (lf 855784546461073558) (lf 1135028616763637916) (lf 141304224686305)) (node (lf 8191210140627843072142) (lf 69823350956087) (lf 1908841) (lf 3522881)) (node (lf 10920940888539839889416) (lf 127008023060679) (lf 131407143362735) (lf 1179664))) (node (node (lf 40134925950983) (lf 8855301943827497320616) (lf 119861130453138) (lf 1144052860663316666)) (node (lf 30238650327047) (lf 94905178124558541550665754) (lf 140202833862871) (lf 3416479)) (node (lf 106113677910173) (lf 140200686117039) (lf 132506789404873) (lf 3318163)) (node (lf 1532077) (lf 1044945627757707400) (lf 9445818464107210014928) (lf 126454441230366))) (node (node (lf 900812294115631236) (lf 33538661720085) (lf 991305) (lf 9445872510601273245884)) (node (lf 32437673631771) (lf 68723839311925) (lf 123710025212065) (lf 3227943)) (node (lf 11342749829) (lf 1441187618913386528) (lf 68727060930637) (lf 3375473)) (node (lf 15906218125) (lf 15906513101) (lf 2056437) (lf 136351656640566)))) (node (node (node (node (lf 2483101701) (lf 1835104) (lf 2483101701) (lf 2483101701)) (lf 1450033) (lf 16040714383) (lf 8523817079)) (node (lf 7674638247921714299016) (lf 11437512784544503480342) (lf 68725718491165) (lf 141304359002353)) (node (lf 1302559) (lf 139100905971885) (lf 108203214782563847118798918) (lf 3408183)) (node (lf 100617059360903) (lf 112163609419908) (lf 69826572574767) (lf 3416479))) (node (node (node (lf 4765048839) (lf 136354877866086) (lf 4765048839) (lf 4765048839)) (lf 106114751783057) (lf 114912724066449) (lf 2056315)) (node (lf 99516339626131) (lf 106115288719529) (lf 53332689936415) (lf 141303956250817)) (node (lf 35736342749213) (lf 69823216705567) (lf 66527500755017) (lf 3342663)) (node (lf 101716168335497) (lf 118211393151111) (lf 1144046262788145326) (lf 86871887822876))) (node (node (lf 2751602697) (lf 1466419) (lf 122060220809414) (lf 14020088513050675216444)) (node (lf 118209782145171) (lf 16845873339) (lf 140202833862815) (lf 3522833)) (node (lf 106113677893777) (lf 140200551866527) (lf 128108608430249) (lf 3342691)) (node (lf 3288703013) (lf 181425459019852) (lf 9445818464106941382832) (lf 109962437656616))) (node (node (lf 95118293082253) (lf 11363716796102272647188) (lf 14967087323) (lf 14093884496544902529118)) (node (lf 87421711769747) (lf 68723570810925) (lf 1153045214564941984) (lf 3457321)) (node (lf 12148056197) (lf 106115557171361) (lf 16980517101) (lf 3482023)) (node (lf 4228243495) (lf 13758931085) (lf 2056419) (lf 1572928)))) (node (node (node (node (lf 9463472261) (lf 2064508) (lf 9463472261) (lf 9463472261)) (lf 62126769446959) (lf 62128917192781) (lf 8523800679)) (node (lf 1543675923) (lf 105015777091735) (lf 139103322218715) (lf 141304358969569)) (node (lf 105014166282391) (lf 9298023808194401697948) (lf 131407277777095) (lf 3522871)) (node (lf 819750800968704134) (lf 56630687948871) (lf 140203907735783) (lf 3383707))) (node (node (node (lf 11208351879) (lf 139654889193596) (lf 11208351879) (lf 11208351879)) (lf 97318390276241) (lf 123709085524113) (lf 8523833435)) (node (lf 98966516703364) (lf 136902151184565) (lf 69825364418639) (lf 9482770506746634698944)) (node (lf 2214830097) (lf 96111964126363120197550110) (lf 66528037642281) (lf 3244363)) (node (lf 8560118009301034123428) (lf 1035941177416278150) (lf 13577312605488510992464) (lf 123155772080156))) (node (node (lf 92918464454789) (lf 3959873587) (lf 999917328870719638) (lf 139105067049149)) (node (lf 118209782145159) (lf 9224227824150620029082) (lf 140202699579599) (lf 3522841)) (node (lf 864779649745649808) (lf 140200551768223) (lf 16712016073) (lf 3457383)) (node (lf 7315365933) (lf 14631420108) (lf 958563) (lf 131952670539816))) (node (node (lf 112711552966797) (lf 103915996881045) (lf 14967070931) (lf 14093884494345342271550)) (node (lf 837756402579759250) (lf 106115557187741) (lf 1859683) (lf 3244331)) (node (lf 56628003282983) (lf 141300197695665) (lf 139104396091565) (lf 3252619)) (node (lf 7449468943) (lf 6376005711) (lf 1859763) (lf 131954281152576))))) (node (node (node (node (node (lf 155653) (lf 117661166649416) (lf 155653) (lf 155653)) (lf 12819226791) (lf 14966989007) (lf 8389566517)) (node (lf 96217938927759) (lf 9002857884217955877012) (lf 1810525) (lf 140204578824383)) (node (lf 88521223348365) (lf 106115557138605) (lf 1099008067021586596) (lf 3178801)) (node (lf 56628540137479) (lf 9445602264933595480224) (lf 139104127393965) (lf 3473785))) (node (node (node (lf 11074183301) (lf 139652339056726) (lf 11074183301) (lf 11074183301)) (lf 62126769446953) (lf 132505178595529) (lf 7986667575)) (node (lf 14161207443) (lf 855785096552530070) (lf 139103322218653) (lf 141304224751857)) (node (lf 8191075032088930599054) (lf 69823350956091) (lf 1044962122311188646) (lf 3440961)) (node (lf 26940786647049) (lf 118211393167559) (lf 132507191861423) (lf 85771570872336))) (node (node (lf 1122313) (lf 106114751733905) (lf 14698602707) (lf 17114816731)) (node (lf 3691175943) (lf 1116994424628740264) (lf 140202833862875) (lf 3318163)) (node (lf 6510092321) (lf 106115691372703) (lf 15638257865) (lf 3342685)) (node (lf 385069) (lf 128107132035271) (lf 132507192107217) (lf 1294366))) (node (node (lf 900799099506311300) (lf 12550856883) (lf 991319) (lf 9445872513900345000124)) (node (lf 270357) (lf 68723570860085) (lf 53332690051153) (lf 3227941)) (node (lf 99517413531813) (lf 1441187619047702560) (lf 132506789159081) (lf 3342701)) (node (lf 11611185293) (lf 6241755149) (lf 1007667) (lf 117659958689846)))) (node (node (node (node (lf 1204359) (lf 136352864600136) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 16040714439) (lf 2072821)) (node (lf 82209907429036952849055752) (lf 11437512784544503578662) (lf 68725987057741) (lf 1153061708313116862)) (node (lf 8117414157133615939724) (lf 139101174472877) (lf 1099008067021340836) (lf 3473717)) (node (lf 127005338443943) (lf 112713432342661) (lf 62129856897103) (lf 3219847))) (node (node (node (lf 1105927) (lf 138553498501216) (lf 1105927) (lf 1105927)) (lf 106114751783081) (lf 132505178595473) (lf 140754200461496)) (node (lf 3556941843) (lf 106115288719541) (lf 1826911) (lf 141304224686273)) (node (lf 8191210140077751713934) (lf 69823350956079) (lf 66528037642343) (lf 3547567)) (node (lf 10920940892388331929608) (lf 118210990497927) (lf 140203773255855) (lf 123154966773776))) (node (node (lf 1140924421) (lf 8855234388183685070992) (lf 1761367) (lf 2072701)) (node (lf 84023517546408279781031942) (lf 12819341499) (lf 123710025162911) (lf 3547567)) (node (lf 123705863954589) (lf 140200686117023) (lf 132506789404841) (lf 3342687)) (node (lf 1532079) (lf 1044949476249747592) (lf 9445818464107210014896) (lf 131951999451166))) (node (node (lf 9887797121271134789636) (lf 11363464594523139899412) (lf 1794139) (lf 2089087)) (node (lf 50029859676187) (lf 68723839311917) (lf 141302345490641) (lf 3375401)) (node (lf 99517413499013) (lf 106115691421873) (lf 68727060930605) (lf 3408241)) (node (lf 3288719399) (lf 14027432077) (lf 2007267) (lf 138550679928886)))) (node (node (node (node (lf 4630585349) (lf 1884262) (lf 4630585349) (lf 4630585349)) (lf 35737416622121) (lf 8781650092566125265038) (lf 8121147495)) (node (lf 7674638256168252850316) (lf 101717107957927) (lf 12839366271999406604316) (lf 141304359002337)) (node (lf 86441664369572614550798358) (lf 139100905971869) (lf 108203214782563847118798886) (lf 3424567)) (node (lf 127005875364007) (lf 1630279) (lf 69826438291535) (lf 3441021))) (node (node (node (lf 10134560903) (lf 138553901154406) (lf 10134560903) (lf 10134560903)) (lf 132504104607919) (lf 132506252353741) (lf 8523849851)) (node (lf 99516339626117) (lf 136902151184567) (lf 69825498701855) (lf 141303956119745)) (node (lf 4362346527) (lf 69823216672815) (lf 66527500754985) (lf 3490121)) (node (lf 101716705222821) (lf 127007486173319) (lf 1144045712428351662) (lf 100066027552796))) (node (node (lf 4899282953) (lf 3691421747) (lf 122060220809366) (lf 14020088513050138345532)) (node (lf 100615985488007) (lf 16845889723) (lf 140202699612375) (lf 3293463)) (node (lf 123705863938193) (lf 105015642808479) (lf 16712081641) (lf 3359079)) (node (lf 4094042157) (lf 1695949) (lf 9445818463007429755056) (lf 1376296))) (node (node (lf 112710479126669) (lf 11363716799950764670996) (lf 14832853203) (lf 14093884496544902529086)) (node (lf 102815008792731) (lf 68723570810909) (lf 9445746397716005126304) (lf 3522857)) (node (lf 810742502202318980) (lf 141300197728441) (lf 16175177933) (lf 3539313)) (node (lf 3154436111) (lf 14832738445) (lf 2056403) (lf 117660629778496)))) (node (node (node (node (lf 10000343173) (lf 2080894) (lf 10000343173) (lf 10000343173)) (lf 35737416605737) (lf 62128917192777) (lf 8523800663)) (node (lf 10134659219) (lf 101717107859607) (lf 123709890977949) (lf 141304358969537)) (node (lf 87421577519247) (lf 9298010295745849426076) (lf 128108608413863) (lf 3359035)) (node (lf 1035923583082487942) (lf 56630151012359) (lf 132507192058063) (lf 3408255))) (node (node (lf 13355835527) (lf 132503030833321) (lf 132505178546321) (lf 8523833403)) (node (lf 1237015) (lf 136901614280873) (lf 69825364418591) (lf 3187075)) (node (lf 4362346525) (lf 106115691405495) (lf 62129453998121) (lf 3293515)) (node (lf 8560081976655523119240) (lf 1646665) (lf 13577312605488510992432) (lf 126454307012636))) (node (node (lf 110510650499205) (lf 3691405331) (lf 8120967255) (lf 141304224522429)) (node (lf 819742003734659206) (lf 1548349) (lf 122609976598687) (lf 3244315)) (node (lf 1351717) (lf 7084410014100092207262) (lf 16712016041) (lf 3506535)) (node (lf 11879686309) (lf 1679437) (lf 958515) (lf 1474612))) (node (node (lf 918828892453732493) (lf 6936804533563976614036) (lf 16846151899) (lf 141304358985967)) (node (lf 1286173) (lf 139101174472891) (lf 23757373539) (lf 3260715)) (node (lf 30239321546759) (lf 141300197695649) (lf 132507057627309) (lf 3375481)) (node (lf 91277957943850287122137102) (lf 6375989319) (lf 1728691) (lf 136352327729216))))) (node (node (node (node (node (lf 141838207991812) (lf 123158724870216) (lf 141838207991812) (lf 141838207991812)) (lf 11745419407) (lf 16040730831) (lf 16980582645)) (node (lf 113810124972175) (lf 9002857885867424645268) (lf 68725987057755) (lf 1153061709118554334)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 1062977070576468132) (lf 3375413)) (node (lf 10846928735012546469894) (lf 9445602264933327044768) (lf 1135039063399170220) (lf 3506553))) (node (node (node (lf 13221666949) (lf 126458870415456) (lf 13221666949) (lf 13221666949)) (lf 62125695639569) (lf 114912858284177) (lf 2039929)) (node (lf 14161240211) (lf 828762948696850582) (lf 139103053652125) (lf 141304224751841)) (node (lf 8191210140627843104918) (lf 35738356211759) (lf 1071984270166769830) (lf 3473729)) (node (lf 57727649128485) (lf 127007486189767) (lf 140203773452495) (lf 86871082516496))) (node (node (lf 1140924423) (lf 132504104607913) (lf 14430134419) (lf 17114816699)) (node (lf 5838921751) (lf 1116998273120780456) (lf 123710025195679) (lf 3326211)) (node (lf 53330676293649) (lf 140200686117047) (lf 15638257833) (lf 3211615)) (node (lf 163831125229612) (lf 1044949476249747652) (lf 141303419363537) (lf 117658348077086))) (node (node (lf 900812293645844612) (lf 12282388627) (lf 794697) (lf 9445872513899808129212)) (node (lf 172041) (lf 35738221977645) (lf 6510321745) (lf 3309861)) (node (lf 99517145063557) (lf 11806208975238779502624) (lf 136904835670185) (lf 3211631)) (node (lf 15906218149) (lf 14027432133) (lf 811059) (lf 123157516910646)))) (node (node (node (node (lf 9798992004) (lf 139651399532616) (lf 9798992004) (lf 9798992004)) (lf 16040452239) (lf 13893165199) (lf 16980549813)) (node (lf 6493974569610265067656) (lf 11437512784544503578646) (lf 53332555702301) (lf 1148555359906676926)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 1892455) (lf 3522869)) (node (lf 100616656707719) (lf 13490495621) (lf 62129856897071) (lf 3375485))) (node (node (node (lf 2617434119) (lf 139653010145376) (lf 2617434119) (lf 2617434119)) (lf 97318524493969) (lf 123709085556937) (lf 136905574121656)) (node (lf 3557007381) (lf 101717107974313) (lf 69825498701915) (lf 141304224555201)) (node (lf 1318945) (lf 69823350956063) (lf 62129454243913) (lf 3211591)) (node (lf 10920940892388331913224) (lf 127007083520135) (lf 1144046262788341966) (lf 131951059927056))) (node (node (lf 2751537157) (lf 8855301943827497287824) (lf 118211661586583) (lf 14020088513050675347548)) (node (lf 100615985488019) (lf 12685107379) (lf 140202833862863) (lf 3383707)) (node (lf 123705863954577) (lf 105015911309471) (lf 136904835915977) (lf 3490145)) (node (lf 12483674284) (lf 1044949476249731208) (lf 8892402629997261095088) (lf 136350046027806))) (node (node (lf 86321394720901) (lf 11363716799950764785700) (lf 6376104027) (lf 69827243532351)) (node (lf 10404368998033204142098) (lf 68723839311901) (lf 1153045214564942032) (lf 3408169)) (node (lf 12148121765) (lf 106115691421857) (lf 1639371844329504812) (lf 3441009)) (node (lf 4228259887) (lf 14832738501) (lf 2007251) (lf 139650191573046)))) (node (node (node (node (lf 2483200005) (lf 1966192) (lf 2483200005) (lf 2483200005)) (lf 62125695688745) (lf 1712209) (lf 8121147479)) (node (lf 7674638256168252850312) (lf 101717107957911) (lf 12839492374438441861148) (lf 141304359002305)) (node (lf 86441664369572614550765582) (lf 139100905906333) (lf 108203214755541699262988326) (lf 3473719)) (node (lf 127005338427527) (lf 56630687899719) (lf 69826438291503) (lf 3539325))) (node (node (node (lf 11208302727) (lf 139653412798566) (lf 11208302727) (lf 11208302727)) (lf 132503030849681) (lf 123709085556881) (lf 8389615707)) (node (lf 85771907383428) (lf 136901614297257) (lf 69825364451415) (lf 141303419248833)) (node (lf 35736342749201) (lf 69823216672799) (lf 57731273269289) (lf 3162443)) (node (lf 101716168319113) (lf 127008023044231) (lf 1974385) (lf 105563585773596))) (node (node (lf 110510650499207) (lf 3959857203) (lf 118211594469526) (lf 14020088509751603462204)) (node (lf 118208171532423) (lf 12550824091) (lf 122610245099679) (lf 3408153)) (node (lf 123708011454621) (lf 140200551833775) (lf 16175145161) (lf 3408231)) (node (lf 7315267629) (lf 1794253) (lf 974965) (lf 123156577386536))) (node (node (lf 95118293049477) (lf 103916265447589) (lf 16846135515) (lf 14093884496544902398014)) (node (lf 120407194837147) (lf 68723570745373) (lf 1153045214564843680) (lf 3162411)) (node (lf 1368103) (lf 106115557105825) (lf 16175177901) (lf 3359091)) (node (lf 7449468967) (lf 15906480269) (lf 2056371) (lf 123158187999296)))) (node (node (node (node (lf 11074084997) (lf 123159664394326) (lf 11074084997) (lf 11074084997)) (lf 62125695672361) (lf 62127843385361) (lf 8523800631)) (node (lf 14161191059) (lf 100617327796375) (lf 139103053766813) (lf 141304358904033)) (node (lf 105014032031895) (lf 9298023808193998979228) (lf 131407143297191) (lf 3211583)) (node (lf 1035927981531652230) (lf 56630687883271) (lf 132507192058031) (lf 3441023))) (node (node (lf 11208417415) (lf 106114751766673) (lf 132506252353681) (lf 17114833147)) (node (lf 3691175955) (lf 136902151184553) (lf 69825364353055) (lf 3227907)) (node (lf 35736342732817) (lf 106115691405471) (lf 66527500509225) (lf 3342667)) (node (lf 8560118005452542083208) (lf 99135754491495030974873608) (lf 13577312605488242360368) (lf 139648446742556))) (node (node (lf 110512261111941) (lf 12282405043) (lf 794711) (lf 139104127525053)) (node (lf 2214780949) (lf 35738222026805) (lf 140202699579551) (lf 3277083)) (node (lf 29140078370853) (lf 9371810785588751483038) (lf 15638012073) (lf 3539303)) (node (lf 12685025453) (lf 6241787981) (lf 1007735) (lf 105565330604086))) (node (node (lf 25840603766799) (lf 9002857885867424759972) (lf 14698569883) (lf 141304358985951)) (node (lf 103914654638235) (lf 103916399665309) (lf 1892579) (lf 3309867)) (node (lf 56628540153895) (lf 7121298999747529801888) (lf 16980484301) (lf 3408249)) (node (lf 11879702695) (lf 7449731143) (lf 1126034062429536434) (lf 138551351017536))))) (node (node (node (node (node (lf 1106053) (lf 126457259802696) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 14027448463) (lf 2040053)) (node (lf 113811198828687) (lf 1499191) (lf 53332555816989) (lf 1153061709118554302)) (node (lf 8117288054694580748428) (lf 139101174472885) (lf 1099005867595432100) (lf 3391797)) (node (lf 10847144907794660253702) (lf 9445602263833815416992) (lf 1957999) (lf 3539321))) (node (node (node (lf 13221798021) (lf 131956428636256) (lf 13221798021) (lf 13221798021)) (lf 62126769446929) (lf 132506252353743) (lf 1693419988264583272)) (node (lf 7748434236364146507923) (lf 855785096552431766) (lf 1008927827197264028) (lf 141304224751809)) (node (lf 8191210140627843104910) (lf 35738356211743) (lf 1071983720075411622) (lf 3506497)) (node (lf 10920940892388331929636) (lf 113812943986823) (lf 140203773452463) (lf 105562780467216))) (node (node (lf 2751537159) (lf 132503030800529) (lf 14698569875) (lf 16846119099)) (node (lf 30238650327059) (lf 1116998273120764072) (lf 123710025162959) (lf 3350935)) (node (lf 88521357631633) (lf 106115691307167) (lf 136905372803303) (lf 3244383)) (node (lf 1433773) (lf 936859236700815496) (lf 132507057856721) (lf 123155906297886))) (node (node (lf 900812294115631238) (lf 1482805) (lf 991329) (lf 9335178535360133824700)) (node (lf 1261025489326342152) (lf 35738221977629) (lf 12986944728738600452128) (lf 3211559)) (node (lf 12148088997) (lf 1441187619047604256) (lf 1941613) (lf 3285391)) (node (lf 15906349229) (lf 14832771277) (lf 111830139851395718072385586) (lf 126456051843126)))) (node (node (node (node (lf 1089541) (lf 1753174) (lf 1089541) (lf 1089541)) (lf 8781505959783715618958) (lf 16040845519) (lf 2007221)) (node (lf 7674566190327676371080) (lf 11437512780695877238806) (lf 68725987057693) (lf 141304359002361)) (node (lf 8117414157133615890572) (lf 103915996946589) (lf 61029808136231) (lf 3359031)) (node (lf 127005875314855) (lf 13758931077) (lf 69826572574799) (lf 3391869))) (node (node (node (lf 4764917767) (lf 131956831289446) (lf 4764917767) (lf 4764917767)) (lf 132503030849705) (lf 132505178579145) (lf 140754200363192)) (node (lf 3556941829) (lf 136901614297269) (lf 69825498701903) (lf 141303956250849)) (node (lf 18144022470673) (lf 69823216705591) (lf 62129454243881) (lf 3227975)) (node (lf 101716168335525) (lf 127008023109831) (lf 1080995317645164718) (lf 136349106503696))) (node (node (lf 40134925950981) (lf 8855301943827363070096) (lf 122609976533143) (lf 14020088513050675347516)) (node (lf 118208171532435) (lf 12685107355) (lf 123710025097375) (lf 3293453)) (node (lf 123708011454623) (lf 140200551866551) (lf 136904835915945) (lf 3514795)) (node (lf 1417261) (lf 745549) (lf 9445818464107209818288) (lf 139648580960286))) (node (node (lf 95117487743109) (lf 11363716799950764785684) (lf 6376087635) (lf 69826438225983)) (node (lf 10404369013426366930962) (lf 33538661785629) (lf 1013431976714698912) (lf 3424553)) (node (lf 11611185285) (lf 106115691389089) (lf 1639378441399271468) (lf 3457393)) (node (lf 7449485359) (lf 15906480325) (lf 2007219) (lf 109964048269376)))) (node (node (node (node (lf 4630814725) (lf 2031736) (lf 4630814725) (lf 4630814725)) (lf 35737416622097) (lf 62128917192783) (lf 8121147447)) (node (lf 7674638256168252833928) (lf 105015777091751) (lf 12839492374438441746460) (lf 141304358969585)) (node (lf 88521357615255) (lf 7084401006900703232156) (lf 108203214782563847118569510) (lf 3506487)) (node (lf 127005875298439) (lf 56629748359175) (lf 13503521126143398363182) (lf 3359103))) (node (node (node (lf 13355786375) (lf 138555109113976) (lf 13355786375) (lf 13355786375)) (lf 106114751766697) (lf 132506252353737) (lf 8389615675)) (node (lf 98966516703378) (lf 106115288703145) (lf 69825364451359) (lf 9482770506747171700928)) (node (lf 53330676293663) (lf 69823216607263) (lf 66528037642313) (lf 3195211)) (node (lf 6789194545579406164104) (lf 963883583378350214) (lf 62129856946225) (lf 1277980))) (node (node (lf 110512261111943) (lf 3557187603) (lf 122060220711062) (lf 139105067180221)) (node (lf 118209782210711) (lf 16845856923) (lf 140202699612319) (lf 3490073)) (node (lf 123708011454609) (lf 140200551833759) (lf 16175145129) (lf 3424615)) (node (lf 7315234853) (lf 1794255) (lf 1007733) (lf 126455112319016))) (node (node (lf 112710479093893) (lf 101716973625493) (lf 14832853147) (lf 14093884496544365527102)) (node (lf 120407194820755) (lf 106115557187765) (lf 1153045214430625952) (lf 3195179)) (node (lf 30239724216359) (lf 106115288670369) (lf 139104396091597) (lf 3391859)) (node (lf 4228243471) (lf 8707854109071898083468) (lf 1859795) (lf 126456722931776)))) (node (node (node (node (lf 13221568645) (lf 126458199326806) (lf 13221568645) (lf 13221568645)) (lf 62126769446957) (lf 62128917192721) (lf 7986798679)) (node (lf 10403111059) (lf 105015642742935) (lf 139103322218701) (lf 141304358904001)) (node (lf 105014032031887) (lf 1564735) (lf 1071984270166999238) (lf 3375425)) (node (lf 1384489) (lf 12027664488512367419398) (lf 140203907735759) (lf 3473791))) (node (node (lf 13355901063) (lf 132504104607917) (lf 8855378520966094717072) (lf 16980599003)) (node (lf 3691241495) (lf 864792845495992488) (lf 105784551419033653416149022) (lf 3252619)) (node (lf 53330676293661) (lf 140200686117051) (lf 16175145191) (lf 3227987)) (node (lf 8560118009301034123400) (lf 114912455614661) (lf 13577312604388730732592) (lf 100066161770526))) (node (node (lf 110512261177481) (lf 12550840499) (lf 8120885321) (lf 9445872513900345131228)) (node (lf 188437) (lf 68723839311931) (lf 140202699514015) (lf 3359007)) (node (lf 29139809902597) (lf 1581121) (lf 136905372803273) (lf 3178861)) (node (lf 15906250925) (lf 7315529805) (lf 974899) (lf 109963377180726))) (node (node (lf 43432789811215) (lf 9002857885867424759956) (lf 16846119067) (lf 141304358887647)) (node (lf 103914386186381) (lf 139100906021045) (lf 15906709701) (lf 3326251)) (node (lf 56627600613383) (lf 9445602264933595545776) (lf 16980484269) (lf 3424633)) (node (lf 12819243183) (lf 7449862223) (lf 8389599349) (lf 139650862661696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ee098832706c5 0x116e407845b1021 0x9ee13d85ef0509 0xa16059816b061e) (w 0x9ea41ec25d0545 0x19d241fc0b302ca 0x187419a88418c66 0xcfc1a481cc9087)) (q (w 0x19a42f48664867f 0x19a626c84508ccb 0x210a422c7990e1d 0x1e443c748478966) (w 0xfc41f6810c9093 0x14142f5850a821b 0x142e2c486728a0b 0xa32425c5f30d09))) (q (q (w 0x13141ec484d8bc6 0x94c146484f899e 0x214e31e865e90a3 0x41242ac7990f2d) (w 0x115a42bc0f10162 0x1daa42cc4c70746 0x1dae2dc864d1092 0x214a42dc0ad04dd)) (q (w 0x2062429c6050d1e 0x1fd242ec8150ae2 0x1ff242fc6a70d4a 0x20ae42f882b0d66) (w 0xcf619e83470399 0xd1e3cb87990ef5 0x1cda42fc7910e41 0x18f433147378f16)))) (q (q (q (w 0x1b343ba85e690c3 0x218e30286288eeb 0x1c22432c68f0c51 0x14ac2de47098f02) (w 0x21a6422870490cf 0xa8a435c357054d 0xea4291486d86ae 0x1d363a7874c90df)) (q (w 0x1152438c85f0e0d 0x181431548738752 0x21de31e866090eb 0x137443cc3ab08ad) (w 0x21f6194867490f7 0x218243fc7990e3d 0x211438f48818d26 0x22161b3828b1107))) (q (q (w 0x732443c55f0c5d 0x7cc1454889846e 0x94c13841f383ee 0x9cc2ed826a83ef) (w 0x9ce3cc876884d7 0x15c4332488b8ea6 0x1b0e36186d2911b 0x1992369c605102d)) (q (w 0x1d2439d488f90ba 0x22460e283d10dfa 0x198a449c16304f5 0x1bfa44ac60d060e) (w 0x115237fc1c50d8e 0x1e443be48978bda 0xf941e548998e0e 0x76c0e6489b8792))))) (q (q (q (q (w 0x227e3c88706913b 0xa9a450c3ab08a9 0xd3c0e648a38312 0x21fe43f8796869f) (w 0x21c41b448a586ce 0x22a62fd8454914f 0x1c8c455c7810efd 0xd9c457c627115b)) (q (w 0x22ce3cc87529163 0x172245ac6390ce9 0x17ec15248b78ae2 0x22ee31f84809173) (w 0x1e5a37ec6fd0389 0x102c2d9427384e6 0x22f635a85d08f2f 0x1d4e36687530a21))) (q (q (w 0x22fe30c887f0a15 0xd8a460c5e90d11 0x1c243c948c39106 0x1e4e3c087928e13) (w 0x9ac462c7090ca1 0x232623a85fc918f 0x119440083a9101d 0x11ec33e86489197)) (q (w 0xfa4280467d8396 0x233e194828a919b 0x206a468c6070c59 0xa2a469c7f10d36) (w 0x235630e83291186 0xd8c42fc85f0f1d 0x1bb63c886ec91af 0x1e0439148d98e0e)))) (q (q (q (w 0x117446548db8dde 0x237632385fc9197 0x165c1e887370ec9 0x1d9619683668b2f) (w 0x1c4a46fc63d0d09 0x1af2389c79d0f02 0x238600286f90ef2 0x140428381e50b09)) (q (w 0x239618881cc91c7 0x1db4377c7810ddd 0xbfc47248e7834e 0x1b34387828e91cb) (w 0x23a6129826c8d9b 0x221630e83291109 0x23ae07a849d0901 0x1402467c61d119d))) (q (q (w 0x94c14548ed8afa 0x23c60b6827c91df 0x732479c61d11dd 0x1b12180c301062a) (w 0x98405343158d8e 0xd340f081cc8d8b 0x97441e828104fe 0x23d613185fc8d8f)) (q (w 0x73247bc05b0799 0x18cc32648f984c6 0x23ce19488f291f7 0x194247ec63f0bf9) (w 0xcec1c048ff8c66 0x240e30386289203 0xd8a482c8d70ca1 0x241e137887190e2)))))) (q (q (q (q (q (w 0x24262e881df0b91 0x193a322c6450399 0x180c1b4890b90be 0x15ac327490d85d2) (w 0x1cce3a78732921f 0xcf236cc6cb0db1 0x5241c383850612 0x1afc35e80049223)) (q (w 0x1afe30385008d7b 0x244e10181fd06fd 0x237248ac0f30249 0x1d7c2b648dd8886) (w 0x1aee1e887350d76 0x64c3afc8f90545 0x246612e827c922f 0x1c62379c6cb0de5))) (q (q (w 0x1b2c38647198d96 0x1c3647081c48d97 0x712470c16d1231 0x179414546f98df2) (w 0x1ce639c83d09237 0x73217bc2f70399 0x1dba17ec30f05fa 0x3d4240476f8ee2)) (q (w 0x247e32184d7123b 0x2462490c1e104fd 0xabc41e4923855e 0x249e2bf8502924b) (w 0x24a630e80bf0521 0x24a2495c5e30ce9 0x1dc43784929866a 0x190c26b868c8de3)))) (q (q (q (w 0x24be07a83d8925b 0xa22498c63d0d0d 0xa3a144c2910bbe 0x176c482429184a6) (w 0x235631988d50652 0x23ba482c3570d19 0x178c32849339186 0x1b24383878f04de)) (q (w 0x1c1e12080928d93 0x1c3e38787990dd5 0x17f2438c87104d9 0x193a16ac2d705aa) (w 0x1d1216bc56b05e2 0x22239bc3d10e6e 0x8841b44745840a 0xbde18182f6926b))) (q (q (w 0xc7249bc1710501 0x16ea18cc3190392 0xa2218ec67104e6 0x240a49cc3671106) (w 0x132c277451b8a36 0x24f61f785029277 0x24fe176813b06d1 0x206c34c88cb1021)) (q (w 0xcb433a451b8a36 0x14c0d549418976 0x156431749438a76 0x17d40ed827c928b) (w 0x49a4a3c1df0cc2 0x16243384949810e 0x3a407588909297 0x19c413985bc81d3))))) (q (q (q (q (w 0x9ce3c0879c81d7 0x7fc1ae81c90491 0x253e27e8522929b 0x1acc31549518a82) (w 0x131c22849538c12 0x110c260845092ab 0x2566222845492af 0x1324344495b81a2)) (q (w 0x3043e1495d868a 0xbe418481cc8183 0xc26268868885f3 0xe1a376c6ed0f1d) (w 0x104152478f82aa 0x12a4276495f807e 0x258e20585b092c3 0x222e2dd888b0a21))) (q (q (w 0x1db24b2c4fd0a41 0x144c3ab85bb0f02 0xe1c1a082f88edb 0xbe44804967870a) (w 0x259c11f8233039a 0x25a62f085109203 0x25ae24f842d09ed 0x3aa139c2730ead)) (q (w 0x9e428440eb8c66 0x1d663b8875884f3 0x13d24b6c4cb09e9 0x13c24b7c427098e) (w 0x3a24b8c4c10936 0x1504468407d80fa 0x25ce0c982a081d3 0x19443bfc7930efd)))) (q (q (q (w 0x25d619d81cc8f27 0xa824bbc0f305b1 0x7413d4979868a 0x1a844ae497b8036) (w 0x25f603083ca92bb 0x19824bfc5ff1031 0x162440949818ae2 0x7fc44e4983902a)) (q (w 0x261601b8522913b 0x261e2f585f904f9 0x124c4c3e909ed 0x132422b4315862a) (w 0x263601a82a49317 0x18ba49bc60f126d 0x20c094498f8aa6 0xd76165835c9323))) (q (q (w 0xd3a4c9c5550ba5 0x81c150434f86aa 0x20f410182a4932b 0x21fc33c499784ba) (w 0xd721b2c58906ca 0xf2a1aec83d132e 0x24841404999875a 0x266e26484529243)) (q (w 0xd9625d832d06c9 0x12ee0ba831f054d 0x199a4cec5890b75 0x8843d6427984f2) (w 0xb442fe47ad8446 0x1ca63958728933f 0x20f24d0c31f0541 0x76c12449a3869e))))))) (q (q (q (q (q (q (w 0x265c363835c8493 0x104a1aec25d04fe 0x19143434413810a 0x1ea411288148d8f) (w 0xd401c808c934b 0x26a6230880a934f 0x14023abc7810ead 0x19123c0c5730712)) (q (w 0xbec0e649ab8402 0x72c18d49ad8616 0x13f428f49af838e 0x1e9c11287f89363) (w 0x1fe631986728f4f 0xd9a4a0c6331281 0x168432249b3915a 0x1eea4dac68b0d12))) (q (q (w 0xd9a3ddc83305da 0xcb445248338e52 0x14e440449b79282 0x17c428449b98a7a) (w 0x1a224dec65f1377 0x26fe32281cd06a2 0x248a3a2c0390e89 0x1abc44349238c12)) (q (w 0x7de30081f6910f 0x249a43dc0d510f5 0x186428549278c16 0x21f630e887c9383) (w 0x25024dec60b1379 0xc444a349418c36 0x223e325888e928f 0x26da1b2c61f06c9)))) (q (q (q (w 0x1b0400249b78c36 0x1b0637a81c4800b 0x71237ac6f70389 0x1c040fd41c58df6) (w 0xb2638d82c883f7 0xf4237bc73507a1 0x1cf41e846fb8e76 0x110639f844087a3)) (q (w 0x179a27dc75109f5 0x1e6436f45e78eee 0xb263cc82c88dbf 0x7ea2f3c7910bcd) (w 0x1d3c36b41fb8ee2 0x1b863a786e08daf 0x1b02368c72b0da1 0x1e2437b46c18f12))) (q (q (w 0x1bd63c586f48def 0x1ba2371c7790dc5 0x1de439746e98ef2 0x11063bc84408e03) (w 0x1b3a0e2c7670389 0x1d2400246cf8e92 0x1bee3a486fa800b 0xa9a38dc60d128d)) (q (w 0x22bc1b4472b922e 0x1cd619688b08e5f 0x1cee12b82550e19 0x1cf6135826f02be) (w 0x155421b838d0799 0x15cc21985c88e7f 0x189c44c826e8e93 0xd3c151474f84a6))))) (q (q (q (q (w 0x1d9e45683628ea3 0x189a3b8c2e70e5d 0x1dde19687678ece 0x1de621b85630795) (w 0x1fb222fc45f1001 0x22c23c4c32d064e 0x22bc41d478b844e 0x44c03e81148f23)) (q (w 0x26aa03ec11500fe 0xe04344868b03ba 0x1fe26e834b070a 0x25d23ccc8a704d9) (w 0xe1c1c08231047a 0x22661a08384847b 0x8c611e89ad0462 0x9f211ec20d0119))) (q (q (w 0x5fc386427d8046 0x18f434448a782f2 0x22be05e86bc915b 0xf42458c4ad1169) (w 0x115245ac4170832 0x97c4bb49178be6 0x25d61118368928f 0x18fc26a844311d5)) (q (w 0x25de36c877291d7 0x98422280cf014d 0x15ba4d5c0b101e2 0xa323b0c6fb0ec2) (w 0xa8a4e1c0bd04b6 0x97415580d70686 0x271e1558918938b 0x19e24e4c17d0a29)))) (q (q (q (w 0x19a24e5c3350966 0x178c14549cd8746 0x1b402d8096939f 0xd2e1a5838293a3) (w 0x22ba1c1c2ab0545 0x2fc14648af8186 0x21e606a887893a7 0x115a450c0d51141)) (q (w 0x18dc32849d589b6 0x7b40f7867293af 0xa0c12e82c493b3 0x273c4ec49db84f6) (w 0xd2a4e7c1ed03d6 0xea4228434b8d3e 0x974155827e93bb 0x278634888de93bf))) (q (q (w 0x275a4f1c3571159 0xbc28a49e585be 0x183418389de805f 0xbe016802e93bf) (w 0x17424f3c31f0515 0xc1c48c49e98b32 0x147a4f5c2ab0c1a 0x16642a489ed8752)) (q (w 0xe0e12e838293df 0x20624f8c0270019 0x35c15449f38c1a 0xe4c255845693eb) (w 0x27e631d867293ef 0x27ee042842b0125 0x27f62ce81930a41 0x236e1b388db0355)))))) (q (q (q (q (q (w 0x11524ffc5f10d19 0xd8a500c3ab01b2 0x177433b4a038e52 0xd9c43f86778cf2) (w 0x281632086668cf3 0x215414685e310f9 0xcfc4da4a07908a 0xcfc3634a098d3e)) (q (w 0x1b1e34f823f0466 0x6a2505c8550ce9 0xe4c22b4a0d82fa 0xf2a508c0bb141f) (w 0x1c4c4234a138752 0x235c47f48479252 0x198250ac32911af 0xd644da4a178c82))) (q (q (w 0x242e48583629433 0x1bee25784ad0df5 0x1ce625784ad0e71 0x1f0a50dc61d0ce5) (w 0x19da50ec81b09ba 0x21544204a1f8b0e 0x21b606b886c9443 0x288e11f82330399)) (q (w 0x148a512c5f50501 0xf62513c4590bee 0x18844e44a298746 0x28ae11a80929393) (w 0x28b638f88450519 0xf32503c61d140d 0x1142517c4310716 0xf2a518c3a309b6)))) (q (q (q (w 0xca45034a33884a 0x147c1038198940f 0x16c5174a358a46 0xf2c00f83c4945f) (w 0x28e638f8366946f 0x9fa51dc17d1271 0x82c2d7427d84fa 0x28fe45688df147b)) (q (w 0x290622b80bb0511 0x22fe31988bf06cd 0x115a521c4750c91 0x32522c3ab01b2) (w 0x18cc3384a47888a 0x292e12e886c9493 0x293611a80830125 0x12cc527c32d0cf1))) (q (q (w 0x294e34b862894a3 0xa3252ac4050b61 0xe7a52bc0bf064e 0x6041454a598062) (w 0xa3a192c621064a 0x1be400288af0306 0x640494a5b8dfa 0x134c2284019812a)) (q (w 0x296e3108a5a94bb 0x297e28f851b0a41 0xba43274a618cd6 0x299620583b894c7) (w 0x108427a45198a32 0x1daa534c4cf14cf 0x2223b5c5890c66 0x131409281230412))))) (q (q (q (q (w 0x18cc18e408987ae 0x21d2091c6190b12 0x1a6431542098d4a 0x21d61d4895a863b) (w 0x1b1a535c76f0b79 0xd44c246c78b32 0x29b62b98504930b 0x66a537c5730ba5)) (q (w 0x29c602082070a3a 0x29ce30286a70c55 0x29d630585530c59 0x19da53bc55911a1) (w 0x18ec33a4a798b12 0x15d40b6850294f7 0x232e465851e94fb 0x1afa53fc4fd0a05))) (q (q (w 0x232540c54109fa 0x2652541c08303fa 0xf40cd49958416 0x150427e88ca950b) (w 0x252e30c894a950f 0x1a2c34489950c89 0x2cc49b4a89869e 0x23c618188f09517)) (q (w 0x174a546c1fd0335 0x55c1184a8f886e 0x238618788e08463 0x1084276837b09dd) (w 0x10dc27a4a91898e 0x2a56422877a9527 0x2a5e30384fd0bf9 0xd9a54cc6b309e1)))) (q (q (q (w 0x15643144a9b864e 0x2a7e21b84ec953b 0x13ca550c60b0cc5 0xe9428f4aa3887a) (w 0x1a12553c5a5154b 0x182c32f4aa98b32 0x13343454aab8ae2 0xe341e34aad8b3e)) (q (w 0x2ac62038128955f 0x1df43134ab389ea 0xc361868664956b 0xf2255bc4d10d15) (w 0xc2c3304ab98752 0x2aee2bf860b0c7a 0x115255ec42909e9 0x294a204c4530812))) (q (q (w 0x133c55e4abf8abe 0x2b0e2be86649583 0x18a2562c25313a5 0x28b41b14ac78a9a) (w 0x2b2e11083669593 0x21f2566c60714a5 0x9cc288487d8c66 0x2b3e2a3862884e7)) (q (w 0x240a568c5410c51 0xcd45624ad38d66 0x2b5e15c862e95ab 0x13d256cc6990c51) (w 0xfc2294adb829a 0xec422b4add88a2 0x4dc1b343b181aa 0x103c2d84adf864e)))))))) (q (q (q (q (q (q (q (w 0x2b86291851f032a 0x115c201844307b1 0xf41e5889b08aa 0x1abc3144ae3806a) (w 0x115c2f68ae115cb 0x148c01e898b08aa 0x15c42814ae1876a 0x2b463038ad095cf)) (q (w 0x1a2223ec47d0891 0x233a574c685147a 0x2bb63ae8aeb8e32 0x2bbe129860304dd) (w 0x2b72578c2e704dd 0x26243324af38be6 0x27042eb86269313 0x2b1257ac6170652))) (q (q (w 0x132c43c4af79186 0x2bee129826e95f3 0xf1a57ec42d09dd 0x4cc1b14aff8712) (w 0x2c0e26484ec9603 0x189a50bc571142d 0x7a42c24b058ef6 0x2c2626784ee960f)) (q (w 0x260245dc4c11175 0xca41b049818c16 0x2c3644f826e9617 0x13ba487c2eb121d) (w 0xa32587c4a10296 0x2b6a588c2530652 0x154c5724adb89a2 0x2c562218adc9627)))) (q (q (q (w 0x16f22a7c54f0c59 0x2b8c51a4b178446 0x13f42a683a912a2 0x2c66189888c95c7) (w 0xc4e31e83131301 0xd8a58dc4230ba1 0x110c2294b1d827e 0x2c8631e895c963f)) (q (w 0x197a446c6a91119 0x182c31e85710d22 0x97430782809647 0x2c9e1ab82a8964b) (w 0xd8a594c4fd13dd 0xd444a34b2b85d2 0x251e0e6864505fa 0x115c22983b5148d))) (q (q (w 0x2cb610085b0948f 0x2242444c22b1111 0x5ca597c32f0666 0x10942094b31804e) (w 0x176c2ea828c8827 0xd2e0a7834a884b 0x1fe350814f00fd 0x176e0e683011409)) (q (w 0x22ee24c84431175 0x1084502c42d07b1 0x17b42f982789667 0xb2c0e642798bee) (w 0x2cd6331865f03ce 0x297239dc73b04dd 0xbc43284a5d8886 0x2ce60eb8654966f))))) (q (q (q (q (w 0x83610684110b5d 0x227c1788b3904d9 0x40c0484b399092 0x4c43b34091812a) (w 0x1e0c313410385da 0x4c41b14b3b8de2 0x2cfe0c98964967b 0x2c1245bc6a9116d)) (q (w 0x5b44934b05908a 0x2d0e27e89ec9683 0x153e30482bb0a9d 0xe425a2c7130ce5) (w 0x17cc22c4b4787de 0x17cc2294b498d1a 0x2d36255894a9697 0x70258dc59f1635))) (q (q (w 0x14e43134b4f82d2 0x14041f483cc96a3 0x2d562cc8a6096a7 0x2aaa5abc2b50c59) (w 0x100c27b4b598d52 0x2d562a38b548807 0x23425adc5530c51 0x9c1c848d18ab6)) (q (w 0x262624f898896bb 0x1c12318c6310d11 0x10e44e846cd8d9a 0xfd458349d182a6) (w 0x2aee34a8aba960f 0x285a470c60f11c1 0x1a441894a178c16 0x272e30e89ca8627)))) (q (q (q (w 0x273a3a7c6170e9d 0x4dc52849cf8c3a 0x2bd62958af494a3 0x1dc2118c6ad0461) (w 0x18443bb47718c02 0x1e4630b87908eef 0x1a239ac6110e69 0x93a033c067000e)) (q (w 0x2e2034c24d038e 0x1d3a05bc0b70012 0x26c4ac40b98c02 0x93e0b189ea849b) (w 0x237a3a7c4a31631 0x1a7455149598d26 0x2c661f786649547 0x7b448dc91b0a25))) (q (q (w 0xe542884b5f83de 0x2d8631e85fc872b 0x2d8e30886170fd9 0x1f8a5b2c67b0bf9) (w 0x208230ac6150c2e 0x185630a87e90c46 0x199a201c40309e1 0x132422c47e98946)) (q (w 0x10cc25084f296cf 0x25261ac894889e7 0x18741298a2d06c1 0xdc22b4a2d8652) (w 0xd1c31340378066 0x132c0678a46868f 0xea44ab4b698012 0x18e425a867096d7)))))) (q (q (q (q (q (w 0x12d425c889096db 0x10d421483d896df 0x278e34989e296e3 0x2c02431c6a310c5) (w 0x177c4954b01865a 0x2dce2ad8b569257 0x2dd640c86a31029 0x175c4958137120d)) (q (w 0x2dde19684b30cea 0x2d0a5bcc467102d 0x15945ab4b438a86 0x206430288010fc2) (w 0x1b740e2815d0fa6 0x44c08a80ef03f2 0x2b423280df158a 0x4dc259832d0156))) (q (q (w 0x44e2ac886281df 0x1c7c36f884501dd 0x210433b813706c6 0x12cc33a863b1162) (w 0x21c45bc8b77065a 0x19d42eb892b026e 0x1452077c32d0966 0x2a1c4094115872e)) (q (w 0x3bc30c8611102e 0x12cc19686770b0e 0x71650187a081df 0x3be09b832d01de) (w 0x7e60b080050dc9 0x61637c86e90309 0x17221cbc41b0b79 0xf4220dc577085e)))) (q (q (q (w 0xbe43c744b3862a 0xa3c2f285128c77 0x1b7638c86759166 0x16541998b4511dd) (w 0x34422946df8302 0xfb458c46e5888a 0x6fc00e81b88dd3 0x22c623488168f1f)) (q (w 0x280e30886131069 0x124a58cc0ad0f6d 0x115a5abc6f70e82 0x7e25bbca470772) (w 0x7e6136826f002a 0x2dee0e381cb062d 0x23e25bec2ad1231 0xad415382a30312))) (q (q (w 0x2e061a7868c96ff 0x20ea03dc1e900f5 0x7a6193828d1106 0xa3222fc45f101d) (w 0x20ee1298623018a 0x23ba441c53f0a41 0x18cc2854b8382fa 0x18cc3c986268a17)) (q (w 0x2cee59d81ac8f27 0x13d2507ca0f0a2d 0x15ac4484b85882a 0x2e260be81aa970f) (w 0x2a161508a850545 0x2cc62818b310a01 0x1cd25c5c1310e69 0x22e422947358266))))) (q (q (q (q (w 0x219630288649173 0x2e3616e82e50dfd 0x2e3e12a8257114d 0xff41cf83150e61) (w 0x2e4602981ac87fb 0xda25c9c58d1121 0x230c41d426984d2 0x2e56319864e9187)) (q (w 0x17bc151868108a5 0x2640fc46818bda 0x94c5c1826f051a 0xba4479890f0306) (w 0x1b2c38c86330c06 0x142c3cd88490f42 0xd8204cc6190652 0x7e630c850b10fe))) (q (q (w 0x296a01dc03b0771 0x22bc37c479b8156 0x2e6612a826c972f 0x19c625785930ce1) (w 0x13ba5cdc32313f1 0x5ec35e4b9d8872 0x88c1b0417b8df2 0x18d4236864c973f)) (q (w 0x18dc171864e9743 0x2e96156883c9747 0x21025d3c6331295 0x2ea62ff8611068e) (w 0x2eae175821f06c1 0x1b9a5d6c1431655 0xc7c1b146e78dea 0x19341ee85b8975f)))) (q (q (q (w 0x1dbc3be88490ad2 0x1b9c0c343dd8f06 0xcac19186fc830f 0x1b9e4b489c08b73) (w 0xc3635684a30619 0x145a5d8c5ed08a5 0x17842894bb382ea 0x2ede2c4894b176b)) (q (w 0xd8447781a104d9 0x68639487190d96 0xfe61ff83f90b79 0x22b24f1c4d113c5) (w 0x8140cd4bb98d26 0x2c9c1ab81290072 0x2c9c3d84bbb8296 0x2eea3d9c7b30f7a))) (q (q (w 0x8c05a47bd89a2 0x6b2011c9df13d6 0x1aa43a740b580a2 0x152421b83c48e9f) (w 0x264e2b8899293bf 0x148a50fca1f0a49 0xd040e64bbb832e 0x2efe1518bbd8676)) (q (w 0x2f060ae82e504d5 0x29ea5e1c5910ced 0x16644d84a7b865e 0xb8c5cc4bc58a7e) (w 0x2f1e01c819a9733 0x2f260ae82ef04d5 0x220a5e5c5990d0d 0x1a22441c4fd0b32))))))) (q (q (q (q (q (q (w 0x5f428b4bcd868a 0x2f4629f8500979f 0x2f425e9c2230b7d 0xcec4444bd189fa) (w 0x22625eac3870702 0x2f5417d89ad1112 0x22661ac81cc9113 0x19525ebc57f10ed)) (q (w 0xb9437e4bd985d2 0x5043d14bdb85ba 0x2f762c3868a8f47 0x224a5bec16716f9) (w 0x224e1aa834f05fa 0x7325bec60f16f9 0x1a125efc353069a 0x8044724be18816))) (q (q (w 0x10bc20d86610ba6 0x199220dc60d0aee 0x158c2e84be383c2 0x16342de4be5886e) (w 0x2fa616c81cc97cf 0x2fae06680d30019 0x27025f6c5910ce5 0x1ad44804bef8bc2)) (q (w 0x2f7c48a81cc9203 0x2fc62c885ba922b 0x2f544b3822b05f1 0x2fce4b1852097ab) (w 0x2fd62828b070051 0x9744908bbf06b9 0x2fde106812686bb 0x218203ac0750209)))) (q (q (q (w 0x167429048618d1e 0x1aa421e84f697f3 0x22607b808897f7 0x25a207bc5a30b9d) (w 0x15fc0e649698b12 0xfb61f6839097fb 0x2d1a5ffc7290ee5 0x2d1e2838503004a)) (q (w 0x2e1a600c5e30ce5 0x12841ec4b878ad2 0x19ca602c49b1807 0x16ac34641f583ea) (w 0x30261c888e2980f 0x2f5250cca19137d 0x16944ac4bd582aa 0x15cc1c485049817))) (q (q (w 0x2fc610c8bf0981b 0x303e094820d0d19 0x672608c0f10019 0x77c2c24c1383fa) (w 0x167c2ba85ce982b 0x306621785d2982f 0x1f9a5eac2b117a9 0x12ca60dc61f0c46)) (q (w 0x1c321cec39d0732 0x107c2de41838306 0x51411383668967 0x85e10b8678828b) (w 0x1c3625183011101 0xcfa440c32d14f1 0x30763448abb9576 0x22b260fc55915b1))))) (q (q (q (q (w 0x1a1e31e8687081e 0x308615089131509 0x1cf2611c207054d 0x2f5c4df4c259792) (w 0x22b6456835911ca 0x5ca1cac61f0729 0x5c428341e183c2 0xf429149bf871a)) (q (w 0xf6421185d297af 0x140431f8a230712 0x30a650b8a22984f 0x309a573c60b15cd) (w 0x182c4c08a170be2 0x21545db4c278ae2 0x2fcc2914c2b9166 0x309e2aa8c2697e7))) (q (q (w 0x2aca4c9c4371325 0xe244764ab3899e 0x15e62bc81cc91db 0x1722552c59b1549) (w 0x21fc49545a38b46 0x2cc40ed85029257 0xd461a8889883b7 0x17c432089fd0399)) (q (w 0x27f60968bae9133 0x1afc28186e916b9 0x1a8c30289810be2 0x4a25aec5530ae2) (w 0x14fc53f4baf97be 0x24c62d7893094ff 0x2ff2616c00517b5 0x129432f4bfd8c82)))) (q (q (q (w 0x1e243df4c2f8afa 0x198c5fe86648f13 0x1a1c49847bf8602 0xc5e16583169263) (w 0x15fe2bf8be3124d 0x1efa493c21917b5 0x169c59f47bf8946 0x2e4e2c58b9297c7)) (q (w 0x1294218807307ed 0x9b25fec57d0712 0x24ac483426d82ba 0x296052847c9257) (w 0xb6613188f505b2 0x1ea024c0490355 0x1554606407b87ea 0x252626f894888fb))) (q (q (w 0x29225b6c61b16d9 0x17fc47d4a498c22 0x2a763038a9c91f7 0x2a4a588c61d1621) (w 0x183c4df4c0d8d5e 0x264e3548992937f 0x2a9257dc60115f5 0x182c6174aa58a92)) (q (w 0x2cde3018b36985f 0x26725a8c5ff16a1 0x14cc5c44c318a56 0x142e30c850a9713) (w 0x2f3a5c1c6211705 0x180c16b4bcf8c42 0x19c630c867085af 0x298a480c1551201)))))) (q (q (q (q (q (w 0x180c5ec4a638c06 0x226005808897b3 0x1efa444c2b11111 0x180c59c47bf8c16) (w 0x1b7e30e86de9673 0x30aa449c2ad1125 0x6045af4c2b8c32 0x2ede30c8bb696bf)) (q (w 0x2d7a03ec12f00f9 0x1a94563412f8c42 0x13444564b5f8c0a 0x159c2ec876c915b) (w 0x14ec29a882e9867 0x19943208578905f 0x822180c3010cc6 0x1a9454e45798566))) (q (q (w 0x30de3528628986b 0x16ea61cc5f50551 0x264448a41d983b2 0x14bc0d3491597be) (w 0x26460af8270834f 0xd8a61dc4cd14cd 0x6544a8492b9256 0x15641e44195875a)) (q (w 0xd646034c3d871a 0x11c4345435989be 0x106c2e584a703fe 0xc4c55585710aaa) (w 0x18f44c088e50b42 0x169453043138d22 0xd6a20dc4fd0a82 0xd6e5bd89310596)))) (q (q (q (w 0xe42238c6a3159d 0x1722253c3bf07ca 0x260421b88e50b42 0x15c431e86910626) (w 0x168626284f08627 0x20422e4c4211611 0x1184400881716be 0x10a427745cb88ba)) (q (w 0x4e411887a88d23 0xd8c49383668273 0x23a584c5b9124f 0x46e07a811b16e2) (w 0x2d7e26780850251 0x301e24c849f07b1 0x7322e5c4630b95 0x87c2dc41ff83fe))) (q (q (w 0x310625187b6987f 0x46e036814b0235 0x30fe1b18c3f06d1 0x2c2461f81c317b5) (w 0x24ae196892a9613 0x9ba5edc2630551 0x7441b44c3f84aa 0x230a621c2e504d6)) (q (w 0x26a2622c3270266 0x118c40b49a988c6 0x1bcc13481ac988f 0x5dc47742698e52) (w 0x2040474c498666 0xf9420283d8811f 0x6b446c826a9897 0x23663058a7e835b))))) (q (q (q (q (w 0x1a1a529c55314a5 0x17c44c046879576 0x26b451180f69303 0x130c55440f785f6) (w 0x2aee0568afa85f7 0x18aa626c42109d9 0x14bc4034c4f8566 0x1f5a404c82f1012)) (q (w 0x20243ec87d10a5a 0x1f662668c0a8faf 0xd9a417c909069d 0x732109c32b0426) (w 0x5f46154235846a 0x2db62c48b6c9817 0x5ca615c13306cd 0xb9c59e40218042))) (q (q (w 0x108c21783d8967b 0x2e760a98b9c8847 0x22cc42a8bef0729 0x89405a43958b12) (w 0x8a43608702816b 0x1b0620585ae8453 0x17cc381c4c908a1 0xba44854bef92ba)) (q (w 0x314e14c868898a3 0x16ba3bfc77f0c4d 0xd542058519110e 0x1a24342845115ba) (w 0xc7431785e90bda 0x19da443c4c90d32 0xa9c45c831f0956 0x315e2a9886298ab)))) (q (q (q (w 0x11424d8c59b1361 0x150428f4c598bda 0x31763598c4e98b7 0x3146099832d18a1) (w 0xa8a62fc607189d 0x88c5284c6181ae 0x22d645a84e698c7 0x96612c8b870c9d)) (q (w 0x5ea258c4b109cd 0x159c531417782ee 0x139e2db8a6282f7 0x13ba2dbc4cf0d21) (w 0xe5a267c4cf1562 0x181c5b943978a76 0x5dc457828e8d23 0x2ac612980ab015e))) (q (q (w 0x148428f80410331 0x2b5630e8ad496e7 0x3e251fc693147d 0x45c04f82cf01fa) (w 0x18fc45d8b1f1542 0x10fa550c49909e2 0x12641ea83d716b2 0x13b440b8a9d0c7e)) (q (w 0x2d6624c84f1029a 0x203c45d8117163d 0x12642788b5908c6 0x22ee56e83b8822f) (w 0x1dda5acc29b0a41 0x2a8422f477785ce 0x206c111836498cb 0x156c57488130fa6))))))))) (q (q (q (q (q (q (q (q (w 0xdc440a87f115a2 0x13b431482090b8e 0xb6c32f84f1025a 0x1f0c40788170cc6) (w 0xf5c5508c650da6 0xd9608b84990c7e 0x205c4a2837102b1 0x18fc24c86630872)) (q (w 0x203c37287e08b8f 0x2a8605684630172 0x2dac632c5cb101d 0x1f6c550852b1026) (w 0x3e42e38159112a 0x120416780fd0f6e 0x10e440a811709e2 0xb6c2768365086e))) (q (q (w 0x3e631f84990cc6 0x2a7407ecc47101d 0x182c1b280f90886 0x50409987a481f3) (w 0xb3e02082a8822f 0x1ab41b2c4c101f1 0x15e62bc8c47101e 0x205a2e3c4c31799)) (q (w 0x1b4c3568895989e 0x244c1504aa188c6 0x2ef41bf8c290496 0x97418386ad02da) (w 0x92e155823113d6 0x30c25e6c3a308a1 0x159c40980e712ee 0x150c0288815134a)))) (q (q (q (w 0x28dc3d48c270cc2 0x4b40ab83710be6 0x13d405d8451001a 0x21641d18a450dca) (w 0x301c05684c70842 0x206c30586ad1882 0xdc433249779642 0xf644b58c278afa)) (q (w 0x15e435689771522 0x26f4185802092ef 0xe242be83f70cca 0x3132010c6ad085a) (w 0x841ec830b898e 0x1e1431340218d5a 0x39c51b86d70a52 0x291437280bb001a))) (q (q (w 0x131c21088590746 0x310460380ad0272 0x8c43d480510042 0x18043e9857912ee) (w 0x2c8440d86110fb6 0x4e623488008043 0x1ab440788950042 0x863058aa10496)) (q (w 0xf1c522805d0019 0x131c37284210746 0xf646038ac28463 0x2914372800c8497) (w 0x131c09c8231071a 0x82440b85790496 0x2ad2118c6ad0562 0x9bc3c7889f0a52))))) (q (q (q (q (w 0x3640688251001a 0x26b40c488a30542 0x8c416d836d06ea 0x1edc3ed8601015a) (w 0x1844356888917aa 0x82440b8b211036 0x3445df42318562 0x8c412e824f0046)) (q (w 0x84158880f17aa 0x202a010c6ad1542 0x2ed433940239162 0x140c0f18b308463) (w 0x92e2638bcc83c7 0x1b94127ca370019 0x131c21083a3148a 0xdb619b8bec84a3))) (q (q (w 0x205a2bcc4c714cd 0x17dc22846d788be 0x202e20083d88f1f 0xf62444c4c71579) (w 0x2e244ac6ad06ca 0x1f843ed8c41015a 0xc1c16d8021102e 0x92c1ec48a38cc2)) (q (w 0x228a4bbc6ad06ca 0xf2c27f85290ab2 0xc2c2638037078e 0x17b40068b3307b2) (w 0xd9451489770be6 0xcc57f48a38d5a 0x197a4bbc3ab085a 0x15f432fc917112e)))) (q (q (q (w 0x1ab424f83ab12ee 0x36a44bc8a3001a 0x25de44b88a3800e 0x194e32985d70ca9) (w 0x195606c80d10019 0x2ee2533c2f31575 0x13f462d4a918992 0x2f1402088829543)) (q (w 0x9b6178826c8083 0x2b4255ac5fb08a1 0x1d8c2b74abb8d5e 0x282c38f456f8dfe) (w 0x2af62a085069417 0x288a077c2e901dd 0x2a141c2826384c6 0x18dc31a8b869587))) (q (q (w 0x2c86174836095ff 0xe025dcc22303f1 0x24d25e6c15505f2 0x5ec28249358282) (w 0x9ac137815b0bc6 0x1abc567417b85d2 0x23662b888d8989b 0x19ca62dc435161d)) (q (w 0x17fc3198611068e 0x2d5e1f08b56868f 0x256239bc737097d 0x164c39b49598992) (w 0x2bf62508afc98cf 0x4a420684111691 0x31a61dc84589693 0x27e2635c4010771)))))) (q (q (q (q (q (w 0x16245284c6d865e 0x144c52c851098df 0x31c60a7896c94b3 0x25442908ad912c5) (w 0x13c2639c6070a82 0x5041b44c7587ce 0x10e449d4c77844e 0x31ee06b891498f3)) (q (w 0x31f62958589068d 0x31fe12982e91591 0x16c2640cb870c99 0x320e291851f040e) (w 0x2eda605c52f1815 0x1c5438c87590f42 0x321e2a68a34990b 0x2b72644c4c715b9))) (q (q (w 0x4cc4db4add8982 0x20864d48820936f 0x238a07cc69301f1 0x26a61e288cd919a) (w 0x322e1fc858f1491 0x1bfc5c382f50c9d 0x13dc2618a0485eb 0x100e34c84f10806)) (q (w 0x25d202ac055011d 0x4ec329c65310be 0x4d41b44a0585da 0xebc4d84c8d8442) (w 0x323e230880c9363 0x2d6a148c17d0521 0x101c0464b5b8d62 0x69a0a8c151012e)))) (q (q (q (w 0x135458f41a78446 0x180c1748870880f 0x32461118b2090e3 0x115a47cc8f9177d) (w 0x2832649c40b081e 0x2f5c51a405380a6 0x25561d78954941b 0x2f5e05682f304d5)) (q (w 0x4f6176813d06d1 0x2c7a4c7c6af131d 0x1abc2764c958982 0x13f455e4c97884e) (w 0xea44ef4abd8c0e 0x297e27e8a5e93bf 0x94c09d80ad120d 0xbb430183291933))) (q (q (w 0x2b2e09a8aca9937 0x30624f4c69d13d1 0xcb446b4c198af6 0x327e10581cc993b) (w 0xaa2650c11909e9 0x14440ba83931152 0xaf453948a98a26 0x3296067800c9947)) (q (w 0x246a06aca4701aa 0x13da523c7190eae 0x17ac5aa4ca782a6 0xea457445eb959e) (w 0x2b6462c85e90746 0x20ca567c6990992 0x1d92419c133065a 0x146438147658266))))) (q (q (q (q (w 0x327a28cc5f315e6 0xb2c2e985d103ce 0x1e5436e878c993f 0x98e131837e8dbb) (w 0x1e721bfc60714a5 0x187433987a1148e 0x294e3598ad0948f 0x25960ba858712c9)) (q (w 0x29be2aa842f14dd 0x30a25edc33b17b5 0xee24d6c233135a 0x116258aca5d162a) (w 0x5240924c2981ae 0x2fdc3464ca981ae 0x19a6425866897ef 0x286a655c4050802))) (q (q (w 0x21543734a1b8652 0x1e4a373c5891166 0x198a656c5ff0c22 0x26b2657c6670b82) (w 0x1a5460e49ad8d56 0x17ec14e84588d2b 0x150c1038522853b 0x16b42d883a909fa)) (q (w 0x21364268a1a8b5b 0x28fa56dc43915b5 0x324c2094a3f8992 0xe2c03b83f68827) (w 0x167c26c89e0983b 0x26c629f89b093c3 0xa9263dc14718f5 0xf62658c26501a2)))) (q (q (q (w 0x2eda659c4c1098e 0x2e5225dca790976 0x190c5744b958bfe 0x2cd410588de976f) (w 0x13ba46fc63d0d12 0x16c21f5c3eb07e6 0xca41b343f38416 0x148c1e08abc996b)) (q (w 0x13f42ac81b1036a 0x6ec2e08c148783 0xcc00641bb8a42 0x7fa60ac09b0036) (w 0x36a0eec2cb03ba 0x1324228898b088a 0x156218805483ff 0x17ec1c98bb313e9))) (q (q (w 0x2ece06b845308ae 0x125624b83cf0929 0x232224bc3ad1775 0xfcc29048c9888e) (w 0xb6413f8297069e 0xa6c3624cb784ba 0xaa2362c25d04fe 0x32e60c98b3f0416)) (q (w 0xf641db8781196d 0x148c154840b0596 0x2c307825d09fa 0x27422285f30392) (w 0x9fa65bc4470146 0xb2e12e82cb052e 0x2a962c28aa507b1 0x141c28183ef0722))))))) (q (q (q (q (q (q (w 0xb6441e82ff04ea 0x724004860f09fa 0x111c05184450be6 0xb2c65b852085b3) (w 0x183c27e809d05b2 0xf643c083b68597 0xaa4205896301a2 0x191c00585230a42)) (q (w 0xb2c2fe864505a6 0x72c30784fd04ba 0xfbc55242d98392 0x9dc5a385070a06) (w 0xb64362809b107a 0x1904168864705a6 0x72416585fd05aa 0xb2e307825d09fa))) (q (q (w 0xb561eb8aa70c91 0xb663f882ed0f6d 0x13b4323c45b102d 0x320c5a183bf0d8b) (w 0x11ec32185b10d6e 0x17f416a83d908ea 0x271c491809d168e 0xfbc0f385750506)) (q (w 0x5b45a085070a06 0x97427e8193039a 0xfca16ac2cb0c1e 0x9dc34185030aea) (w 0xaa415285fd039a 0x97404d809d1972 0x148c20582cb0c1e 0x9de27e82d50a42)))) (q (q (q (w 0x5b428181e70505 0x18fc1ec43f38c1e 0x129c362447591da 0x290c1ea847b11c6) (w 0x17f423a86b70c92 0xabc06880a3076e 0x2fe44ca8cb90556 0x9dc1f981cd17c6)) (q (w 0xb5429185210816 0x13f4004800b0596 0x24da13bc60f04ba 0x183c0b889bf168e) (w 0x734224899e8597 0x2d1c2ba83d70506 0x5c44df8503076e 0x140216ac60f000e))) (q (q (w 0x15c444c8caf07da 0xecc65c85b111ca 0x65c2918521007e 0x2d04307825d092e) (w 0xece13b800d09fa 0x2cfc2d483b70a45 0x2d1c14188e50326 0xecc0038171137e)) (q (w 0xece307825d09fa 0xa0c2c282ff0399 0x140c5a3838f07e6 0x5c44df82d50a0e) (w 0x147c59f8197001a 0x183c12e84fd0a42 0x23945f442d584ee 0x18f42d3834f014a))))) (q (q (q (q (w 0x13f45a083b316c2 0xece16a860f04ba 0x5c44f884970721 0xf542c288e30a06) (w 0x13f432285fd0892 0xecc13b860f04ba 0x321f6c2d50b32 0x141c0128b47092e)) (q (w 0x97427e816d07e6 0x13b21f9c2770c1e 0xe4428085c10b86 0x112423c847307aa) (w 0xaa432382d30bfa 0x257c01f8963055e 0x13f424b81970a46 0xb5413b860f04ba))) (q (q (w 0xfb40e68277001a 0x11cc27642d387e6 0x170c2fe83d908f2 0x1614168859b0b82) (w 0xabc1c782830c8e 0xb2c2838503168e 0x7341698171137e 0xb54307825d09fa)) (q (w 0xeda165c3f30766 0x148c01f800d137e 0xb2c0c985a91972 0xb5413b825d09fa) (w 0xb463078a7c8597 0x1612169c3b51775 0x140c1ec82ff0b36 0x944f8838f0506)))) (q (q (q (w 0x9630784fd001a 0x9428381710019 0x64c1f981cd11ba 0x183c12e85230a3e) (w 0x13f416582d304ee 0x2fe432b8584804b 0x110c0e685fd0326 0xe3c14183d911ba)) (q (w 0x5c42838503168e 0x183c12e83f3001a 0xea427e82d304ee 0x961658025075e) (w 0x14220c9c44311f9 0x9de3078171071e 0x150c165c8b11001 0x16c2012c0250a82))) (q (q (w 0x271a16ac64907ae 0x183c5de82f702da 0xece16d897482db 0xed605880b30019) (w 0x2a021f6c7ad0f4d 0x19221f8c3f507e2 0x22221f9c9630396 0x2c1446743f582ae)) (q (w 0x11ce30885e30bae 0xcd43138a950511 0x297a23ac6170bfe 0x54c55144798a82) (w 0x37606e83628a13 0x128c305869311bd 0xd840ea864e8b37 0x3cc09341d585d6)))))) (q (q (q (q (q (w 0x11c6302847081e7 0x254a2d3c6970bd5 0x130c07c45c38572 0x17ae30588ec81f3) (w 0x171a323c14d16bd 0x180c5d145c78c86 0x1a0e30e8a7a8caf 0x31e2362c44315b9)) (q (w 0x181c5ad4781829a 0x1eb630e8c6c8f4f 0x5b2444c4d91955 0x137c5a4416d8682) (w 0x9b6301826c89bf 0x32a244cc1dd193d 0x136433448cf8686 0x23b60a389148cd3))) (q (q (w 0x3da189c5550625 0x14b41ca40f78d56 0x1aae27e8c72872b 0x1b72029c53500a5) (w 0x186437346dd8c42 0x22b630688ac8dcf 0xc6247ec60318a1 0x10dc4f4431986b6)) (q (w 0x14840fe8b7286b7 0x190c17d49158b9a 0xd3c4da42fb8d3a 0x267e36389e892a7) (w 0x17c432281fd0a41 0x2e540eb88e8938f 0x1e1c36585ff05e2 0x23ea4f4c77d1092)))) (q (q (q (w 0x17fc5c382f50926 0x1bdc3a083d10c66 0x2dac1c483d885eb 0x1f4a249c9df1362) (w 0x2b5a37bc8130a66 0x11b432846b18d62 0x2ccc63846358c6a 0x316446f474196d6)) (q (w 0x2c0247dc4c90d26 0xfda4a0c94110fe 0x31a203cc0790af6 0xa824efc00b01a2) (w 0x216a521c2ab177a 0x141a42dc60305e6 0x21ba52fc543071a 0x152437c4fd0a86))) (q (q (w 0x71450d405580e6 0x24520e2c13b0652 0x147c0b88167094e 0x14fc5e88a7f09fa) (w 0xae407444a78c1e 0x132c63a896c922b 0x28ae21e8a2a94f7 0x29f627b897116e1)) (q (w 0xee254ac1530946 0x13b45798451085a 0x1e3a551c5f307a6 0x222427a478f8752) (w 0x2a9e34c8a9c954b 0x2b5e27883e709e9 0x213245dc8bb18b1 0x1d743ac87190f3e))))) (q (q (q (q (w 0x94c483479f8652 0x250c387828895bb 0x20ae4158a9c8e1f 0x2b6a582c3b71905) (w 0x14bc4ce4adb8d32 0x2cfe57e8a28933b 0x2d0607a849b0901 0x3022489c9af1225)) (q (w 0x320c51a83d3000e 0x3d45fb4a3589fa 0x135c34440f58c86 0x57c18a44d78c86) (w 0x2d1e157862c862b 0xa92512c5e91449 0xe9c1e54b4984ba 0x4f6113813c874f))) (q (q (w 0x16362c681790a25 0x134434c88c115b1 0x2d6e4ca8a849183 0x2c4a11ac2410469) (w 0x17b445d4b138c0e 0xe3402e83cc9177 0x11442fb89a896bf 0x6d41f4850496c3)) (q (w 0x2e8e1c4889b078a 0x2d4e514838d16a5 0x1c1a58ec3291639 0x1a842e3470780e2) (w 0x73432288f49777 0x116428e868c8c8b 0x147602e8b4e88b3 0x4e00980171675)))) (q (q (q (w 0x1e2a00bc0350339 0x4d630b8327026a 0x28da0cec3d7176d 0x103401d478b8a86) (w 0x3de07b86608077 0x1f6a206c9ad1325 0xfec28842f785ee 0x10dc2a4899e91eb)) (q (w 0xc1e18387da933f 0x133626184cd07b1 0xca40be8473148d 0x1b1464483d888e7) (w 0x13f429f82d0935b 0x49c07f8a4c85a3 0x1aea07fc083028e 0x19cc1ff889117da))) (q (q (w 0x943ed41279082 0x25a64b4894a9677 0x251635982b31289 0x1ce25a7c4d30339) (w 0x1e9c40a4739915e 0x9b43848b36976f 0x29dc1bd8a9c8e13 0x2cde57c800c86f7)) (q (w 0x7ea5a0c4c51681 0x7cc2ca8181025e 0x273c0fd412f8666 0xccc0f985950302) (w 0x2b54389884283e7 0xa3c0f8818283f7 0x60e129861710a2 0x320f8c4d3163d)))))))) (q (q (q (q (q (q (q (w 0xaac3ed484384ca 0x9142b1851c939f 0x13244a9451d8562 0xa9c48988f892a7) (w 0x2a1247ccbbd0706 0xb364d7831b059a 0x2e52131c2631841 0x974166431b8efe)) (q (w 0x2a3c2e7854916b6 0x10dc35a802106ea 0x15241d48a368eff 0x9442d985d09227) (w 0x12a418549af886e 0x16cc542c3d307ae 0xdac0f385cf17d3 0x1ad40108bbd0682))) (q (q (w 0xdd4561436b886e 0x71c5f442338466 0x10dc01085cf0efe 0xdac11986b5070a) (w 0x2d6a119c9010d6a 0x13244ae868b0bea 0x6c592436b868a 0x79c16681710e7e)) (q (w 0x240401082630466 0x147421b891306d6 0x15544d741e78d6a 0x79c19d83411446) (w 0x244c28e86b506d6 0xbcc18d41e7886e 0x300c27b42338c02 0x1ad40aa897112de)))) (q (q (q (w 0x2064179879284c7 0xb36300881b0f6e 0x147401084830dee 0x244c50182630fb6) (w 0x29bc1ec433b886e 0xaac19d8a9f0982 0xb3219dc1e70d6a 0x120c2278a370a52)) (q (w 0x2a3427a84f717b6 0x280c19d83771446 0x1f6c489851d000e 0x98c54281e70556) (w 0x79e01086b5086e 0x29ba166cb190fb5 0x171c4a983d9047e 0x841318a8503ce))) (q (q (w 0x30620f3c4370d6a 0x118c4074263847e 0x79e40a81e70677 0xdd60cb8a7112f9) (w 0x19541bbcc9507b1 0x130454f451d84a2 0xcec2aa851c8b8f 0x23e23bfc1e7102a)) (q (w 0x158c5ea82630caa 0x1e4e35a80210562 0x15242e7836b0b65 0x71c11f8c190af6) (w 0x1ad4010890111f2 0x11f21b5c3d3086e 0x1ad42aa826302e6 0x19543c9836b0556))))) (q (q (q (q (w 0x20540f3877f0676 0x75c13541e79002 0xaae1788b9503af 0xdae19883371121) (w 0x20723bfc48f0f6d 0x119c408479388c6 0x1bd438e833891f3 0x1c7601f81288673)) (q (w 0x1922480c4651005 0x111454b845308f6 0xb4c32a89f104ca 0x9c0e4845d101e) (w 0x170435f85031662 0x181c5aa869115a2 0x150427e88cb004a 0x244e372880e8b83))) (q (q (w 0x13f424b82d31201 0xe345b0496f8a82 0x1dbc1cb88010752 0x203c11189750e4a) (w 0x25bc00687d3102a 0x1a442c386071226 0x150427e88cb0cfe 0x13842e08ad10d72)) (q (w 0x1f6c174814306be 0x26a21cbc45d004a 0x20622e0c3a9071a 0x13f42e04397872e) (w 0x244e2238a968b83 0x28c5bf496f8c86 0x16041a7864502e6 0xf641c48a81157a)))) (q (q (q (w 0x181c20d8be312de 0x994012854109fa 0x106e2c28b308147 0x203a4b7cbe30c89) (w 0xe3452f801d1572 0xe5c2a085cb0c0e 0x21d4632497189fa 0x125c1cb8971001a)) (q (w 0x324a43ac4fd0a82 0x148c64189718536 0x150427e80e91196 0x203463187c092fb) (w 0xa5420384650fa2 0x2cc42be83d90326 0x25f41d78963038e 0x13f446585870c0e))) (q (q (w 0x9434883970a82 0x21d4480886501d2 0x20541cb85cb0a82 0x1f841cb84710fc2) (w 0x9942228a96872f 0x150427e82d313e2 0xe5e1cb87f08fa3 0x5cc1e980071609)) (q (w 0x2a0455e88e303ca 0x21d62a084fd0c0e 0xe5c465c2b301d1 0x1bb45c843978fc2) (w 0xba411186330c9e 0x200429d87f11036 0x20543ed88190c06 0x7940b9801d1572)))))) (q (q (q (q (q (w 0x2a042b38abd02b6 0x232c3e980250a82 0x1bb635283648a77 0x2a042be83d91022) (w 0x11341544901875e 0x19141a7851b0bf6 0x240429d866b17c6 0x7942a084fd0c0e)) (q (w 0x115a28dca81157a 0x2b44074867f0536 0x13f42a0851f0a46 0x320c4b880e88a77) (w 0x146c291851f0a76 0x106a28dc54109fa 0x64c4b1853b838e 0xebc22683d916ca))) (q (q (w 0x3a414a829b12a2 0x150427e860715a2 0xe3c0748b59004a 0x146c2a084fd0caa) (w 0x64c64a86b8852b 0x19161c783d88327 0x192433fc6a51021 0xfbc2fe8b310392)) (q (w 0x19140068391088a 0x2b4407482930326 0x94465860705a6 0x14844f682950a36) (w 0x150428f83af14c2 0x19ec4b1419389fa 0x2cc43e881c7122e 0x150427e86070a06)))) (q (q (q (w 0x293a1c8cad1004a 0x20b425587c70266 0xf640f88b1f080e 0x1f5441387f50446) (w 0x320c0e389628fa3 0x1f443528ad90836 0x2b44649839107de 0x146c14a81930b0e)) (q (w 0x942a084fd0c0e 0x64e3f083971196 0x243439085e31619 0xba4301822312ea) (w 0xb343e988150fe2 0x24c09681530fb6 0x11240048c0906ea 0xa4c1eb84110bfa))) (q (q (w 0x1aac2d88a5505aa 0x106c0e381c903be 0x181c3528819160e 0x942a080e909fa) (w 0x1ae20efc56715a2 0x77a14ac81d0b96 0x30407341df87de 0x9ac17487b48183)) (q (w 0x30436a889f17ae 0x54c40787db059a 0x4ac0218093025a 0x302405283cb06ea) (w 0xf4c20784110bfa 0x295416a8293052e 0x7244b186ab0b62 0x78c0ad8027038e))))) (q (q (q (q (w 0x77c0ed85031662 0x181c14a86a51032 0x15040748ad109fa 0x298a021c0251196) (w 0x1a6440840938bc6 0x10e5688043014b 0xa544b186a50a75 0xe241c6800d0146)) (q (w 0x2544205803f076e 0x13f430380430536 0x2b442a088cb004a 0x25bc43a404381d2) (w 0xf541f48449079a 0x150427e860711c6 0x7940b9801d0012 0x28e55e80251502))) (q (q (w 0x3062e586a51039 0x1fc417489410f85 0x29c27780b70296 0x111c54b847f08f6) (w 0xefc00683d91192 0x181c1c4838d074a 0x3022053c7db09fa 0x19242fe84490012)) (q (w 0xf4c1eb841b0392 0x206440780a7076e 0x65c14d8293052a 0x148428f8a6108f2) (w 0x3a406080a30086 0x150427e860715a2 0xe5c0c988cb004a 0x18cc47e40258fc2)))) (q (q (q (w 0x181c62688108087 0x1f843488397004a 0x28e21a84f6804b 0x255422b85f71419) (w 0x1bfa053c3af098e 0x24c13740c185d6 0x4ae2478a048127 0x1f0a0c9c1331255)) (q (w 0x1eda0cbc81b01de 0x195443941c9876a 0x77e3048b4683b7 0xd41e585c514a9) (w 0xa1c4a88c87040e 0x30da0f1c4fd004a 0x128c65342938c0a 0xa5e1748aee852b))) (q (q (w 0x3b607686370591 0xf242928c4b0795 0xb361938ac88593 0x23cc05d8175144d) (w 0x258c0f142d59622 0x13f4012828716e6 0x1aea175cad10a82 0xafa0e1c5970386)) (q (w 0xa1c626862f0c12 0xdd63578547004a 0xe460e385b116e5 0x70a0d0c2530341) (w 0x19cc23683e107fe 0xe841de41c390fa 0x23fc0e18a62872f 0x18cc0d087950f42))))))) (q (q (q (q (q (q (w 0x70e30182e90c3a 0xe86012828715c5 0x2af20e1c3290385 0x26144cc43bd927a) (w 0xf2634788de877f 0x244a1d0c54f0741 0xf64006863f04c2 0xbac2f581950b52)) (q (w 0x153c27e8a87137e 0x20442a6886508e2 0x6563048ac70d4a 0x2a82175c45d101d) (w 0x19ca0f1c54d03c6 0x211442a828912ca 0x18cc06286230e3e 0x26dc3e143e98652))) (q (q (w 0x10b460e800c881f 0x2c1c207892f01e2 0xb6c602810f0212 0xfa465a8b9f025a) (w 0xca41d283ad076a 0x2ccc51b43ad8446 0x941d681e287d3 0x206c40788190a9e)) (q (w 0x153431682b90d72 0x1f6c0ca8609158e 0x1c7c16c8b9e83c7 0xeb619480c5140e) (w 0x10941468bed04b1 0x1c8442288551092 0xca431983610e3e 0xeb425a84b905b2)))) (q (q (q (w 0x18b415c822303c6 0x65440c86090a9a 0x1f6c40780c50c46 0x1fc440a881b004a) (w 0x18242a6862d0572 0x1f6c2a787d30fb6 0x6543578810832b 0x1f6c1758609158e)) (q (w 0x182456382eb014a 0x2963ed83a10fb6 0xce019803d0591 0x29f2051c1530145) (w 0x1184407419582a6 0x29412cc80103c7 0x5c43228abc8593 0x1a64232881086c3))) (q (q (w 0xe8640086090c52 0x2a5c33e83f316e5 0x345bb8261088a 0x18243148c9506c2) (w 0x153c0128287014e 0x2dca1d6c4fd15c2 0x2a5c1f986490396 0x34604826107aa)) (q (w 0xa1c3048a3509fa 0xe442c241cb804a 0x5c41b0850307aa 0x2b841d6844d0396) (w 0xe8435c8a35014e 0x153c012828709fa 0x10fa053c6090c52 0x41e497810700da))))) (q (q (q (q (w 0x1f6c2a080a5014d 0x119440040a78592 0x1cda164c0a50397 0xb2440843618c72) (w 0x1f6c30486290d4a 0x1f6c48a8541014e 0x1ac41ba8810814f 0x2940e5854f0a8e)) (q (w 0xef2052c0a70fb6 0x286a053c54109fa 0x163c5c342c98e26 0xe461738c9886eb) (w 0xe8624e84a507b1 0x13da1d6c2dd120d 0x55c1fa8b71180e 0x1e8438c8ad4877b))) (q (q (w 0x203c2d681ca87ab 0x2a1c43284710b96 0xfce2a082931022 0x25440d883cb0395) (w 0x2a1c1f983af080a 0xa4c3538811057e 0x203c2a080e915a2 0x99c2e58025050e)) (q (w 0x53c53d41b1814a 0x295452e83d887e7 0x62c1e585c5080a 0x2d0c4378ba30782) (w 0x9414383a915c6 0xf0656880e90a9a 0x103e1e082eb1021 0xb2631982c91621)))) (q (q (q (w 0x20543e986af17c9 0xb2451685870422 0x20640e182e9018a 0x143401280a50362) (w 0x20520e1c40f101e 0x70e0e1881b0b4e 0xc7c19488c11035 0x139c1644411804a)) (q (w 0x2c8456d881b0c66 0x504424871f0f52 0x20ec4618711108a 0x31462287c30822) (w 0x294174854d004a 0x203c0d8840f1032 0x294c1e087f10386 0xb260e581c3881e))) (q (q (w 0x45a1e0ca531021 0x1aac290812d047a 0x6cc0d781b510e2 0x29c1f88b6902b6) (w 0x2941298c09001a 0x2b8455d81c30362 0x9419480e909fa 0x181c2a08ad91036)) (q (w 0x5d45758794835f 0x7c2b381bb0c9e 0x5a455e80a70a06 0x9412982e9035e) (w 0x13f405286030362 0x2b6440d863315a2 0xafc3f886070a82 0x20641e0881101d2)))))) (q (q (q (q (q (w 0x99c01282870592 0x7e40781b1014a 0x2002012c32718fd 0x7e00f84610386) (w 0x9b45778ab10df1 0x118440040a584a6 0x100c61d8c04814f 0x146434540e98d32)) (q (w 0x6be26486990d12 0x25644448ca11925 0x22ea0d8c4c9147e 0x6ce2f48c5917c2) (w 0x1a141e9840512c1 0x1f6a0ddc19d15d2 0x18cc48641c38576 0x242c1948788847b))) (q (q (w 0x21fc28542bb8c66 0x114a164c32d1602 0x142a1e0c445019e 0x2b5419a87190f42) (w 0x100e1948c7e87e3 0x241a207c13b0f45 0xe9a208c2530652 0x104a1d3c3d91666)) (q (w 0x69a209ca2909b6 0x8d400c41a782fa 0xc1618287da846b 0x1f6a20dcbb10c51) (w 0x130c0ce42b98572 0x1324574443f803e 0x111e2f685e9139a 0x28221eac3d51395)))) (q (q (q (w 0x9f43ed44498aea 0x2b144348a6684fb 0xd6e2a4835a88db 0x1dec38c88551099) (w 0x11c630e83290f0e 0x286223cc4c7192d 0x180c364447b89ba 0x1276510871e88ff)) (q (w 0xd62252c9250fb5 0x2c5225ac9cd0be6 0x1f6a25cc3d709a6 0x316c497426184c2) (w 0x26ea273c647024a 0x2b462145198bd2 0x2ff41ec451b8276 0x53407d8c410b6e))) (q (q (w 0x1a9440b845f098a 0x13142658b71052a 0x1a9447586d6852b 0x13bc278843916e2) (w 0x3ec0a68c41052a 0x27404d899a852b 0xc3e18787da813b 0x1f6a0b5c16b0fb5)) (q (w 0xa043ed416382c6 0xa1614287da8503 0x1f6a292c83d0fb5 0xabc3ed427f84fe) (w 0xc0e18187da855f 0x1f6a141c2830fb5 0x215c3ed427b84f6 0x150641f87da8a77))))) (q (q (q (q (w 0x1f6a2a3c60f0fb5 0x2c43ed40b38166 0x153630487da8163 0x1f6a2a7c60d0fb5) (w 0x5943ed42b7856e 0xab615687da82cb 0x1f6a12ec25d0fb5 0xbfc3ed425f84be)) (q (w 0x59e0b387da85ff 0xb1a0b8c1710fb5 0x99c16142c784ce 0xafe13382be8587) (w 0x5ca160c2670581 0x9d43ed417384ce 0xc4618887da84eb 0x1f6a2c2c9190fb5))) (q (q (w 0xbf43ed458f9246 0x165e4bd87da85fb 0x1f6a2d3c71b0fb5 0x23943ed45b19242) (w 0x172e4d187da8b8b 0x1f6a2fec9970fb5 0x261c3ed4609926e 0x183e4d587da8c1b)) (q (w 0x1f6a31bc9f30fb5 0x27ac3ed43838706 0x19264ed87da8c7f 0x1f6a33ec9c50fb5) (w 0x23843ed46859496 0x1aae54587da8d23 0x1f6a13cc2790fb5 0x1d3c3ed46b1964a)))) (q (q (q (w 0x2de13380b68d77 0x1f6a364c26716f5 0xd743ed46d5974a 0x1b5e4a387da86bb) (w 0x1f6a389cb7d0fb5 0x22b43ed471b9126 0x1e264df87da8e9f 0x1f6a18cc2670631)) (q (w 0x99c18b43138626 0x78613381e0862f 0x1f6a133c5c30fb5 0x9dc3ed416d82da) (w 0xed61da87da84ef 0x1f6a2e1ca430fb5 0x2d243ed44a7894e 0x1ed651287da8f47))) (q (q (w 0x1f6a0efc1df0fb5 0xb443ed41c98392 0x1f4647887da85a3 0x205c3eac01f1025) (w 0xb0c23481e68fb7 0xa0a161c817033e 0x1d7437981a902b6 0x36c1c9809d0a2e)) (q (w 0x17d4579858708a2 0x1a2c02885e90be6 0x55c1b787a90d12 0x5f423488011526) (w 0x273c17b87e10696 0x71c34e85b50586 0x184c2648a09047e 0x6a640b88130a66)))))))))) (q (q (q (q (q (q (w 0xdbc3f882d90ecd 0x17cc6028689063e 0x2a4c42c899b025a 0x17fc34e84c9153e) (w 0x204c29986130272 0x15ec13b423f902e 0x1a242f8864307b2 0x254c14c800d155a)) (q (w 0xb1c16280d101b2 0x13240cf823f0352 0x12dc1b541a98d3a 0xffc39b423f897a) (w 0x9de31986731082 0x1dbc3bd88551915 0xe241fb42c38f06 0x574135434b80e6))) (q (q (w 0xa3c6248b9686d7 0x2bc4c843f784a6 0x23bc19783f687ff 0x14c1fbc15f02ba) (w 0x1c1438588450de2 0x145e3d68a5a80a7 0x1cdc198833705e9 0x1dda17ac4b7097a)) (q (w 0xc642e243318c02 0xf1c27f868710ee 0x13240ff8037074e 0x10841e981b106ca) (w 0x111c3868a3f0816 0x2a444ac820b0d26 0x56402d8aae806f 0x25d423f87208363)))) (q (q (q (w 0xc664ca85ae83ff 0x67219bc60f166d 0x13d45498b3316d6 0x17745da419d8992) (w 0x30616f80c0874f 0x1260bb80490009 0x5de261849b0a11 0x24a1e9c17d11a9)) (q (w 0x24e301889f1092 0x1152205c09b01b5 0x26b406d8c951452 0x189c23f877c888f) (w 0x13fe05682f30987 0x94c56a886910b5 0x7423e83768a13 0x127c51446f18e7e))) (q (q (w 0x15b45d044998932 0x31c21e7c4bf079e 0x319a2b6c4370d6a 0x32b41a38ba90912) (w 0x1c361e0800c8e17 0x200421b8af916be 0x14ac37b8531102a 0x14c628684cb0a52)) (q (w 0xbb438584911959 0xc6c31a8b568e17 0x189c3be8849195a 0x1d8c1e747778bfe) (w 0x1c2c3bb80c10e96 0x1654394884903aa 0x1e1c3be85890b26 0x14c431383471752))))) (q (q (q (q (w 0x44427085ff0c66 0x446194861d0896 0x27220eac14b09e5 0x1c64459828b0bca) (w 0x1f6a1e7c7870ef6 0xf62298c80f08c6 0x25da2c9c57912d6 0x1c2e4aa8859088a)) (q (w 0x1d2e1d4842d0f15 0x1b8457d82ef00f9 0x2b543888717113e 0xcd43db80bf1632) (w 0xadc03083c680fb 0x153c183827f0dd2 0x93443980a100fa 0x1d2c44b800b088a))) (q (q (w 0x10b440d84ed0956 0x301c1ec88fb07b6 0x1ea42c981550e16 0xea45b587c3077a) (w 0x204c35682870e82 0x2852005c7db0a62 0xa0c24082db0906 0x130464a809b013e)) (q (w 0x17dc125844707b2 0x140c23e85f10bf2 0x158c143854702ce 0x18608885ff0ace) (w 0x1f62fd8261088d 0x7241d580570ef1 0x59c23e807d0506 0xaec16d82ed0a8e)))) (q (q (q (w 0x200408887c30266 0x18945bc84691022 0xcec2ff866b050e 0x2044099833b00c2) (w 0x124c409406188ce 0x204419d80610137 0x11d2030c7c308ce 0x124c40986f702fa)) (q (w 0x119c40880610fa6 0x18619d87c3017e 0x28619d811111f1 0x136c62c85c101a9) (w 0x20041d48b430b5a 0x192c33588150a6e 0x24a424987c30a52 0x1e845bc87191022))) (q (q (w 0x5d42c383471436 0x204c09c886f1686 0xca419d86330c4a 0xd1a050c0a10223) (w 0x143440a89830a56 0x11a4030880084c3 0x1f0c09980bf004a 0xca408882610c2e)) (q (w 0x843f840258142 0xccc40c88110fc2 0x16b45a140618656 0xe4c2878a408143) (w 0x9862648aa48223 0xdb215dc61117d9 0x18841e742ef8c22 0x2f745e7436d82fa)))))) (q (q (q (q (q (w 0x1dec1b688b3063e 0x15cc2aa85008757 0x181443043bd8712 0x178c57683a6878f) (w 0xe9a1e7c329148e 0xf6e38a8a470eb2 0x10b619488f30b12 0x111e0be8329148d)) (q (w 0x2e0a23ac2e91265 0x193a1edc17d07b6 0x163439d44818bc6 0x9bc0ae815f0bca) (w 0x8545f344c184d6 0xb3e01f82ce842b 0x1712287c5ff0c99 0x16fa298c65b0b46))) (q (q (w 0x1a7455645378ec2 0x168e0b582828b27 0x13b22e0c60115e1 0xc40c2464d9666) (w 0x61616e8c3e8063 0x43a16ec32b1785 0x23a232dc06d0166 0x1b141dc41d183a2)) (q (w 0x2a8c40546e192ae 0x1ba62f9845109da 0x1bd42f0872d14b1 0x1bd630c89f90ce6) (w 0x18644ec81eb074d 0x7c1eb86e083d7 0x1b860b8828287af 0xb6477802d10a1)))) (q (q (q (w 0x167e514859f0cd1 0x132434980f90c99 0x127c2d283d88c9b 0x206c3268959006e) (w 0x1ab41438365081a 0x1b4c60f881686cb 0xd961b2881b0676 0x19942f984e908a1)) (q (w 0x24451440d8cc2 0x13a6222824a8013 0x21646388009112e 0xa1c2be88950842) (w 0x14ac00545a58d5a 0x82440a88170172 0x19641b88b1901ee 0x316420682db060e))) (q (q (w 0x108426385790616 0x169418686ad0746 0x211456a87c28017 0x2c6440b8afb0e0a) (w 0xb6c183837114e6 0xfcc24f896b0cca 0x1694186800b112a 0x2e19d83650d5a)) (q (w 0x2c40b86ad1539 0x2aca07bc2590017 0x1f0c18f80bb029e 0x211456a8b83051e) (w 0x269440d89430dd6 0x5f43108253102a 0x1f4c343880107ea 0x2c3568b13057a))))) (w 0x51f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222652312633348),(4,100066162565253),(5,1139534414273323063),(9,299617157098853695484477120517),(11,1035927981531652233),(12,7674638256168252850309),(15,2040039),(16,139103321989303),(17,16644636792),(18,572025880273494071),(22,11437512784544503603207),(23,108203214755541699262603271),(24,21460573363691889757585447),(25,70126220915305778919956615),(27,631425893449107672498221686966),(29,126457260597391),(32,140203907670151),(33,4686036004053637832735),(36,551306617957315708254927436968549486313476),(41,6267579039965456684293282771312678),(42,61964864567030738534408327),(48,572025328839942191),(51,109962438246537),(52,1080969475564830864),(58,56825896815999337094086789),(60,72845898136035275568423069),(61,130302598054029),(62,557138004968402315688916795444),(63,9408852905718483189919),(68,68010157747890537482051728),(71,62870046294216368882516103),(72,62870636581021727692275848),(73,126035128867268016761905172),(76,38388006967746290789048373),(77,1085491219684466790),(78,1148541614467227795),(80,9372026980363044241609),(81,9445746396615486447761),(82,51513832128344090136407327488354926633),(83,1638487),(88,86321663205428),(89,86321663090740),(90,10920981455571303825425),(91,10470203445),(92,4464580473187998277652),(96,1842040971433844782),(106,1040453574142976132),(110,11806208975238779297813),(116,9408960997607634895005),(117,2576175540341064627155384631164976),(118,562193327975765808330108961174509393772562),(119,4686035998006323879967),(121,67102393593621030745907342),(122,5172608729671458909241187981582493),(123,1139534415145738295),(124,140204712927451),(126,2031830),(127,4888610422728648514998616997470353),(129,2535600817613557656686692804059165),(131,326707630253518710233325391745822972084357),(134,7564052382712138514580),(136,767589927672524290240012599351),(137,139104932995273),(138,886400735277397600362601693191),(139,86871082803233),(141,557121078272726585324201902213),(145,314474553079800153585719427120),(147,519972560685230351204896658078686977146924),(149,37783101313559910500605981),(151,70622499146272975151635090492348579887),(154,299616552525263421529078882321),(156,1638521),(158,11806479219254303629329),(162,11806425167262682431505),(168,62569032400989367489888392),(177,95119098552372),(178,92919806599220),(179,11342749748),(181,95118829854772),(182,106115691372596),(184,11074052148),(185,774711505958502453),(187,9408924968811823866001),(189,7708078290576763779688409084633108),(193,51510039263260711473697133034555457540),(194,11363716802699946532884),(195,30829748429675369062522886),(201,314471832295536066892524675092),(202,9445746396616157536401),(203,9371657626911563587637),(206,9445881507353758081184),(208,8782575547291691768124030245576745),(211,89464680079549716725309476),(212,5172628540036928654206339287851049),(214,257509664014224383754369138696),(215,77078208528443739909718206),(216,515043812170929262312792752261),(217,77380661398322226495414472),(221,5192928284126414261219557172297884),(225,136901614182452),(226,38387896273750158593155101),(228,81922609283100),(229,1638497),(232,93091568025197764837515309),(234,77380144799411770892738717),(235,11363685274753373151252),(236,111225344864159680141066285),(237,8523364151435908800644),(238,12819341489),(239,136904768413748),(240,851272699623800885),(241,1753161),(243,8301904128510815764552),(244,292173496529775496914805170198),(245,945894393560854487196821233711),(248,140202431144086),(249,8620969961438410985317472563249199),(250,115457101795695838296924199),(251,11363739315200122454036),(252,314474553079777614144354091056),(253,4686035996356385349663),(255,2535581002713029497046704324870164),(260,139104932864184),(262,131957436235919),(265,11806488200064071442464),(266,111225344837137533896089641),(267,314470018906806646047871598609),(276,33852062992223840661471248),(280,7748766872050815134043690043424806),(281,314474553374993096960435986461),(282,72845455315073572302602373),(286,38388006945207401125904416),(287,4685900878472496381983),(292,8855301943827497287845),(293,1013428127752904905),(294,118210788761747),(295,8560226109437932355718),(296,8560302678328783478967),(300,1753288),(302,12282388532),(303,12550823988),(304,9445881507353758130336),(305,77380144830927622167339181),(307,136904298733620),(308,8782540869556344792471200375939080),(309,1387141674136010772),(310,11363757328498919055401),(313,115759001155155279460712518),(314,103916265316404),(315,63473212974270073368504562117532696606),(316,76473265944736015861325876),(317,846777896022474804),(318,9002857885867223064628),(319,9002857885867223187508),(320,9002839868169239298100),(321,9002857882567748780084),(322,828757449729155124),(324,1396149973036613654),(327,42041886243827278825565214125257580597),(328,93696104915636158239940630),(329,139104932921569),(330,1139534411454455953),(331,11363757335096324431892),(334,8191322751510859112615),(341,940927521831035346569444827156),(342,101717107875892),(343,136901614297140),(347,106115288604724),(348,136902151184436),(349,115457101795697490987040815),(351,864792845495894069),(352,1116998273120780341),(353,933445177628180507861923258416),(355,1116998273120665653),(356,38388006967746290789089311),(357,2031816),(358,292173496529775496914872295446),(359,896320791733747847),(360,132506654711860),(361,8560329705974398378119),(362,51512290927688938728386912515430735925),(363,14020088513050473570349),(364,105563586273341),(366,14093884491595489222703),(373,1753185),(375,115457101795697490986917919),(378,517250301749860366105474223117976751038495),(379,106115557081140),(380,106115557081245),(381,1148550411634614491),(382,103915527053364),(383,139100906020916),(384,77380587606848379209236637),(385,106115557072948),(386,106115556941876),(388,9445881521098324426911),(391,103915459944500),(392,139100905906228),(393,1148557009375273012),(394,15089675365617135403014),(395,7084410015748688412725),(396,72544367756486159990448306),(397,314474553374993101358751350844),(398,1148554810553540792),(402,11437445232199360462895),(408,314473343821745462803484106781),(411,68010010358585532997468212),(412,19345137664825822487609374),(413,1753209),(414,106115691282591),(415,140200686117036),(419,4686036011203483729982),(421,71334740861516989435453585),(423,140200551833772),(424,140200551743647),(428,1148555357825917087),(429,9408924972110761762992),(430,76775792385399869672685620),(432,314473947989642491072568983582),(437,11363464594522804396052),(438,113945095885355379990126633),(442,314474553079813667132507897902),(443,1013428127484444822),(445,136902688120993),(447,17114800369),(449,869299193969295412),(456,4279937393164946939933),(458,124826276857168573095288894),(459,446504633550722663928413208842008329781254),(462,31133160660864922755940356),(464,139103053660317),(467,13208422760010325221414),(469,7647102322954005687761189808300073),(470,287221736446438968159098896404),(472,999917328669073543),(473,11806767449630455439392),(474,86321663098932),(478,1099010815397830857),(479,8560329705973928763527),(480,122060220391571),(483,1148557009912299708),(484,9408979025203170099420),(487,38387453524891682856165414),(488,224306412503116),(489,2576175535806817837663254319800352),(490,4685968444011242233887),(491,1121520016971981000),(493,314470019275912664308439752745),(494,933444573054567718107344601165),(500,8560302679977648242821),(501,1013431975707672717),(502,1080969473349263401),(504,38388006967746290117943327),(505,9445746393866707673247),(507,767561212105387863428523409445),(508,13577312602189103489072),(510,33550864658584844682444804),(511,11363716796102272688133),(513,314474553264073912597447180310),(515,120410952949910),(516,118211594543254),(517,819742003734683782),(519,85771571175457),(520,314471831225602389870454767636),(521,539806844529100977525486698641),(525,9445854489604754432150),(529,132505782591689),(530,1396180210076278806),(534,314470925970277376929588224038),(543,9445881520549575532763),(544,1787978535861379090),(547,314473646274736963220765335593),(548,1148550412037243073),(556,5172633488774476053746941877870742),(557,15034138745),(559,14362935417),(566,309521584181099266069793857565),(568,13909417049207180025878),(569,314473344043282059563471659049),(570,309520675531379683284700413984),(572,9187564039927376830671),(573,9445881516149850865823),(574,132504910110884),(575,15385147558008749203476),(576,14020088509751603200051),(585,1085494518890553545),(586,1567320846489067548),(587,8560329705973458854023),(588,9335065932723656401095),(590,11843381721201604542526),(594,1121500773102043188),(595,8892402629997193773108),(600,106389051208812818512216095),(601,111225344864159682556985361),(602,9408807865324699771039),(604,1148544363515273416),(605,63477898356985088577031112086896042078),(608,3992252638021494115669297917526191455655329798),(609,2535600817613557656701536076996628),(614,140202833862860),(615,68010194853064910488985750),(619,1153061707037786271),(623,77076954032733892203765910),(627,557140120071893146995522715793),(628,1013428127551529107),(633,77380144799411770892746909),(637,27381252195),(639,309521584181342487390324170781),(642,129757942939812),(644,4686035974915774210077),(645,14093884498193834369086),(647,14020088513051010891868),(651,520002966816169035266385572311188799373316),(652,138004548583588),(653,11807303351597028188189),(654,70125999540867744992256132),(658,855785096552300596),(664,5132046388157991812474359244103732),(667,61147003104702867231287880841762832428),(669,56825417196149820548546612),(672,6936804526965497307188),(675,2007092),(678,16712114228),(679,16980549684),(694,8892344071655152689311),(695,4575283464424686731308),(700,9445746393866841956512),(703,9445872504003532390573),(706,9002857885867558862900),(710,886400735609443500039457857577),(711,1121499673590530100),(713,1148550411231813822),(715,846777894210412596),(717,1148557008301703325),(719,633902378027427679816402960585),(720,9445746396616425996447),(721,73751411773999945809436724),(723,9445872477611964604468),(726,9372026984761090752713),(728,9002839868169843277876),(731,8302025738897511932049),(732,1819524072808636460),(736,93091752515155400356765716),(737,7121267469051774681140),(738,139100905914420),(739,77380144799410672321093833),(740,8302025738900263403679),(741,9408668240540165390388),(749,76473561164703735578198173),(755,126035018231867610875183154),(757,1139538264241840329),(766,828762948495392820),(772,828760197904244788),(774,1022420481855488052),(775,968361341596360756),(778,136353804632183),(792,1153061707239112827),(794,14020088509750731038780),(795,16442687540),(797,77379554359465331444269213),(799,1139516820879081524),(802,119860593467525),(803,8301967182756440096913),(804,614092011044941602134019964980),(806,9408979012007419896009),(809,309519165960660268824102510624),(810,118209782145156),(811,1711436585125765173),(813,66497856775238581174181940),(815,77380587570808036982833302),(824,14093884496543895789647),(826,8377402724799867251619418779992086),(827,1720444884026638398),(828,38387453479834795660148768),(830,968380035038961716),(831,141304224751712),(832,77682892853217634901483670),(833,1720444882952609847),(834,9408807852679107960884),(840,828762948361232436),(842,1148557009979424961),(853,828760198508224564),(856,828762947757178932),(861,1139543211976663092),(862,218254266122244),(863,1121526065158439108),(864,1080995317645107374),(865,3318039),(866,123709756727431),(867,1148550411634352305),(868,864795044049289269),(869,3547445),(870,11400619292548458135574),(871,3318029),(872,3547409),(873,16980549752),(874,855784545856962612),(875,9408623198495705374772),(876,3547417),(878,115154243070420634778779670),(879,4686022490505305563183),(880,9002857882566674915380),(881,3252517),(882,122060220588179),(883,124826276857169123924820030),(884,633901168695811224612172939479),(886,1139547610023682263),(887,3449129),(888,72846082635001760146702469),(889,3547433),(890,4259929638372505559577604093013725535137021996),(892,217707194990636),(893,1824027674583752780),(894,222105241501740),(895,224854020571180),(896,3252551),(897,1148541614467727558),(899,72845455256526777952116878),(900,37783433282871452972195881),(902,999917325447643268),(903,279796514062347898620161081366),(905,103366375317556),(908,3547447),(909,77076068480920418014887988),(910,67102725648525156399825031),(916,3547457),(917,8523251547150365327510),(919,299617157098853693286259228704),(921,3514697),(922,38387859407305049750503455),(923,29017724957496355706208286),(924,38386973868998525683163140),(925,6247269378149671555080554283057156),(926,6247269378149671555080555692457990),(927,1085491218744410245),(930,113260906021007),(932,9445818464106941522125),(934,3514721),(935,9445881522747591614516),(936,9408668240540568223894),(937,124825944802264998271008838),(939,3449191),(943,7010591510958058078358),(946,1441221704109391903),(947,299617157098853693286393544736),(949,2576175539736601708340871393149008),(950,2393604140929220610521119093817382),(951,3481969),(952,299617156655956188533887336477),(954,124826092412252981700476978),(959,85770296369245),(960,8302025743298309906577),(964,1044959371853865012),(967,1040456323392266441),(968,299616552193046385068060434461),(969,123159664599136),(971,1144045712428294318),(972,287221736372624968617094840352),(973,51509674068472335439780080278497828868),(975,108505778314892924187762710),(977,828762947891413044),(979,16712081601),(985,440756830163169145189180882972),(986,1130504672546816052),(989,9298194926832661831741),(990,5172583969358076896419974768468118),(991,1153060607928680605),(1000,9002880403865360244788),(1002,2039910),(1003,1080990367829262441),(1004,1148557008704381135),(1005,983142),(1012,76473782561670216627486877),(1020,14093884498194169970750),(1028,1080990367828746281),(1040,136353804779640),(1045,1121506816456130624),(1047,633902378027517761154866208951),(1049,1950128462002257951),(1056,14093884498194169839678),(1057,100617327526020),(1058,3383607),(1059,4686035998005652668447),(1060,3416445),(1061,1153061708313116883),(1063,123710025072799),(1065,1148557009912430812),(1066,3383679),(1068,1013428127551529110),(1069,1387177408264028189),(1070,15905816688),(1071,3121473),(1073,139104932995304),(1074,140204713124072),(1075,111225640025578959729721392),(1077,9408668240539762811030),(1078,9408807852679108116639),(1079,127008023060646),(1080,37781330218939061262123040),(1081,1040449725517078678),(1083,9445881522748867313852),(1084,999917328266420359),(1085,1148536115969646727),(1086,14093884498192558989367),(1088,115457101755155197461012511),(1089,140203907670182),(1090,38385793097219529056239648),(1091,77078208514932941027475639),(1092,1153061706769506511),(1093,2393604140929220610521119093997616),(1094,1139543211977179324),(1095,1153060607593250928),(1096,3320765255823988736044),(1100,9445818460806795747517),(1101,1044947826982305928),(1102,105015844151461),(1103,3416373),(1104,968389382095757447),(1106,1724914395571945504),(1107,31131979875570177766735876),(1108,59487313999912299240833095701996822626),(1109,3449209),(1111,218256749289476),(1112,2031689),(1113,3383655),(1114,1010265461698397453190494371872),(1115,9335137999664684212432),(1116,8191322743814277611670),(1117,9039940546092196282568),(1118,72846562326919316090921136),(1119,314474553079777614144353992736),(1122,11400650854583918886972),(1123,309521886338902304169849552916),(1126,76171329727821077353734340),(1127,67103315957858958371430554),(1128,16711614633),(1129,141303955308608),(1131,314474553190408538990710325280),(1132,139104396042404),(1133,257511175503540295367743766536),(1134,9003029041897000100018),(1135,9445881522748867199196),(1139,13614165527149926465572),(1140,11363716799950899028004),(1141,1139531116677685405),(1142,67102135271649454511538321),(1143,11437512784544503603238),(1145,11437553318590417379366),(1146,886400735498763035597200941135),(1147,8560226109437798129797),(1148,1835129),(1151,14020097521899197399100),(1153,17181909224),(1154,9408965508355497320607),(1155,287221736446443471758726266900),(1156,9445818464106941382829),(1158,37783433354935644281241632),(1159,114852565098911132782436397),(1160,9445602261634255151261),(1165,7261870196599025378302320429162534),(1166,75566055071195379098968221),(1167,9408830389920510238877),(1171,122113314206227216940310560),(1174,1148548761561579679),(1175,927853684095951003),(1176,77380661434356521609183406),(1178,1441187618913329169),(1180,19647332212727234408218646),(1181,8302025743298779676831),(1183,1441220604597764125),(1186,1121520015763841207),(1188,9408771818932743168154),(1189,14093884496544566927454),(1190,76775644847480476873851038),(1191,127558852591782),(1193,77380661380305078736838828),(1194,1040455223410835663),(1195,123709756727494),(1196,1148557009174143191),(1197,118210789040275),(1198,9408965501208202059959),(1199,896317493198864519),(1203,77378373727311667630702749),(1204,7748766872050815147554488925798470),(1205,9445872500153832251552),(1206,9445746393866908729503),(1209,8523251547150365376687),(1210,11806425149670160670752),(1212,9408708773487305965734),(1215,16912425077),(1216,1153060609002856636),(1217,131956831412335),(1220,9445872500153832145056),(1221,1148541614467629206),(1222,6789226075723526119559),(1223,136905372737720),(1225,1139543211977023664),(1226,1076461478293684399),(1229,1148541614467727510),(1230,111225861386506744732450857),(1231,9408924972110761763009),(1232,828762948696850495),(1234,131951059410985),(1235,6494006103054195196039),(1240,132506655056079),(1241,1697892797807722528),(1242,9445881516150320775340),(1243,4686035992508765700127),(1244,1080973869852729385),(1246,9445872506202152796324),(1248,14093884496544566927422),(1249,1396180759832092691),(1251,77078282337941882249027756),(1252,108202698242201285109932073),(1254,1148536116574019785),(1255,106115288719412),(1256,8301940153461960220805),(1257,11437512784544503578655),(1258,968387732626989206),(1259,14020088509750529458235),(1260,14093884496544902029359),(1262,1040453574143393993),(1263,569519521387309359252769267859),(1264,1148557009375387855),(1265,1148557008301383839),(1266,14020088509750529499195),(1267,11437841578103627202598),(1268,113945944534689999508381741),(1271,9408924972110828986569),(1274,7932955736241568268447),(1275,118207567093831),(1277,72845418376549429549342860),(1278,1441256894924070972),(1279,1148548762098712766),(1280,968389382095954055),(1281,139653412757623),(1284,1148550411030372524),(1285,11843381719552337100862),(1287,7261652348470038079608838326902822),(1288,122060219670551),(1289,8560329699926614810760),(1290,314474553190408538990576066592),(1291,1153060609002537147),(1293,14093884496544365289527),(1294,122609975935006),(1295,945856316234855744563084771390),(1300,981902929958609095),(1301,72846082454832482526281868),(1303,1044947826981871749),(1304,968389382498754719),(1305,8560221605838304977032),(1307,1044949476249747589),(1308,1855518784765689888),(1309,255035295425001063863829135382),(1310,1080995317645164735),(1311,77078356133924276428005582),(1314,999917328266616967),(1316,14093884498194371297374),(1318,72845455265533977341075596),(1319,38387453479834794720493599),(1320,4685968444011913281567),(1323,11437512786193771020319),(1324,59489565169092874325779411905010057288),(1325,6287802010311564371225781291073540),(1330,1076486768202145926),(1331,11363757365882650009629),(1332,9445746389468392456351),(1333,15680241429891131244592),(1334,1085495067304034468),(1337,139104932602040),(1338,139104932995256),(1339,16711753912),(1340,14093884491596093440062),(1343,1099010816069132452),(1345,52896666541324006669254792),(1346,77380550627777544346738844),(1348,77380661294714143680905388),(1351,77380144848956865694474416),(1352,1148557008301646014),(1353,9445818456959444656288),(1354,9445872500154502979729),(1356,9187491980684071280800),(1357,11806208971389683367967),(1358,17181909193),(1359,9445818456959444811977),(1361,633901168695811224612172914893),(1363,140204444491977),(1364,9445881521099398504670),(1365,1153060609606951132),(1368,8052884171139521842748726696026133),(1370,122060220711091),(1371,9445881514501254660255),(1375,1148554810553671881),(1376,9445746389465640984721),(1380,292173496603584993957834391574),(1381,11806208975237504294929),(1382,140204444623080),(1383,77078208559972786263220425),(1385,136904768757953),(1386,1396185707164639263),(1387,1153045214564819104),(1388,1148554810553598177),(1390,287221736446443472858439221268),(1391,11806353092075787255839),(1394,1121530463808979169),(1395,1139543212446990500),(1396,77380661420845722727334094),(1399,11363757332347545362452),(1401,138003609215111),(1402,945899833727092297571810943031),(1403,292173496603584993958035718175),(1404,1013428127148531847),(1405,11363739317949035880468),(1406,8302034745000006516893),(1407,4612240023311276949550),(1408,1441221704109490207),(1409,9445881507354093740240),(1412,122113314269304000203890720),(1413,11806488200064943972400),(1415,8302034746649542385821),(1416,11437553318590417379350),(1417,16712081633),(1419,111225344864159681416273961),(1420,10469416981),(1421,77380661380308926490812592),(1422,96718751479049958212427805),(1425,140204713058524),(1427,9408663734191356371094),(1428,1148550411634532553),(1429,11806479192865823432736),(1430,1144046262788145329),(1431,38386715538020300621275180),(1433,123709689569481),(1434,77380587633871626241040558),(1436,15385147558008279416877),(1437,15503646772),(1438,11806208975238309601309),(1439,557140121105158536195325821085),(1440,9224385467181551575197),(1441,130857387614409),(1442,11474446838078146199614),(1445,138003609215126),(1446,14094316844858177626215),(1447,9445881515601102069975),(1448,13872514559911377379369),(1449,4949482415781588556917802401857669),(1451,4021822604766240948252),(1454,1139547611097268412),(1457,139650191532151),(1459,9408852905719624155286),(1460,1040455223410417811),(1461,1040455223679312073),(1462,14093884491596093415511),(1463,38386900045993434027507756),(1464,123709689569425),(1466,141303955292272),(1468,2031713),(1472,9408965508355497320620),(1474,1153045214564450385),(1475,37783101318059662709833774),(1476,89464975227449398050234376),(1477,314473344264642967556124303389),(1478,1842007985816510510),(1479,31131795439656287464644612),(1481,34156250045217882449068076),(1484,11363757363134139375652),(1485,14093884494345342033979),(1486,8302034753246343700625),(1487,11806425149670295044137),(1491,14093884498193834369118),(1492,4686036011203080994878),(1493,11806479219254303899693),(1494,11806479210458210877493),(1495,67102135271650004401569934),(1497,59487456038678643604649163526769541223),(1499,16711688304),(1500,314474553079777614144354091049),(1501,1148541614736023735),(1502,106115691372716),(1503,7121271975400583823510),(1504,11363487112520941248532),(1506,140203907670214),(1507,1035923583082487951),(1508,11363433064927097757716),(1509,9445881521099398504638),(1510,77379554359468630516023453),(1511,108202919607636518030991401),(1512,1099010816069132484),(1513,111225344855152482161532969),(1516,14020088505352482988085),(1519,105015642783903),(1525,100615985488004),(1526,115457101795695841719599151),(1527,9408852905718818807991),(1528,111225861386506744799698991),(1529,76775645027646455489609894),(1530,623994323909180582197724250245),(1532,8892375605650314879142),(1533,9335137992517052792977),(1534,1139523419156750481),(1535,3023169),(1536,14093884494345342009395),(1538,123709890871453),(1539,139103322218702),(1541,124826276857168573564903465),(1542,9187564039927510933664),(1543,5172633491494854327299237135769750),(1544,716158662817661060),(1545,1035927981732978822),(1546,10134659209),(1547,77380661380295732351074477),(1549,126456051982423),(1550,71334740861516989435453573),(1553,8818399452329718177942),(1554,6247269378149671555078905619709958),(1555,77380587498742195131195553),(1556,8191322758108935544991),(1557,1441187619047604255),(1558,19647295310230786880356356),(1559,1153060609606656157),(1560,111225861422538290866479152),(1561,4807223265279966923562076994928678),(1562,139104932864201),(1564,1130507972356915350),(1566,1121506821422514309),(1567,11363716799951167463444),(1568,139103322218524),(1569,96725429056282854917668884),(1571,2031703),(1572,93696437024583479422476329),(1575,1153058410180649143),(1577,77380661420835824102465687),(1578,945851176566060885467527635054),(1579,16980582641),(1580,134705074331846),(1582,1121530462734917815),(1583,140754200043703),(1584,7932955736791659724959),(1589,1035942826683719814),(1591,38387564200849226951163935),(1595,1441214007528095761),(1597,67103315912816914783772817),(1598,4686036011203685048382),(1599,309520675531379683284700364822),(1600,63140865403076393025513981398514876462),(1602,93998668456996079970009126),(1606,11806208974137992667153),(1607,139651399532631),(1608,96718677764131257546350633),(1609,131406069620886),(1610,123709756727446),(1611,9187564039927511089359),(1613,4686035980413466746909),(1614,314474553190408538990575878175),(1617,139104932602025),(1618,968361341193601156),(1624,968375087236694163),(1625,123710025162956)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613472,get4 s2613472 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613472 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3c183c00b0045 0xa3c1048022851f 0x11a43ed800b01ee 0x22c207bc00b1002) (w 0x309c104428f8c4a 0x2c011849f0d5a 0xf641eb80228617 0xc2e07b800b0616)) (q (w 0x1c00483b90cbd 0x13dc1f289bd03c2 0xf6424f89890afa 0xc1c00f86ed1946) (w 0x3dc00586ad050e 0xfcc1ec40078616 0x1c01186ad0dda 0x2c09c80f70016))) (q (q (w 0x22c2003c00b04b2 0x1c005880104ce 0x2602486fc800f 0x18f449886c90cc5) (w 0x21540fa88ee8017 0x126199861d108a 0xf745cd832b16dd 0x21542c4850b174e)) (q (w 0x1df4424890f0ef6 0xd4c15440f78c66 0x27020c8c0d90322 0x16244598855074e) (w 0x7d638987d283c3 0x452081c5ff0205 0x95c0af84c1114e 0x9ac2ef85e504aa)))) (q (q (q (w 0x114a08ac53504de 0x221c26482991096 0x28f2135c699003e 0x221c13582991926) (w 0x13ac048426b803e 0xa9422b8039006a 0x2c4c31580d9129a 0xabc12e895f0a9a)) (q (w 0x94c05685c08123 0xc1e3bf88188533 0xc2e1ec864514d9 0x1baa186c3a90e05) (w 0x59c3e941e183c2 0xd9619a8ba882cf 0x9fa0e0c1c10fa5 0x1f4a1b8c5e90bea))) (q (q (w 0x116c41443f391a2 0x10362ad87d287eb 0x27ba0dec1bd0fa5 0x13541ec44218f1e) (w 0xc8c10d86fe8983 0x84c5c6836306d2 0x4940408c1089d7 0xf9c1ec41258252)) (q (w 0x4140a8809708ee 0x1b41b98379021e 0xdce0308bec82a3 0x15ba1b0c3df06c1) (w 0x122c3b5437987be 0x7c40f43df8ad2 0xf9e14386210c2a 0x974150818905f9))))) (q (q (q (q (w 0x2040cd4477855a 0x137463d8129038e 0x20c5e3450b86ae 0x13441ab81290daa) (w 0xa1c20787b10f66 0x4cc335812d04ba 0x4cc3e1440f8276 0x103c3de87c28a6b)) (q (w 0x322adc13304ba 0x1c6c0c682850162 0xab436a82a50b96 0x103e12e840f0ab6) (w 0x129436a850b07e9 0x1eac3e38357164e 0x4b412e840f0f72 0x4ec09981430282))) (q (q (w 0x1b5c17e85a287eb 0x11dc2a0800c881f 0xf6223bc357055a 0x1a742c981d509ae) (w 0x2b5c1ec41d589a2 0x135c2d5840e89af 0x13441848ab70bd2 0x2cc37043098166)) (q (w 0x1a408085b6881f 0xbf4043820f1292 0x1a62f4867b081e 0xbf40b585470c91) (w 0x2cc03483590dae 0x75407a830906be 0xa2034c12d09a2 0x2c3c21a83e500ce)))) (q (q (q (w 0x1ea2033c0770166 0x19c1c5802900b6 0x301403b810f04ea 0xabc14d806907b2) (w 0x3d4059847704ba 0x34c066800d03aa 0x50c1fa881109a2 0x1aac1ab812d0282)) (q (w 0x97406980cd001a 0x1edc09987c307ea 0x4cc3e340678276 0x2cec03340698286) (w 0x21e2a6835c80cf 0x23a07ac69117bd 0x14ec00680d3131a 0x974142830f00e2))) (q (q (w 0x165c08d81048203 0x1824006410580da 0x149406980cd0392 0x3ec12e810117be) (w 0x23e01a808e8203 0x131427882950d6d 0x10d421e83d9180a 0x4b43d481010852)) (q (w 0x19c0a085350c4a 0x3d4292410186be 0x1eaa08dc0d7021f 0x46c034416b8286) (w 0x50c3c9411b8202 0x269a080c1010236 0x1c4006858f113a 0xd3405980b105fa)))))) (q (q (q (q (q (w 0x21c15285fd17be 0x50c12e8829094a 0x1a40808067025a 0xa8208dc14102d6) (w 0x2f7c17e801d1506 0x16c413f828100da 0x20a45f5854d0166 0x5040b5811b0286)) (q (w 0x404096825d00d2 0x10e4602810680d3 0x645158429086a 0x2fac04180b300da) (w 0x9741a982a103fa 0x3405981048033 0x6406680d305fa 0x6609680690a6a))) (q (q (w 0x34c06686ab0019 0x6612e8019022e 0x45c3d780f50949 0x1b600c81010282) (w 0xe542c48769162d 0x1f3c3e487cb0f8a 0x2f7c04887d70f82 0x25403884150872)) (q (w 0x6343e98249011a 0xd7c00680350072 0xc7c00f8067025a 0xbf42c780b10166) (w 0x21c15285fd131e 0x1a4033825d094a 0x1a6099806d0032 0x4cc034810f0f99)))) (q (q (q (w 0x1eda00cc1010032 0x6600c80698276 0xf62036c2950f51 0x50403640878aee) (w 0x101c1ec408d80d2 0x246265885915fa 0x2040328c050cb5 0xc3c383809713f6)) (q (w 0x31ec038843d0482 0x1ea406b80910996 0x1a400c82ad025a 0xc3c32d40658282) (w 0x32048c12511da 0x293417e865b011e 0x3014048884f00e6 0x10f412e82a90c8e))) (q (q (w 0x47c602810a811f 0x1c4120870713f6 0x10f41a98bdf05fa 0x196c5f5808e8123) (w 0x1cc427408f8122 0xbf407f80831456 0x3cc11a40cd887a 0x213c323808517d6)) (q (w 0x34e21e84a1180a 0x23c07880b10211 0x1ebc04880cd01a6 0xabc03481410676) (w 0x196032812d0032 0x30142d080a307b1 0x1adc034812d1582 0xd7c046806500ce))))) (q (q (q (q (w 0x5043d48019055e 0x1960968b848033 0x14d40a180191021 0x10dc2aa88b68033) (w 0x134c26c83d880cf 0x23634e8b0280d3 0xf9a047c5630fa5 0x1a6421f40918c46)) (q (w 0x2c626d83b08147 0x221a066c61d1891 0x51c02a40d3803e 0x3c63018b9880ab) (w 0xf22079c5470fa1 0x7c57440f58c0a 0x40631e869481ff 0x277a082c25d0b85))) (q (q (w 0x14bc2c64107888a 0x42e34e89528213 0x852016c6170059 0x4cc54d410f8a5e) (w 0x47e349874e8237 0x8ca092c61d0f3d 0x184418d416b8c22 0x7f630b846c83ab)) (q (w 0x7aa098c1310661 0x16441ba41eb83de 0x24e174809283df 0x25a2107c53308e5) (w 0x197429842158c32 0x4be30c812e8467 0x5ea0f9c62103e5 0x15843e9417b8c06)))) (q (q (q (w 0x8de11b87d2846b 0x1f4a11cc2390fa5 0x58c3e9423b8476 0x8ae11587d282c7) (w 0x1f4a121c2430fa5 0x15943e94245848a 0x9d62ab87d28493 0x1f4a13fc5450fa5)) (q (w 0x152c3e942818aba 0xa6e2a887d2852b 0x1f4a152c2b50fa5 0xac43e942b5857a) (w 0xade15b87d28563 0x1f4a123c2470fa5 0x8b43e9422f845e 0x17e02f87d2845b))) (q (q (w 0x1f4a02cc0590fa5 0x5943e9405780ae 0xab615687d282cb 0x1f4a0c4c1890fa5) (w 0x63c3e9418b8316 0x5a60b487d2831f 0x1f4a02ec05d0fa5 0x6343e941b5836a)) (q (w 0x70e0e187d2831b 0x1f4a0dcc1b90fa5 0x6fc3e941b7836e 0x6660cf8198837f) (w 0x5ca0cdc19f0335 0x67c1624173833e 0xb160cf82c6857b 0x3da0cfc19f057d))))))) (q (q (q (q (q (q (w 0x2ccc1e240f78c32 0x14040f28172857f 0x9140df41e58a0e 0xb1e0c78522837f) (w 0xbe2101c2030331 0xd0c153837d0312 0x8a2184c2b101ae 0x32c4006422993b2)) (q (w 0x6fa0dac01d036a 0x16404b41bf8562 0xa52037c06f0472 0x17c428f85270332) (w 0x1d20cccaa90b32 0x4641a8811d061e 0x8bc0e640758166 0x105c25840b38476))) (q (q (w 0x5a41c68bf48233 0xc3e01780e6823b 0xa36194861d0519 0xc6e40784cb0f85) (w 0xac41db803f0e55 0x174a01fc2c7177a 0x15cc12286b504ea 0x2040cd43318866)) (q (w 0xd0e0b481b88103 0x31f45d383dd05e9 0x21543be88490b12 0x18cc30886270ef6) (w 0xd662028a3685eb 0x16b420283bf049d 0xea45a1854309fa 0x2ac12b8270849f)))) (q (q (q (w 0x2ce05985cc86bb 0x28ca1bac32715b9 0x29da1bec3d91452 0x15c0064395833e) (w 0x1804261405780ba 0x17944f3868c8763 0x22cc5e789c90b0e 0xede0be8621108a)) (q (w 0x18b2123c2470381 0x29da1dfc2490386 0xae453b43c5856a 0x215460089d28573) (w 0xcd43c3877b0e32 0x175c5a284248793 0xcd405f83c90c4e 0x12ac0ba8a0e8793))) (q (q (w 0x22cc42a84bb18aa 0x27dc37343e58b12 0xa5a1f3c85514f2 0xc7c51c43f58152) (w 0x186406b84a507ca 0x77c29482af0032 0xf961118a3a83bf 0xefa202c2490c59)) (q (w 0x1ae454e43bf8a9a 0x10161528404881f 0x1c7a214c8a50ce5 0x37c564443587ce) (w 0x37e12983290822 0x4865ef81210e0d 0x88c29781e10355 0x70460981bc83c3))))) (q (q (q (q (w 0x10fe0b386b0837b 0xf42236c2e3187d 0x2e1c2b480f1062a 0x63c13f894e81e3) (w 0x16602c8246862b 0x136026815f0359 0x6b6297817d0859 0xc0c17b81890209)) (q (w 0xf642698448820b 0xbde2f88ae6848f 0x62e14a818b17f1 0x1e1c38c817d1235) (w 0x2c8a1e8c77b1166 0x16ca216c9e1180e 0x843f04449845e 0x863f88007800e))) (q (q (w 0xcd41b6811107a1 0x2b9a088c7870e32 0x9d40b382331302 0x9e01381728467) (w 0x8ec2e9436d8afe 0x1d2211dc2750aea 0x24244e344738a7e 0x5bc1c7851888ef)) (q (w 0x109c60b416f8b02 0x2ec4258b66871f 0xf4414483930b0e 0x1c64264817d0756) (w 0xf45b344a58f0e 0x166442581990a4e 0xf62648aa90be2 0xf64219857b0b9d)))) (q (q (q (w 0x2d9a01ec03d075e 0x5bc00680d9059e 0x41c2f985f50216 0x164c1ec84c912ba) (w 0x202083cbbb068a 0x4140fa40818106 0xea42fa83188107 0x2fbc158895d0d16)) (q (w 0x91a0ccc4c9068a 0x2a3c2648a0904c6 0x91e04782451636 0x303a131c1630b09) (w 0x249a18cc4dd06ae 0x3643d144b1800a 0x98a25dc2ad031a 0x98e2a782ad0622))) (q (q (w 0x1142188c9c30961 0x1a2c2f98af314ca 0xab434244b18d12 0x166c61784cc8987) (w 0x144226bc63d0d26 0x52c3d2439b8736 0x27f413044d982a6 0x14063498a3f1522)) (q (w 0x142e32184431681 0xe0228ccc0711bd 0xc141c38237067e 0xc1615b86a102aa) (w 0xc0c328833f0c61 0x17cc228430385b6 0x12ce11384b2870f 0x23bc11c8175036d)))))) (q (q (q (q (q (w 0x24ea28fc31f06a2 0x278460345239666 0x1ea409a87c28a4b 0x1ea42c384b2826b) (w 0x1f0c50e8147120a 0x31ec3e145278cd6 0x4ec099806f0f6e 0xe6c5c3406f825a)) (q (w 0x122424885e51726 0x216c23680930e76 0x27443db8b1909fe 0x1cbc0f68211043e) (w 0x34007806f0ece 0x1b2c3be8a450dca 0x1ea421c877b1166 0x189c3c3872918ee))) (q (q (w 0x1be30986010a56 0x2ec4f28b390305 0x2e7428f84e70906 0x136405780ab02b6) (w 0x2e447487b70f86 0xb04129829914ae 0x1ea402f806f0fc2 0x18942808c771032)) (q (w 0x1b2c38c87290992 0x189c3be88490f0e 0x23e440a852b0c02 0x4e43f888130c26) (w 0x2064620864c80df 0x4e403782e905ce 0x2bda037c8f90fe2 0x26d43f087c3063e)))) (q (q (q (w 0xba411d810b08f6 0x674292812d1032 0x1bc21b869d011a 0x204c30988f90992) (w 0x1be19d81390fe2 0xa8413e81890b89 0x98c3a8834f0caa 0xdc2a7825d055a)) (q (w 0x126c59f40378272 0x17c5ce81530796 0x17408e40938872 0x2e657c8337076a) (w 0x1e2412885af13fd 0xa840c484c90502 0x70208ec25d055a 0xa040fa811d03ba))) (q (q (w 0x340b2805d055a 0xbf208ec4bb0dca 0x1ed413d8b81132a 0x60e12e83b5050a) (w 0xda05cc2810171 0xde03781390626 0x1b9400681650305 0xf620b2c4bb055a)) (q (w 0x2a7c250849b0b3e 0x320c1c4c90d3a 0x1b940ac816300b2 0x12ec261810b055a) (w 0x102c14140598992 0x12a444c86c503e2 0x11f423d89b500fa 0x10dc0b385470476))))) (q (q (q (q (w 0x132434e8a9f0306 0x1a740c1819d00b2 0x2e4049813480b3 0x1f844bf88150502) (w 0x205429584c902ca 0x83449684a880fb 0x1e0404b809507d6 0x24e21c84c9029a)) (q (w 0x1f0c3c8811d0fc1 0x1ea418f805f0126 0x24fc09e87670422 0x1f43db82d90276) (w 0x206431387870e52 0x23e4264803712fe 0x1bc09c88150a56 0xde40986130fe2))) (q (q (w 0x23c189805911f1 0xde0378139006e 0x16614f81dd036d 0x70201bc0370675) (w 0x2f32037c24300be 0x1f60aa83850456 0x1edc0aa819d0675 0x189c3c386cb10b6)) (q (w 0x204c295861304a6 0x1a843008139102a 0xd7c47c80211032 0x9440cc4093806e) (w 0x24c3f08463101e 0xdc14088f90d42 0x2741b840938272 0x266c24180db0606)))) (q (q (q (w 0xf642f98af31546 0x1fc5428b4f0376 0xcec4bf86a10992 0x2064313877d1092) (w 0x23e4182802112fe 0x204c295861306be 0x24c15b8139102a 0xdc0498083006e)) (q (w 0x23e4123833a80ff 0xdc03f869f0272 0x1fe0c7886e806f 0xfa422280330019) (w 0x2dac1d4830d1316 0x20e21983d88067 0x24e09c829b0065 0x51c0388239012d))) (q (q (w 0x153c3ec851880e3 0xda04ac4c90d26 0xde19d88f90126 0x71c1aa8c231701) (w 0x1a34360829c8127 0x17d404982a70546 0x30e404087448127 0x35c18c84df0252)) (q (w 0x17cc1c983b68103 0x20204ec45308ae 0x81c0cd408186ae 0x2e6167868d0552) (w 0x27206dc14b0101 0x476148809d8176 0x116209ac2050335 0xca09ec86b0bf6)))))))) (q (q (q (q (q (q (q (w 0x53609c80338a86 0x21b406b85f50279 0x13f42a185ea827b 0x54602d815082b3) (w 0x58e56b826107b1 0x2e20b2c25f11b9 0x13244cd898b0be6 0x2a240e3819a8173)) (q (w 0x17d457989cf12f2 0xdc08081bb0fc2 0x36a080c6a10992 0x133427a40db8992) (w 0x1a4c07c896b1666 0x19540e486e08333 0x6de2a3825d01b2 0x88c18f8c2b0f85))) (q (q (w 0x7760108a9113c6 0x4cc3e1813d01b5 0x3244174831f12ea 0xd7c2648625058a) (w 0x77440c893f0f6e 0x205411187e111f2 0x12640d840db806e 0x6643268b330946)) (q (w 0x291400689e301f2 0x204a07cc4c90dca 0x2d44309813d8066 0x205406d87231156) (w 0xd7c09c80f91032 0x36e01b87e111f2 0x184c18f89b316a1 0x262c1d488130172)))) (q (q (q (w 0x3e440c88150446 0xdc47c835f0272 0x1f8406d801904ba 0xb6c17681b68173) (w 0x88c29c86130e5e 0x204a0ccc019102a 0x36c05c81991676 0x4e407c897f1032)) (q (w 0x1f8447c803706be 0x40424184fe8173 0x55427686130f6e 0x27740ce8b331026) (w 0x25fc40c85f30272 0x84350895d1776 0x23e426480b90fe2 0xdc40a85390fc2))) (q (q (w 0x36e20c856e8173 0x1c6409c811d0279 0x180431387870ef6 0x2e430b88150a72) (w 0x3e647c84c9006e 0x5f43138c3310ed 0x82c40983d10b8a 0x2541118587063e)) (q (w 0x1a4c01089591522 0x205429c88190c6e 0x23e401b80b90c2e 0x88c08d409581f2) (w 0x26940288b888203 0x67440981570f52 0x4043f886a10066 0x1e1c379872911f2))))) (q (q (q (q (w 0x2e430b809516a2 0xce09c8037102a 0xa141ec84b50dad 0x142c0a5833715fa) (w 0x88c49f82bd0f6e 0x1324143862506be 0x1e1c39480f911f2 0x2e430b809516a2)) (q (w 0x1f0c09c8037102a 0x53c0ce40958066 0x1f0c04a87f10d42 0xcec47c81390066) (w 0xe601c81348067 0x2f2c1ad854908ed 0x25621b869d0b32 0x10644180410405))) (q (q (w 0x275a05cc25304d9 0xbec01e40f985c6 0x28240e3869d0b32 0x13242cc868b068a) (w 0xe3c1ec403d8d3a 0x1a740a9817709e6 0x11cc1ec41018482 0x23e4216833a8237)) (q (w 0x2c641d8411d8066 0x42c04681010906 0x10f440986130992 0x32343d4833b0066) (w 0x1ca440c88f905d2 0x4744bf86270f0e 0x4064098613006e 0x1edc0cd89a10205)))) (q (q (q (w 0x4e40d48183148a 0x1894264810b038e 0x206447c80370066 0x9744098613023a) (w 0xcea080c33b0202 0xd5c55b85871766 0x22cc08087c309a2 0x4744bf86270ef6)) (q (w 0x23e434e88130c26 0x108409c41018066 0x20bc04a41038992 0x53422f84370a92) (w 0x23e434e81010b32 0xe1c34441018066 0x12941d5831f0726 0x1324216897f0c4e))) (q (q (w 0x185c019869d006e 0x1f8447c810b8676 0x40c47c411d8202 0x40e019811d1026) (w 0x40c22f80410129 0x23e4080811d1026 0x46a020c033006e 0x116c2cc869d05f6)) (q (w 0x20045e28b29074a 0x104299853d1026 0x5ca020c033006e 0x14cc0854095983a) (w 0x117a01bc03711f2 0x1f840f383bb020e 0xcc2da8813006e 0xde47c80410fe2)))))) (q (q (q (q (q (w 0x267c363803d08bd 0x1043f888f9006e 0x1c741dc40378066 0x24c151403d8076) (w 0xa040b481c08083 0x35c020409380ba 0x4060b0835c8083 0x6fc16981b50371)) (q (w 0x40e27e82b1048a 0x2eba083c1690a09 0x10ac042870709b6 0x30b2042c14701ae) (w 0x180419481a1005a 0x33638c80cd0c2e 0x1a2085c2550759 0x3d4347863d185e))) (q (q (w 0x1814152862c8237 0x2ffc259411d8492 0xbc0654135828a 0x1ca43658c42805f) (w 0x4f611a88628197 0x1b4c35182350c51 0x15f40344145902e 0x53640d885301ea)) (q (w 0xf3411683ef0bb5 0x1cc2188071012e 0x1f0c475814706fa 0x4d43d483d500be) (w 0x47412487e10652 0x20540a689830396 0x205c0a2801f0da6 0x2ff43d440718906)))) (q (q (q (w 0x136c33c83d9044e 0x25e47588150956 0x17dc0b48ca508a5 0xe242be85eb0a0a) (w 0x17461e414d90f2 0x28a42288445001a 0x23ac04b8879029a 0xca44c183d50f86)) (q (w 0x47443287e11036 0x20540a1852d1002 0x55e294801f0fb6 0x1c640b814500e2) (w 0xdd405f85d503d1 0x51605682e704a6 0x214c07a84d3010d 0x44c0e5408793c2))) (q (q (w 0x2c2c1831682e7 0x3d41e3868f00d2 0x2e302801f10a6 0xb9c0e285d70821) (w 0x1f8408e81ca81eb 0x1edc09f8b1901ea 0x5cc005881b1306 0x7c038835f0906)) (q (w 0x21c0054071902e 0x21e05f82cc8017 0x1ce20b9c49d1759 0x10442018173015e) (w 0x180c17483290c3a 0xd5c02041778286 0x1e6a020c01f054a 0xa5c190821f002a))))) (q (q (q (q (w 0x2eb41b4832511d2 0xba439487190d96 0x226a0c1c2530c06 0x1a0432a844f00ba) (w 0x92415284050c5e 0x1884043419980d2 0xa9453b408784a6 0x21c0d0c7e1033b)) (q (w 0x50c3ed81a985d2 0x2d4a0d8c1cb102e 0x114c22b85ed0bee 0xfd401441b583e2) (w 0x1e64390815b113e 0xe2c3d4822718ee 0x180c1748a2f00ee 0x27341ec407784a6))) (q (q (w 0xd641ec415b923e 0x17cc221844d0d1a 0x31fc18f807702b6 0x188440a81b50176) (w 0x1f841e0800d00ba 0x206c50e887b0082 0x92418381430906 0xa9431740778f86)) (q (w 0x19ac04c86b90fc2 0x72c12481b100ee 0x13841af87db102a 0x1c440c8071102e) (w 0x296c36d80ec80ef 0x540c08845115e 0x11d4483871f017a 0x180c5958c7f10e2)))) (q (q (q (w 0xba4043862104a6 0x11ec34481cf063e 0x1f8404387c3143a 0x1a5c2f4862f054a) (w 0x1f6c40d8143157e 0xba42478077046a 0x5640b81cb090a 0xa8c255831f02e5)) (q (w 0x35c2f685ef08a6 0x5dc3f082a5080a 0x1f6c30c80ef0f86 0x205c24581cb002a) (w 0x1de5ef875e802b 0x10bc2bd87970165 0xf641a9834d17be 0x115420484070546))) (q (q (w 0x101406b85ed0bde 0x2ce11a801f054a 0x5603880151031 0x1c63178c530835) (w 0x6ac2c5817f01e1 0x39458b85bf021e 0x3960bd80ab09ca 0x88c2ac80690712)) (q (w 0x1c84424889f0a5e 0x1c943b787230dde 0x206c1bf881512ea 0x50c174848501de) (w 0x341c680e480d3 0x1dbc0348a450dca 0x1c9444f88490dde 0x25d429787210e46))))))) (q (q (q (q (q (q (w 0x15641bf88150446 0x3bc043881b0fc2 0x1a6242814305d2 0x20422985f30a4d) (w 0x29dc3b7819f01ae 0x20544ba852f0e4a 0x137400f82e906be 0x1c40cf40818f86)) (q (w 0x2afc34b85e90c5e 0xd7c26e80810abe 0xd7c20740718f86 0x1e404a40818c96) (w 0x10bc1c4847d0ae6 0x8f203cc4db07b2 0x30743d485670442 0x345148a2f0846))) (q (q (w 0x1e443c83c108ae 0x35c20380810abe 0x1c440d81770fc2 0xc1c3ed80690f86) (w 0x192c27081430396 0x120c00a848b102e 0x1dbc5e0853680d3 0x88c3908725113e)) (q (w 0x1dbc2c58b1680f3 0x1e6297872500f2 0x17c457380270d7d 0x71c2a985711556) (w 0x46c40d40278602 0x2ff420983d88103 0x9a43b9408791d6 0x21c3d480510966)))) (q (q (q (w 0x1f843e180d70286 0x2040d6858918de 0x205429782230396 0x120c40c8b19012b) (w 0x1f6c5bc8069002a 0x57c1f1806a81cb 0x2c2405a808b0d9e 0x1ca437986d10196)) (q (w 0x14420f84b30ee6 0x119440080870f52 0x1f843e180d70286 0x88c29781ad14a2) (w 0x206404088151306 0x14600f848301f6 0xb745cd8bc91121 0x215444f841709c6))) (q (q (w 0xda438f872100f2 0x123424382e7027e 0x20544c187b70446 0x2064005881b0c32) (w 0xd7c24180e500a2 0x2de400f8069002a 0x315c40c40158fb6 0x560348b79002a)) (q (w 0x17c4320857f0399 0x2d742a98aab0d92 0x14640c86a30226 0x9e30286a3004d) (w 0x9c11a8ae51021 0x2ffc27540278c0a 0x10740a08983162e 0x135c3d488011036))))) (q (q (q (q (w 0x14bc3528a95186a 0x7c40988151022 0x2044206829280d3 0x1d0c013806900d7) (w 0x54241864b092a 0x171c1eb402781f6 0x2c4c40840698d5e 0x206034808280f3)) (q (w 0x133c22b8b330079 0x52c06b840709de 0x1f8418d87c3063e 0x112c04c82c91772) (w 0x1a2201ec2e9003e 0x13240cf86e904d6 0x206c18e86990146 0x7c1af8607007a))) (q (q (w 0x2ccc635403d902a 0x22e42778457031a 0xa940a580d7080e 0xb243f0831b0f86) (w 0xba400f844b0132 0x222437480fe8107 0x1a6405184c909da 0xf4041881b0117)) (q (w 0x7c3ed88151022 0x120c013881900f2 0x1ca41d94027802a 0x2c5c37487730cc6) (w 0x13c4276812d082a 0x99409089f4807b 0x29340cd800d0dca 0xf640398a2f00aa)))) (q (q (q (w 0x101c21d8085028e 0x1562af801f01ae 0xd8a039cbc10229 0x7c04540839416) (w 0x22e15283f2810b 0x12ac18d88551101 0x260c4ba803d0e3e 0x7c2258051102a)) (q (w 0xd7c005881b0c0a 0x4ec17386ed0d4a 0x14614985290f6e 0xa944c180f50fc1) (w 0x4ec58c8051027a 0x1f6c40887b70412 0xd7c40c800b1036 0xcb4420400b803e))) (q (q (w 0x2d65d987c280a3 0x1f8418f88b30636 0x1c7c30c89830592 0x25d440d8411117e) (w 0x2054042852f0446 0xba400f844b1626 0x206a065c13b0c06 0x10cc3f0808d1936)) (q (w 0x1a431783d9054a 0x1a611a84790d5e 0x326c046c08b0fc1 0x32c03480851036) (w 0x1f6c40887b71632 0x64459a400b8016 0x17cc2fd8c6b059e 0x13b422984571666)))))) (q (q (q (q (q (w 0x181400f84cb01ae 0x202034c6ed0d4a 0x132404284ed192e 0x120c00540818d32) (w 0x5640b8027002a 0x9e1d4895b049d 0x1fc2042c38d020d 0x39600a80cb8f4e)) (q (w 0x14e0be861900a5 0x1a9c076ca9d0395 0x2672077c0150fe2 0x2cbc10e815d11ce) (w 0x1624297817d07b6 0x3be077881081e3 0xfca07ac0150fe1 0x2e1c0784107856a))) (q (q (w 0xf6c199832f0916 0x72a078c5890a5e 0x296a087c2b314ee 0x206430180b907fe) (w 0x32143828291017a 0x5f412986191816 0x14bc1ed8333065e 0x3c440c40b98b12)) (q (w 0x1f8405c84ad095e 0x41c00f8813021e 0xbc41b540b9902a 0x3d405c881081e3) (w 0x3b205cc0e501de 0x18ba072c81b0d36 0x3943f840ed8492 0x2e640880b9002a)))) (q (q (q (w 0x2e605c8b791051 0xd0a072c1490611 0x14841d7800d165a 0x63c16382d31962) (w 0x22ea077c27f09fa 0x7c22884ed0802 0x8dc5de40f58bda 0xfc43f0410f92ce)) (q (w 0x46e40d87db102a 0x18bc62c83c301e9 0x1f0c08d82b3189e 0x20427884ed029e) (w 0x5401088190d66 0x3d605c88170906 0x132c3e18c5f0235 0x2064359808101ea))) (q (q (w 0x205c24180150042 0x186407540f58172 0x1f6c40a8983134a 0x13e444541219036) (w 0x7428285070ace 0xe3451b83cd0726 0x1da41c98752803b 0x23342de895709f2)) (q (w 0xe3400e84151666 0x1fc209ec6070ab2 0x205c589801501ea 0x325429140158172) (w 0x8dc11580768173 0x1de15880e501ae 0x39630188c515dd 0x3d617182f10df1))))) (q (q (q (q (w 0xca458880c30621 0x180c50a41478c3a 0xe4154415b85d2 0xe601d8c290bf6) (w 0x24ba01dc85906ed 0x233c06b8afd10b2 0x1ea0afc1550996 0xa41e685050872)) (q (w 0xa0402e838d02d2 0xe601c81288053 0x1bea03dc33d0701 0x89420f80eb07be) (w 0x3ae29786190b12 0xcb447f885f1921 0x8dc03d412985d2 0x240a03dc9110292))) (q (q (w 0xad45394149881a 0x205c0e5806a82d3 0x554087807c80d7 0x1f8404c87f0821f) (w 0xa94409881b02e7 0x2064083801f07e6 0x1ae40a881700d6 0x10343038ad91021)) (q (w 0x52634c8148820f 0x72c40b810700d5 0x574365811480d7 0x194446387550f2a) (w 0x41e301863308fe 0x12ac18d8117149d 0x1edc01e819500d2 0x181400f844b1882)))) (q (q (q (w 0x2d201ec2230d4a 0xc7c19684c71166 0xda42148c070e3e 0x3ec173813b0016) (w 0x162440b85d7007a 0xf2005c2230c32 0x227c0394069815a 0xda438f87211166)) (q (w 0x1a401e82e70276 0x67c3f882230016 0x8243ea8589000e 0x202440a881b102e) (w 0x1ac40883d7003e 0x1c52003c8170396 0x2dc414889a514d6 0x25b41ff88af082a))) (q (q (w 0x1f0c02986f9029e 0xf6c19782530c32 0xfc436f87090b12 0x1f84319860304a6) (w 0x317c409881b1012 0x2e1eb801f0d66 0x2c6406b814b0071 0x41c18f87c30636)) (q (w 0x1fc41748bb90252 0x112c40981730c06 0x2054005881b003e 0x5440880071032) (w 0x200440b806b0396 0x2e0e58810800f 0x9ac0cf836f02c5 0x1a640d984b10c56))))))))) (q (q (q (q (q (q (q (q (w 0x2c00f84b90992 0x1e40b806b000e 0x2c7201cc43506cd 0x5a43f8403d85ce) (w 0x14c1e2840e80a7 0xad435980ec80a7 0x6743ee40698fe2 0x14e034805280d7)) (q (w 0xa343db80bb010d 0x1ca438c87a9007a 0x270421487a1044e 0xca42c4862104a6) (w 0x1ea402f837c807b 0x55c04b8135029a 0x175c1c887b711d6 0xca42c48143007a))) (q (q (w 0xf640b80070492 0xf42c483d50f85 0x1c02987db1036 0xd7c2078811102e) (w 0xf640b800700a6 0x1c40b811d0fc1 0x3b415287e080e7 0xd7c01e80730d72)) (q (w 0xf640b800700a6 0x206c039c0991025 0xf414988190342 0x205c124801f00a6) (w 0x3b201ec815000e 0x14e3f888d3056a 0x21e15a869b01d9 0x1c01e866b00a5)))) (q (q (q (w 0x159c0424053902e 0x21ec1e08bd9001a 0x60c3e18a1d0f2a 0x50c40c88130352) (w 0x924432866b003e 0x14c1248acf1022 0x205c003803d002a 0x1ae043806a80a7)) (q (w 0x21612488651031 0x6a40cc80410f85 0x7c0a188130fc2 0x9245678811010a) (w 0x1c01e805300d6 0x67a01ec815102e 0x181431686290d4e 0x205c40c82870ab2))) (q (q (w 0x3202020c03d000e 0x321436e84af095a 0x9c41ff83f7115e 0x18840be860304a6) (w 0x14bc2c483db065e 0x18cc36f80e501ea 0x19c4061839e80a7 0x22cc42a8291179e)) (q (w 0x1c040298705108a 0x1624310852f01ea 0x112c31980e50dbe 0xeec40a87d51036) (w 0x12ac0a8870c80a7 0x1464287a90056 0xcbc37e8a5b01d6 0x2a741ed87090dbe))))) (q (q (q (q (w 0x5f429787c314ee 0x46c2c4863306f6 0x2c6440d87f11026 0x14c05480ab015e) (w 0x205440b801f002a 0xa1c01e8253000e 0x67a020c0410c06 0x14e53b8a9d0d66)) (q (w 0x205c02082871022 0x1faa020c007007a 0x1fc2035c7fd0566 0x29dc0358a9d0d4e) (w 0x1ae415987e080d7 0x192c2708a77153a 0x216415806b80d6 0x20943fb89450fcd))) (q (q (w 0x14c3f24087803e 0xfb421c88f680a7 0x1564297838d027a 0x12ac1398ba6812f) (w 0x186422a84530726 0x79427c85f70b12 0x25c32a803b0712 0x156430382b30fea)) (q (w 0x1864297864b14ee 0x21c02988150b12 0x1ffc4a287ec80a7 0x1ac0428053105a) (w 0xf400388170082 0x14e1af83948083 0x22cc42a8b4d1765 0x16ea035c5890c32)))) (q (q (q (w 0x1da46218b1701b6 0xcac035871f0e0a 0x88c214831f0646 0x2162c486190a5e) (w 0x1ca43a684eb1169 0x19b4454875d0eb6 0x178431c8039063e 0x14bc3e180d7010a)) (q (w 0x88c63785890c32 0xe841d189d4810b 0x21406b8b19012a 0x31bc32581430f86) (w 0x2a7435c87d50446 0x20541af805309c2 0x205c003803d002a 0x2a72029c81b0082))) (q (q (w 0x2bf428e40858cfe 0x1ac04b84ab0f62 0x14bc30c8589174e 0x24fc18f812d0faa) (w 0x1ca442a8b9f12ea 0x4a447f87950f1a 0x1ae430182e90c66 0x15640cf80851032)) (q (w 0x88c1af8a77153a 0x205c003803d002a 0x206c40a804100a6 0x19ac4698a9c8083) (w 0x17840848afe80a7 0x1d3432881190bba 0x1c9c03888b31092 0x204c58c871f0e42)))))) (q (q (q (q (q (w 0xba432981ff12ea 0x1a3c40a88190c06 0x14c0a1801f153a 0x14c553881080a7) (w 0x1c00a803d0082 0x5c0e04007902e 0x72c03c40178372 0x1060038817007b)) (q (w 0x14e40b80cb000d 0x206a038c1131031 0x44c40c814302b6 0x21e0cb8818810b) (w 0x44c04287e10166 0x1794187409580f2 0x9bc39e81a3034a 0x86c02a8b19118e))) (q (q (w 0x22cc49a83690f52 0xcac39486d90d96 0x235c30c87950f1a 0xba440d88ff0c66) (w 0x50c04a80710c06 0x2143f0801f1026 0x14c03c8113010e 0x205c0038041002a)) (q (w 0x205c020855f159a 0x16a401f4007800e 0x63c5f98521038e 0x210a00ac4fd04fe) (w 0xd0411589730126 0xa6c27e849717e6 0x2d5c327403f831e 0x85a020c63311fe)))) (q (q (q (w 0x1437c85b90b2a 0x116022804b0d7a 0x244403d822b05f1 0x14e003880e8097) (w 0x1c6408805588ba 0x205a010c0211031 0x29c02940798116 0x21545b7821480f7)) (q (w 0x1c7c2b585691166 0x18cc1118975121a 0x2165dc832b0646 0x1c440b8c351031) (w 0x1a440b408780f6 0x2bbc06286cc80d3 0x204c3f0825302fa 0x7c60d82f3015a))) (q (q (w 0x1a640b806900a6 0x1ec03489450fe1 0x1a60438071102e 0x5243f080991035) (w 0x1c440b801f1026 0x1e440a8069010e 0xe745c785148127 0x216c07885e504ae)) (q (w 0x122424888b3113e 0x1340ff871f0e42 0xbcc056813b127e 0x1f54297861f0446) (w 0x24c034808700a6 0x1363db8815102e 0x1a635982b500f9 0x2db203ec08b0fc5))))) (q (q (q (q (w 0x1c7c1cc8b8710aa 0x50463b8085047a 0xc8c195852f0446 0x18ea042c2e91772) (w 0x46c19f8349046e 0x1a4025810f0f86 0x1acc043804d056a 0x482025c071102e)) (q (w 0x13dc25584150872 0x1a6359801f1532 0x29a43e189450235 0x20040748069180a) (w 0x1acc02584610a5e 0x203c40987f102aa 0x13440b801f000e 0x208a025c071010e))) (q (q (w 0x1c440b80070292 0x1a404c807c80d3 0x205c00f8007103e 0x1e05380870096) (w 0x7c40980990119 0x1f6553881a80d3 0x1c440b800700d2 0xd2a003c0870096)) (q (w 0x131409183d90ace 0x52c2e48b9d0956 0x2fac32340698872 0x10e400e8069180a) (w 0x21430385590f52 0x7c03987e10f86 0x1624297861b136e 0xba411181f9063e)))) (q (q (q (w 0x1c02680530fb6 0x205c03d804b010e 0x205c03d807d00e2 0x14a003c81500e2) (w 0xbdc555401d88c2 0x20443578a9c8097 0x15440b80071002 0xdfc40d4007803a)) (q (w 0x1360168186803b 0x1c30080dd04dd 0x1560e981d880a7 0x5600a82b101dd) (w 0x1a63db806d0f85 0x1c58880bd0199 0xfe439b406d8e32 0x7bc19c8a4913b2))) (q (q (w 0x11b42b4848904ee 0x1804056816b09fe 0x1c631980070c22 0xc628880310a25) (w 0x1c300848104dd 0x17941b9803080e7 0x1ee2c486130bc6 0x40a042c28f000d)) (q (w 0x20d2043c18f052a 0xdc41c408d806e 0x195c5ab80f88127 0x1f3a04ac0070c02) (w 0x1a440c4097806e 0xb461680528133 0x94c0978329051a 0xb605580af000e))))))) (q (q (q (q (q (q (w 0x14e17881d700e5 0x1ce00386010309 0x1c30081d11615 0x27a431340a785ca) (w 0x2efa054c0070c02 0xdb2059c0d104ca 0x15c43058bd1180e 0x26c427e853f11b2)) (q (w 0x1fc3f240b58d52 0x9ba03fc805103a 0x1c300825505c2 0x30e0108810817b) (w 0x1c194804d11e5 0x26604c8810809b 0xfe415d846706c1 0xb7419587350b7a))) (q (q (w 0x1c3008bf10b22 0x119c06140cb8432 0x35c22b40cd800e 0xc6c3f087c30752) (w 0x119c408833b1002 0x36e003808501a3 0xa6c02f84391425 0x89c19d88010f52)) (q (w 0x21430080db0e6a 0x13400384671022 0x1e1c365871900e6 0x1c30086110c4e) (w 0x256c1f4800c809b 0x1f8414d83a916d6 0x14015833b1002 0x2ac0718b09028e)))) (q (q (q (w 0x1dbc065804d015e 0x1e0c394871910aa 0x184431387870ef6 0x119c40880850c02) (w 0xcc40d4005800e 0x16d40668813000a 0x21c3ef4005800e 0x124c09c402b8fde)) (q (w 0x1c2338811102a 0x206a019c0070676 0xcc409404d806e 0xc543f04005800a) (w 0x5d42558a1e8067 0x1c6419488f305aa 0x1ce3bd88550f0e 0x1eda043c139000d))) (q (q (w 0x27c0a282db021a 0x1f843e180df07b2 0x2da40a0895510e6 0x1ea4222824d12b6) (w 0x2ccc509805f00ae 0x21c1d48b6b057e 0x119c40880cd1026 0x14a400386010c22)) (q (w 0x1c01b881b000a 0x17e2338006800b 0x1404fc33b000d 0x32e2318006800b) (w 0x1600384630009 0x4cc09d814100d1 0x33440d82e501be 0x180430b84671022))))) (q (q (q (q (w 0x160028007006e 0xfa416385f703b5 0x119c4088b6b0fc2 0x14034c3a90536) (w 0x20644098007010e 0x1b2002c0070676 0x1c30086cb07fe 0x2d44dc406d84a6)) (q (w 0x1e1c31384671022 0x180440680cd00da 0x204c0038617006e 0x1ca036c085000a) (w 0x2052039c3a90a86 0x119c4088539016a 0x180406680730c4e 0x1440980070c2e))) (q (q (w 0x1c01b881b00da 0x2fec111881480db 0x26462081530eca 0x2cf43db88110f52) (w 0x1472039c32d1596 0x189c29483e902b2 0x1f8403987231156 0x21c1d48b6b01a2)) (q (w 0x119c40880cd1026 0x1c04286010c22 0x206c036844b000a 0xcec40c8007006e) (w 0x1dc3e14005800e 0x184118406d8fc2 0x14cc309859502f2 0x11401780e680c3)))) (q (q (q (w 0x8a401886c30cde 0x95c03d81eb0b72 0x1dc41b185e30bca 0x146c2e08131017a) (w 0x2b4173813b0532 0x1e1c36586d90e52 0x189c3bd88551166 0xbe00386130c02)) (q (w 0x1bd433b85e111e9 0x223a018c3291436 0x204462088150d52 0x4bc16d80310b12) (w 0x94c053802d15f6 0x1b2c38c87290f06 0x215422588b30f0e 0x184c30086270ef6))) (q (q (w 0x2e2016c0070186 0x1bd2018c0d70296 0x260c44084bd05ca 0x2c0416d888d102a) (w 0x1edc01887c3065a 0x204462088010fc2 0x22cc3c387290a1a 0x1804313877b10aa)) (q (w 0xbc01680070c26 0x1402f80c30896 0x1c043a3402d810a 0x14441fd8a59097e) (w 0x19dc39a85e10c72 0x16540f5832b0ce6 0x189c3bd88551166 0xbe00386130c02)))))) (q (q (q (q (q (w 0x17c061844b005a 0xb604f8005010a 0x264c1288449116d 0x205440087e1086e) (w 0xb9c09d84111022 0x17c061850d0c02 0x14ac294866b010a 0x2b40028007005a)) (q (w 0x264c11787be8063 0x1aa401888010f6e 0x21402f8811102a 0x14003802d0a56) (w 0xc3a016c0070676 0x170461285e5008e 0x1b6405682e70276 0x1dec45987870d96))) (q (q (w 0x184c30085330c4e 0x23ac2914031800e 0x1cc3e187b70296 0x1ca440888011882) (w 0x215403087870062 0x14cc313877b1166 0x30c00386130c02 0x17c01680070676)) (q (w 0x1a002c085000a 0x2064002802d809a 0x1fc4036880e800b 0x11e01b880c808b) (w 0x14a030c0451631 0x1df442487870d96 0x1c533807080a7 0x132c1f480d480db)))) (q (q (q (w 0x20b44118b6b0752 0x11c04b829b006e 0xac4034071811a 0x2da4127402b9006) (w 0x204c400833b0f86 0x1c02f88110b6a 0xfa039c66b010a 0x1c201fc7e30562)) (q (w 0x17c003808500e6 0x1fc42b687c280e3 0x200403bc33b00e7 0x2044003808500f7) (w 0x1c6038881500be 0x203c3e18af90e19 0x1b8c0b0800f1002 0x94c0f981f70df2))) (q (q (w 0x11b438c80530f06 0x252c25587870d96 0x189c3bd88550c66 0x1c29586130c02) (w 0x3c02287b6801f 0x1b2c029806d1022 0x1dbc3bd88550f0e 0x180429586270f06)) (q (w 0x1c02680070c26 0x1160398800801f 0x1ce40a807b1021 0x145a007c007001e) (w 0x1e1c38c82530dbe 0xb5c030877b10aa 0x2ac05786330b12 0x214002805f001e))))) (q (q (q (q (w 0x14ac313877d1092 0x1c03886130c02 0x214003804d00e6 0x543ef400f80be) (w 0x19ac2da88070fde 0x1c231800e802b 0x11040018100801f 0x1be427d86e30bce)) (q (w 0xb5c17780950dfe 0x12f444f88490f42 0x7f43888719096e 0x94c19a8ad503f6) (w 0x18cc00386110c02 0x18603f88248007 0xca01fc03f103d 0x1fca019c8130752))) (q (q (w 0x16d43358033007e 0x17c0028003002a 0x22f2001c085001e 0xce3f88015848a) (w 0x14a42c38801086e 0x1e8431387f91022 0x2b5442287190ef6 0x1c3088601066a)) (q (w 0x1f9c03487e2807f 0xac03087f103ce 0x2140018815007e 0x3c02f8005000e) (w 0xb5c11f894a8007 0x1dec1ee884910aa 0x14ac63e86270efa 0x1c30886010b12)))) (q (q (q (w 0x161c019402b8c66 0x2b5438c87a10ff2 0x23c0038611066a 0x79c3f84033886e) (w 0x2004019803f8fc2 0xc01588151022 0x17c0028007010a 0x118c003804d001e)) (q (w 0x12f40204003800e 0x20c007c849096e 0x4cc580832d0e42 0x184405682e90c02) (w 0xea019c633000e 0x1f840a580d715fa 0x1edc407831b0f86 0x2b40038041804a))) (q (q (w 0x17c00180cb0066 0x1340428801000a 0x18602f8811000e 0x2c040c9800f0e41) (w 0x3e17480070c02 0x1c00780411001 0x2124155812680d3 0x42c25b8855113e)) (q (w 0x327438f872107c2 0x2c04021832d0326 0x1c30882e90c02 0x32021c13b0c66) (w 0x2dc37288790052 0x1f84407831b0f86 0x180409d841101f6 0x1a4021800705d2)))))))) (q (q (q (q (q (q (w 0x18404280cb00be 0x21440080050006 0xe016805f1022 0x204c299802f0061) (w 0x10c270800701a2 0x1804056813b0822 0x3a014c2e9000e 0x1c01480410066)) (q (w 0x1dbc036400f89c2 0x1e0c02986cb10aa 0x14e45a887870ef6 0x203c3e1856d102a) (w 0x138400386110fe2 0x204a014c0ad001e 0x1f842da802b004e 0xa42848027807e))) (q (q (w 0x3c3358007101e 0x5f443788128053 0x180413883f702ea 0xae12980070c22) (w 0x1a0c197863504ed 0x754052865107c2 0x18cc00386110c02 0xb8c55880f4805f)) (q (w 0x212442a802b005e 0x2a402487190d96 0x1f843c3877d0ef6 0x20540af853916a2) (w 0x203c3db80450f86 0x18cc00386110fe2 0xc014800f09c2 0x9a015c085000a)))) (q (q (q (w 0x1c007880f0cd6 0x205435a8a92804f 0x2114255877b16a2 0x5540138ad503f6) (w 0xa430887f10f6e 0x2140158007001e 0x1c09c80050006 0x1c231800711f2)) (q (w 0x35c01d4003805a 0x1e1968aca800b 0x3e05084e9049d 0xf9a013c00302c9) (w 0xca43bd84710176 0x284428840298b12 0x1e7438c8757084a 0xfca015c5d90f42))) (q (q (w 0x12a016c0030386 0xc0b386a904ea 0xc17f8a16805f 0xbb409f83d28063) (w 0xfe2c484468067 0x323a019c48f0065 0x211433a404186fe 0xfe297803e8087)) (q (w 0x4428a83fd0a25 0x1bbc14581a70bca 0x32406388451166 0x28ec46d871f0e46) (w 0x88c09b832715be 0x46297817d0c42 0x1302022c6e10019 0x1e2400688790162))))) (q (q (q (q (w 0x1260018547077a 0x2472025cb751539 0x340b8830b09aa 0x17c42fb88a11462) (w 0x120c183860f0092 0x12c5bc40538006 0xc1df404b8396 0x22840e4804480bf)) (q (w 0x12416d85f90bee 0x1f0c029860f07a6 0xcc423880f0f6e 0x192c2a9854708ba) (w 0x1f6c02f817d0286 0x1fc400e80030c4a 0x12c5bc87e1176e 0x3fa00ec8150396))) (q (q (w 0xce26e80b115e6 0x2212022c0030571 0x5f4111803f0bc6 0x161c03a89fe8093) (w 0x114c095876d0f6e 0x14142fb84f90ace 0x340b8838d0f12 0x1a3c43d83c11032)) (q (w 0x1f0c024881b143a 0x18840be852f0022 0xeec0a186250fb6 0x88c54e844b0ab2) (w 0xbac0018a770386 0x1f840e58b79003a 0x1fc402281ca8023 0x273a008c01116f2)))) (q (q (q (w 0xc141401d8006 0x12e0018546808b 0x5c2029c00304b9 0xc2d3405f8006) (w 0x1a600185c480c3 0x1822036c0030bf9 0xc30640718006 0x1d6001838280e7)) (q (w 0x9e203dc0030c7d 0xc35d407f8006 0x216001811e8107 0x5b2043c00304cd) (w 0xc59d408d8006 0x25600184a6811f 0x3ca04bc00305a1 0xc33e40998006))) (q (q (w 0x28600182ae813f 0x59a052c0030769 0xc15b40a78006 0x6600180188153) (w 0x7d2055c0030559 0xc21f40ad8006 0x2c600181de815f 0x41205ac0030465)) (q (w 0x4440840038006 0x4442558364816f 0x73205cc5330c42 0x25604b80950b3a) (w 0xbc60384270169 0x2dc017c8190d52 0x2c4c0128816816b 0x205a05ac0b5016e)))))) (q (q (q (w 0x2c4c05a80bb809a 0x9c1ec40b5816e 0x62c53f81cd0ae6 0x20c427e80971362) (w 0x2062013c0a70096 0x161c04bc13900ce 0x8040e640bd841e 0xc4033899300c2)) (q (w 0x2f440b40618d52 0x26c09c40679626 0xc404a409b80ce 0x20c441b85710d52) (w 0xc658980670136 0x24c0308469008d 0x2c4c15e8031102e 0x2dc05a802506be))) (q (q (w 0x13405b8b13102e 0xc605b8b13102e 0x84451d40478676 0x200403e89930652) (w 0x4ec01787db08c2 0x203c3db8817018a 0x24e2017c8190106 0x30342e8812d0422)) (q (w 0x21f43fc84ab0b0e 0x31414487190f42 0x1f6c40786af02fa 0x10dc1948091102e) (w 0x11c01780b50aaa 0xc412c80b70062 0x5f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,106115557154856),(2,8302003219252859297951),(3,11806488200063668707345),(4,402911603879095863382613444073036984762372),(5,1835208),(7,9372026980363715403977),(8,1491041),(9,299617157098853695484477120517),(10,72846562326919316090921000),(11,574473698252265859756737200168),(12,12281454625),(14,12953526455),(15,2040039),(16,15100510272),(17,16644636792),(18,572025880273494071),(19,9150670546275687776296),(20,933471774069962972253716488247),(21,63641293525484742607529595456547438647),(22,2039848),(23,1085467574277775415),(24,1085485719910621239),(25,77380661416342122092814471),(27,2089081),(28,35726045062631087805130783762785108000),(29,1013428127350202518),(30,16712081608),(31,38387896287281848531738665),(32,1121528811789205591),(33,1022574139820154865833218457622),(34,1098981675118133396),(35,1085467573875122231),(36,38387564200831634093973536),(37,245),(40,115457101809206639326666783),(41,1499315),(42,13577312605488242204717),(43,110510717607976),(44,472950223541218124266982146088),(46,110510113595432),(47,1351813),(50,1153045214563803169),(52,16980091054),(53,68625756470933596199128701562516209767),(54,101167352111254),(55,70125113998062017532010536),(56,101167016345733),(57,124807187726500),(58,106115624263830),(59,8892344063953201528862),(60,12281905192),(61,139101174423716),(62,136904298799230),(63,9335115471769533186197),(64,1148554809278431447),(66,140204712927391),(67,16711950529),(68,68010157747890537482051728),(69,16711606312),(70,12953575607),(71,1892535),(75,1085498367180505209),(76,106115221569709),(78,8377266582831490986025017424551959),(79,118210453495967),(80,16711622839),(81,1148554810285105371),(82,10537312390),(83,1351720),(84,12953526312),(85,12416639016),(86,12617965608),(87,101167351889960),(88,5050852360840381533085078569623600),(89,7932969247590541787283),(91,1835190),(92,7647000773181579467121407495053343),(93,2031742),(96,1842040971433844782),(97,8322285632),(105,9408960997608574615735),(123,7646782895129870252964139848360001),(126,2031830),(146,13245334262553636167702),(156,1638521),(183,138002468020357),(196,100617059360808),(215,77078208528443739909718206),(220,8560118009300832780328),(221,5192928284126414261219557172297884),(222,574473698252265853157117050920),(224,8560118009300698333224),(240,314470925933212750346121953288),(241,1753161),(243,8301904128510815764552),(247,38388006967750691788636218),(260,139104932864184),(265,11806488200064071442464),(290,132504104607784),(293,1013428127752904905),(296,8560302678328783478967),(300,1753288),(304,9445881507353758130336),(314,16175145000),(320,15638011944),(353,933445177628180507861923258416),(356,38388006967746290789089311),(357,2031816),(378,21104030033902548466414372910912946207),(397,123710024106014),(408,1085491219013312552),(413,1753209),(419,4686036011203483729982),(424,140200551743647),(444,4575283467173465800748),(459,446504633550722663928413208842008329781254),(467,13208422760010325221414),(480,122060220391571),(484,38387859416315550157430815),(487,38387453524891682856165414),(498,279805581116707001826910928918),(532,314473646569911869106960072736),(574,132504910110884),(585,1085494518890553545),(637,27381252195),(647,14020088513051010891868),(654,70125999540867744992256132),(657,68010194902618253036880031),(700,9445746393866841956512),(810,118209782145156),(882,122060220588179),(888,72846082635001760146702469),(889,3547433),(903,279796514062347898620161081366),(916,3547457),(921,3514697),(927,1085491218744410245),(946,1441221704109391903),(951,3481969),(954,124826092412252981700476978),(989,9298194926832661831741),(1005,983142),(1012,76473782561670216627486877),(1040,136353804779640),(1049,1950128462002257951),(1060,3416445),(1066,3383679),(1070,15905816688),(1075,111225640025578959729721392),(1094,1139543211977179324),(1113,3383655),(1119,314474553079777614144353992736),(1148,1835129),(1210,11806425149670160670752),(1215,16912425077),(1217,131956831412335),(1225,1139543211977023664),(1230,111225861386506744732450857),(1280,968389382095954055),(1281,139653412757623),(1288,122060219670551),(1314,999917328266616967),(1338,139104932995256),(1339,16711753912),(1358,17181909193),(1363,140204444491977),(1370,122060220711091),(1385,136904768757953),(1388,1148554810553598177),(1402,945899833727092297571810943031),(1404,1013428127148531847),(1406,8302034745000006516893),(1417,16712081633),(1445,138003609215126),(1448,13872514559911377379369),(1457,139650191532151),(1477,314473344264642967556124303389),(1485,14093884494345342033979),(1487,11806425149670295044137),(1492,4686036011203080994878),(1493,11806479219254303899693),(1499,16711688304),(1511,108202919607636518030991401),(1513,111225344855152482161532969),(1538,123709890871453),(1539,139103322218702),(1546,10134659209),(1560,111225861422538290866479152),(1571,2031703),(1582,1121530462734917815),(1584,7932955736791659724959),(1589,1035942826683719814),(1598,4686036011203685048382),(1625,123710025162956)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613472 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x203a026c07d102d 0xbc02688210082 0xbe05b8031008e 0x5400b82070371) (w 0x1fc400ac0a9048a 0x9d40538493086e 0x5e05b802f0272 0x18c55a801b00e1)) (q (w 0xd421b843d18d6 0x6e40e08cb3002a 0x2a412283310a1a 0x9d400b87fb004e) (w 0x2dc589802f014e 0x5e00880c2802b 0x14cc31380b900ed 0x206c24988130bfe))) (q (q (w 0x5401780b7002e 0x205c09c803716c6 0x205a00ac0b71626 0x543f8833b176e) (w 0x563f08815005e 0x159c16d80730a05 0x5e025850f0ca2 0x189c57a831b0055)) (q (w 0x162429580290792 0x204c194844b0c3a 0x4400a80b70186 0x15c06780888037) (w 0x2be40a781bd0a46 0x1bc00b84830f86 0x1df442487f10152 0x162429583c90c4e)))) (q (q (q (w 0x17fc31980b7002a 0xa0430e801b004a 0xb440b8813014e 0x5c0118139002f) (w 0x3c1654017805a 0x542da802d002e 0x49200bc0b70cd6 0xfc0f083a701c2)) (q (w 0x5f42c4852f0092 0x5c00a88130652 0x4e2008c0110186 0x19ac008801b801e) (w 0x8c00a85b5016e 0x19ac008800f003e 0x4600a85b5016e 0x1eec2bc8afd07b1))) (q (q (w 0x3c4004023900e 0x16d41af86b70046 0xe5a007c4ab002a 0x24000804f0026) (w 0x11bc3ba825b001e 0x13ec5e981ef08d6 0x30409680650e62 0x2e7c5d5836705be)) (q (w 0x1ca437987330ede 0x1e0c16185910956 0x2ea43c3877b0f0a 0x2d442ff83470d6e) (w 0x19ac2da86250a72 0x192c05b844b0c3a 0xfc111832906be 0x540088633002e))))) (q (q (q (q (w 0x44319803f0fb6 0x204a000c017002a 0x4400a833518fa 0x2f3c50880428013) (w 0x204c4c1831b02fa 0x16d4459844b0c3a 0x445a8877b0012 0x2dc00b85390c3a)) (q (w 0x2dc335801b002a 0x205a004c0150b6a 0x400487f1010e 0x2619d8001816e) (w 0x3e004802d102d 0x1fc2008c3cf0041 0x44319803f15a6 0x15640be85890a5e))) (q (q (w 0x2440088170fb6 0x2605b8015001e 0x6004800103c5 0x3e01680098176) (w 0xd9c1f2809d0e3d 0x5bc00640118446 0xf041a881bb0952 0x206a009c0850066)) (q (w 0x4440940018002 0x7c6028261025a 0x4626480810d32 0x1f0c0be80bf0e1d) (w 0x88c31288010fb6 0x12c56c81af063e 0x2405b8001154e 0x440098015001e)))) (q (q (q (w 0x28c34c801f001e 0x132404080150b6a 0x2b640d7831f0a52 0x2405b8aa70096) (w 0x2dc04387f10002 0x2a7412c400f8012 0x2dc000800f0d32 0x88c3b240018012)) (q (w 0x600087e08013 0x11f428e805d0e7d 0x9d405380010272 0x3e000807911f2) (w 0x2054007833b00f1 0x305402c400f8002 0x14c0c4806d0542 0x2ac05780ad014e))) (q (q (w 0x31843e140118002 0x206463e82c9063e 0x205c05d801100d2 0x2ac04780531026) (w 0x400780ad05b6 0x440344013805a 0x189a008c001015a 0x2ec295897f01ee)) (q (w 0x4c407861f102e 0x2064000808f1026 0x4045800f0022 0x2b400187f0801f) (w 0x4e2001c00f0002 0x198460385f30496 0x23e4354804b111a 0x4e41008992801f)))))) (q (q (q (q (q (w 0x23e40078069012e 0x3e40c881510ba 0x3c40b80a114e9 0x3e40c8001102a) (w 0x1f0a008c8f9102d 0x30c400287731066 0x88c40c85670afa 0x2ec40b80030022)) (q (w 0x40478813001e 0x1fa42f98a008027 0x56000804b014a 0xcb45c585d70851) (w 0x127c1c4807e802f 0xc6c06b800508a6 0x543db80170f86 0x88c40c844b0032))) (q (q (w 0x162401b8a030a5e 0xc00881390026 0x23c409800f0176 0x199a002c8170002) (w 0xcb424f831b1696 0x17c32a80390076 0x4e40098005008a 0x112c00c80530096)) (q (w 0x4429782231032 0x3c05d88170006 0x16000808f1026 0x219c4ce805506f1) (w 0x1dbc4ba82131736 0x1dec3c1872910aa 0x14bc11180190f0e 0xdc000808f1406)))) (q (q (q (w 0x1c7a008c5890006 0xcb41b487c300d6 0x1421482db063e 0x162400886270bae) (w 0x205c05d80371406 0x3c29782230032 0xc000808f1026 0x2e53b800a800b)) (q (w 0x206400280a10412 0x14418d40058002 0x1c3d4400f8956 0x1cfc06b805b0f86) (w 0x2914372800d0de2 0x1ca409c855504a2 0x23e400788150f0e 0x25fc313877b10aa))) (q (q (w 0xc40985330c96 0xdc000808f1406 0x112c00280bb102e 0x1f0c18f806a800f) (w 0x1ca4003800918fa 0x18cc31387870ef6 0xdc501897f0a66 0x204c00188170176)) (q (w 0x143258001011e 0x28453b803c800f 0x1f0a004c001000e 0x206c05888bf065a) (w 0x88c232881101a6 0x29dc4008009102a 0x204c00280070142 0x400c8003011e))))) (q (q (q (w 0x203a003c0fd000b 0x29dc4004005800a 0x1c050800508c2 0x119c17a40058002) (w 0x25fc23488f903ce 0x3402f807b1032 0x264059807501b2 0x1f0c299808d003a)) (q (w 0x204c3f8880f102e 0xc000808f00a6 0xe05d8c47000a 0x43f8809f101d) (w 0xe6238003000a 0x2a002c0050fe1 0x317400080030142 0x400280030096))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h42 h44 h64 h76 h106 h114 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2613472 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4103 u42 42) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1159 85),(R u101 Z1985 101),(R u57 Z2950 57)⟩,⟨Z331,Z1338,Z2325,Z3247⟩,⟨Z707,Z1536,(R u114 Z2588 114),Z3540⟩,⟨Z954,Z1655,(R u114 Z2798 114),Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4130,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1199,Z2042,(R u57 Z3014 57)⟩,⟨(R u65 Z446 65),(R Z1389 u123 123),Z2370,Z3300⟩,⟨Z770,Z1554,(R Z2642 u123 123),Z3615⟩,⟨Z990,(R Z1791 u33 33),Z2841,Z3886⟩⟩,⟨⟨(R u65 Z130 65),Z1224,(R (R Z2086 u33 33) u42 42),(R u121 Z3138 121)⟩,⟨(R u12 Z519 12),(R Z1443 u76 76),Z2409,Z3325⟩,⟨(R u12 Z794 12),Z1584,(R u114 Z2675 114),Z3742⟩,⟨Z1041,Z1848,Z2887,Z3969⟩⟩,⟨⟨(R Z188 u76 76),(R u121 Z1271 121),(R u44 (R u12 Z2232 12) 44),Z3206⟩,⟨(R u12 Z570 12),Z1506,Z2435,Z3465⟩,⟨(R (R Z906 u17 17) u50 50),(R (R Z1628 u28 28) u64 64),Z2691,Z3816⟩,⟨(R u85 Z1107 85),(R u37 Z1913 37),(R u57 Z2923 57),(R (R Z4054 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4110,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1169 85),(R u101 Z1995 101),(R u121 Z2976 121)⟩,⟨(R Z349 u69 69),(R Z1362 u28 28),Z2339,(R Z3260 u123 123)⟩,⟨Z720,Z1540,(R u114 Z2592 114),Z3566⟩,⟨Z967,(R u114 Z1750 114),Z2811,Z3866⟩⟩,⟨⟨⟨Z87,Z4138,Z87,Z87⟩,Z1205,Z2046,(R (R Z3099 u108 108) u123 123)⟩,⟨Z459,(R Z1393 u123 123),(R Z2380 u106 106),Z3304⟩,⟨Z775,Z1560,Z2647,Z3619⟩,⟨(R Z1013 u28 28),Z1799,Z2851,(R (R Z3907 u42 42) u106 106)⟩⟩,⟨⟨Z151,Z1230,(R (R Z2112 u97 97) u106 106),(R Z3155 u117 117)⟩,⟨Z529,Z1470,Z2414,Z3331⟩,⟨Z806,Z1588,Z2679,Z3756⟩,⟨(R u85 Z1062 85),(R Z1868 u108 108),Z2906,Z3974⟩⟩,⟨⟨(R Z193 u76 76),Z1305,(R u44 (R u12 Z2243 12) 44),Z3210⟩,⟨Z621,Z1513,Z2465,Z3501⟩,⟨(R u114 Z925 114),(R (R Z1632 u28 28) u64 64),Z2767,Z3826⟩,⟨(R u85 Z1112 85),(R u101 Z1934 101),(R u121 Z2931 121),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4115 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1182,(R u101 Z2000 101),(R u57 Z3000 57)⟩,⟨Z402,(R Z1366 u28 28),Z2349,Z3292⟩,⟨Z724,Z1544,Z2615,Z3574⟩,⟨Z979,(R (R Z1760 u97 97) u106 106),Z2815,Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4151,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1216,Z2050,Z3105⟩,⟨Z491,Z1425,Z2391,Z3308⟩,⟨Z780,Z1569,Z2655,Z3651⟩,⟨Z1023,Z1809,(R Z2856 u117 117),Z3940⟩⟩,⟨⟨(R u12 Z158 12),Z1235,(R (R Z2217 u108 108) u123 123),(R Z3181 u64 64)⟩,⟨Z554,(R u85 Z1482 85),Z2418,Z3399⟩,⟨Z817,Z1595,Z2683,Z3774⟩,⟨(R u21 Z1077 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2910,Z4022⟩⟩,⟨⟨Z287,(R Z1312 u28 28),(R u101 Z2304 101),(R Z3232 u64 64)⟩,⟨Z645,Z1518,(R Z2484 u108 108),Z3512⟩,⟨(R u114 Z929 114),Z1644,(R u114 Z2790 114),Z3830⟩,⟨(R u21 Z1140 21),(R u101 Z1938 101),(R u121 Z2939 121),(R (R Z4068 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z4122 u42 42) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1191,Z2025,(R u57 Z3010 57)⟩,⟨(R u1 Z408 1),Z1373,Z2358,Z3296⟩,⟨Z756,Z1549,Z2626,Z3579⟩,⟨(R Z983 u81 81),Z1782,Z2837,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4167,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1220,Z2055,(R u57 Z3117 57)⟩,⟨(R (R Z511 u76 76) u106 106),Z1433,Z2399,Z3314⟩,⟨(R u12 Z788 12),Z1574,Z2665,Z3665⟩,⟨Z1037,(R Z1814 u97 97),(R Z2880 u64 64),Z3952⟩⟩,⟨⟨Z179,(R u57 Z1248 57),(R Z2222 u123 123),Z3194⟩,⟨Z558,Z1496,Z2425,Z3439⟩,⟨(R Z824 u76 76),Z1599,(R u114 Z2687 114),Z3789⟩,⟨(R u21 Z1085 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2916 57),Z4030⟩⟩,⟨⟨Z293,Z1331,(R u101 Z2313 101),(R Z3236 u64 64)⟩,⟨(R Z665 u69 69),Z1529,Z2488,Z3521⟩,⟨Z943,Z1650,Z2794,Z3854⟩,⟨(R u21 Z1145 21),(R u37 Z1960 37),(R u121 Z2943 121),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4104,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1166 85),(R u101 Z1986 101),(R u57 Z2953 57)⟩,⟨Z334,Z1339,Z2329,Z3252⟩,⟨Z708,Z1537,(R u114 Z2589 114),Z3545⟩,⟨Z956,Z1656,Z2799,Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4132,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1200,Z2043,(R u57 Z3015 57)⟩,⟨(R u65 Z447 65),(R Z1390 u123 123),Z2371,Z3301⟩,⟨Z772,Z1557,(R Z2644 u123 123),Z3616⟩,⟨Z1001,Z1796,Z2842,Z3896⟩⟩,⟨⟨Z141,Z1225,(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨(R u12 Z520 12),(R Z1444 u76 76),Z2411,Z3326⟩,⟨(R u12 Z796 12),Z1585,(R u114 Z2676 114),Z3749⟩,⟨(R u21 Z1044 21),Z1850,Z2888,(R (R Z3970 u42 42) u106 106)⟩⟩,⟨⟨(R Z189 u76 76),(R u121 Z1274 121),(R u44 (R u12 Z2233 12) 44),Z3207⟩,⟨(R u44 (R u12 Z578 12) 44),Z1507,Z2437,Z3491⟩,⟨Z920,(R (R Z1629 u28 28) u64 64),Z2692,Z3817⟩,⟨(R u85 Z1108 85),(R u37 Z1914 37),(R u57 Z2925 57),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4111,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1170 85),(R u101 Z1996 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨Z379,(R Z1363 u28 28),Z2343,(R Z3262 u123 123)⟩,⟨Z721,Z1541,(R u114 Z2593 114),Z3568⟩,⟨Z969,Z1751,Z2812,Z3868⟩⟩,⟨⟨⟨Z88,Z4139,Z88,Z88⟩,Z1213,Z2047,(R (R Z3101 u108 108) u123 123)⟩,⟨(R u12 Z462 12),Z1421,Z2382,Z3305⟩,⟨Z776,Z1562,Z2652,Z3620⟩,⟨(R Z1014 u28 28),Z1800,Z2852,Z3909⟩⟩,⟨⟨(R u12 Z152 12),Z1231,Z2170,Z3158⟩,⟨Z538,(R u85 Z1475 85),Z2415,Z3339⟩,⟨Z807,Z1589,Z2680,Z3757⟩,⟨(R u85 Z1066 85),(R Z1869 u108 108),Z2907,Z3977⟩⟩,⟨⟨(R Z272 u5 5),(R Z1309 u28 28),Z2276,Z3211⟩,⟨Z622,Z1515,Z2469,Z3508⟩,⟨Z926,Z1634,Z2768,Z3827⟩,⟨(R u21 Z1130 21),(R u101 Z1935 101),(R u121 Z2932 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4117 u42 42) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1187,Z2009,(R u57 Z3001 57)⟩,⟨Z403,Z1369,(R Z2351 u42 42),Z3293⟩,⟨Z747,Z1545,Z2616,Z3575⟩,⟨Z980,Z1765,Z2823,Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4152,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1217,Z2051,(R u57 Z3106 57)⟩,⟨Z502,Z1427,Z2392,Z3309⟩,⟨(R u12 Z783 12),Z1571,Z2656,Z3658⟩,⟨Z1026,Z1810,(R Z2858 u117 117),Z3945⟩⟩,⟨⟨(R u12 Z161 12),(R u57 Z1239 57),(R (R Z2219 u108 108) u123 123),(R Z3182 u64 64)⟩,⟨Z555,(R u85 Z1488 85),Z2420,Z3428⟩,⟨Z818,Z1596,(R u114 Z2684 114),Z3784⟩,⟨(R u21 Z1078 21),(R u101 Z1889 101),Z2911,(R (R Z4023 u42 42) u106 106)⟩⟩,⟨⟨Z288,(R Z1314 u28 28),(R u101 Z2307 101),(R Z3233 u64 64)⟩,⟨Z647,Z1519,Z2485,Z3515⟩,⟨(R Z930 u81 81),Z1645,(R u114 Z2791 114),Z3832⟩,⟨(R u21 Z1141 21),(R u101 Z1940 101),(R u121 Z2940 121),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z4123 u42 42) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1193,Z2028,(R u57 Z3011 57)⟩,⟨(R u65 Z434 65),Z1375,Z2359,Z3297⟩,⟨Z761,Z1551,Z2630,Z3589⟩,⟨(R Z985 u81 81),Z1784,Z2838,Z3882⟩⟩,⟨⟨(R u65 Z127 65),Z1221,Z2056,(R u57 Z3118 57)⟩,⟨Z512,Z1435,Z2401,Z3318⟩,⟨(R u12 Z789 12),Z1580,Z2666,Z3668⟩,⟨Z1038,Z1818,(R Z2881 u64 64),Z3954⟩⟩,⟨⟨Z180,(R u57 Z1251 57),(R u44 Z2229 44),Z3200⟩,⟨(R Z559 u76 76),Z1500,Z2426,Z3445⟩,⟨Z883,Z1600,(R u114 Z2688 114),Z3791⟩,⟨(R u85 Z1103 85),Z1905,(R u57 Z2918 57),(R (R Z4039 u42 42) u106 106)⟩⟩,⟨⟨(R Z297 u69 69),Z1335,(R u101 Z2316 101),Z3239⟩,⟨Z671,Z1530,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3522⟩,⟨Z944,Z1651,Z2795,Z3858⟩,⟨Z1154,(R u37 Z1969 37),(R u121 Z2944 121),Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4105,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1167 85),(R u101 Z1987 101),(R u121 Z2973 121)⟩,⟨Z335,Z1340,Z2332,(R Z3258 u123 123)⟩,⟨Z718,Z1538,(R u114 Z2590 114),Z3563⟩,⟨(R Z957 u17 17),Z1657,(R Z2803 u117 117),Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4134,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1201,Z2044,Z3052⟩,⟨(R u65 Z450 65),(R Z1391 u123 123),Z2375,Z3302⟩,⟨Z773,Z1558,(R Z2645 u123 123),Z3617⟩,⟨Z1002,Z1797,Z2849,Z3897⟩⟩,⟨⟨(R u12 Z146 12),Z1226,(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨(R u12 Z522 12),(R Z1445 u76 76),Z2412,Z3327⟩,⟨Z797,Z1586,(R u114 Z2677 114),Z3752⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1865 u108 108),Z2893,Z3971⟩⟩,⟨⟨(R Z191 u76 76),(R u121 Z1277 121),(R u44 (R u12 Z2241 12) 44),Z3208⟩,⟨(R u44 (R u12 Z580 12) 44),Z1511,(R u44 Z2446 44),Z3495⟩,⟨Z923,(R Z1630 u64 64),Z2693,Z3820⟩,⟨(R u85 Z1109 85),(R u101 Z1932 101),(R u57 Z2927 57),Z4056⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4113,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1171 85),(R u101 Z1997 101),(R u121 Z2979 121)⟩,⟨Z400,(R Z1364 u28 28),Z2344,(R Z3263 u123 123)⟩,⟨Z722,Z1542,Z2594,Z3570⟩,⟨Z970,(R u114 Z1754 114),Z2813,Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4140,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1214,Z2048,(R (R Z3102 u108 108) u123 123)⟩,⟨(R u12 Z471 12),Z1422,Z2385,Z3306⟩,⟨Z777,Z1563,Z2653,Z3644⟩,⟨(R Z1015 u28 28),Z1801,(R Z2853 u117 117),Z3914⟩⟩,⟨⟨(R u12 Z155 12),Z1233,Z2211,(R Z3179 u64 64)⟩,⟨Z550,(R u85 Z1478 85),Z2416,Z3341⟩,⟨Z812,Z1591,Z2681,Z3762⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z1870 u108 108),Z2908,Z3978⟩⟩,⟨⟨Z284,(R Z1310 u28 28),(R u37 Z2278 37),Z3227⟩,⟨(R Z640 u5 5),Z1516,(R Z2482 u108 108),Z3509⟩,⟨(R u114 Z927 114),Z1635,(R (R Z2776 u50 50) u53 53),Z3828⟩,⟨(R u21 Z1131 21),(R u101 Z1936 101),(R u121 Z2933 121),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4120 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1189,Z2011,(R u57 Z3002 57)⟩,⟨Z404,Z1370,(R Z2352 u42 42),Z3294⟩,⟨Z749,Z1546,Z2618,Z3577⟩,⟨Z981,Z1773,Z2824,Z3879⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4153,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1218,Z2052,(R u57 Z3111 57)⟩,⟨(R (R Z507 u76 76) u106 106),Z1429,Z2394,Z3310⟩,⟨Z785,Z1572,Z2657,Z3661⟩,⟨Z1029,Z1811,Z2859,Z3946⟩⟩,⟨⟨Z174,(R u57 Z1242 57),(R (R Z2220 u108 108) u123 123),(R Z3184 u64 64)⟩,⟨Z556,(R u85 Z1490 85),Z2421,Z3433⟩,⟨Z819,Z1597,(R u114 Z2685 114),Z3786⟩,⟨(R u21 Z1080 21),(R u101 Z1891 101),(R u57 Z2914 57),Z4025⟩⟩,⟨⟨Z290,Z1325,(R u101 Z2310 101),(R Z3234 u64 64)⟩,⟨Z648,Z1520,(R Z2486 u108 108),Z3517⟩,⟨Z936,Z1646,(R u114 Z2792 114),Z3833⟩,⟨(R u21 Z1142 21),(R u101 Z1941 101),(R u121 Z2941 121),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4124,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1195,Z2030,(R u57 Z3012 57)⟩,⟨(R u65 Z441 65),Z1381,Z2365,Z3298⟩,⟨Z762,Z1552,Z2639,Z3608⟩,⟨(R Z988 u81 81),Z1785,Z2839,Z3883⟩⟩,⟨⟨(R u65 Z128 65),Z1222,Z2057,(R u121 Z3132 121)⟩,⟨(R u12 Z515 12),Z1438,Z2402,Z3321⟩,⟨Z791,Z1582,Z2667,Z3670⟩,⟨Z1039,Z1841,(R Z2884 u64 64),Z3960⟩⟩,⟨⟨Z183,(R u121 Z1265 121),(R u44 (R u12 Z2230 12) 44),Z3204⟩,⟨(R u12 Z566 12),Z1501,Z2427,Z3446⟩,⟨Z894,Z1603,(R u114 Z2689 114),Z3792⟩,⟨(R u85 Z1104 85),(R u37 Z1907 37),(R u57 Z2919 57),Z4050⟩⟩,⟨⟨Z308,Z1336,(R u101 Z2320 101),Z3240⟩,⟨Z700,Z1532,(R u121 (R u114 Z2516 114) 121),Z3524⟩,⟨Z945,Z1653,(R u114 Z2796 114),Z3859⟩,⟨(R u85 Z1156 85),(R u37 Z1970 37),(R (R u121 Z2945 121) u123 123),Z4077⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4107,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1168 85),(R u101 Z1988 101),(R u121 (R u114 Z2974 114) 121)⟩,⟨Z346,Z1341,Z2333,(R Z3259 u123 123)⟩,⟨Z719,Z1539,(R u114 Z2591 114),Z3564⟩,⟨(R Z959 u17 17),Z1658,Z2806,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4137,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1202,Z2045,(R (R Z3074 u28 28) u64 64)⟩,⟨Z455,(R Z1392 u123 123),(R Z2377 u106 106),Z3303⟩,⟨Z774,Z1559,(R Z2646 u123 123),Z3618⟩,⟨(R Z1011 u28 28),Z1798,Z2850,Z3903⟩⟩,⟨⟨(R u12 Z149 12),Z1227,(R u121 Z2109 121),(R u121 Z3150 121)⟩,⟨Z524,(R Z1446 u76 76),Z2413,Z3328⟩,⟨Z805,Z1587,Z2678,Z3753⟩,⟨(R u85 Z1060 85),(R Z1866 u108 108),Z2897,Z3972⟩⟩,⟨⟨(R Z192 u76 76),Z1288,(R u44 (R u12 Z2242 12) 44),Z3209⟩,⟨(R (R u12 Z586 12) u28 28),Z1512,(R Z2459 u64 64),Z3500⟩,⟨(R u114 Z924 114),(R (R Z1631 u28 28) u64 64),Z2753,Z3823⟩,⟨(R u85 Z1111 85),(R u101 Z1933 101),(R u57 Z2929 57),Z4058⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4114 u42 42) u106 106),Z35,Z35⟩,Z1180,(R u101 Z1998 101),(R u121 (R u114 Z2981 114) 121)⟩,⟨Z401,(R Z1365 u28 28),Z2345,Z3291⟩,⟨Z723,Z1543,Z2613,Z3572⟩,⟨Z971,(R u114 Z1757 114),Z2814,Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4150,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1215,Z2049,(R (R Z3103 u108 108) u123 123)⟩,⟨(R u12 Z473 12),Z1424,Z2390,Z3307⟩,⟨Z779,Z1566,Z2654,Z3645⟩,⟨Z1017,Z1808,(R Z2855 u117 117),Z3915⟩⟩,⟨⟨Z157,Z1234,Z2214,(R Z3180 u64 64)⟩,⟨Z551,(R u85 Z1481 85),Z2417,Z3378⟩,⟨Z813,Z1592,Z2682,Z3763⟩,⟨Z1076,(R u37 Z1875 37),Z2909,Z3980⟩⟩,⟨⟨Z285,(R Z1311 u28 28),(R u37 Z2287 37),Z3231⟩,⟨(R Z643 u5 5),Z1517,(R Z2483 u108 108),Z3510⟩,⟨(R u114 Z928 114),Z1638,(R (R Z2778 u50 50) u53 53),Z3829⟩,⟨(R u21 Z1133 21),(R u101 Z1937 101),(R u121 Z2934 121),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4121 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1190,Z2019,(R u57 Z3003 57)⟩,⟨Z405,Z1372,(R Z2355 u42 42),Z3295⟩,⟨Z751,Z1547,Z2619,Z3578⟩,⟨Z982,Z1775,(R Z2829 u53 53),Z3880⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4165,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1219,Z2054,(R u57 Z3112 57)⟩,⟨(R (R Z508 u76 76) u106 106),Z1431,Z2398,Z3312⟩,⟨Z787,Z1573,Z2664,Z3663⟩,⟨Z1036,(R Z1813 u97 97),Z2863,(R (R Z3950 u42 42) u106 106)⟩⟩,⟨⟨Z177,(R u57 Z1245 57),(R (R Z2221 u108 108) u123 123),Z3193⟩,⟨Z557,(R u85 Z1493 85),Z2424,Z3437⟩,⟨Z823,Z1598,(R u114 Z2686 114),Z3787⟩,⟨(R u21 Z1083 21),(R u101 Z1895 101),(R u57 Z2915 57),Z4027⟩⟩,⟨⟨Z291,Z1328,(R u101 Z2311 101),(R Z3235 u64 64)⟩,⟨Z657,Z1527,(R Z2487 u108 108),Z3519⟩,⟨Z941,Z1649,Z2793,Z3835⟩,⟨(R u21 Z1143 21),Z1957,(R u121 Z2942 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4126,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1197,Z2031,(R u57 Z3013 57)⟩,⟨(R u65 Z443 65),Z1384,Z2369,Z3299⟩,⟨Z764,Z1553,(R Z2641 u123 123),Z3614⟩,⟨Z989,(R Z1787 u33 33),Z2840,Z3884⟩⟩,⟨⟨(R u65 Z129 65),Z1223,Z2060,(R u121 Z3137 121)⟩,⟨(R u12 Z518 12),(R Z1441 u76 76),Z2404,Z3322⟩,⟨Z793,Z1583,(R u114 Z2674 114),Z3701⟩,⟨Z1040,Z1845,(R Z2885 u64 64),Z3965⟩⟩,⟨⟨Z186,(R u121 Z1268 121),(R u44 Z2231 44),Z3205⟩,⟨(R u44 (R u12 Z569 12) 44),Z1504,Z2428,Z3460⟩,⟨Z897,Z1606,Z2690,Z3810⟩,⟨(R u85 Z1106 85),(R u37 Z1908 37),(R u57 Z2922 57),Z4053⟩⟩,⟨⟨Z309,Z1337,(R u101 Z2322 101),Z3245⟩,⟨Z705,Z1533,(R u114 Z2579 114),Z3525⟩,⟨Z946,Z1654,(R u114 Z2797 114),Z3860⟩,⟨(R u85 Z1157 85),(R u37 Z1972 37),(R u57 Z2947 57),Z4078⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
