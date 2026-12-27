import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2610752 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226767) (lf 140202833862863) (lf 3309933)) (node (lf 9961593105864873598982) (lf 33538661785629) (lf 9298240007368015970476) (lf 100066161770526)) (node (lf 87421711769747) (lf 56629748359175) (lf 140754468831420) (lf 138550679928886)) (node (lf 1351717) (lf 6241820693) (lf 3309863) (lf 136354877866086))) (node (node (lf 4630585349) (lf 132504104607919) (lf 15906709669) (lf 3375481)) (node (lf 82814444134824463330082835) (lf 139100905971885) (lf 111225344864161882050265136) (lf 1597603)) (node (lf 86322065875085) (lf 1695939) (lf 141304224751841) (lf 688195)) (node (lf 56627600613383) (lf 8120967253) (lf 3522869) (lf 56627600613383))) (node (node (lf 4765048839) (lf 1482805) (lf 66527500755017) (lf 3408255)) (node (lf 12147925125) (lf 34638307647519) (lf 13651140117477859147826) (lf 13087604776)) (node (lf 8191075032088930599054) (lf 15906480325) (lf 3293443) (lf 876616)) (node (lf 792726454291169416) (lf 68725987057741) (lf 3547567) (lf 792726454291169416))) (node (node (lf 92918464454791) (lf 11437260579116744491030) (lf 1117024664621465768) (lf 86871887822876)) (node (lf 14429642887) (lf 1441187619047702576) (lf 2039929) (lf 12080472116)) (node (lf 106113677910161) (lf 62127843418185) (lf 3211543) (lf 126458199326806)) (node (lf 7315365933) (lf 69825498701915) (lf 3277149) (lf 7315365933)))) (node (node (node (lf 1204357) (lf 1450033) (lf 122609976598687) (lf 3244399)) (node (lf 1187857) (lf 106115557187741) (lf 62129856897071) (lf 10603888670)) (node (lf 120407060603027) (lf 127008023109831) (lf 2089087) (lf 12885590080)) (node (lf 10773132750418740527108) (lf 6376054807) (lf 3457321) (lf 16643981419))) (node (node (lf 11074084997) (lf 132504104607917) (lf 1892455) (lf 3473785)) (node (lf 1220629) (lf 9298023808194401632412) (lf 141303419347121) (lf 1335380)) (node (lf 8117414157133615939724) (lf 1925339) (lf 141304224555201) (lf 15033983072)) (node (lf 96218610196615) (lf 1549304248285167688) (lf 3473719) (lf 96218610196615))) (node (node (lf 13355786375) (lf 11363716796102272647188) (lf 66528037642281) (lf 85771570872336)) (node (lf 47832446984211) (lf 106115691405495) (lf 8389566549) (lf 126455112319016)) (node (lf 18144022470673) (lf 7449747535) (lf 3416479) (lf 16912449608)) (node (lf 1044931881915957384) (lf 68725718556701) (lf 3195211) (lf 1044931881915957384))) (node (node (lf 11342520453) (lf 12819325083) (lf 1007723) (lf 105563585773596)) (node (lf 7896026205551422750854) (lf 1153027620231151776) (lf 8389615707) (lf 138550545711156)) (node (lf 15100813469) (lf 53331750363153) (lf 3162395) (lf 136353804124246)) (node (lf 15906349229) (lf 69825498701855) (lf 3408225) (lf 15906349229)))) (node (node (node (lf 1335431) (lf 35737416572945) (lf 12986944728738600452128) (lf 3408241)) (node (lf 79724190736521) (lf 139100906021021) (lf 69826438291503) (lf 131951999451166)) (node (lf 981886983952621714) (lf 5436416071) (lf 1720444884026638398) (lf 12885778496)) (node (lf 12148121765) (lf 122060220711062) (lf 3195179) (lf 17047576702))) (node (node (lf 13221798021) (lf 132503030800529) (lf 13208364209916567371846) (lf 3219847)) (node (lf 46732801187861) (lf 35738356211759) (lf 1007733) (lf 15436374118)) (node (lf 52229017165847) (lf 7315529805) (lf 141303419248833) (lf 16643981379)) (node (lf 8486322024707295297670) (lf 14967087323) (lf 3522875) (lf 8486322024707295297670))) (node (node (lf 13355901063) (lf 12617949332) (lf 13282196226605859799080) (lf 13087408144)) (node (lf 10256777031044682629126) (lf 106115691307167) (lf 2040039) (lf 105565196386356)) (node (lf 35736342732817) (lf 14966989007) (lf 3178761) (lf 15435874388)) (node (lf 1433773) (lf 123709890977949) (lf 3342667) (lf 1433773))) (node (node (lf 42333143965709) (lf 68723839311931) (lf 68727060930637) (lf 117658213859356)) (node (lf 10067542152) (lf 581699) (lf 2072701) (lf 12214403126)) (node (lf 15100813457) (lf 123709085573265) (lf 3522845) (lf 15033262176)) (node (lf 7449485359) (lf 69825364353055) (lf 3359079) (lf 7449485359)))) (node (node (node (lf 873787397950718084) (lf 106114751783081) (lf 1153045214564941984) (lf 3539313)) (node (lf 7674638256168252833928) (lf 106115557073053) (lf 1974385) (lf 11275624488)) (node (lf 51129505521685) (lf 1695949) (lf 141304358969569) (lf 138551351017536)) (node (lf 30239724216359) (lf 6510272585) (lf 3375413) (lf 138555109113976))) (node (node (lf 2617368583) (lf 3959857203) (lf 1908841) (lf 3441021)) (node (lf 12147925139) (lf 69823350956063) (lf 1007699) (lf 16644333688)) (node (lf 86441664369572614550765582) (lf 14832771277) (lf 3195139) (lf 688200)) (node (lf 10920940888539839889416) (lf 68725987057755) (lf 3440961) (lf 10920940888539839889416))) (node (node (lf 40134925950981) (lf 1396149973036711974) (lf 16712081641) (lf 123154966773776)) (node (lf 10671546503) (lf 9371810785588483047582) (lf 2089143) (lf 12080283700)) (node (lf 106113677910173) (lf 1712209) (lf 3457297) (lf 16643981396)) (node (lf 3288703013) (lf 139103322218653) (lf 3211609) (lf 3288703013))) (node (node (lf 112710479093893) (lf 35738221977629) (lf 16980517101) (lf 138548935098396)) (node (lf 17044376608787) (lf 1630403) (lf 14020088513050675216444) (lf 126456051843126)) (node (lf 319523) (lf 132506252353681) (lf 3195173) (lf 138553498501216)) (node (lf 11879702695) (lf 123710025195679) (lf 3539303) (lf 11879702695))))) (node (node (node (node (lf 155653) (lf 16040583343) (lf 123710025097375) (lf 3342701)) (node (lf 113809185431687) (lf 68723570810925) (lf 1957999) (lf 105563719991326)) (node (lf 102815008792731) (lf 56630687948871) (lf 140754468700348) (lf 139650191573046)) (node (lf 29140078370853) (lf 102762974726246480931749908) (lf 3375401) (lf 138553901154406))) (node (node (lf 2483200005) (lf 132503030849681) (lf 15839592644) (lf 3408249)) (node (lf 10134659219) (lf 139100905971869) (lf 13577312605488510795824) (lf 589859)) (node (lf 103914386186389) (lf 1794255) (lf 141304224751809) (lf 1597524)) (node (lf 56628540203047) (lf 8120868937) (lf 3359031) (lf 56628540203047))) (node (node (lf 9597689991) (lf 11363464594523139899412) (lf 66527500754985) (lf 3441023)) (node (lf 810733704834072708) (lf 69823216672815) (lf 8389599349) (lf 11274879016)) (node (lf 8191210140627843104918) (lf 15906611405) (lf 3318163) (lf 1925192)) (node (lf 1044931881915957412) (lf 53332555702301) (lf 3342663) (lf 1044931881915957412))) (node (node (lf 11342520455) (lf 104465886920854) (lf 893035) (lf 10940022812)) (node (lf 14429905047) (lf 1441187619047702560) (lf 206716307144808) (lf 15772057652)) (node (lf 123708011454623) (lf 62128917192781) (lf 3227927) (lf 14362173526)) (node (lf 15906250925) (lf 69825498701911) (lf 3211615) (lf 15906250925)))) (node (node (node (lf 1335429) (lf 35737416622121) (lf 9371950412022486253726) (lf 3285391)) (node (lf 82209907429028706310520840) (lf 139101174472891) (lf 69826572574799) (lf 117658348077086)) (node (lf 102815008776339) (lf 118211393151111) (lf 1720444884832075870) (lf 117660629778496)) (node (lf 99517413531813) (lf 5839052823) (lf 3506473) (lf 16644923512))) (node (node (lf 13221568645) (lf 132503030833297) (lf 61029942616103) (lf 3506553)) (node (lf 29139004465171) (lf 1564735) (lf 9445818464107210014928) (lf 14362001443)) (node (lf 8117414157133615890572) (lf 1053962173398220994) (lf 141303956250849) (lf 15436636262)) (node (lf 127005338443943) (lf 1794139) (lf 3522871) (lf 127005338443943))) (node (node (lf 11208351879) (lf 11363716799950764670996) (lf 62129453998121) (lf 10939924496)) (node (lf 30238650327047) (lf 106115691405471) (lf 8389566517) (lf 131952670539816)) (node (lf 35736342749213) (lf 7449862223) (lf 3514795) (lf 17046683720)) (node (lf 1044931881915941000) (lf 68725718491165) (lf 3244363) (lf 1044931881915941000))) (node (node (lf 11342585993) (lf 104466222637210) (lf 1941739) (lf 13087506460)) (node (lf 10134659209) (lf 9445602264933595480224) (lf 8389615675) (lf 139650057355316)) (node (lf 123705863938193) (lf 62127843385361) (lf 3244315) (lf 138552827412566)) (node (lf 1433647) (lf 69825364451415) (lf 3490145) (lf 1433647)))) (node (node (node (lf 1597575) (lf 62126769446953) (lf 141302345490641) (lf 3441009)) (node (lf 6493974569610265067656) (lf 106115557138605) (lf 110620845065368920025317422) (lf 136350046027806)) (node (lf 1286173) (lf 7047094345) (lf 14093884496544365527102) (lf 15772155968)) (node (lf 12148056197) (lf 6510272597) (lf 3244331) (lf 136355548954736))) (node (node (lf 1105927) (lf 8855301943827497320616) (lf 13208364209916567371814) (lf 3375485)) (node (lf 46732801122309) (lf 35738356211743) (lf 958563) (lf 1925283)) (node (lf 52228882882575) (lf 6241755205) (lf 9482770506747171700928) (lf 16644595832)) (node (lf 1384489) (lf 14967070875) (lf 3350935) (lf 1384489))) (node (node (lf 7305658333200028598407) (lf 12148048020) (lf 16175145191) (lf 9664266256)) (node (lf 10671546515) (lf 140200551768223) (lf 2040023) (lf 12080144436)) (node (lf 53328528777233) (lf 14027448463) (lf 3178765) (lf 876628)) (node (lf 1532077) (lf 139103053766813) (lf 3391829) (lf 1532077))) (node (node (lf 9887797121271134789636) (lf 33539064504349) (lf 68727060930605) (lf 123155772080156)) (node (lf 10738647176) (lf 680003) (lf 68726792364093) (lf 12214501430)) (node (lf 15101075617) (lf 132506252353741) (lf 3359007) (lf 15772418144)) (node (lf 7449468967) (lf 105784551419033653416149022) (lf 3408231) (lf 7449468967)))) (node (node (node (lf 1089541) (lf 97318524493969) (lf 1153045214564843680) (lf 3359091)) (node (lf 1204243) (lf 139101174472877) (lf 62129856946225) (lf 12080930868)) (node (lf 85837127663781805736280084) (lf 1679555) (lf 141304358969537) (lf 139650862661696)) (node (lf 56628003282983) (lf 8120967255) (lf 3391797) (lf 139654620758136))) (node (node (lf 4764852231) (lf 3557187603) (lf 66528037642343) (lf 3539325)) (node (lf 99516339626131) (lf 34638576148511) (lf 1007667) (lf 16912769148)) (node (lf 122606352326807) (lf 15906513101) (lf 3227907) (lf 14362001480)) (node (lf 10920940892388331929608) (lf 68725718605909) (lf 3473729) (lf 10920940892388331929608))) (node (node (lf 40134926016521) (lf 1396149973036711958) (lf 16175145129) (lf 131951059927056)) (node (lf 12282224791) (lf 1581121) (lf 1892567) (lf 117659824472116)) (node (lf 123705863954589) (lf 62127843434569) (lf 3490065) (lf 16912449620)) (node (lf 7315267629) (lf 139103053652125) (lf 3227993) (lf 7315267629))) (node (node (lf 918828892453707908) (lf 68723839311925) (lf 139104396091597) (lf 139648446742556)) (node (lf 32437673631771) (lf 112163408068740) (lf 14020088513050138345532) (lf 12214689846)) (node (lf 811043) (lf 1080978823360118928) (lf 3227941) (lf 139653010145376)) (node (lf 12819243183) (lf 123710025162959) (lf 3178857) (lf 12819243183))))) (node (node (node (node (lf 9518817198302440767492) (lf 16040452239) (lf 140202833862815) (lf 3162479)) (node (lf 96217938927759) (lf 68723570810909) (lf 69826572574823) (lf 13087522846)) (node (lf 120407194837147) (lf 56630687883271) (lf 139104060407996) (lf 13087801408)) (node (lf 29139809902597) (lf 1761367) (lf 3408169) (lf 139653412798566))) (node (node (lf 4630814725) (lf 106114751766697) (lf 15839592612) (lf 3424633)) (node (lf 10403094675) (lf 139100905906333) (lf 13577312605488242360368) (lf 1335368)) (node (lf 121508719730843) (lf 1925327) (lf 141304224686305) (lf 14362001475)) (node (lf 56628540137479) (lf 8120967241) (lf 3408183) (lf 56628540137479))) (node (node (lf 10134560903) (lf 11363716799950764785700) (lf 57731273269289) (lf 3473791)) (node (lf 1237015) (lf 69823216672799) (lf 8121131093) (lf 11274977320)) (node (lf 8191210140627843072142) (lf 1695823) (lf 3326211) (lf 16107044936)) (node (lf 8560081976655523119240) (lf 68725987057693) (lf 3490121) (lf 8560081976655523119240))) (node (node (lf 9731907717) (lf 94905178124558541550665754) (lf 909419) (lf 98966515908636)) (node (lf 118208171532435) (lf 1441187619047604256) (lf 17181909224) (lf 131953475846196)) (node (lf 10805813393) (lf 53331750395921) (lf 3277079) (lf 15772336214)) (node (lf 12684992677) (lf 53332690001951) (lf 3318163) (lf 12684992677)))) (node (node (node (lf 1597573) (lf 62125695688745) (lf 1843297) (lf 3342703)) (node (lf 82209907429036952849072136) (lf 103916399665309) (lf 69826572574767) (lf 123155906297886)) (node (lf 981886983952629915) (lf 1035941177349128326) (lf 1720444884832075838) (lf 123158187999296)) (node (lf 99517145063557) (lf 52232641372183) (lf 3522857) (lf 16912449643))) (node (node (lf 11074183301) (lf 106114751733905) (lf 61029808365639) (lf 3539321)) (node (lf 46732801122323) (lf 35738356244535) (lf 9445818464107210014896) (lf 14362632278)) (node (lf 1302559) (lf 1679437) (lf 141303956250817) (lf 16107044931)) (node (lf 8486285992611741450374) (lf 6376104027) (lf 3359035) (lf 8486285992611741450374))) (node (node (lf 13355835527) (lf 103366241058964) (lf 66527500509225) (lf 98965710602256)) (node (lf 47830836371463) (lf 106115691372719) (lf 7852433461) (lf 136350717116456)) (node (lf 35736342749201) (lf 7449731087) (lf 3547567) (lf 14362001492)) (node (lf 385069) (lf 105181121531399715726917660) (lf 3260747) (lf 385069))) (node (node (lf 756683911430455428) (lf 1548349) (lf 1958123) (lf 10469572636)) (node (lf 87970997764232) (lf 1153027620231053472) (lf 8523833435) (lf 105565330604086)) (node (lf 123708011454621) (lf 62128917192721) (lf 3326235) (lf 139652339056726)) (node (lf 3288719399) (lf 69825364451359) (lf 3514795) (lf 3288719399)))) (node (node (node (lf 1335443) (lf 62125695639569) (lf 1153045214564942032) (lf 3457393)) (node (lf 7674638256168252850316) (lf 106115557138589) (lf 132507192058031) (lf 138549069316126)) (node (lf 51129237069845) (lf 99135754491495030974873608) (lf 1153061708313116862) (lf 131954281152576)) (node (lf 6641602578041397330052) (lf 5839167561) (lf 3309867) (lf 138554572243056))) (node (node (lf 1543577607) (lf 8855234388183685070992) (lf 13208337187768711561254) (lf 3391869)) (node (lf 10182981046450943836164) (lf 69823350956087) (lf 958515) (lf 16107462768)) (node (lf 86441664369572614550798358) (lf 7315497029) (lf 3162371) (lf 16913031292)) (node (lf 26940786663461) (lf 122060556427418) (lf 3375425) (lf 26940786663461))) (node (node (lf 1122313) (lf 103366241058964) (lf 15638257833) (lf 9664364560)) (node (lf 12282159251) (lf 9371810785588751548590) (lf 2039991) (lf 13087703092)) (node (lf 53330676293661) (lf 13893165199) (lf 3211535) (lf 1925204)) (node (lf 1532079) (lf 139103322218701) (lf 3359063) (lf 1532079))) (node (node (lf 86321394720901) (lf 68723570860085) (lf 13429734148749316948012) (lf 126454307012636)) (node (lf 10738630792) (lf 811075) (lf 14020088513050675347548) (lf 117659958689846)) (node (lf 123708011454609) (lf 123709085556881) (lf 3522847) (lf 131956428636256)) (node (lf 4228243471) (lf 123710025195735) (lf 3424615) (lf 4228243471)))) (node (node (node (lf 1409359877) (lf 132503030849705) (lf 1153045214430625952) (lf 3391859)) (node (lf 1543675923) (lf 139101174472861) (lf 13577312605488510992464) (lf 12215148598)) (node (lf 85837127663781805736280076) (lf 1794253) (lf 141304358904033) (lf 589891)) (node (lf 30239321546759) (lf 8120885321) (lf 3424565) (lf 139654889193596))) (node (node (lf 2617434119) (lf 3959873587) (lf 62129454243913) (lf 3359103)) (node (lf 10537312389) (lf 69823216705591) (lf 811059) (lf 17046986878)) (node (lf 122606218076311) (lf 14027432077) (lf 3252619) (lf 15033172040)) (node (lf 10920940892388331913224) (lf 68725718605853) (lf 3506497) (lf 10920940892388331913224))) (node (node (lf 9740205138888510980100) (lf 1396146124410372118) (lf 16712016041) (lf 136349106503696)) (node (lf 14429708439) (lf 35738356260897) (lf 1892535) (lf 123157382692916)) (node (lf 12953329823) (lf 62128917192783) (lf 3522835) (lf 17046683732)) (node (lf 4094009381) (lf 1135028616763637916) (lf 3277145) (lf 4094009381))) (node (node (lf 43432789811215) (lf 68723839311917) (lf 16980484301) (lf 10940039198)) (node (lf 50029859676187) (lf 1630279) (lf 14020088509751603462204) (lf 131953610063926)) (node (lf 1351843) (lf 5839167571) (lf 3309861) (lf 15435915366)) (node (lf 12819226791) (lf 140202833862871) (lf 3260777) (lf 12819226791))))) (node (node (node (node (lf 1106053) (lf 8781505959783715618958) (lf 122610245099679) (lf 3211631)) (node (lf 113811198713999) (lf 106115557187765) (lf 62129856897103) (lf 10603790366)) (node (lf 102814874558611) (lf 98531217821735768159698950) (lf 1153060608667254972) (lf 12885491776)) (node (lf 10773096719422698307588) (lf 6376054855) (lf 3424553) (lf 16108052592))) (node (node (lf 10000343173) (lf 106114751766673) (lf 15570862244) (lf 3449251)) (node (lf 84672462880915) (lf 9298023808194401697964) (lf 13577312604388730732592) (lf 688163)) (node (lf 8117288054694580748428) (lf 1794243) (lf 141304224686273) (lf 14362894422)) (node (lf 88858040197222780681601030) (lf 1549291054145634376) (lf 3424567) (lf 88858040197222780681601030))) (node (node (lf 11208302727) (lf 11363716799950764785684) (lf 66528037642313) (lf 3539327)) (node (lf 30238650327059) (lf 69823216607263) (lf 8121131061) (lf 117659019165736)) (node (lf 1318945) (lf 6376005711) (lf 3350935) (lf 16643981384)) (node (lf 1044928033423917192) (lf 68725718556749) (lf 3162443) (lf 1044928033423917192))) (node (node (lf 92918464454789) (lf 12685107355) (lf 876643) (lf 100066027552796)) (node (lf 118208171532423) (lf 1441187618913386528) (lf 8523849851) (lf 136351522422836)) (node (lf 12953329821) (lf 62128917192777) (lf 3293463) (lf 131955757547606)) (node (lf 15906218149) (lf 69825498701903) (lf 3375457) (lf 15906218149)))) (node (node (node (lf 1204359) (lf 62126769446957) (lf 6510321697) (lf 3375473)) (node (lf 82209907429036952849055752) (lf 139100906021045) (lf 69826438291535) (lf 126454441230366)) (node (lf 981886983818403986) (lf 4899528773) (lf 1720444884831944766) (lf 126456722931776)) (node (lf 12148088997) (lf 12617996332616565440534) (lf 3162411) (lf 17046683755))) (node (node (lf 13221666949) (lf 132504104607913) (lf 61029808136231) (lf 3187075)) (node (lf 29139004465157) (lf 69823350956091) (lf 9445818463007429755056) (lf 15033720928)) (node (lf 52229017165851) (lf 6241787981) (lf 141303956119745) (lf 16107724912)) (node (lf 8486322021408760414342) (lf 6376087635) (lf 3391803) (lf 8486322021408760414342))) (node (node (lf 11208417415) (lf 12617949348) (lf 13282196226605860044872) (lf 100065222246416)) (node (lf 47832447049751) (lf 106115691372703) (lf 2089209) (lf 100067638165556)) (node (lf 53330676293663) (lf 14027448519) (lf 3383707) (lf 15033172052)) (node (lf 10994736881380318609442) (lf 139103322218715) (lf 3293515) (lf 10994736881380318609442))) (node (node (lf 24740957921293) (lf 35738222026805) (lf 1941613) (lf 10469670940)) (node (lf 10738647188) (lf 1153027620096835744) (lf 8523833403) (lf 13087719478)) (node (lf 12953329809) (lf 132506252353743) (lf 3490077) (lf 126458870415456)) (node (lf 4228259887) (lf 69825364418591) (lf 3342691) (lf 4228259887)))) (node (node (node (lf 1597587) (lf 62126769446929) (lf 1013431976714698912) (lf 3482023)) (node (lf 7674638256168252850312) (lf 139101174472885) (lf 9372022478413690945710) (lf 139648580960286)) (node (lf 33537319477269) (lf 12175328519692063703106) (lf 141304359002337) (lf 136352327729216)) (node (lf 1368103) (lf 8120885333) (lf 3326251) (lf 139654083887216))) (node (node (lf 1543626759) (lf 3691421747) (lf 13208364209916567142438) (lf 3416479)) (node (lf 10537312403) (lf 69823350956079) (lf 1007715) (lf 16643981347)) (node (lf 86441664369572614550798350) (lf 7315628109) (lf 3187075) (lf 17047249022)) (node (lf 10920940892388331929636) (lf 1810525) (lf 3408193) (lf 10920940892388331929636))) (node (node (lf 40134925950983) (lf 1499191) (lf 132506789404841) (lf 117657408552976)) (node (lf 14429642899) (lf 9371810785588751548574) (lf 2089175) (lf 12080185396)) (node (lf 10805829789) (lf 14966972559) (lf 3244303) (lf 16107044948)) (node (lf 1053944579064430754) (lf 123709890863261) (lf 3178841) (lf 1053944579064430754))) (node (node (lf 112710479126669) (lf 35738221977645) (lf 13429788191944845393964) (lf 136349911810076)) (node (lf 1269787) (lf 1614019) (lf 14020088513050675347516) (lf 123157516910646)) (node (lf 303139) (lf 132505178579089) (lf 3178789) (lf 136354475212896)) (node (lf 7449468943) (lf 140202833862875) (lf 3457383) (lf 7449468943)))) (node (node (node (lf 2483101701) (lf 106114751783057) (lf 13060772241828601151522) (lf 3252619)) (node (lf 1812111379) (lf 103915996946589) (lf 13577312605488510992432) (lf 12886237248)) (node (lf 85837127663781805736230924) (lf 1925325) (lf 141304224751857) (lf 1597512)) (node (lf 56628540153895) (lf 6510256201) (lf 3506485) (lf 56628540153895))) (node (node (lf 4764917767) (lf 3691405331) (lf 62129454243881) (lf 3383707)) (node (lf 12147990677) (lf 69823216705567) (lf 679987) (lf 98967321215016)) (node (lf 7010483411371519295630) (lf 14832738501) (lf 3260675) (lf 15435874376)) (node (lf 128104447385737) (lf 68725987057749) (lf 3522881) (lf 128104447385737))) (node (node (lf 9731907719) (lf 1396149973036613654) (lf 136905372803241) (lf 138548129792016)) (node (lf 12282159239) (lf 11806208975238779502624) (lf 1761463) (lf 126455917625396)) (node (lf 15100813471) (lf 53331750395977) (lf 3178773) (lf 123159664394326)) (node (lf 7315234853) (lf 1826911) (lf 3342681) (lf 7315234853))) (node (node (lf 9961593105863934074886) (lf 68723839311901) (lf 16980484269) (lf 98966650126366)) (node (lf 10404369013426366930962) (lf 56630687899719) (lf 140754468831452) (lf 136351656640566)) (node (lf 1368227) (lf 5704933395) (lf 3227943) (lf 131956831289446)) (node (lf 11745419407) (lf 123710025162911) (lf 3178861) (lf 11745419407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e7e0a582b305c5 0x1e861d283a10e71 0x1d343d1c39b0e9d 0xe841cb875e8f4b) (w 0x139c28747a58f4a 0x143a3d4c2c50f4f 0xa5412844b98972 0x175631f85d48f57)) (q (w 0x18d23d6c63f0b45 0x66412c47af8c6e 0x164c0c381cf0586 0x14ec29b853d0aee) (w 0x14323d8c0050a6a 0x99c08847b3890a 0x96a3dac1270256 0xfe419547b78976))) (q (q (w 0x8dc12d47b98806 0x1ef631f863c8f77 0x13e428787bf8c66 0x1f0e27383ef0f83) (w 0x34e06980d90031 0x1c323e2c7af0c21 0x3ca3e3c5230a42 0xb440eb47c982be)) (q (w 0x18fc31042d18596 0x18dc2db47cb8c7a 0x1f3e31885c88f9b 0x1f460b9815d0d19) (w 0x186e2a7861b0981 0x16723e9c15f01d9 0x1eb42cc459d8c4e 0x174e31b85d28fab)))) (q (q (q (w 0x17aa2a7c54f0b31 0x1f342cd45eb8bda 0x1f6615a850e8faf 0xe0a3edc63f0b69) (w 0x1eb42da47dd898a 0x89611281d68fbf 0x90a3f0c2370491 0x1db2121c24b096a)) (q (w 0x183a125c4cf09a6 0x11e428347e38c7e 0x150e2a185668fcb 0x173a2a5c54b0add) (w 0x73c18b85950bca 0x15be269873a8acf 0xa5c28147e78e8e 0x73c2a385968fd3))) (q (q (w 0x1fae15185028b2f 0x166a2b1c61f0ac5 0x1ccc00c47ed8c6e 0x11ec28347338d72) (w 0x1f6c31e43db87b6 0x1b740b986d08fb7 0x1d3c0b987088fdf 0x1d7c0b9870a8fe3)) (q (w 0x5a40b3870c8fe7 0x5a40ab868c8feb 0x1fde313862482af 0xb9427187f98b72) (w 0x1ff61ff83908ff7 0x143a3ffc63f0be1 0xf5420a480189da 0x201623c84ac9007))))) (q (q (q (q (w 0x18f22cac595039d 0xf643f547e38fc6 0x42608483b48fd7 0x62403c7db0f65) (w 0x35c342c67d0d0a 0x1a2a404c0dd01c2 0x2024356872701a6 0x202626f869c81a7)) (q (w 0x202e0b3829d05dd 0x18e2406c7df05c5 0x189c31c459d8b3a 0x203e2ce84f88c73) (w 0x1d6a0a9c1530821 0x1b62408c749073e 0x18ca409c6d7073e 0x103c27c48158f5a))) (q (q (w 0x18fc2da863305c6 0x139c15a82590b46 0x13e440a8258902f 0x96240ac4e7056a) (w 0x146c3ae4819856a 0x203412c481b8e12 0x1f3431a480d856a 0x3d240ec2e30f9b)) (q (w 0x189c2dc481f817a 0xd0424048218b0e 0x20961c987389047 0x205e13d84cb102d) (w 0x181a413c80f0489 0x181e24983170f9e 0x169e32186270b4d 0x14ea414c50f04b2)))) (q (q (q (w 0x20ae00285930c3e 0x108c21381e70901 0x20b615081d683cf 0x184c2c3c6270b0d) (w 0xa3e147882c905f 0x20b62a4863509f1 0xed2418c2370489 0x9621e9c10507a6)) (q (w 0x6441274833846e 0xa4415281d6906b 0x50413482d48523 0x151c2a24269828a) (w 0x78c2548822854b 0x63c21281cb084e 0x12a605d825085ab 0x20ca2a2c4e709e9))) (q (q (w 0x139c27c4547856a 0x20de13682ea9047 0x91c41cc7d705c5 0x20f63e684f69077) (w 0x171241fc47309ed 0x126c27b45c58bda 0x14f429d80048937 0xcd619a84f48a77)) (q (w 0x171c29b85ff08e9 0x15342c6453d862e 0x21062a685aa8b1b 0x15342d0484384b2) (w 0x168641581ce8a9b 0x9622c9c593039d 0x172c18b482b897a 0x211614381d68b97)))))) (q (q (q (q (q (w 0x211e14f828d03ad 0x206230ac6170c29 0x12ec28747d58faa 0x14dc29a80049093) (w 0x14de30b85888a6b 0x1a422c4c23704b9 0xb143e14691858a 0x91c25d84f89097)) (q (w 0x15242cd8635109b 0x15a631785688a93 0x166e2d1863f0b05 0x20ca2d1c0a50281) (w 0x20e412246358566 0x11cc14184f69073 0xc5c3e785e2909f 0xa9e13382a68bc7))) (q (q (w 0x21123e7c1010281 0x64c12948458526 0x142c3f1849e90a3 0x97a106c48d041a) (w 0x105a429c2e50fbe 0x12dc2894855869e 0xba410f884490af 0x1084127485985da)) (q (w 0x1402210c4e50a02 0x121428541e383c6 0x3ec07e856690b7 0x3f63f184a481f7) (w 0x189c321485d8a16 0xa2414c81d690bf 0x123c24885668513 0x127c31386128533)))) (q (q (q (w 0xfac2b346138bea 0xcc423982bd0586 0x127c286850b068e 0x189c3078643094a) (w 0x10dc2f885f50c7e 0xcc624284e7033e 0x10ca1f5c60f0949 0x11c07945f18c26)) (q (w 0x21861f787a88c27 0x16a428984bb04c1 0x17dc31386170c86 0x12dc21845138bea) (w 0x21961e484f890c7 0x170425e85ab04c1 0x218428986470866 0x16ae16280cf07de))) (q (q (w 0x10ca087c3f9021d 0xa5c21045138a26 0x153e2a7863c90c3 0x217231ec85f0be9) (w 0x1ee433f485d89ce 0x17da371c6d50dc6 0xffc20d45f78c2e 0xdbc1fd841a8f73)) (q (w 0x219e1e8841890bf 0xf243e1486987ea 0x9c07747c3850a 0x7e4176486b81e6) (w 0xa4c42282d110db 0xbbc11382d090df 0x214103487185d2 0x211443782d1043e))))) (q (q (q (q (w 0x75a042c8710526 0xbbc16482cd0452 0x18e4312486f85d2 0x75a31cc4f90c4b) (w 0x110c39f48738592 0x13143ad4875889a 0x11e428048778986 0x1d5c242875090f3)) (q (w 0x13d43e284a690f7 0x21f619d841c8f8b 0x3ea152c2a50009 0x52408d811f00de) (w 0x46e1fa839081f7 0x211243fc2211089 0x220617782ed059a 0x13922d5c4850b55))) (q (q (w 0x1f6c288488388b2 0x2400380e8910b 0x84c108865a81d3 0x16fe2e085be8cb7) (w 0x262443c1f904c5 0x8543ab488986f2 0x854329488b8caa 0xb44176488d8e8a)) (q (w 0x18f4288488f82c6 0x17d631385f49123 0x75a313c2571011 0xbb2404c29b0516) (w 0x1f0a443c2cd110e 0x17042ba47c38996 0x224e273850c8aeb 0x22563a4827f0cd9)))) (q (q (q (w 0x225e22684490e89 0x21fe440887f10dd 0x6ba440c29704a1 0x11b424b41af82fe) (w 0xc3617c830c88db 0x6c217dc2f705f5 0x5fc0d641b182fe 0x11ae2358480835b)) (q (w 0x1eaa0cac17d0329 0x118c23b4481817e 0x11d6231847488ef 0xc1a0bcc179034d) (w 0x119424941a785e2 0x107e233841e860f 0x6220c3c177030d 0x131c3f0418982ee))) (q (q (w 0x78e15081e28927 0xa62150c16110e1 0x584042429988ca 0xcc621f8330810b) (w 0x120bbc1770f61 0x14e400244978a82 0x1629f80048a73 0x73a050c55d0141)) (q (w 0x16440e7453f8b1e 0x15062d68264839f 0x9922aec5af04c9 0x171c18b42658b62) (w 0x16462e483168b1f 0xc5a2d6c5cd062d 0x174418b45af8b9e 0x107e2f7841e862f))))))) (q (q (q (q (q (q (w 0x15ca260c61d0981 0x18fc2a045738c7e 0x157631b855c8a83 0x1562260c6370981) (w 0x17b42ad45598c2e 0x15c62e085708ab7 0x992050c5c10141 0x18bc30242658b82)) (q (w 0x14fe317853e8b63 0x15e22c7c62f0b1d 0x18c429c45798c62 0x73e31881ce8a73) (w 0x15ea2c8c6310b21 0x187c2bf457b8c3e 0x170630f85da8aff 0x122e3c60b0bf9))) (q (q (w 0x182c2d640058c16 0x125e2f284968b5b 0x15b22d7c5e50b5d 0xc8400c456d8b66) (w 0xbde17b80188643 0x6217cc2f90031 0xc9c00c431b8636 0x16ce3608018864f)) (q (w 0x622e4c71f0031 0x1c1400c45cd8e46 0x174639a80188b9f 0x622edc7370031) (w 0x1c9c00c45e58e5e 0x17be37780188bdb 0x622fec72b0031 0x1b5400c46058e52)))) (q (q (q (w 0x185e32880188c17 0xcaa00cc66b0031 0x1a841954017802e 0x36006832a8c3b) (w 0x1872009c0130655 0x5ec20f432b8d66 0x107e34c85b282f7 0x17322d9c6a50b91)) (q (w 0x1a7c2e745c98d52 0x173e35d85d08b9b 0x17922e8c6bd0bb5 0x1ab42f645db8d6a) (w 0x17b634e85ee8bcb 0x18122f7c6b10bf9 0x1a6c30545fd8d5e 0x182e32586168c0b))) (q (q (w 0xb5200cc6630031 0xae43fd42d588ba 0x8ec11c85a08c2f 0x90c12381850c3b) (w 0x4c00b87328c3f 0x1cca317c78b001a 0x96a06ac0df01aa 0xb8a06fc2b3019e)) (q (w 0xae4318c4e30ff2 0x18fe1ce87388c6f 0xbfc36f464b872e 0x121436f46518dae) (w 0x9fc33246638dca 0xdbc20a466584f6 0x87c11388728cd7 0xbb234fc2ef05d2))))) (q (q (q (q (w 0x202410f86a1859a 0x20840db469f8d3e 0x1ace1ac80988d63 0x1aee0fd82010125) (w 0x6860cd81a10b41 0x89e113821f03ad 0xc5a1f0c3e11001 0xf4a1aec35d06c6)) (q (w 0x39405343d3880e 0x11da05dc0bb0202 0x10d2072c5af0c02 0x5c2e64477833e) (w 0x17422d0c00d0026 0x16be3c8800d0026 0x143a2e6c4850861 0x13dc3c64601857e))) (q (q (w 0xe42360c46308d2 0x7c428646d58812 0x12f421a41ef83de 0xf401f84348ddf) (w 0x1c7e14b824e8e0b 0xe42391c0230371 0xf7c1c84727818a 0x168638985a08e53)) (q (w 0x314389c2fd0e51 0x1cae277850c8e53 0xc1a397c5f70c51 0x4c2f2460d8c1a) (w 0x1cd63b28017001a 0x1cde17288210375 0xb923b2c5bf05c5 0x12ec3ec478d910a)))) (q (q (q (w 0x1eae3d687bd04b6 0xe423d8c7bd0a1d 0x208a3f0c0c505fa 0x200615a87fb903a) (w 0xb8a40ec8410bf1 0x5c2d74821907a 0x80c42245af8f22 0x584150808510b2)) (q (w 0x8a411081d6810b 0x8a60be824e82c3 0x1d5434480850ca9 0x4c2ed47918d52) (w 0x96a41ec787002e 0x1eaa42cc5b50f5a 0x97a3d5c2b307d2 0xb92438c391018a))) (q (q (w 0x142a403c4e7100e 0x68c12c487389ce 0x9ec27b42b18562 0xb5c0ea82d8910b) (w 0x30c007806c85af 0xb6643580ef01e6 0xa2c40481610d41 0x34036486f90de)) (q (w 0x22661bc83730026 0x21ba416c82d0c81 0x19407a486f8a4e 0x144244ec0bd1137) (w 0x1104364489f890a 0x148c43048a18d86 0x3bc02280f48a47 0x7fc26e81ac90c3)))))) (q (q (q (q (q (w 0x7fe22386ca835b 0x20d23f1c7e30939 0x5d434f48358526 0x4ec09e812682eb) (w 0x4f63d686208277 0xb8424dc49b0a19 0x186c2db86410c66 0xbcc11b827b0982)) (q (w 0xbce15a84e705ea 0x81628a82050289 0x1cc439083a30e39 0x1d405e812a8d3f) (w 0x21561fd88549147 0x13fa03cc0790f69 0xd4c0a247b588f2 0x91a452c41b06a7))) (q (q (w 0x57407748a78162 0x145620285149153 0x140a455c57b030d 0x1faa456c52107b2) (w 0xdc420d47eb8a42 0x22c622e84e4915f 0x141a459c17301dd 0x216417148b588fa)) (q (w 0x22e610882e4916f 0x139245dc4e70fb1 0xaac17648bd8a5e 0xe42460c209117f) (w 0x39e07388c38616 0xbca462c4790849 0xe5439042f38996 0x210440c47218e4a)))) (q (q (q (w 0x1c8438e47258bf2 0xf8c45d472189a6 0x8dc2658246918f 0x232e13c82469193) (w 0x138a43ec87d0a0d 0x233615a87b30962 0x130234fc7210d3d 0x8dc12344c1846e)) (q (w 0x35c05c80a68e43 0x233e31084e2814f 0xfec461c0e11185 0x234e1fa83b491a3) (w 0x20fa46ac2b505c1 0xad412d483f84fa 0xdac25248d7846e 0x7a423548d9842e))) (q (q (w 0x11ae10984a483d3 0xb8a151c2a30fc9 0x31412e48db82aa 0x63c05c825291bb) (w 0xbd417885cc91bf 0x42e085826a85e3 0x1d6a135c18f04a5 0x17363a4876b072a)) (q (w 0x4c00680170b91 0x63c12748e18eaa 0x89610c822491c7 0x239619b83ad062d) (w 0x1ed20cac0310329 0x7cc0bc48e78a3e 0x96a474c431086a 0xa4428248eb896a))))) (q (q (q (q (w 0x2b405982a491db 0x168e05185a291df 0x1dfa469c3cf11a5 0x20f2478c441088e) (w 0x23923c3c787001a 0x91c27b8023054a 0x70241ec24509f2 0x91a479c02d004e)) (q (w 0x134c355461d8c3a 0x23d617f84348d57 0x23de13f814b0c61 0x23e629b862909c5) (w 0x1cbe271872f0865 0x1a9a47dc14b05c5 0x1eb446748fd8746 0x22464488432919f))) (q (q (w 0x1432417c82f0949 0xd0417d48ff8b4e 0x238e14388e29203 0x1a8a481c44909c5) (w 0x1ed2353c6a7072a 0xd4420e47b58a4a 0x241615c82e286a3 0x13e2353c6a70d55)) (q (w 0x3d2355c4e70c76 0x23f435b490780d2 0xbea351c6a30d4e 0xf5443e46a78062) (w 0x5c41bc841a8d6f 0xf6e14e83da90fb 0x23f6104826d05dd 0xf6a0bdc2f502f5)))) (q (q (q (w 0x118c47242f58a4e 0x39623180e487b7 0x23321b7c36f1131 0x14a40ba48998876) (w 0xa8e1ec82a282eb 0x220a450c8751141 0xd0428348cd8a3e 0x1a9e19f86a691cb)) (q (w 0x96a415c82b0865 0x1c061413d827a 0x8fc12e4909801e 0x30444d40c98192) (w 0x35c05c80ee9137 0xfa41f2876c9217 0x1a2c1f1869687cb 0x8dc40b43e587ca))) (q (q (w 0xd461a88418902f 0x1292282c3d90a09 0xb820f6c1ed03e6 0x216615a823710b2) (w 0x96c12c803d01a1 0x1140248390921b 0x1f2e3e584e2808b 0x3f4288490f8f52)) (q (w 0xdd41b8800c81fb 0x3ee35180fa9223 0xa62198c6a30661 0x1a8c30f42998d46) (w 0x68635181a08c3f 0x1229ac6a30a69 0x1a8c29c40058d46 0xa9635182a48a73)))))))) (q (q (q (q (q (q (q (w 0x125a29dc6a30a75 0x1a8c2ca44978d46 0x165e35185968b2b 0x14fa2c9c6a30b25) (w 0x1a8c0e7453f8d46 0x159e3518566839f 0x20f230ec6a30c39 0x1a8c477483d8d46)) (q (w 0x1d641cf87468d47 0x135426886f891df 0x24561e184109227 0x245e3ad851f0ead) (w 0x246605b80bd0e65 0x20ea48dc3930eb1 0x143c2588849029e 0x23ba48ec2b907d2))) (q (q (w 0xdc152491f8f42 0x4540558135026e 0xdc09b4921815e 0x248e35180ff026a) (w 0x249626988cd0ecd 0x3fc1d483691229 0x15ac2e585df00fe 0xda629d82a50aae)) (q (w 0xea422885c70bb9 0xea42e085ca8ad7 0x4d21b3c36706c6 0x157a04fc09d013e) (w 0x3fe05a80ff0ad2 0xd8c01d838f1249 0x119425c858f0a6a 0xd3404f802307c2)))) (q (q (q (w 0xae4288814f0272 0x10d4489456987d2 0xda418983110072 0x7dc27084650752) (w 0xd9403f4039869a 0xec29d85570b96 0x15a42eb8039071e 0xd3407f81150822)) (q (w 0x1eac09a813903ee 0x8c25b84650972 0x53c04f87ff0baa 0x14441f085731022) (w 0xfa43d3850f09de 0x114447440398572 0x11942c983070306 0x113c0dd403b8c12))) (q (q (w 0x17ec2bb807f830e 0x73424881f103e6 0x172c1b2805d0076 0x1544232834906ba) (w 0xd3409b403b8bf6 0xf0c08a85cb026b 0xa942c0803b0822 0xe2c066853b092e)) (q (w 0x119442480df0732 0x13bc25b83e10a22 0x27c2af80b50a1e 0x8c15c83e9029e) (w 0x248409a83168077 0x37e23283c3022a 0x14ec06587051225 0xd24189835f0b96))))) (q (q (q (q (w 0xec1d480df0822 0x11942af85d7016a 0x143c01184e1096e 0x53c04f851107c2) (w 0x1fa01dc2b907d2 0x1fe0e6849103e2 0xc1c0c1856b0e09 0x15e42e3807f0b26)) (q (w 0xea42ec85dd0b82 0xd241b3858f06be 0x4dc07f81150822 0x33401e8035006e) (w 0xe401d85b10a6a 0x8c27084b708ca 0x1eb40a7809f0ffe 0x13bc28883e10ae6))) (q (q (w 0xd615c83e90a1e 0x248a01cc3631249 0xd2401c83170ada 0xe4c1c080b10822) (w 0x13bc2328811006a 0x14443d383e10a1e 0xfa40a78573013e 0x161c2f5869f0572)) (q (w 0xb8c2da85b90b7a 0x247c48e82b9029e 0x12c4424814f1072 0xd615c83e90a1e) (w 0x70201cc3010869 0x1d94323403b80d6 0xd60a782b9006a 0x15f203fc5350aa1)))) (q (q (q (w 0x5e204fc187092e 0x17f2066c5930afe 0x1dcc00b800d0026 0x3fe25e843281bf) (w 0x45642087ff04ba 0x124416188ff1065 0xcfc47241358346 0x53e0b9841c8273)) (q (w 0x5e6070804501d9 0x9141238023013d 0xf24058884c813f 0x21420f8c7af0fda) (w 0xcec20b41f38182 0x1f7c3cf41f78686 0x229a180c2b304b6 0x1d32183c4cd04f2))) (q (q (w 0xc46325873b0746 0x3d2189c3a30e85 0xae17d802b005e 0x96a19fc0a90925) (w 0x1d521a4c237119e 0x28c07a43138626 0x166c0dd40a381e6 0xd761ca8742869b)) (q (w 0x1eca1afc19f1065 0xfb414c436389ce 0x1cd214cc50d0f4e 0x14b4441436589a6) (w 0x139c31c84e286cf 0xe3e47c81bc86d3 0x106a189c3130f15 0x11cc2b343a986b2)))))) (q (q (q (q (q (w 0xd941ae87548787 0xc7e1948325063e 0x108a192c19f0375 0x184a194c425032a) (w 0x38c079404f809e 0x1ef4424825886bb 0xd9631686211082 0x97a1f0c0db0f91)) (q (w 0x1f5c17043e9871a 0xf6e35183da8823 0x13dc41181a5091e 0x20cc28687d9048e) (w 0x1eb43de87ed0f5e 0x8dc17085b50b6e 0x9ec27384cd056a 0x67c3778818889f))) (q (q (w 0x18843ff862d1082 0x17603f805c88a3 0x13d203fc57b0b25 0x20a225cc4e90776) (w 0xd9427184b50962 0xfa2288c3df0a1f 0x11441b283e99082 0xd960cf82b50c5a)) (q (w 0x13da2a8c4890acd 0x27404f455789ce 0x8dc1af824704b6 0x9ec2a3883f034a) (w 0x153442084e70996 0xd8c32087af0c8e 0x1f6c1704569856a 0x134186456b86c6)))) (q (q (q (w 0x15ce11c82448adb 0xf9e1f3848f0a15 0x10d2285c53f0bfd 0xabc39545798342) (w 0x164c0ce853a855f 0x15f610982e08af7 0x13ae275827509ed 0x1e9a2bfc4e710b5)) (q (w 0xb822c0c4c30f96 0x163e13e8587841e 0x11c427a832f0939 0x18a430a86230f5e) (w 0x166e43187b2865f 0x10ca189c31f0625 0x121442d831f896e 0x16f645585928b63))) (q (q (w 0xb8441981b50489 0x6d62df88410a9a 0x170648680050ac9 0xd1e1a583470949) (w 0xf3208bc11705c1 0xa8a1e6c5ad0bc2 0x11e41bd42a38a4a 0x14a417745ad8d6e)) (q (w 0x7439145c7852e 0x17560b985c6803b 0x175e0c182770485 0x5da2eec4ef0c01) (w 0x172a0bbc2370306 0x15ca2efc3c70776 0x7d4040457384ea 0x13d625d84f483eb))))) (q (q (q (q (w 0x10da2f0c15f0cc1 0x12c0d64437833e 0x1bdc29286fc8097 0x17ae2298422835b) (w 0x75a253c213094d 0xc4c16841d78626 0xb5618982d485a3 0x211a148c3130521)) (q (w 0xc4c0f345fb8626 0x17fe189884483cf 0x21fa144c3130511 0xc4c15046018626) (w 0x1826189888e8543 0xa3a309c3131011 0xc4c006428f8626 0x89e1898226801b))) (q (q (w 0x5a009c3130025 0xc4c1b740178626 0x216189808486df 0x21ba0b0c31302c1) (w 0xc4c0ba46398626 0x896189822482eb 0x2442351c31311d9 0x5cc33943138626)) (q (w 0x14c430046ef82ce 0x1c1600686048c03 0xb3c131804b0289 0x5c2f6404b81b6) (w 0x4c2f74263801a 0x282167c00d002e 0x4c38240a181f2 0x5c20f40f9802e)))) (q (q (q (w 0x238c112441f801a 0xb2411245c78b8e 0x1a82382c2ef05d2 0x1c141458613044a) (w 0x1c1622a84268d43 0x91404f81d905c1 0x9bc13b8594813f 0x816169820483b3)) (q (w 0x55e0ab85e10ce5 0xb4e28b82910a05 0x3400b80130031 0x28611d80a08bc3) (w 0x8161ec820505a5 0xb4e0b481710c91 0x81628b84050409 0x98a202c013083d))) (q (q (w 0xb240eb42638026 0x8a42e342c9859a 0x72622d81c88453 0xb3629885250e31) (w 0x16ca20fc1ef05c1 0x584175451780c6 0x6fe0df80f482c3 0xbae06d815f01dd)) (q (w 0x18ba2e3c3d10c5d 0x1072324c37106ea 0x51238cc52506f2 0xe543a3472383f6) (w 0x13923a1c3970e57 0x1d9622f87558a56 0x17ee05f85fb0499 0x1dce22e82d509c9))))))) (q (q (q (q (q (q (w 0x237c3b980690a2d 0x14844584517872a 0xe5428b873d0ee7 0x240228bc7430726) (w 0x1e2e2138425005e 0x68c21947ab84a6 0x11c41e148098912 0xf441eb80168787)) (q (w 0x145c1ca86d69023 0x171e1eb85c68a2f 0x1404174847f05a1 0x107e15b841e88ff) (w 0x159a0d8c1f90361 0x11d20fcc3c70776 0xb143e1450b8a16 0x1efc46347c38dde))) (q (q (w 0x1fb418347bf9046 0xf54317483f8b4a 0xae444f4845879e 0x213616882e8908f) (w 0x22b20bbc18502ed 0x13342604863853a 0x58e0b1884c8983 0x65417d829b0271)) (q (w 0x114c21184250062 0x5f4462403188f2 0x225c36141958872 0x1ffc3de85b0909b) (w 0x57406d888690df 0x47c03880fa81b7 0x11240ca86b481f7 0x3400985b2823f)))) (q (q (q (w 0x13043704195802e 0x1ad620188a48983 0x12b625684950c25 0x109243fc7db1091) (w 0x11e443c832903ca 0x10920f2c4590a3e 0x125c0ec432988a6 0xd7c2d3889e8a3f)) (q (w 0x22960b4841c911f 0x1542455c237060d 0x60c1224551890e 0x21fe43f883a918f) (w 0x91a088c3b30221 0x16dc3de87ed1092 0x6ea1d9c2e10b6a 0x1044123405780ae))) (q (q (w 0x1cca208c237056a 0x130c2a2484980be 0x1c8626387208a8b 0xc92471c4c31205) (w 0x1a7c02e43258886 0x213e265884e80bb 0x2212050c0ab0141 0x132c0f848858996)) (q (w 0x8160ad820483e3 0x15421e1c4630785 0x131c487455188ca 0x20f6265883c91cb) (w 0x7c2114c2970451 0x57402541f1850a 0x191c25e88428097 0x210e242889f1122))))) (q (q (q (q (w 0x224622584450efd 0xe54474c4cf0e95 0xe4c1ca873c91db 0x19b413688ac91f3) (w 0x16943f68307048e 0xad4268873f06be 0x1b5c37884cd046e 0x23b447c84d50d86)) (q (w 0xe2c21b48ad872a 0x67c2d285f304ba 0x144c32388568717 0xd7c06783ef1082) (w 0xba423f82ab0d0e 0xe2c3f6824704da 0x1cfc3a2819f090a 0x8dc26881e50872))) (q (q (w 0x1b5c0b988bd099a 0x1bc436187070d4a 0x1f1c39e88ed09aa 0x33e1c98395115a) (w 0x16d40f2c7ff086d 0x84c42182e1070e 0x10843a2826d090a 0x1cfc15a819f119a)) (q (w 0xe54361874b0de2 0x10e426884d5099e 0xe1e47c852109ca 0x33c1c385230e0d) (w 0x1dcc47c40cf872a 0xa3a067c0cf070f 0xdcc09c84ab092a 0xca4211819305f6)))) (q (q (q (w 0x4e623c852508a6 0xbee12c881d0869 0xb8a210c91901dd 0x33c395442390fe) (w 0x45e08b82e4819f 0x3b221ac3930eed 0x1ac408b449580ca 0x1d1439f8213033e)) (q (w 0x45e15a86c30cda 0x144e33680b10dad 0x1c1a2f9c2b5111d 0x1cfc3a285f310c6) (w 0x1d2c36186f10dae 0x13540b4841907be 0x148426883d911ce 0x23e406783950a26))) (q (q (w 0x60408b4513899e 0x1d2c37882530e0e 0x139446685230872 0x144c26a87eb099e) (w 0x2a4290839509a2 0x9a2067c8f9019e 0x33c39541178e46 0x144e30a85a8819f)) (q (w 0x33e3958387019d 0x7fe44b81ff1099 0x33a08fc11f0d31 0x31446b40cf872e) (w 0x1d1421d873e870f 0xf3c1ea88e08be7 0x7d60fa808c8d33 0x1652358c3d90cdd)))))) (q (q (q (q (q (w 0x91a139c2730502 0x14a428142818472 0x5a3b9c29d0e47 0x157c05a41098212) (w 0x20ca05ac69f0a6a 0x98a161c2c30332 0x165c306453586e6 0x1ac41a888e08abf)) (q (w 0x183613682790d6e 0xbb417781fd0c25 0x115e22b88048d63 0xdea2f9c8f10be5) (w 0x10fc39f47c782ea 0x1b223f5c8910e8a 0x1fac36586c3087a 0x18e60b986388d93))) (q (q (w 0x75a018c1390061 0x67c43741398446 0xbb410086128447 0x1ac0b7809705de) (w 0xec3054097845a 0x2c008817d02fe 0x1104383403b802a 0x11043a5417f8e1e)) (q (w 0xd9427142018f0a 0x1b2e0b884168c17 0x1cb2387c27911f5 0xadc17042f185e2) (w 0x27604e80b48e5b 0x138a402c4c709c5 0x221438846258c4a 0x110c39747118dc2)))) (q (q (q (w 0x1bea397c46708ca 0x15ea3b1c76309be 0xef405a457b8332 0x1a7c29d85cb0bbe) (w 0x100c1a98416816b 0x6dc0c0842486a7 0x7f443644038a6e 0x5c43da837a83fb)) (q (w 0x106420a831d0646 0x20fc46b4415879e 0x18da2e5c6ff046e 0x18e43e345df84f2) (w 0x1052191c31d0646 0x1f1e294841587ea 0x207636c80cf0db5 0x14a41e783230839))) (q (q (w 0xc8e0b987c70d5a 0x33c41fc4d50eb1 0x137443d484d8646 0x185420e8359094a) (w 0x112444584e30c52 0x1b1431c875702ea 0x1aa43ae84c70d42 0xc8c067884d103a)) (q (w 0x1f1c1e787e902e6 0xba2191c52909b2 0x1c7c14b81910592 0x238434c88b48593) (w 0x1e4c22587468e3f 0x7fc01888a08f8f 0x30a018c529023e 0x33c354411f802e))))) (q (q (q (q (w 0x38c20547e98d5a 0x1adc30980db110e 0x10641a8841d06f6 0x5cc26c83230a52) (w 0x1fa206dc1750c72 0x36e06d83238c4e 0x135406783110ed1 0x14a419182c88c4f)) (q (w 0xc443ac42c982e6 0x1fa61c280cf0c73 0x13543f486270e99 0x189c07182d88c4f) (w 0xc8c35081750592 0x14a40b980db07b2 0x30c03680f481b7 0x1184016842682eb))) (q (q (w 0x3d401484268593 0x217c26d84610592 0x38406b8175001a 0x14a4269802b05b2) (w 0xf3c1ec83d502e6 0xd3c009830c82eb 0x21141d181948593 0xc8e1e783d505b3)) (q (w 0x1bfc313c3a30de1 0x1b9c1d186d68d43 0xcee19d84fe8fd3 0xfd41a8814f11c2) (w 0x213629481730832 0x1c84058833b0bc1 0x215e26684e28bc3 0x1786136829d0bc1)))) (q (q (q (w 0x15342f085ad0a0d 0x14a41a888570c5a 0xcec31740318062 0xd440a784d30062) (w 0x14a40b9841907ea 0x134c06d86a1109a 0x21343f48031909a 0xdd40bac4d302ea)) (q (w 0xfd41a8814f01f2 0x141e29481730832 0xb1444784db059d 0x101413185af0d0a) (w 0xc4c3c38013002e 0x141c018871906ea 0xf7c1fa83fd07fe 0x36c0a7841906a2))) (q (q (w 0xc8a018c52902e6 0xfec16c426386e2 0x14a426981730836 0x5d2167c3cf07aa) (w 0xb3c01884d304c6 0x22bc0ba40318062 0x5cc294869907f6 0xc6018884d0062)) (q (w 0x17c041830b00a5 0x1c7c2e480e1009e 0x14e1fd88ae809f 0x30411a804f05b2) (w 0x140c44081fb079e 0x78c43c82e90d6e 0xc42ea82971216 0xc629484d302e6))))))))) (q (q (q (q (q (q (q (q (w 0x1aec1ba88f300f5 0xa6c30980970d62 0xbb401d880b01ea 0x224116806b05de) (w 0x5a01dc1730a52 0x30c075830d0236 0x8a40e484571212 0xbb4101880b03fa)) (q (w 0x5cc01885290432 0x53c1e7811e809f 0x5cc114804f06f6 0xc410c880b0076) (w 0xcec0a7404f8a52 0x14a4027807b87aa 0x2c43f68720809f 0x8dc12d85c90b4a))) (q (q (w 0x17b439980190c0a 0x3bc43080c501ae 0x8a426980db009e 0xaac177826d1016) (w 0xc4294821905da 0x23cc483401982e6 0x14a410c81fd0032 0x1ada00cc03102e6)) (q (w 0x14a4005800d0c26 0x1ee294807a809f 0x4c041c3a30b91 0x1ec00b862f032a) (w 0x10542698019009e 0x109a00cc1730a52 0x4f4402404f8872 0x226313807b846e)))) (q (q (q (w 0x13c04483490de5 0xaac1c880c5098e 0x125c1bf80a08113 0x18642b880fb04e6) (w 0x694280846f0942 0x136c3c084850346 0x1e4c3c48391018a 0x121425040978292)) (q (w 0x1c14280878108de 0x28428982608143 0x19dc3c98237012e 0x1bfc32e86930f36) (w 0x31434f80890eb2 0x109c21c82ab0722 0x1b5c1d186d88113 0x36c04486e7012f))) (q (q (w 0xd1401d822909a6 0xd4401583d9076e 0xe4406e84d706b2 0xc4177820905d2) (w 0x106c1a7885f0632 0x14a400c83fb02e6 0x6c483802d0152 0x38401886130642)) (q (w 0x106c1a7839101ae 0x641fd81730a52 0x13c162807a8077 0x1a6c35c867d0d7a) (w 0xe44062817d0d3a 0x8640fe81c0809f 0xec0348907005a 0x38406b804f0642))))) (q (q (q (q (w 0xd3c1c884d701ba 0xc641fd841b0056 0x36c01882290032 0x6629484d302e6) (w 0x13f2015c4b509e9 0x42a018c4fb0962 0xa0c463403b8516 0x49413382a8809f)) (q (w 0x2261dc831680f7 0x1bca050c3a10b91 0x1c2a075c6f5019e 0x23ac271410b872e) (w 0x16d42dc87ad0fee 0x47e1cc87388237 0x1ec42da41258e9e 0x5d613c8034827b))) (q (q (w 0xb820bec4cf0eb9 0xf44195419584f6 0x1aa41ca85b28347 0x1ab4008800b002a) (w 0xca20e0c6b909a6 0xe8c35441c988f2 0x54008800b0b66 0x461eb81a28017)) (q (w 0x130c27387cb0a19 0x68e2f183f2802b 0x68a005c00b0381 0xe8c2d941c1891e) (w 0x2b405985c083c7 0xd3c18640b3846e 0x7f61ca85c883f7 0x1062101c2ab06c5)))) (q (q (q (w 0x13142e442198672 0xad424d88d48453 0x1ff2116c4c309ce 0x121400a423581ba) (w 0x1742131c43b04c3 0x137c26b85ed056a 0x9ce1dd84f884cf 0x22da0f3c43903cd)) (q (w 0x37a154c23704f6 0x8a427140a18142 0x227c114c6430fee 0x136c39985ef0876) (w 0x135c2e883df09a6 0x2104393825a859f 0x22643d9862d0976 0x2c17c843b0452))) (q (q (w 0x8a626b85d1059e 0x17bc11484d30c5d 0xc6c26f84db0bda 0x99c00583270642) (w 0x1a1411a80a08453 0x134c2f68733058a 0xc9c19082f909be 0x88a133c00b0636)) (q (w 0x191c2d84223887e 0xb3e2d488410bee 0x17ba0f3c49903cd 0xbdc0f384db04c2) (w 0x1ccc133800b0636 0x16820f3c5cf09a6 0xc9c19082290032 0x2840f3800b0636)))))) (q (q (q (q (q (w 0xc8418d84d30e66 0x1742050c00b064e 0x1cd2050c0a109ae 0xc6c19080a103fa) (w 0x2862d9800b064e 0x79e1a3848b10e5 0x7f605c80c10bc9 0x8a6032805f0bc9)) (q (w 0x98603180690bc9 0x99e3c3800d0141 0xb66108814d05cd 0x1622173c3950e95) (w 0x9ec41c42f7833e 0xa9c095430b8996 0x14ac4414127824e 0xc4e1d1874a854f))) (q (q (w 0xc6e3ae839f0e95 0x2d445d834b0a19 0x8c055803d0f7a 0x20ec45b83cb0b6a) (w 0x203440082e30616 0x132c15a84e7046e 0x53445c40b584fe 0xc8615a856a8617)) (q (w 0x80e322820305d9 0xac4138807f0311 0xac018801f03ba 0x16343d781bb036e) (w 0x129c30c86111082 0xae21f819f0426 0x14fc40484bd0561 0x6dc00f81890aee)))) (q (q (q (w 0x21042c687ff0376 0x67c10986190c1e 0xdc407c401f887e 0xdc12f403186ea) (w 0x22c0a682dd0102 0x162c3d6855b011e 0x62403981b70b06 0x12f447a80d0806f)) (q (w 0x67c12c825f0616 0xacc16e81f480e7 0x1ffc2ad85bb00e6 0x160c2c585370f5a) (w 0xdc0dd80030002 0x1b5c018864d00b6 0x15542b085530aee 0x12241d581cf0a7e))) (q (q (w 0x7c2358551090e 0x84c37086d304e2 0x7e1ac843f033e 0xaac33f84830a29) (w 0x186417082d908d6 0x6ec29b858d0b76 0x219a01bc21300b6 0xdc326803107ee)) (q (w 0x7c19086eb0dae 0xd64015847108e6 0x67c10981130dc2 0x7e26886df087e) (w 0xacc20088430dd5 0xf441ef86e301f2 0x7c452841b07ae 0x134436f819f087e))))) (q (q (q (q (w 0xedc0b484d50d9e 0x51c33283df0832 0xad440383211086 0x67c10984cf0dd6) (w 0x135436788b10d7e 0x1b9421c84d10dbe 0x17dc101401f88b2 0x194419884370412)) (q (w 0x134c37586db0cc6 0x7c36887ef099e 0x1b7c20686e10da6 0x1afc26a86cf09a2) (w 0x116437284391162 0x1ba4269881c803f 0xc640e86e88057 0x191a00fc01f0055))) (q (q (w 0xd8c421833107d2 0xa9c372843f0426 0x1afc0cf86e10da6 0x1b6c26886df1162) (w 0x133c37582b509a6 0x22f436884d50d9e 0x7e2698031003e 0x67c21f80ff1031)) (q (w 0x145c36c402b890a 0xac35f84d30db6 0x191c42086430bea 0x148437482b506c6) (w 0x1464375852f0da2 0x7e00f852b0dca 0x7e00f84d50d9d 0xae18e83d700f1)))) (q (q (q (w 0x7e00f84d10dbd 0x1b72018c2b90ff5 0x67c421401f803e 0x20aa01bc43f056a) (w 0x7a039c8410bea 0xae4403401f9026 0x12ac110846c80f3 0x18ec08a863280ff)) (q (w 0x1fe03f84ae8103 0x143432380730c85 0x7e00f86e680e7 0x22e110861310f1) (w 0x1512047c14d0c2d 0xad428640f98c4a 0x7e04b801e81ff 0x12143ff87bd0b35))) (q (q (w 0x4562618368812f 0x22a0a9c36d02a5 0xbf4218408b8a4e 0x73e3db80fe8313) (w 0x155a0eec23d0a81 0x12dc2f841f58986 0x80e15a848500e6 0x5a400480bd0055)) (q (w 0x1b5c05f866c8057 0x1c2413f866e85b3 0xc7605085da85bb 0x1b0a191c3a30e89) (w 0xe8c38343278746 0x7fc3e386cc8653 0x1d1c1ca876883ff 0x1d6406787688657))))))) (q (q (q (q (q (q (w 0x17ac35381c88673 0x233c40c41c988f2 0x13da19dc4bb0962 0x76e13e82e103b6) (w 0x9fc17087cd1045 0x5944514349856a 0xda626584ea869f 0x12e201dc2cb0075)) (q (w 0xbcc2b442cb8992 0xdb61ec877285e7 0x157a027c4cb009d 0x52407d43a188ca) (w 0x2ce34f80b281f7 0x5263a484410f05 0xee637884410df1 0x11a423384c10df5))) (q (q (w 0xf562318710879f 0x19d218cc31907b9 0x1cf21eec66d0882 0x42c38443e98f42) (w 0x139c474410b8e2e 0x33c3a443f389f2 0x1b0c0cf87390b56 0x1f9c27284391162)) (q (w 0x1d14267874b09c2 0x145c2b743f7854e 0xa405044018e72 0x5a4126886101ea) (w 0x9fc44a84a905b2 0x14bc38386d704da 0x14ac3a285210e92 0xc8426a86f0849b)))) (q (q (q (w 0x84c12684d10e7e 0x1d243a284010d86 0x14bc290852b0e0e 0x21ba126c4cf0e96) (w 0xfcc3198081071a 0x223413683c90662 0x120404282e90cda 0x1cc15582b50e0e)) (q (w 0x12140af84e70992 0x33c3a286870e92 0x1ce40cf82a707ee 0x134421c86c30e7e) (w 0x1f9c27288b10de2 0x133c3a5824d09aa 0x1c743a086a509c2 0x8643dc40818dae))) (q (q (w 0x33c3a8421987fe 0xc861d1873e849b 0xdc61b883fb082d 0x1d42126c24d0ec1) (w 0x17321c6c73f0746 0xe543a443f389a6 0xec418c840a87ef 0x100a18cc41b083a)) (q (w 0x67c109820308de 0xf441da4203887e 0x85402e4105820a 0x1cda02ec1b9036e) (w 0x61415241b78422 0x12d425982fa8373 0xa960cf845109c6 0xbee3ad83a30e91))))) (q (q (q (q (w 0xec617d83f30f31 0xacc27187f90615 0x12240cd8432876b 0x9c411e88b68337) (w 0x4e611581388803 0x100e26483c90691 0xb2a202c2b511b5 0xb2e301831708ea)) (q (w 0x582205c0bd0929 0x941c741618a4e 0x1f8412f40218042 0xad40cf844308a2) (w 0x15b2012c62d1082 0xa14390435586aa 0x7a219c0b1071f 0xa5c00f44578bfe))) (q (q (w 0xcce1998334852f 0xad40cf833b00e5 0x8f415e855c866b 0x1494401433b89de) (w 0x11b61d1870888cf 0x412239c3670e89 0xf24407410587f2 0x10ce2638433050a)) (q (w 0xd5e0a18357027d 0x11d63b683970eb9 0x1ce41cb84df0e75 0x7d40ef82428903) (w 0xb1c2b341df8506 0xf1433741f5857e 0x1440a242c7877e 0xf161ba841c80a3)))) (q (q (q (w 0xeca13ec27d0b2d 0xf4400644898572 0x167441143d187ae 0x126e13d88c8892b) (w 0x1d7a156c2ad0801 0xf40594401917a 0x18ec42088d70167 0xad440b80351046)) (q (w 0x96201ac27b099a 0x2ce11b825b0166 0x73630381cd0a79 0x7320dac2370369) (w 0x14341d683370696 0x69c18a41cd9176 0x1b040e68884834f 0x6d431d86471046))) (q (q (w 0x132c13d869f09ce 0xc5606e86d4839b 0x7a0e6c2b50399 0x13c40e6425184a2) (w 0xf4440882f8839b 0x5c009826685f3 0xf160b583c484cf 0xf14434805304cd)) (q (w 0x169c07f426782d6 0xf4624583c2878b 0xf1627383c511ad 0x2d44118119048d) (w 0x46613f84cb046e 0x134c39c80cf0e75 0x1c1c17983f28943 0x1d9445e84a10e8a)))))) (q (q (q (q (q (w 0x1d2c268873f0102 0x1354378845d099e 0xaa615a82a88943 0x12a611b82b51075) (w 0x7a255c7c30fa1 0xe543624295852a 0x12bc26986c6895f 0x37445444af8d86)) (q (w 0x12bc19386cc8963 0x21043de81ce864f 0x73e15a862d0c42 0x1522233c37308cd) (w 0x2fc00f44af8996 0x1e60a68078817f 0x7be24681ef0949 0x7a14fc29f003d))) (q (q (w 0x93c00f418b8316 0x94e129801e849f 0x7a143c287003d 0x95400f42938526) (w 0x30e12080c284ab 0x7a05cc0b9003d 0x63400f40c18182 0xa36146801e831b)) (q (w 0x7a0c7c18f003d 0x64c00f41918322 0xb5616a801e8327 0x7a147c28f003d) (w 0x2ec00f44b390a2 0x12d63c8801e8177 0x7a042c085003d 0x9ac00f40a7814e)))) (q (q (q (w 0x12e646f801e84d7 0x7a151c2a3003d 0x226c00f44c19216 0x13be120890889d7) (w 0x7a0f9c1f3003d 0x180400f44f59102 0x13f62fd801e89f7 0x7a280c7ab003d)) (q (w 0x90409345038a46 0xf5612083d4824f 0x7a120c241079d 0x20d400f41fd83fa) (w 0xdde1bb8098803f 0xf3e3ac84d10ea1 0x229a283c52f0835 0x13bc4304513846e))) (q (q (w 0x146646e86b48a2b 0x7d61f883ed03e9 0x14343d3834b0345 0x1ef40f341a389ce) (w 0x79e31486150c42 0x34415d82c10b29 0x1600284970aca 0x5da15dc1830485)) (q (w 0x1f8c44f4177857a 0x106420e83df06b2 0x13543b442c1890a 0x20bc0dd434b8622) (w 0x87c32b805b06d6 0xba417682890412 0x67c21f80730556 0x5b424286ad0d8e))))) (q (q (q (q (w 0x5b422e840082db 0xdb43b584e70e76 0x13443b0840d0ce2 0x1da426a86f50a5e) (w 0x87e26385de82db 0x1d62144c28d04a9 0xf243ac428d8992 0x139c14684f90a47)) (q (w 0xa363d386410f5e 0x21ba1a6c34d04b9 0x9c413e454187c6 0x15ec02b849684fb) (w 0x9fc26484f880af 0x138c2578622892f 0xa662738298895f 0x227a29cc5390bb1))) (q (q (w 0xef40e045458f96 0x70608a80150b02 0x9fc0e083cb0229 0x152615387588383) (w 0x1ffc12c84bd08ed 0x154631686211082 0x154e1e7863f0e99 0xc421fbc0cf07ed)) (q (w 0x10bc43845558032 0x5c4275442f85fa 0x132414288648aaf 0x15460cf85508ab7) (w 0xe5437f84df0ed1 0x674065825c8abb 0x217c422841c8197 0x8dc13c88b6833b)))) (q (q (q (w 0x1a2c06282048abf 0x18d412e86710eda 0x94c11b88ab0a8e 0x16142c187ed0f5a) (w 0x1d3437a819f0376 0x13443b086ad09aa 0x1a2c03c876c840b 0xa9c17584cf0ece)) (q (w 0x94a175c4d10ec2 0x160c3d6824b0a8e 0xbac37a819f0376 0x1d8410882050ed6) (w 0x816363805509a2 0x1d9c11b82150699 0xa9c12980c5033e 0x1c2c1a588b30dea))) (q (q (w 0x1cec32b8445040a 0xa403482290d8e 0x1d843af8055004e 0x1daa004c00909a2) (w 0x91c136828508fe 0x67c12e85a50fda 0x1d8435688b10d8e 0x1bd4297823709a2)) (q (w 0x19c43a684cd0696 0x3a405480bd03fa 0xd2c43580f5018a 0x1c206870b0fe6) (w 0xbc22e8426840b 0x1354074402d805a 0xb407a80f102be 0x1cd419e813a805b)))))))) (q (q (q (q (q (q (q (w 0xd4445280e907f2 0x5a41ec80ed0832 0x92a017c4d50a42 0xc1c2cc87ad0a8e) (w 0x13443b0819f046e 0x1bd401786710966 0x1b1c10284d50e9a 0x1f4c345402f805a)) (q (w 0x8dc12e8635018a 0x1fb4289874c81d3 0x67c26580e90b4a 0x13443b0802d0d8e) (w 0xbc3b5820504fe 0x19c40b480f481d3 0x3a625986f501d2 0x1db432b865b00f1))) (q (q (w 0x133c34581710ece 0x3a41f080f5054e 0x13443b0802f0ed6 0xbe01686c7040a) (w 0x84c20884d50de9 0xa9c26787670eda 0x19c405484cd04f2 0xbc05e81fd0e9a)) (q (w 0x1c102802d0d8e 0x141a003c40d0012 0x18641ef84a506b2 0x6ec2c1858d0446) (w 0x34c10487c900aa 0xaac16282ed0d16 0x5cc00384e700e6 0x67c20084390a5e)))) (q (q (q (w 0x1b1c206834b0dea 0x262688761090a 0xec14d82270c11 0x23f40dd402d8542) (w 0x16a43f68537048e 0x1a2c162835f0b4a 0x28c02a806d005a 0x8dc05884cd0bca)) (q (w 0xdb43a6816d0a2a 0x1d9c004876b0a06 0xa9c21c876d033e 0x14bc20084cf0dea) (w 0x1d84356834b02e6 0x1da4003840d09a2 0x1c9418f40078d8e 0x121415a80730976))) (q (q (w 0x133c3b387eb0eda 0x135437a819f054e 0xc7a004c4d10ec2 0xb62d480730bee) (w 0xbe15a8547090a 0xee3cf87df0c69 0x2638580090d8d 0x1e60cf82b500e5)) (q (w 0x1e3b480070011 0xbcc25c826105a9 0x1bd438585210ed6 0x1d9c3b6840109ca) (w 0x1d94267845d09aa 0x13443b0840d000e 0x125412340078ed2 0xefc11b827b006a))))) (q (q (q (q (w 0x1c1cf875e8013 0x1b201ac74d0e76 0x3d443082530052 0x67c016835e8147) (w 0x34e1888034805b 0x97c01f823f01a1 0x67c22185511032 0x21042c983a10ac6)) (q (w 0x1872074c2b50c5a 0x60c0c284bd0336 0x952078c243048e 0x131c465413b8322) (w 0x10602080cc82db 0xb82066c26f0501 0x60e107849f03c2 0x125a0c8c3270d89))) (q (q (w 0xd6c24e419b8792 0x7bc0f6831e83c3 0x18843de87ff090a 0xc5a0f6c6290c2a) (w 0x1eea0f7c3ed07e2 0x156a0fec833007a 0x33c3ae42058b3a 0x92e00c82298eda)) (q (w 0x9760678311000d 0xb1442085190d11 0x10dc01685f90556 0x12144588191033e) (w 0x133c21c87570eba 0x154c45e82ff0a92 0x97401a83390e72 0x14a42aa801902e6)))) (q (q (q (w 0x22c43644261846e 0x6419c852909a2 0x233419c429b8aaa 0xa6e2aa80190536) (w 0x1e00380cf0a91 0x1a150c3f50c5d 0x1c8a003c5550032 0x98400c825d0d32)) (q (w 0xb0411388be85ab 0x133c3ae847d06f6 0x5cc20e87570016 0x97434c84ff08de) (w 0x155419c85290032 0x1c14d82610aa6 0xb54145801904ba 0x9742818638844f))) (q (q (w 0x1652113c2270032 0x27a02bc69f00ae 0x27e34f8237098e 0x64403380610e65) (w 0x18610482130126 0x1ffc3de831f0f65 0x238c0c84067890a 0x97627482728127)) (q (w 0x6da130c4c311ed 0x68401c41b780b6 0x8e411d818501e2 0x11141238243097a) (w 0x1bcc1cb86f48073 0x1a243d4875c81e3 0x6420d0c75b0de6 0x138401a418f831e)))))) (q (q (q (q (q (w 0xfc403e81368477 0x4de162858080fb 0x1dda0e5c1cb0321 0x1d3c39e84d30746) (w 0x94a139c0d30487 0x9cc0b980f50052 0x20c39940298182 0x16cc0b984c109a6)) (q (w 0x17f2041c1730982 0x34c01480830982 0x1bc0ee85668517 0x15c403e811d00e2) (w 0x13e431d86330aea 0x135c3bd84e7058a 0x7ac26f83ab0dee 0x9b41438457021a))) (q (q (w 0x51c07b87710d5e 0x1bbc32c83c904a2 0x1fd40ae87d102de 0xb6c34f84c50516) (w 0x13d41d880a70e9e 0x34c04185fd0172 0x134c3bb406f8052 0x34c014808300de)) (q (w 0x1bcc09b875c8053 0x64422683a30d12 0x139c41687a880df 0x1d2c16c86f10792) (w 0x130c03787390d0e 0x1e6c162828c80df 0x1bc37f86770d26 0x1e02037c4d304da)))) (q (q (q (w 0x3f4242807189b6 0x1e4c0ff821506d6 0x1fa03ec7470322 0xe0a03fc43909b6) (w 0x12f425f8477061e 0x174c3d687ff04b2 0x67c0de85850b06 0x136c12787810302)) (q (w 0x19dc1e484c90152 0x8241a1807f017e 0x14c41b782ef083a 0x1a4c3cd82c500fa) (w 0x1d6432e87470dfe 0x64402f805509a6 0xff41fd801300de 0x1141ef83ff07ea))) (q (q (w 0x3cc26f80bf00c6 0x641d8886101c2 0xc4c3ae407d82e6 0x21d2041c58100ff) (w 0xaac04180fd89b6 0x1bc0c8853105d2 0x1141ef83ff07fa 0x3cc26f80bf00c6)) (q (w 0x641d8886101c2 0x1e12037c07d02e6 0x20c192868f058a 0x18c0c8805509b6) (w 0x20c1d1888c8107 0x16343de81a10c4e 0x7fc271862d0c42 0x64403e84c300de))))) (q (q (q (q (w 0x18c1ef83ff07fa 0x3cc26f804500be 0x134c0b980190762 0x34c01480e104e6) (w 0x1be05c82528053 0x23ba03ec7a10051 0xa403e808389a6 0x384399402981a6)) (q (w 0xe4c014407d81ae 0x1ddc48d8028821b 0x4de1cc8028823b 0xa20b7c19f0b55) (w 0xcaa09bc137104a 0x1e943bb41a1872e 0x1d440b7875c83bb 0xe543ab86890de6))) (q (q (w 0x10e4051808508b2 0x204267852f0016 0xec401484d1117a 0x6440b98251052e) (w 0x1ce41ce875883ff 0xe140d0802904e7 0x7fe0ff81a18052 0x94a139c74304e5)) (q (w 0x6840b988bd037e 0xe5c01441bf83fe 0x133c1cb843483ff 0x1d62129c1bf0052) (w 0xa41c287a5099e 0xf3a129c1bf04a6 0x1ef427c885b0986 0x54c2f485e70f5e)))) (q (q (q (w 0x195416384e707c6 0x9b4014866f0eba 0x1d3c14b83b1052a 0xbb411280a282a7) (w 0x212c34687d105a2 0x1dec37b86730792 0xa4c14a826d0052 0x54c264800b050e)) (q (w 0xa5c1d881bf04a6 0xa40a9839304a2 0x28e1288253037e 0x19cc34683c91095) (w 0x13241c9877b0dee 0x12d421f816e82a7 0x13443a886f30eba 0x4920b7c1910052))) (q (q (w 0x2c051808502a6 0xec414a826d0052 0x94c0df8251052e 0xefc1f287c0810b) (w 0x28e27384c9070a 0x4720a9c39508e5 0x6fc0148153072e 0x8843ab411d810a)) (q (w 0x1aa422b82d105da 0x944149815d023a 0x1e8c014411d810a 0xe6c0144153837e) (w 0x54e0ff81528443 0x1e6c16280a30eb1 0x54c34987770dfe 0xa5c1d8826d0052))))))) (q (q (q (q (q (q (w 0x47412981bf04a2 0xe641ca874e8147 0xa404280a308e6 0x7943194085837e) (w 0xf2428b84f90322 0x10f417f874f0992 0x1dd424284e70e7a 0x146c296876f0ef6)) (q (w 0xec4136802909a2 0x19cc37b8085052e 0x6fc1288295026e 0xe140df813703ba) (w 0x13543bb40858052 0x214014874f072e 0x21441f810d0147 0x3ba051c0a30442))) (q (q (w 0x13540b981f301aa 0x1a2206ac0850146 0x216c1ef83ef0096 0x9ac04986210f7a) (w 0x3540428029072e 0x94414b83b109ce 0x13643a887570eba 0xe5c35484fb09ba)) (q (w 0x214051817301aa 0x192c014404b8052 0x24e0be8758810b 0xa404284cf0e55) (w 0x28c17380288147 0x1d5a049c0850126 0x11cc15380a3872a 0x1d0c3ac40d58052)))) (q (q (q (w 0x21401480d5021b 0x4fc143810e810b 0x7c1688163028a 0x2fc06c80f30086) (w 0x21405081730016 0x14bc02580c10172 0x8540b7401f8342 0x1354242839510ba)) (q (w 0x2141f988bd0872 0xe1400f831906b2 0x142429785030052 0x12c0b980bf0126) (w 0x1a22025c1910342 0x24c02583ef072a 0x2044588029003e 0xa200fc1a10a5e))) (q (q (w 0xa447c801f024a 0x18c0c8401f803e 0x1d441ca873e8097 0xa400f81a109a2) (w 0xa61ca86f0803f 0xc0c0fc406389aa 0x134439f40858662 0x21427c4093872a)) (q (w 0xbb4027826d0412 0x1fb43d7824105d2 0xb41c582ab057a 0x14bc25084390322) (w 0xdf4266869f117a 0xe4c255823704ae 0x11cc2738135090a 0x24c031801f072a))))) (q (q (q (q (w 0x10da042c8f911da 0x121421f857f0c7a 0xf5c1b9814e8127 0x2e626980348143) (w 0x2e2042c4e1010a 0x216270808507ee 0x134c06ac11f0069 0x89c3a780d989c2)) (q (w 0x2141f984d50de6 0x2141b38756821f 0xd445e8124823b 0x138404284d308ba) (w 0x17400e8248824b 0x166418280c902ee 0x150404982cf0b06 0x132c34f839907c6))) (q (q (w 0x67c2738073046e 0x2e40c8843f090a 0xb6c297881b0e9e 0x47400f8753021e) (w 0x1bcc27083cf024a 0x47a02ec08509aa 0x13842698035010a 0xcc446080728127)) (q (w 0x133c3ae84e7090a 0xd417f80930fe2 0x67c02e84d30e72 0xb6c0928191087e) (w 0xf3c3a9810f0d3e 0x21426a86f309c2 0x11740c8405d823a 0x2160e3819080e7)))) (q (q (q (w 0x24e204840701bd 0x1e0204ec0230139 0xea205cc43d088e 0x59420540c9828e) (w 0x39e20480e681bf 0xf52049c3ff0125 0x132c2b9410f88d2 0x4600882f8823b)) (q (w 0x144a092c4c904b9 0x118c2854137899a 0x53e231853c827f 0xf420a9c14b043d) (w 0x110c19a4163891a 0x5de273841e82df 0x642002c69f0009 0x62c0c841a188be))) (q (q (w 0x6fe11781908317 0x6420e3c45b0321 0x8c40c841dd88aa 0x7fe10e819083cb) (w 0x64210ac21b0321 0x1a40c8406b80d6 0x6360c6819080d3 0x6420d4c1a90321)) (q (w 0x70c0c841ab8356 0x6460e281908387 0x8ca0d7c1b3035d 0x6cc23041c58366) (w 0x1b60d9806c8437 0x1d520d9c1e30b91 0xe4c2f241e38342 0x14ac2fe85c909a6)))))) (q (q (q (q (q (w 0x6cc399831d09ca 0xc740d9873308b2 0x7940b588888367 0x7941bb416b80ea) (w 0x15dc0018186843b 0x9dc2a1853f01a2 0x91c12481d904de 0x964059825b034a)) (q (w 0x13342a68841046e 0x3461fd82a08007 0x2520c3c48703c1 0xe42021c0990086) (w 0x3141ef84b70312 0xb143dd85450a1a 0x1ef43ff862d1082 0x121426384e30c42))) (q (q (w 0x19b41d1866e812b 0x76613b85868313 0x1c1a0f0c06b01e5 0x3143dd421f88da) (w 0x1d7c47c874e8443 0xf2426384ae844b 0x512117c2790162 0x8c61c8814586aa)) (q (w 0x1ef444f8713012d 0x906063851e8467 0x952128c07309c9 0x642060c0c1031a) (w 0x8920c6c1970302 0x6c404241918486 0xd8407241b18396 0x89613a828081cb)))) (q (q (q (w 0x11c408e81b9062d 0x4c4318411d8786 0xadc24888928263 0x10fc0cf802e8373) (w 0x75c0c581ca805f 0x1f92023c1a9008e 0x114c23c84ad0392 0x67c415418b8116)) (q (w 0x18843ff862d1082 0x4c00b81b28393 0xfec335400d801a 0x89c06d86f2802f) (w 0x10bc0e442438e12 0x18b442082c50aa2 0x11e02381c28393 0x1a540e1c2c506bd))) (q (q (w 0x94e3ce87830e02 0x217c43480a10019 0x1a40d940a182e6 0x72a12ec04b04b3) (w 0xa240ff804704b2 0x1bc0e380bf09fa 0x69404f4047831e 0x1cea04fc6350566)) (q (w 0x7fe1d1839709ae 0x1ce426b839d0e99 0x59c40f41ff83fe 0x9ae1cb80d284b3) (w 0xc42137c3730019 0x7a412a427789b6 0x1094213878b0682 0x1aca0f4c1dd031e))))) (q (q (q (q (w 0xa0624f849d0412 0x6643dd82410369 0x210406586350566 0x22743274199846e) (w 0xa7c09d42418cce 0x8fc1bf861a8277 0x61400e8492850f 0xbdc0cf80c7000a)) (q (w 0x32c2a6858d06be 0x4fa002c841046e 0xa2e27c84f7078e 0x13a093c0a9024d) (w 0x9ec413404f846e 0x6d613d81b4851b 0x1461aa80510619 0x1d8a10ec0770439))) (q (q (w 0x3fe234846501fe 0x50e0a1810104b9 0x584006810306ad 0x56414e83d305ea) (w 0x135437941038016 0x5860cf854682b3 0xa4e265827b0911 0xa561a980510721)) (q (w 0xad43d683870465 0xa6e19b83cc852f 0x224a09ec13d05c5 0x1f5c0ca429d8f7a) (w 0x48c28287990936 0x5e40a082ab0152 0x1bfc0fd835500a2 0x1e4c10b84df09b6)))) (q (q (q (w 0x3432e837303ee 0x105c42a81050c92 0x5a41ff823501ba 0x10641b980d0832b) (w 0xa4a14fc525033a 0xb6c104822b024e 0x49c0218420824f 0x49e3cc869300ee)) (q (w 0x49c32e814d0279 0xdcc27382b900fa 0xff4068879b0056 0x9ec0ca869307be) (w 0x49e0b4829f0f32 0x1bfc3d6835f0399 0xae418584df0b6a 0x14741bc879b0cba))) (q (q (w 0x1a4c0938419082e 0xa7c3cc8499032a 0x1ac10e412782d2 0x108c05480ee843b) (w 0x1f410e865d029a 0x3443cd802b0572 0x1a4c0b483df07fa 0xfc41ed422b84f6)) (q (w 0xaa4410813d007a 0x1bfc11b84a9101a 0x139c15c814d09be 0x14741bc879b0cba) (w 0x49c1158419082e 0x133414f879904f6 0x1a4c0b487310eb2 0xedc0418777032a)))))))))) (q (q (q (w 0xe041d9422b89a6 0x1e6c34982b907be 0xedc3ac84cd032a 0x84c041877707fa) (w 0xa4e269822b0f26 0x74c0ea81c50085 0x4ac05281111232 0xb6c149826d0252)) (q (w 0x8ac1db819502d2 0x34403b83f50c92 0x78426980830eee 0x344015807d02d2) (w 0x20c3bb83b7032a 0x1ea41e6402b89a6 0x122c3de87d909da 0x1bfc172878d0b6a))) (q (q (w 0x19740a6821709be 0x1e6c19682b90056 0x1e241ef83fd01a2 0x65434981130e62) (w 0x1e4c1db80830eee 0x1c2015c4d30456 0x1e4c26f86ff005e 0x1e6a021c4d30456)) (q (w 0x134c02180a589ae 0x48403083ea8087 0x3bc0268485052e 0x6cc3c080b90722) (w 0x1bfc3c984db00fa 0xc3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4828255632321009331477151394882273417061793822),(2,589389166230694606219403856973695744811039),(3,139104395993281),(4,2576175539736011313440872974442549),(5,163),(6,14631420108),(8,8302030241950000717958),(9,119860593524871),(10,4686036011203483729982),(11,9445818456959310553295),(12,139103322169537),(14,10920940888539839766533),(15,1581108),(16,36574286156379930770087941),(18,7647018130938571280943393435738153),(20,100061397295158),(21,67405547250598390033555509),(22,314470019275912664308439752745),(23,38387564200831634094071849),(24,314474553190408538990575878175),(26,14362280022),(27,38387564200847577683779625),(28,32704533607949322257717609316852706240407930216468),(29,19647258425753688349073437),(32,262464748901864310168371920935),(33,64985555622408549877325865),(34,122060220211335),(35,1085456581174657064),(37,9195020328),(39,11363757329598632009769),(40,69521425910060841983803551),(41,9445746393866841620625),(43,3300654586387551407578436753094382396029157380),(46,2040001),(48,102033335950263656056186744027682636541078777100978263922401878069),(49,136895036825654),(51,124826276857169123924754470),(52,9195003944),(53,9731907624),(54,648593671881523241),(55,11007057972),(56,136353871233126),(57,16712015912),(60,314473646274736963220765335593),(61,9298154414233064145051),(62,1117010915222388856),(63,17046683769),(64,136904297742388),(65,14429388897),(66,1044926384022028328),(68,1010196854899879905402200621122),(69,1139543209829343394),(71,314473344264642967556124303377),(73,1004420928095117408),(74,4361032538129263103672664084357151),(75,124826276857169123924820030),(78,3099219652964123844614),(79,3568541233077613930657007818268912989440827410),(80,9445818456958974828701),(81,131948912238665),(82,136353871282296),(83,118207835955252),(89,767548819398283230912360726549),(90,314474552821352054828417941533),(92,1117019159009239113),(93,968361341596360756),(95,10537312308),(96,103363018915880),(97,702643465285042229),(100,1153045214563803169),(101,11437229051169969790983),(102,11363716802699946532884),(103,16979255381),(104,9150598493086072537208),(105,1753174),(106,117655798030420),(108,16710901844),(109,139103321989303),(111,86321730297989),(114,2515298598248234991777954761556012),(115,118211392823431),(116,2311098319362081328184796555477713460535403047150168645662),(117,139102583701558),(120,117659958976566),(124,38388007003782237519675484),(125,386578382959305066761281567924922548912145),(126,118205621018665),(127,1720444883825246273),(129,626470505592003451394198839446),(130,123709756268701),(132,8191345273908451582099),(133,136353804714048),(134,16643981399),(135,1711473419906539573),(138,4686036011203080978492),(139,5152281742740121750094793346826382),(140,7708078258839841491549495354630173),(141,11843354688055209811990),(142,28135300469020532069232304747031250388287192449030),(143,6510272596),(146,1711436583985127484),(147,41210956487186388643897201277129891881),(152,2454458795566542813643822025924631),(154,4686022490505305563183),(155,11363577188362450542621),(156,1085469776657268881),(157,95118293106740),(158,38387896201692564689485856),(159,4132561606655657492524),(161,549702807322814799190548357160),(162,69521425878530694776610966),(164,1135033558257049705),(167,33853944744784538091667500),(169,38387859353240412939870237),(171,88517128732700),(172,16710795318),(176,93696436957034982704324649),(177,314474553079813667132507963450),(181,72846082373759442292351016),(182,93091752515155400356765716),(183,38387859380282902230523945),(186,4685909879623765975069),(187,115464222261430136812830767),(188,999917325514866823),(189,27381252195),(190,16711139412),(191,1035933475532513344),(193,911220587149068666456068571181),(195,111225344855152483705151561),(196,10469974044),(197,9445872508951670038690),(198,8560081958505124519973),(199,11073388584),(200,1835104),(201,11074052148),(202,5030594721222145581177583109152821),(204,71946818293835833217536451380376756228),(205,14020088513048594620445),(206,5192923331156999191128259740041336),(208,136905372803112),(209,519972560685190730473846523740230540312606),(211,446504633550722663928413208842008329781254),(212,96218475716648),(213,127005338427432),(214,9482765964655509372982),(215,1035927981061619753),(216,70126183859667699789512744),(217,9798992004),(218,1072093857232939668389298085929),(219,257513593465923039463133675537),(220,14093884498193162969135),(223,132504104607784),(224,11602063207603230047492104238926142863872901759005),(225,93696436957029485011869727),(227,16175145000),(228,7647018130938571204382199099236383),(229,1044931881580167208),(230,314474553042879622396837797929),(231,13909417049207180025878),(235,102266259734690),(236,11806425149670294986797),(237,940931148534693700615275003949),(238,15638257704),(239,940927521831035346569444827156),(240,87970997739560),(241,136905372737576),(242,132503030603816),(243,113945944534685604750417968),(244,1135039062995271720),(246,113945944480637461352546351),(247,123315119551120690450546719),(248,1878069769794920477),(249,1089588),(250,314468810017930061362114166815),(251,1067476821644779680),(252,2535563671855448907461402672087084),(253,126457864577158),(254,1396149973036736519),(255,2089081),(256,1144040757646008425),(257,1052319155776092840265718882345),(258,11400650854581838192669),(262,314473646385435442613234032681),(266,97318524297256),(268,9445746393866707402911),(269,1117024664621465641),(270,8892253969423082332200),(271,12885893184),(272,1396198901773951029),(273,124826276857168573564903465),(274,11363757363134139375636),(275,139103321989175),(276,139654957023358),(277,72845713438864221319733301),(278,63478344906699133715565043604680835127),(279,37783396443444094274281501),(280,69521425950588288814538902),(281,1022603457747123634779745738814),(282,123709488152735),(285,16711860310),(288,6715335491891803422736),(289,139103321096256),(293,1144053408674095230),(294,139103657705574),(295,12617809972),(296,17181909032),(297,6288175926842787762340842975961129),(298,103365100077108),(300,106113409286277),(302,9799016488),(304,37783396443433098956496925),(305,4686036011203685048382),(306,130870721258093759498174490),(307,77380107905922524633079953),(308,5152281742740121736583994464714894),(309,14362288213),(311,1085491219885859022),(313,2031703),(315,1892473),(318,15089999660526313381934),(320,7464322918785112699623181562773608),(323,124826092403235885968449555),(324,842263300809064500),(325,63140865403076392988588951559687487532),(326,309521886338902306918628737060),(327,1139514621251829812),(328,1139514621251829917),(330,4665511348961063143014308028604566),(331,8377167518912596803964546518016053),(332,63473212974265539158703144723340951583),(333,2515288693821447759003461135908892),(334,1860056473481887806),(335,626472622171562600512659652728),(337,1139543211976663092),(338,2576165632589140860415081416417321),(339,16712081633),(342,4611978784842451255318),(343,1720444884026400827),(344,11437445232199360462895),(349,11363464594522804396052),(353,11437553313092724973609),(356,1035947775090065607),(357,67798335410198960808242130852264820780),(358,1157557610485874752),(361,123705862881296),(363,1144019871287656606),(366,864776898751397949),(371,139646433157205),(376,13208949690512576405571),(377,38388006967746290789048373),(379,11437445226701668032534),(381,16912449657),(384,19647258425752038611853334),(389,11806208975237504294929),(392,1753209),(394,118211393142943),(397,17046683745),(400,126451958202453),(401,131949516423253),(404,105561237135424),(407,933444573054567718107344601165),(409,14020088513050675093573),(413,15385156547615750807578),(415,11363865452273706901540),(419,13577312602189103489072),(420,314474553190408538990240464925),(423,990895282651799685),(426,15436669071),(430,118209782218888),(431,11437445230550093045801),(433,14093884498193834369086),(434,933445176853336177676560818217),(436,1711436585125765173),(440,8302025743298712567953),(454,15436030054),(455,93091900341310668878880788),(472,2064508),(474,299616552193046382318341840913),(476,1035927977974374454),(482,38388006954214600514904086),(487,8053899348),(494,1035913684323213340),(499,14093884496543895789647),(500,15033376840),(505,16913473660),(507,8322211925),(513,38388006841624609830600733),(514,96718751479049958212427805),(522,1153060607929049303),(529,2576153250165031468994611160285204),(537,37783433413493434687594525),(539,108202919607636518030991401),(551,2576175535806559587752570792615984),(552,933445176853336168330711982121),(563,1139543211977195725),(565,111225344864159681416273961),(570,139652339056761),(571,108202698242201285109932073),(576,12281913416),(586,11400659863432441069628),(589,11363757335096324431892),(595,111225344855152482161532969),(596,314471831225602389870454767636),(600,118210453299348),(629,87970662096948),(631,85771907293237),(640,15570599988),(642,1139540463197847709),(647,38387859353256356462649382),(648,67402300461503032393654310),(657,1116961435118444573),(666,72846082648514208632062006),(667,3481897),(668,1553778156534546436),(669,1787965337157812228),(676,132506251624532),(677,3514653),(678,3547445),(679,3137845),(683,123704789999668),(684,3481873),(686,1116958683990401078),(687,19647332212729982784610326),(700,3991977687542609296293890848450006720660520964),(702,11806425149670295044137),(703,14093884498193834369118),(704,4686036011203080994878),(710,3547433),(711,11806479219254303899693),(712,14499618272979467206722),(713,1783483730447679532),(715,1842030525603495980),(721,8191075032088595030158),(734,32038674249289998237212676),(735,3547457),(736,51509329287318229683920250671667920900),(738,3514697),(739,9150598491985956544632),(741,5030488230267736517742854200860694),(742,16913186940),(745,3416405),(747,11363487112520941248532),(750,1720444882952609823),(761,131956831363177),(762,3449191),(773,2576165636215955361377998892097577),(774,5192923324204826885310747958026293),(778,3481969),(781,15237560107816880586802),(783,419247152002633912475140212974033521770502),(792,36574286156377732686512160),(795,314473344264642967556929617951),(804,9150598490336890331256),(813,1080943079768596521),(840,8855148793948214386743),(847,67),(849,9335115471767049879709),(853,15938558905564990767164),(859,9445872500153832145056),(869,1013431976714698897),(903,11806208975238309601309),(916,118203875909655),(917,136347495620693),(918,11806488200064943915055),(919,4464634542225271103526),(965,15570600085),(976,991329),(980,14093884498192558907423),(982,3383607),(983,3416445),(986,139104395993308),(988,9445746393866908729503),(989,1396149973036736534),(990,3383679),(991,2576175539736011340463570250334263),(994,2535603292889062655211326757535792),(996,123705729663112),(999,67101286662874168734933134),(1000,106113677393950),(1002,11400659830442998251558),(1004,14093884496543291547703),(1005,3137857),(1006,102763159193687218027266068),(1014,3416373),(1023,3383655),(1024,314474553190408538990576066592),(1030,38385793119740276106379296),(1032,1013431426018943123),(1034,2576175539735826751410799137669158),(1035,38388006895667805359087654),(1036,11437553318590417354790),(1040,309521886338974364513270726688),(1041,14020097521899197399100),(1044,38387896201690914952200230),(1048,11363716799950899028004),(1051,9445602264932790042685),(1052,287221736446443471758726299680),(1054,34714098371530974360876913147404806476809793323014),(1056,3547447),(1058,9335169517714511872120),(1059,115457101755155197461012511),(1060,9150242665829321703544),(1063,14020088513050473570349),(1065,19647332212727234408218646),(1066,8302025743298712887456),(1068,38385793119740276307787798),(1069,14093884496544566927454),(1071,9445818456958974943392),(1072,10738630791),(1077,10738647173),(1081,1720444885033402462),(1082,126451958226985),(1083,16912425077),(1084,140754468872380),(1085,1080990362929848404),(1086,1153054010859307153),(1090,14020088513050138124341),(1097,1720444885033402430),(1099,131949516365865),(1100,945899833727092297571810943031),(1103,14093884491596093440062),(1109,11363577191111229612061),(1117,14093884498192558989367),(1121,122060220784775),(1122,139104396050596),(1126,16980582641),(1128,123709488226439),(1129,1139534415481462938),(1131,11437553318590417379350),(1132,111225344864159680946511889),(1137,1693422187489140777),(1138,314474553374930038865783070751),(1140,16711139400),(1141,1396180210076278806),(1143,16643981409),(1148,15033098325),(1154,11806488200064943783967),(1163,1157562001754292308),(1164,1116979029250982008),(1167,2031713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610752,get4 s2610752 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610752 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1fb419d85bd1061 0x21640f585a5041e 0x314136829111ae 0x18400d80df069e) (w 0xd7408480f70dfe 0xdd4035874711a6 0x1e4c3c483710c92 0x1d64266841706b2)) (q (w 0x106416d85090a66 0xa6a030c00b02d2 0x211c25183ad07e2 0x1ef430a8071090a) (w 0x85c17285b50b76 0x13c4030865d029a 0xb6c28482b90a66 0x1a4c08987310f12))) (q (q (w 0x10641158793032a 0xedc015841706b2 0x20c3bb81690086 0xae26980a509a6) (w 0x119c20a80170019 0x148c3cc40438a4a 0x42626f86fe81ef 0x172a088c47b09fd)) (q (w 0x342071c0c501c6 0x10e02185250222 0x108a088c17103c1 0xf7c13c8759099a) (w 0xffc34982b90296 0x4a605887588243 0x71613c84a90211 0x136c07784ef03f5)))) (q (q (q (w 0xe440e28147082e 0x4843ac84cd01c6 0xac33b83b70252 0x29404184d30eee) (w 0xa0c15d402b89a6 0x89c06d86fe8107 0x36e015871701ee 0x13cc0c3820d03f1)) (q (w 0x185404182250072 0x190c322854d0bea 0x139c265885b0c8e 0x23bc3bb4039887e) (w 0x3bc06b825c8107 0x12c07940e381ea 0x19dc05e891900fa 0x5cc07187590792))) (q (q (w 0x1c5c04180190f32 0x36c04140f58056 0x28629880a081b7 0x230c1c880510d25) (w 0xb41ef82ab058a 0x1e043cd84850072 0x5cc3c4869f09ae 0x137c37f80190f32)) (q (w 0x1f448c80a90eb2 0x1e4c3a3844b017a 0x20c06d86770142 0x136c07a802b0e2e) (w 0x105c0bc81fa8073 0xb1434983ff046a 0x135c3cd8485005a 0x137c37f8173076e))))) (q (q (q (q (w 0x3d43c0843f0072 0x36c33b80a10f26 0x136c01587170106 0x132c400402b89a6) (w 0x2c0eb403984f6 0x36e005828e80a3 0x22a07ac00b0d45 0x2c09c408b8016)) (q (w 0x11e005804681ef 0x1ed2005c00b0315 0x22ac3ac412187b2 0x8d406e81448253) (w 0x137c37f82c50d26 0xd8c2bf82ab07be 0x139c27c86330f7a 0xac3c084d70f36))) (q (q (w 0x643cc84cb02e6 0x643cc828509b6 0x4a209cc7930e2e 0x1e4c33b82970b32) (w 0x19dc0418139014a 0x1e4c3a380b90f02 0x4da094c4db0212 0x19dc14286ff040a)) (q (w 0x135c3cd84e70eb2 0x1c5c04180190f32 0x4e412b855c8273 0x170209cc7470eb2) (w 0x2ae11b80ab015e 0x694420854d0936 0x208c40a814b0c76 0x8dc13c82b5016a)))) (q (q (q (w 0x3ec34940af8996 0x217c43e815f0cba 0x10c422834507f6 0x1cc43c4802b0a4a) (w 0x10e33b82790252 0x10c3cc80af0149 0x167c3d6854b0562 0x1d6405888ab0b32)) (q (w 0x1cc43c4802b070a 0x1ddc09c82370cee 0x136c084878111de 0x2e293800a8087) (w 0x3cc07780b704b9 0x1f412e8258815f 0x1c5c0b380af01ae 0x11bc07a40b58086))) (q (q (w 0x1dc04c8281042a 0x18413380d10826 0xf6446c865d00d6 0xbcc14b87990c1e) (w 0x137c37f80b5090a 0x10f4021808302d2 0x1863a387810f26 0x171c07680e71231)) (q (w 0x10c0b4819501ba 0x18603080a480ef 0x1dc1aa87cf04b9 0x5a406e83ff046a) (w 0x1de04180b50086 0x1e6413d84950935 0x133446885c7053e 0x3b43ac80a91232)))))) (q (q (q (q (q (w 0x34602181690056 0x342073c3d9053d 0x1974035816b00fa 0x1bfc0158039029a) (w 0x39c3cc80b509be 0x1a4c052804302d2 0xe6041806100ee 0x1a4c06e83ff0461)) (q (w 0x121401682ab058a 0x2843cd86ff0f26 0x20c0b484d709be 0x1e0401c84450086) (w 0xbc084402d8e8e 0x1e4c3c080390f36 0x18626b802d0e2e 0x230c48c80dd01dd))) (q (q (w 0xe409385c707f6 0x5a4030802d0e2e 0x42203bc0430106 0x1dc34982b906be) (w 0x1e6c411863b1082 0x1e6426b827b0996 0xb438b806101ce 0x5a43c0802b0072)) (q (w 0xae26d80430106 0xffc016c2ab0461 0xae269802a8073 0x8d43dc82190591) (w 0x9ec0da86aa8087 0x57c0214061856a 0x1de13c84048087 0x1e0a030c4cb00c1)))) (q (q (q (w 0x243c14083839a 0x4f205ac7850ea2 0x9ec27387bf081e 0x19442440d18996) (w 0x39e1ca875880cb 0x3d6015810d0ed1 0x224a07dc14301d9 0x47a084c2e10fb6)) (q (w 0xac01a819111f2 0x1344015824c821b 0x174384411f81ea 0x4a626a80f4824f) (w 0x1c2202ec05d01e9 0xd402e8707072a 0x1484128405d8056 0xbc26782288273))) (q (q (w 0xfcc09c811f01d6 0x1bca017c02b01ea 0x5f2075c2f3072a 0xe543a880eb072a) (w 0x43407a84d1005e 0xbe015803500ba 0x23a2075c3f70e71 0x1cfc37880eb05e6)) (q (w 0x17407a84d1005e 0xbe094802b006a 0xd401780a30e89 0xe543a2402f8056) (w 0x67c3ea849a8147 0x5dc30f40eb846e 0x13440418784821b 0x20e017849901ea))))) (q (q (q (q (w 0x6842728499122d 0x3d40f181910726 0x3440158035005e 0x6441f1805d056a) (w 0xd401780f503c6 0xe4c18d81590056 0xbc07a81e30322 0x352068c02b006a)) (q (w 0x15240c840d58056 0x3aa017c02f01aa 0x20c1fb80610702 0xac01a802f019e) (w 0xe543a580d100ba 0x1760158035005e 0xac01a8063005d 0x3d4267805d01ea))) (q (q (w 0xbe1d281908057 0x99202ec7a10055 0x8e42ee82bf025e 0x18843de862d04ea) (w 0x90c3ad406189ce 0xac3d0876e80c7 0x7fc3d0877a8107 0x7fc38140cf8056)) (q (w 0x3561fa800c81a3 0x1a5a075c1ff0f39 0x7fc38d40f583fe 0x4a60ff877a823f) (w 0x332097c1c71189 0x2ca066c02b098e 0xad446b87d90262 0x18843de862d1082)))) (q (q (q (w 0x4c601584c709c6 0x27209cc48f0595 0x126c41881fd0262 0x131c15a88d70232) (w 0x46613d84e70056 0x1dea098c0630e9d 0x3ae07581ff0496 0x1e38380070e79)) (q (w 0x47a0a1c1210e89 0x50c33640eb81d6 0x5160ff875c8287 0x19ea0a3c1ff0e95) (w 0xf04044415983fe 0x5ae24086f08113 0x213c17881f510b5 0xcbc3d787ff0f7a))) (q (q (w 0x98c27186230c42 0x131c24c84850876 0x4320bbc4e70056 0x43601584c704f6) (w 0x1fb43d781df029d 0xcdc1dd838107e2 0x2084018813d0b6e 0xac27384c7120a)) (q (w 0x1ca421b40318572 0xaa0a7c22305ee 0x61e26d817d8622 0x6ca0c5c02b071a) (w 0x35c070825d04b2 0xe8c37940af815e 0x2ac0b641958de2 0x8dc2a6869f02a6))))))) (q (q (q (q (q (q (w 0x18b442082b503fa 0x68601584c709c6 0x6d638080190dd9 0x131c122809d048d) (w 0x1eb4055409d8056 0x203425485b5007a 0x9e40ba80770abe 0x8dc34f84c702aa)) (q (w 0x2ba01ec2b50056 0x63440a407782ce 0xac27384c7051a 0x165a055c27b046e) (w 0x18dc0f7806103b6 0x139c34f84c70572 0x18b42df827b0056 0xae42c086230f5e))) (q (q (w 0x131c13d84f9066e 0x1ebc01584e7110a 0x105430640618c46 0x2be04e87570a4a) (w 0x217c20a826f0839 0x2bc1d187450a4a 0x6240b482fb07b2 0x15343108191052e)) (q (w 0x68411b805d0316 0xad40fe88d7070a 0x131c271862d1082 0x1cf2057c02b02fa) (w 0x5c29a41438286 0x1bf40d68415083a 0xd640f640178dee 0xabc1ef8041082e)))) (q (q (q (w 0x211c04b806703b2 0xf640b48017090a 0x16fc0a982b90cce 0x1ef407f818b0c5a) (w 0xe1426384e30c42 0x5e0be86f70056 0x6b4020c4150085 0xffc11882ab0466)) (q (w 0x5c34080dd02be 0x188405787010dee 0xac0c384c709c6 0x87c0be805d0316) (w 0xe8c0a340178056 0x5c0ff807e812f 0xaac14a40178056 0x55c0d180dd07fe))) (q (q (w 0xcdc11783b70d02 0x1bdc08a812500c2 0x9ec0dc88850de6 0x1534420869f0232) (w 0x1ef431187af0c5a 0x61c26384e30c42 0x5f41c2818b0056 0x43c02e821f09ce)) (q (w 0x138c31187af002e 0x27a030c02b098e 0x2b4420827b0b7e 0x138c316854d0936) (w 0x3ea04fc02b098e 0x2cc06e83ff0556 0x2a40b4809f01ea 0x4a4455849b02b2))))) (q (q (q (q (w 0x1843ae80d1023e 0x153402e818b002e 0x131c271862d1082 0xac0be81ff070a) (w 0x11040a18748802f 0x5c02e818b0876 0x14e41d340618056 0x31c25480b10046)) (q (w 0xc040a58839034a 0x131c03082790076 0x110415a82370d3e 0x5f41c2805d0316) (w 0x102011c02b002e 0x17cc39e86870a4a 0x62c22080230e92 0x5f40c3802b00ba))) (q (q (w 0x61c01583b9002e 0xac0c3817f002e 0x153c04e4023802e 0x69421583c51126) (w 0x2d415a823704f6 0x131c0048817007a 0x61c0be81ff070a 0x8c27880170056)) (q (w 0xdc406a86ca8013 0xde410e80ab076e 0xc40a6865300d6 0x5a439c844f0412) (w 0x1a7c1ee85f30e7a 0x10ec13d8439030e 0x5f4015818b0882 0x16d4215829c8063)))) (q (q (q (w 0x9ec018870f0076 0x68a018c18b056a 0x2ac32383c70776 0x40439c825d0006) (w 0xe140c582b50d3e 0x8d41aa81410e82 0x1cf41ff815f030e 0xe0be868701ba)) (q (w 0xee1ee84330e71 0xffc1aa81170006 0x1a1c11a80dd02be 0x110409a80310e7a) (w 0x7fc0c380090316 0x5c21c802b02fa 0x61c1dc802309ce 0xac0bf80170056))) (q (q (w 0x5c1008017030e 0xe01581ff030e 0x19e2004c07702f9 0xbba00bc6730032) (w 0x1e540b982cd037e 0x1dd2011c2db0ef2 0x6040118019025e 0x4dc058826d0492)) (q (w 0x153416d80950262 0x138c316818b046e 0x2400b802b098e 0x168c12e402382fa) (w 0x3741ff87c906aa 0x1de434a82350962 0xc63e8817d030e 0x8c01880190321)))))) (q (q (q (q (q (w 0x240c4402382fa 0x1194063883d050a 0x5412d81fd07e2 0x153434f82c511ca) (w 0x210411b86230f5e 0x139c26384e30c5a 0x168c06140318056 0xffc3e48355004e)) (q (w 0x19cc11a84b101ba 0x1f440be81870cc2 0x2a407140278012 0x5f40158027071e) (w 0x153401180310fa2 0xac26384e30c5a 0xac00381488047 0xb6c21d8745030e))) (q (q (w 0xac0c580230882 0x240c3803a800f 0xac0c580230882 0x17403f800709ce) (w 0x654001802b03fe 0x54c01540038056 0x5f426f8002800f 0x2602e81908007)) (q (w 0x199c33481610ce9 0x66407a40238006 0xc105872c804f 0xac34f84c70c3e) (w 0x23a018c0030bae 0x235c12086810422 0xee0158003098e 0xec3c7802701a1)))) (q (q (q (w 0x37442081b30036 0x218431680c501ae 0x1a7c26384e301de 0x44c01581ff0006) (w 0x1a2200dc00902d2 0x14ca013c6870746 0x106420b800d06e6 0xac0ff84e110aa)) (q (w 0x6a01dc3ff046a 0xed432f401b89be 0xac26387010d2a 0x23c327403d8006) (w 0x138c316869f0332 0x9c0158003098e 0x149432d81bd030a 0xfd4009803d0d6e))) (q (q (w 0x3cc02a805f008a 0x163407088d102d2 0x3fc086803104da 0x6cc019869f070a) (w 0x18843de85bf0bae 0x131c271862d0a9a 0x2dc05e802b0006 0x137c004801b0152)) (q (w 0x1d7404b802a8067 0xce01581ff0066 0x7dc09185050075 0x134009814107ae) (w 0xcc11a83ff020a 0x2f40d988d101c2 0x240b4801b016e 0x61419f80ee8027))))) (q (q (q (q (w 0x199c185819905a6 0x16fc34f80070572 0x131c271862d0a9a 0x1a0200dc02b0006) (w 0x199a019c6610342 0x1c15c801b0442 0x3fc31688410066 0x131c27186210f7a)) (q (w 0x2400984df0056 0xac0ff807f070a 0x425e8578800f 0x175c0b686f90136) (w 0x6840d98031019a 0x8c02480a904f2 0x136c3e480ef10d6 0x57c06e80130d3e))) (q (q (w 0x24003823505fa 0x18b42a688410b7e 0x18843de80ff0ffe 0xe1400184c709c6) (w 0x7fc03f84df0056 0xca401540078056 0x1e0038709000e 0x1c00180fd0055)) (q (w 0x1bdc0e1868c800f 0xc01581290ede 0x18b4420814e8013 0x131c27186210ffe) (w 0x4e242802b0006 0x1e0c3a881f10ce9 0x6402e80088037 0x18b4420800704a6)))) (q (q (q (w 0xc26381ff09c6 0xe41af40238056 0xc02e87830ef2 0xc6003815d01ba) (w 0x5c0458837026d 0xaac081805d0e9e 0x57406e854d06be 0x210401885270032)) (q (w 0xc26384e30c5a 0x6404180070056 0x18b442080070062 0x8c01584c709c6) (w 0xd7c1628026802f 0x17400480a10036 0x18b44208623000e 0xac00184c709c6))) (q (q (w 0x4fa004c01709e2 0x22400680f9065a 0x8c42cb8409080e 0xf9c39782ab057a) (w 0x1a7c263819f06be 0xac02786210f7a 0x210400182c30a9a 0x57406e84e70c5a)) (q (w 0xcb409c400d800e 0xffc04988730e9e 0xaf4118859707be 0x67c1af872f0556) (w 0x188c3d7869f098e 0xac02786210f7a 0x210400182c30a9a 0x1c0ae80dd0c5a)))))))) (q (q (q (q (q (q (q (w 0x1dbc050801a8047 0x188c003805d0046 0x5c00484f10932 0x2601584c709c6) (w 0x57411883ff019d 0x314155801b800e 0x1417b835f01ea 0x13c004878f0f0a)) (q (w 0x15344208385002e 0x131c0ff84e30c5a 0x1a42004c02b0006 0x18b4420835f0026) (w 0xac00184c709c6 0x6402e8774802f 0xc600380130f2a 0x1cfc3c18019005d))) (q (q (w 0x2401580070062 0xda40fc87508033 0xfb4063811d01f2 0x1ea406587bb07e2) (w 0x1a3c3be877f058a 0x188c3d7869f002e 0x2411b86210f7a 0x153402788410586)) (q (w 0xc26384e30c5a 0x8a004c0190056 0x131c2718013001a 0x64004838d0056) (w 0xe9407540098056 0xb6c1c28005009e 0x1d2c3c7854d000e 0x16001802b03fe)))) (q (q (q (w 0xaac002801b01e9 0x1e1417b835f018a 0x138c31688410012 0xac00184c703fe) (w 0xb6c0da802e800b 0x14378802b000e 0x1bdc05086668013 0x1c379805d03e2)) (q (w 0xac26384e30c46 0x240bb86fd001b 0xac0ff87030d02 0x4e00286f90df6) (w 0x1bf41ff802d06c5 0x2402e800d0dee 0x131c27186210f7a 0x1be401581ff0e06))) (q (q (w 0x4c0ae80dd000a 0xc2418a4005800e 0x137c26d80048013 0x19b405083e8800b) (w 0x2c3a484e70866 0x51c003889710ea 0xc002844d0e72 0x14226816b0056)) (q (w 0x6ca001c02b0006 0xc0be400580be 0x1e1ef80248007 0x18840e780c50465) (w 0x1e2005c485056a 0x80c39f400d890a 0xbf423b4013828e 0x6cc03481b0802f))))) (q (q (q (q (w 0x6a406d824e8033 0x6e001804b010a 0x30404281ab01b5 0x6c0d9801900d2) (w 0x160200dc00300de 0xad422184e3000e 0x67c2888024800f 0x4a011c2b50886)) (q (w 0x10fc00640138436 0x960d48084801b 0xae001818f025d 0x1d5c26983f701a5) (w 0x362016c3b1119a 0x247c26980d30726 0x218427581b2805f 0xc600180bf02ca))) (q (q (w 0xce001878b04a9 0xe615a819f00cd 0x138c1b280070e99 0x11c1d888770886) (w 0x7c38481450546 0xe241d340078006 0x214c09e85d90882 0xf2c0a885910c62)) (q (w 0xd2432a848f077a 0x8240f281970212 0x139c16e81cb010a 0x641d888770096) (w 0x63c0e3802b00de 0xad421487530d3e 0x19bc00f8709028a 0xc017874f000e)))) (q (q (q (w 0x98430581c08077 0xf622182b50986 0x31432a811b0615 0x8d41c8887d004e) (w 0x149439c839d01a6 0xf7c17e803d0762 0x67c221850f054a 0xad4003866f0076)) (q (w 0x1d3c3a9869f028a 0xc00f8709005e 0x1c13b8750800f 0x1d5c3a782a70eb2) (w 0xc12a4007805e 0xee0018192804f 0x2ea01ec00301b5 0xc05340418006))) (q (q (w 0x11e00181f2808b 0x202024c0030a01 0xc05f404d8006 0x1560018556809f) (w 0x63a02ec0030511 0xc00f405f8006 0x186001806e803f 0x4ea033c00303d1)) (q (w 0x12c01240038006 0x1840198019007a 0xc8c3c9401980be 0xec4016802b004b) (w 0x4840c8402b800e 0x138a016c3b1005e 0x8e26284430046 0x134c0b883790339)))))) (q (q (q (q (q (w 0x9b443c40338a4a 0x6ec29b85bb05be 0xcc32e821100b6 0x1d1c34984450296) (w 0x105402180230cee 0x10a415a81910a4a 0x34c269802d033e 0xec4017800707ee)) (q (w 0x14440e4402d8056 0x138c0218683058a 0xb342628443082a 0x134c01687170e1a) (w 0x10a4017801f01a6 0x67c00383f70762 0x134c3c9402d8056 0x1d9c11387150046))) (q (q (w 0xbc015802d0eea 0xae00383f70762 0x134c26b80970f35 0xac00383f701a6) (w 0x71c02f80488057 0xce0178190805b 0x13c07680df0009 0x5e00b8234800b)) (q (w 0x7c1948023012d 0x10e0a681b6807b 0x1d402e80f70131 0x194002807d0076) (w 0x76c145404b809e 0x190411e85bf0f5e 0x1ea4414826d0c8e 0xe4440883df0256)))) (q (q (q (w 0x81c1aa8091010e 0x41c076805101ee 0x11406b81af0006 0x19741bc804b001e) (w 0x132409682d70086 0xad427385090e8e 0x5a400f84d30e2e 0x1ec0134003809e)) (q (w 0x7ec0e8803b082e 0x5e4134814100da 0x1041aa80ed000a 0x1a4c11a80dd07fe) (w 0x13c40b4804f0006 0xe284801f09a6 0x18cc34987ff002d 0x2054411814b097a))) (q (q (w 0x19dc1e4827f1002 0x1e424184910006 0x67c264842909ce 0x1d1c222801f0e2e) (w 0xf405284d3007a 0x743ee400389a6 0x164c14c853b0666 0x8f401f80e903f2)) (q (w 0x97c0ed8287097e 0x1ebc3de842d1032 0x16fc420858d0ba6 0x18842288491091e) (w 0xad40b7862d0c46 0x11d408584e309ce 0x7fc221872f072e 0x160cf84c909c2))))) (q (q (q (q (w 0x3e01a82a70e55 0xc34f801f000a 0x1c015802d0066 0x5e03980488007) (w 0xc003802500be 0x140118796803b 0x1600f871503fe 0x1e4c26980a30ecd)) (q (w 0xac001801d000a 0xc82001c0070d3e 0x34c003800309b6 0x1c2002c007072e) (w 0xc003800f09a6 0x6a002c0050066 0x92007c05f03ba 0xc002877f09a2))) (q (q (w 0x65437f4003800e 0x1e001800589a6 0x1c07882a70dfd 0xbc00186f70dfa) (w 0x60c1a380e48007 0x183c235849f09da 0x121401b800d0b6a 0x112c10982b50072)) (q (w 0x3140888654800f 0x210430a88eb11b2 0x138c44c86470c8a 0x17cc43d87390016) (w 0xc01984990ea2 0x6e2698759056a 0xec40198063001e 0xe8c0058706803b)))) (q (q (q (w 0x17cc2718033044e 0x131400184990762 0x3c00e8321003a 0x11c0d9400b8762) (w 0x10c417e839101c2 0x227c28683df096e 0x763ff87bd090a 0x197402a807d0221)) (q (w 0x10e400e860f11b2 0x134c00c80610e8e 0x1e04001848500be 0x1c5c15a800f09a6) (w 0xec4113800b09a6 0xad4131400b8066 0x9b40278026801f 0x1ef40cd822d0cea))) (q (q (w 0x188c31085bf0f5e 0x6c00784e30c5a 0x130c273805f0006 0x12642f9801f043e) (w 0x1972007c00b0006 0x66c46c86770062 0x2e400e86330c1e 0x1e043a382b5090a)) (q (w 0x134c03087590e2e 0x3c273805f003e 0x13c4033800b0006 0x2e00184990016) (w 0x3e3a8887b02dd 0x138c31483a30025 0x138424c800f098a 0x87c00580030892))))))) (q (q (q (q (q (w 0x3e01983b1044e 0x1e02009c04d0e8d 0x1c009401989a6 0x2c01980030d3e) (w 0x6c26987168037 0xcc1d882270032 0x1cfa007c4db001e 0x840d3401b89b6)) (q (w 0x6c02b800100b2 0x58c1d7861b047e 0x3242e1817b094e 0x163c172827104fa) (w 0x16342e286150afa 0x119424683df0b7e 0x1884315862903ce 0x5429985810c5a))) (q (q (w 0x138422488e30986 0xe1428484990d3e 0xad416d84f10066 0x139c005800d0426) (w 0x1cfa000c003001e 0xc00784e7001a 0x13443a340158016 0x6200ac001002a)) (q (w 0x3c273800b001a 0x1f1200cc0010006 0x10640b18359076e 0x22ec1ef83ed0836) (w 0x6e15a84e71126 0x5a402985c704cd 0x23409982ac803b 0x1ef42ac88bb0036)))) (q (q (q (w 0xc2c0a685b50b76 0x7432e805b06d6 0x112c26482b502d2 0x126428482db0a66) (w 0x84c201867709e2 0x10640bc80108037 0xffc02782350012 0x19dc00d869302b6)) (q (w 0x5400c84d10a66 0x3400083cf0806 0x126434f82db0426 0x13c4019800b0a12) (w 0x6001800f09ce 0x1c1a004c01f0e11 0x22005c001003e 0x2600583a30002))) (q (q (w 0x4004801f0e2d 0x9ac39c400189a6 0x2601980130002 0x34c07380010621) (w 0x5c005c0090002 0x1c126400f80be 0x1a7c2e683f700c6 0x3c005823b09a2)) (q (w 0xc01980010012 0xf3c0068126800f 0x2c11d839509c2 0x139c0008009001e) (w 0x1d62000c003000e 0x51c3a34003828a 0xe8c00140078002 0x1da2004c001000e))))) (q (q (w 0x4004879b09ae 0x241ca80068013 0x134c001c0010006 0x4173875c800f) (w 0x1c00184e1006a 0x14000c003099e 0x1bcc01486f48007 0x137c000c0010006)) (w 0x426a827301a6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h64 h76 h92 h100 h106 h114 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2610752 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1169 85),Z2416,Z3816⟩,⟨(R Z326 u5 5),Z1517,Z2803,Z3965⟩,⟨Z645,Z1775,(R (R Z3206 u122 122) u125 125),Z4063⟩,⟨Z883,(R u44 Z2130 44),Z3505,Z4151⟩⟩,⟨⟨(R u1 Z39 1),Z1217,(R u114 Z2580 114),Z3858⟩,⟨Z429,Z1544,Z2882,Z3992⟩,⟨Z702,(R u101 Z1894 101),Z3302,(R Z4081 u106 106)⟩,⟨Z946,(R u44 Z2235 44),Z3570,Z946⟩⟩,⟨⟨(R u1 Z104 1),Z1288,Z2655,Z3882⟩,⟨(R u76 Z499 76),Z1570,(R (R u57 Z2929 57) u59 59),Z4021⟩,⟨Z772,(R u101 Z1937 101),Z3325,(R Z4108 u100 100)⟩,⟨(R Z1036 u92 92),Z2343,Z3620,(R Z1036 u92 92)⟩⟩,⟨⟨Z173,(R Z1367 u59 59),(R Z2698 u100 100),Z3940⟩,⟨(R u76 Z547 76),(R (R Z1628 u28 28) u64 64),Z3052,Z4044⟩,⟨Z811,Z2023,Z3424,Z4126⟩,⟨(R u21 Z1085 21),Z2385,Z3746,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1182,Z2426,Z3821⟩,⟨Z353,Z1529,Z2813,(R Z3970 u106 106)⟩,⟨Z651,Z1808,Z3211,(R Z4068 u106 106)⟩,⟨(R Z908 u50 50),(R u44 Z2177 44),Z3512,Z4156⟩⟩,⟨⟨(R u65 Z64 65),Z1223,Z2594,Z3862⟩,⟨Z459,Z1550,Z2900,(R Z3996 u106 106)⟩,⟨Z721,(R u101 Z1901 101),Z3306,Z4086⟩,⟨Z968,(R u44 (R Z2247 u12 12) 44),Z3577,Z968⟩⟩,⟨⟨(R u65 Z118 65),(R Z1312 u28 28),Z2665,Z3896⟩,⟨Z528,Z1580,(R u57 Z2952 57),Z4027⟩,⟨Z779,(R u37 Z1961 37),Z3331,(R Z4112 u100 100)⟩,⟨(R Z1040 u92 92),Z2348,Z3663,(R Z1040 u92 92)⟩⟩,⟨⟨(R u76 Z181 76),(R u85 Z1487 85),(R u37 (R u21 Z2720 21) 37),Z3946⟩,⟨Z564,(R Z1655 u92 92),(R u57 Z3111 57),Z4048⟩,⟨(R u76 Z816 76),Z2029,Z3441,Z4130⟩,⟨(R u85 Z1111 85),Z2392,Z3759,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1199,(R Z2459 u64 64),Z3827⟩,⟨Z380,Z1536,Z2824,Z3977⟩,⟨(R Z670 u69 69),(R u44 Z1823 44),(R (R Z3236 u59 59) u64 64),Z4073⟩,⟨(R u114 Z927 114),(R (R Z2218 u105 105) u108 108),Z3519,Z4161⟩⟩,⟨⟨(R u65 Z71 65),Z1227,(R Z2615 u59 59),Z3868⟩,⟨Z478,Z1558,(R u57 Z2915 57),Z4004⟩,⟨Z731,(R u37 Z1908 37),Z3310,Z4097⟩,⟨Z988,(R u101 Z2304 101),Z3596,Z988⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2673 u50 50),Z3905⟩,⟨(R Z534 u12 12),Z1587,(R u123 (R u121 Z3027 121) 123),Z4035⟩,⟨Z791,(R u101 Z1986 101),Z3351,(R Z4117 u106 106)⟩,⟨(R u85 Z1060 85),Z2359,Z3670,(R u85 Z1060 85)⟩⟩,⟨⟨Z262,Z1504,Z2767,Z3951⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u37 (R u1 Z1672 1) 37),Z3158,(R Z4053 u100 100)⟩,⟨(R u76 Z821 76),Z2046,Z3458,Z4135⟩,⟨(R u21 Z1133 21),Z2402,Z3784,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1213,(R Z2484 u108 108),Z3832⟩,⟨Z405,Z1540,Z2859,Z3982⟩,⟨Z684,(R u101 Z1889 101),Z3296,Z4077⟩,⟨Z941,(R u44 Z2228 44),Z3563,Z4165⟩⟩,⟨⟨(R u1 Z100 1),(R u57 Z1242 57),Z2647,Z3876⟩,⟨(R u76 Z488 76),Z1563,(R u57 Z2924 57),Z4012⟩,⟨Z749,(R u101 Z1933 101),Z3319,(R (R Z4103 u100 100) u106 106)⟩,⟨(R Z1013 u28 28),Z2332,Z3616,(R Z1013 u28 28)⟩⟩,⟨⟨Z157,(R (R Z1363 u28 28) u59 59),(R u114 Z2684 114),Z3909⟩,⟨(R u76 Z543 76),Z1604,(R u123 (R u121 Z3038 121) 123),(R Z4039 u106 106)⟩,⟨Z806,Z2011,Z3395,(R Z4121 u106 106)⟩,⟨(R u21 Z1077 21),Z2371,Z3726,(R u21 Z1077 21)⟩⟩,⟨⟨Z291,Z1512,(R u114 Z2790 114),Z3959⟩,⟨Z619,(R u101 (R u65 Z1698 65) 101),(R Z3181 u64 64),Z4058⟩,⟨(R u21 (R u1 Z842 1) 21),Z2057,Z3489,Z4139⟩,⟨(R u85 Z1156 85),Z2412,Z3792,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1170 85),Z2417,Z3817⟩,⟨Z333,Z1518,Z2806,Z3966⟩,⟨Z647,Z1782,(R (R Z3207 u122 122) u125 125),Z4064⟩,⟨Z894,Z2142,Z3508,Z4152⟩⟩,⟨⟨(R u1 Z43 1),Z1218,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3859⟩,⟨(R u65 Z434 65),Z1545,(R Z2883 u64 64),(R Z3993 u100 100)⟩,⟨Z703,(R u101 Z1895 101),Z3303,(R Z4082 u106 106)⟩,⟨Z954,(R u44 Z2237 44),Z3572,Z954⟩⟩,⟨⟨(R u65 Z115 65),(R Z1309 u28 28),Z2656,Z3883⟩,⟨(R Z510 u106 106),Z1571,(R u57 Z2947 57),(R Z4022 u100 100)⟩,⟨Z773,(R u101 Z1939 101),Z3326,(R Z4109 u100 100)⟩,⟨(R Z1037 u92 92),Z2344,Z3651,(R Z1037 u92 92)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1388 u89 89) u92 92),(R u37 (R u21 Z2710 21) 37),Z3942⟩,⟨(R u76 Z548 76),(R (R Z1629 u28 28) u64 64),(R (R (R Z3074 u28 28) u59 59) u64 64),Z4045⟩,⟨Z813,Z2025,Z3425,Z4127⟩,⟨(R u85 Z1106 85),Z2388,Z3752,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1187,Z2434,Z3823⟩,⟨Z376,Z1530,Z2814,Z3971⟩,⟨Z656,Z1809,(R (R Z3232 u59 59) u64 64),Z4069⟩,⟨Z920,(R u44 Z2179 44),Z3514,Z4157⟩⟩,⟨⟨(R u65 Z65 65),Z1224,Z2601,Z3863⟩,⟨Z465,Z1553,Z2906,Z3997⟩,⟨Z723,(R u101 (R Z1904 u69 69) 101),Z3307,Z4090⟩,⟨Z969,Z2276,Z3579,Z969⟩⟩,⟨⟨(R u65 Z126 65),(R Z1314 u28 28),Z2666,Z3899⟩,⟨Z529,Z1582,(R u57 Z2953 57),Z4030⟩,⟨Z780,(R u37 Z1972 37),Z3337,(R Z4113 u100 100)⟩,⟨(R Z1041 u92 92),Z2349,Z3665,(R Z1041 u92 92)⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z1496 u89 89) u125 125),(R u101 (R u85 Z2736 85) 101),Z3948⟩,⟨(R u76 Z593 76),Z1656,(R u57 Z3112 57),Z4049⟩,⟨Z818,Z2030,Z3445,Z4131⟩,⟨Z1129,Z2394,Z3762,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1200,Z2469,Z3828⟩,⟨Z400,Z1537,Z2829,Z3978⟩,⟨Z671,(R u44 Z1835 44),(R Z3237 u59 59),Z4074⟩,⟨(R u114 Z929 114),(R u44 Z2224 44),Z3521,Z4162⟩⟩,⟨⟨Z88,Z1230,(R Z2616 u59 59),Z3873⟩,⟨Z479,Z1559,(R u57 Z2916 57),Z4008⟩,⟨Z742,(R u37 Z1910 37),Z3312,Z4098⟩,⟨Z989,(R u101 Z2317 101),Z3613,Z989⟩⟩,⟨⟨Z139,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u114 Z2674 114),(R Z3906 u100 100)⟩,⟨(R u76 Z539 76),Z1599,(R u123 (R u121 Z3028 121) 123),Z4036⟩,⟨Z792,(R u101 Z1988 101),Z3372,(R Z4118 u106 106)⟩,⟨(R u85 Z1062 85),Z2365,Z3708,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z272 u5 5),Z1506,Z2768,Z3952⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R u37 (R u1 Z1677 1) 37),Z3178,(R Z4054 u106 106)⟩,⟨(R u76 Z822 76),Z2051,Z3460,Z4136⟩,⟨(R u21 Z1142 21),Z2404,Z3786,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨Z35,Z1214,(R Z2486 u108 108),Z3833⟩,⟨Z406,Z1541,Z2863,Z3984⟩,⟨Z694,(R u101 Z1890 101),Z3297,Z4078⟩,⟨Z943,(R u44 Z2229 44),Z3564,Z4166⟩⟩,⟨⟨(R u1 Z101 1),(R u57 Z1245 57),Z2652,Z3879⟩,⟨Z491,Z1565,(R u57 Z2925 57),Z4014⟩,⟨Z757,(R u101 Z1934 101),Z3321,(R Z4104 u100 100)⟩,⟨(R Z1014 u28 28),Z2335,Z3617,(R Z1014 u28 28)⟩⟩,⟨⟨Z160,(R (R Z1364 u28 28) u59 59),(R u114 Z2686 114),Z3914⟩,⟨(R u76 Z544 76),Z1606,(R u123 (R u121 Z3039 121) 123),Z4040⟩,⟨Z807,Z2017,Z3397,(R Z4122 u106 106)⟩,⟨(R u21 Z1080 21),Z2375,Z3727,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1513,Z2793,Z3960⟩,⟨Z621,(R (R Z1760 u100 100) u106 106),(R Z3182 u64 64),Z4059⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2060 u100 100),Z3491,Z4140⟩,⟨(R u85 Z1157 85),Z2413,Z3793,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1171 85),Z2418,Z3818⟩,⟨Z334,Z1519,Z2811,Z3968⟩,⟨Z648,Z1785,(R (R Z3209 u122 122) u125 125),Z4066⟩,⟨Z897,Z2170,Z3509,Z4153⟩⟩,⟨⟨(R u1 Z45 1),Z1219,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3860⟩,⟨(R u65 Z437 65),Z1546,(R Z2884 u64 64),(R Z3994 u100 100)⟩,⟨Z707,(R u101 Z1896 101),Z3304,Z4083⟩,⟨Z956,(R u44 Z2240 44),Z3574,Z956⟩⟩,⟨⟨(R u65 Z116 65),(R Z1310 u28 28),Z2657,Z3884⟩,⟨Z512,Z1572,(R u57 Z2949 57),(R Z4023 u106 106)⟩,⟨Z775,Z1958,Z3327,(R Z4110 u100 100)⟩,⟨Z1038,Z2345,Z3658,Z1038⟩⟩,⟨⟨(R u76 Z178 76),Z1470,(R u37 (R u21 Z2716 21) 37),Z3944⟩,⟨Z551,(R (R Z1631 u28 28) u64 64),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4046⟩,⟨(R u76 Z814 76),Z2026,Z3427,Z4128⟩,⟨(R u85 Z1107 85),Z2389,Z3756,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1189,Z2435,Z3825⟩,⟨Z378,Z1532,Z2815,Z3972⟩,⟨(R Z668 u69 69),(R Z1814 u100 100),(R (R Z3233 u59 59) u64 64),Z4070⟩,⟨Z923,Z2188,Z3515,Z4158⟩⟩,⟨⟨(R u65 Z69 65),Z1225,Z2606,Z3864⟩,⟨Z469,Z1554,Z2907,Z3998⟩,⟨Z724,Z1905,Z3308,Z4095⟩,⟨Z985,(R u37 Z2278 37),Z3589,Z985⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1335 u89 89) u92 92),Z2667,Z3901⟩,⟨Z530,Z1584,(R u57 Z2956 57),Z4031⟩,⟨Z785,(R u37 Z1974 37),Z3339,(R Z4114 u106 106)⟩,⟨(R u21 Z1044 21),Z2353,Z3666,(R u21 Z1044 21)⟩⟩,⟨⟨(R Z190 u100 100),Z1500,(R u101 (R u85 Z2742 85) 101),(R Z3949 u100 100)⟩,⟨(R (R u76 Z613 76) u108 108),(R Z1657 u92 92),(R u57 Z3117 57),Z4050⟩,⟨Z819,Z2031,Z3449,Z4132⟩,⟨(R u21 Z1130 21),Z2398,Z3763,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1201,(R Z2482 u108 108),Z3829⟩,⟨Z403,Z1538,Z2839,Z3979⟩,⟨Z678,Z1841,(R Z3261 u125 125),Z4075⟩,⟨Z930,(R u44 Z2225 44),Z3524,Z4163⟩⟩,⟨⟨(R u1 Z90 1),Z1231,(R Z2618 u59 59),Z3874⟩,⟨(R Z481 u12 12),Z1560,(R u57 Z2918 57),Z4010⟩,⟨Z747,(R u37 Z1911 37),Z3317,Z4100⟩,⟨Z990,(R (R Z2325 u105 105) u125 125),Z3614,Z990⟩⟩,⟨⟨Z141,(R (R Z1339 u89 89) u122 122),(R u114 Z2677 114),(R Z3907 u106 106)⟩,⟨(R u76 Z541 76),Z1601,(R u123 (R u121 Z3029 121) 123),Z4037⟩,⟨Z793,(R u101 Z1997 101),Z3384,(R Z4119 u106 106)⟩,⟨(R u85 Z1066 85),Z2369,Z3716,(R u85 Z1066 85)⟩⟩,⟨⟨Z284,Z1507,(R Z2776 u50 50),Z3954⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u37 (R u1 Z1678 1) 37),(R Z3179 u64 64),Z4055⟩,⟨Z823,Z2052,Z3467,Z4137⟩,⟨(R u21 Z1143 21),Z2409,Z3787,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1215,(R Z2487 u108 108),Z3835⟩,⟨(R u1 Z408 1),Z1542,(R Z2880 u64 64),Z3986⟩,⟨Z695,(R u101 Z1891 101),Z3298,(R Z4079 u100 100)⟩,⟨Z944,(R u44 Z2231 44),Z3566,Z4167⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1248 57),Z2653,Z3880⟩,⟨(R u76 Z496 76),Z1566,(R u57 Z2927 57),Z4016⟩,⟨Z763,(R u101 Z1935 101),Z3322,(R Z4105 u100 100)⟩,⟨(R Z1015 u28 28),Z2339,Z3618,(R Z1015 u28 28)⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z1365 u28 28) u59 59),(R u114 Z2688 114),Z3915⟩,⟨(R u76 Z545 76),Z1609,(R u123 (R u121 Z3040 121) 123),Z4041⟩,⟨(R u76 Z809 76),Z2019,Z3410,(R Z4123 u106 106)⟩,⟨(R u21 Z1081 21),(R Z2380 u106 106),Z3729,(R u21 Z1081 21)⟩⟩,⟨⟨Z309,Z1515,(R u114 Z2796 114),Z3962⟩,⟨Z622,Z1765,(R Z3184 u64 64),Z4061⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2067 57),Z3495,Z4148⟩,⟨(R u85 Z1166 85),Z2414,Z3797,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1180,Z2421,Z3820⟩,⟨Z336,Z1527,Z2812,(R Z3969 u100 100)⟩,⟨Z650,Z1791,(R Z3210 u122 122),(R Z4067 u100 100)⟩,⟨(R Z906 u50 50),(R u44 Z2175 44),Z3510,Z4155⟩⟩,⟨⟨(R u65 Z63 65),Z1222,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3861⟩,⟨(R (R Z455 u89 89) u105 105),Z1548,(R Z2885 u64 64),(R Z3995 u106 106)⟩,⟨Z719,(R u101 Z1898 101),Z3305,Z4084⟩,⟨Z957,(R u44 (R Z2245 u12 12) 44),Z3575,Z957⟩⟩,⟨⟨(R u65 Z117 65),(R Z1311 u28 28),Z2664,Z3886⟩,⟨Z524,Z1573,(R u57 Z2950 57),Z4024⟩,⟨Z777,(R u37 Z1960 37),Z3328,(R Z4111 u100 100)⟩,⟨(R Z1039 u92 92),Z2346,Z3661,(R Z1039 u92 92)⟩⟩,⟨⟨Z179,(R u85 Z1481 85),(R u37 (R u21 Z2719 21) 37),Z3945⟩,⟨Z556,(R (R Z1632 u28 28) u64 64),(R u57 Z3106 57),Z4047⟩,⟨(R u76 Z815 76),Z2028,Z3428,Z4129⟩,⟨(R u85 Z1109 85),Z2390,Z3758,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1197,(R u44 Z2448 44),Z3826⟩,⟨Z379,Z1533,Z2823,Z3974⟩,⟨(R Z669 u69 69),(R u44 Z1820 44),(R (R Z3234 u59 59) u64 64),Z4072⟩,⟨(R u114 Z924 114),(R Z2196 u59 59),Z3517,Z4160⟩⟩,⟨⟨(R u65 Z70 65),Z1226,Z2613,Z3866⟩,⟨Z476,Z1557,Z2911,Z4000⟩,⟨Z728,(R u37 Z1907 37),Z3309,Z4096⟩,⟨Z986,(R u37 Z2287 37),Z3591,Z986⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2668 u50 50),Z3902⟩,⟨Z531,Z1585,(R u123 (R u121 Z3026 121) 123),Z4034⟩,⟨Z787,(R u101 Z1985 101),Z3341,(R Z4115 u106 106)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2358,Z3668,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z261,Z1501,Z2753,(R Z3950 u106 106)⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R Z1658 u92 92),(R u57 Z3118 57),Z4052⟩,⟨(R u76 Z820 76),Z2045,Z3456,Z4134⟩,⟨(R u21 Z1131 21),Z2401,Z3774,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1202,(R Z2483 u108 108),Z3830⟩,⟨Z404,Z1539,Z2858,Z3980⟩,⟨Z683,(R u37 (R Z1888 u5 5) 37),Z3293,Z4076⟩,⟨Z936,(R u44 Z2226 44),Z3525,Z4164⟩⟩,⟨⟨(R u1 Z99 1),(R u57 Z1239 57),(R Z2619 u59 59),Z3875⟩,⟨(R u76 Z486 76),Z1562,(R u57 Z2923 57),Z4011⟩,⟨Z748,(R u37 Z1913 37),Z3318,Z4102⟩,⟨(R Z1011 u28 28),Z2329,Z3615,(R Z1011 u28 28)⟩⟩,⟨⟨Z151,Z1341,Z2680,Z3908⟩,⟨(R u76 Z542 76),Z1602,(R u123 (R u121 Z3037 121) 123),(R Z4038 u100 100)⟩,⟨(R u76 Z804 76),(R u101 Z1999 101),Z3385,(R Z4120 u106 106)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2370,Z3725,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z288,Z1511,(R Z2778 u50 50),Z3958⟩,⟨Z618,(R u101 (R u65 Z1692 65) 101),(R Z3180 u64 64),Z4056⟩,⟨(R u21 (R u1 Z836 1) 21),Z2053,Z3488,Z4138⟩,⟨(R u21 Z1145 21),Z2411,Z3789,(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1216,(R Z2511 u50 50),Z3854⟩,⟨(R u1 Z411 1),Z1543,(R Z2881 u64 64),Z3988⟩,⟨Z697,(R u101 Z1892 101),Z3301,(R Z4080 u100 100)⟩,⟨Z945,(R u44 Z2234 44),Z3569,Z945⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1251 57),Z2654,Z3881⟩,⟨(R u76 Z497 76),Z1569,(R u57 Z2928 57),Z4017⟩,⟨Z771,(R u101 Z1936 101),Z3323,(R Z4107 u100 100)⟩,⟨Z1031,Z2341,Z3619,Z1031⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1366 u28 28) u59 59),Z2691,Z3916⟩,⟨(R u76 Z546 76),(R Z1627 u28 28),(R u123 (R u121 Z3041 121) 123),Z4043⟩,⟨(R u76 Z810 76),Z2022,Z3412,Z4124⟩,⟨(R u21 Z1083 21),Z2382,Z3732,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z323 u5 5),Z1516,(R u114 Z2797 114),Z3964⟩,⟨(R Z643 u5 5),Z1773,(R (R Z3205 u122 122) u125 125),Z4062⟩,⟨(R u85 (R u65 Z868 65) 85),(R u57 Z2074 57),Z3501,Z4150⟩,⟨(R u85 Z1167 85),Z2415,Z3810,(R u85 Z1167 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
