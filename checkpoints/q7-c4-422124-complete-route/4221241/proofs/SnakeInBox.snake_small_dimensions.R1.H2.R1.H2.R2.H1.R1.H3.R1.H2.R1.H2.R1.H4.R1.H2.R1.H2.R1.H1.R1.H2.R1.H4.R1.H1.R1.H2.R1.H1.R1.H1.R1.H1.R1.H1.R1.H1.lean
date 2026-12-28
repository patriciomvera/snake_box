import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2752536 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 11363464596172608782356) (lf 974899) (lf 141838207991812)) (node (lf 14161207443) (lf 69823216672799) (lf 3162371) (lf 14161207443)) (node (lf 120407194837147) (lf 1712209) (lf 3178833) (lf 120407194837147)) (node (lf 101716705222823) (lf 131407143297191) (lf 131951596797976) (lf 101716705222823))) (node (node (lf 1543577607) (lf 93696104703966975552176150) (lf 2023543) (lf 1543577607)) (node (lf 99516339658901) (lf 112713432342661) (lf 3178773) (lf 99516339658901)) (node (lf 2214846489) (lf 2785300) (lf 3440993) (lf 2214846489)) (node (lf 7315365933) (lf 16175145191) (lf 1490998) (lf 7315365933))) (node (node (lf 40134926082057) (lf 31339638497305) (lf 1153056760913527000) (lf 40134926082057)) (node (lf 3691241495) (lf 12101532530700077023240) (lf 3244331) (lf 3691241495)) (node (lf 10773132750418941878276) (lf 1040479) (lf 3285391) (lf 10773132750418941878276)) (node (lf 12819226791) (lf 132507057627309) (lf 12819226791) (lf 12819226791))) (node (node (lf 86321394720901) (lf 9224227824150620029082) (lf 208915397443644) (lf 86321394720901)) (node (lf 10330320810210796666888) (lf 7315497029) (lf 3178813) (lf 10330320810210796666888)) (node (lf 100617059377319) (lf 1884387) (lf 3391869) (lf 100617059377319)) (node (lf 1466419) (lf 1144046262788145326) (lf 1466419) (lf 1466419)))) (node (node (node (lf 1089541) (lf 6936804533563976614036) (lf 1666398940256026674) (lf 1089541)) (node (lf 1677893651) (lf 140200551866527) (lf 3252619) (lf 1677893651)) (node (lf 10478020867438799912972) (lf 7583965261) (lf 3473749) (lf 10478020867438799912972)) (node (lf 8560118009301034123400) (lf 9076843046387410583718) (lf 131951865233436) (lf 8560118009301034123400))) (node (node (lf 4765048839) (lf 105015777091735) (lf 974951) (lf 4765048839)) (node (lf 1237015) (lf 6912811079) (lf 3473689) (lf 1237015)) (node (lf 2214797329) (lf 188024407965766) (lf 3375461) (lf 2214797329)) (node (lf 12684992677) (lf 128108608430249) (lf 139650191573046) (lf 12684992677))) (node (node (lf 110511187370119) (lf 12416639145) (lf 1153056760108089528) (lf 110511187370119)) (node (lf 100615582834835) (lf 8560262142083443769540) (lf 3375413) (lf 100615582834835)) (node (lf 99517413499013) (lf 6376087583) (lf 3408241) (lf 99517413499013)) (node (lf 26941189333009) (lf 62129856897103) (lf 26941189333009) (lf 26941189333009))) (node (node (lf 96217938927759) (lf 4094074925) (lf 14093884496544902398014) (lf 96217938927759)) (node (lf 10330428900450345582600) (lf 14832738445) (lf 3547567) (lf 10330428900450345582600)) (node (lf 127005875314855) (lf 7315431461) (lf 3506557) (lf 127005875314855)) (node (lf 3959873587) (lf 13577312605488510992432) (lf 3959873587) (lf 3959873587)))) (node (node (node (lf 4630683653) (lf 9002857884217955877012) (lf 2007219) (lf 4630683653)) (node (lf 3556974613) (lf 140200551768223) (lf 3416479) (lf 3556974613)) (node (lf 34636831121431) (lf 62127843385361) (lf 3408215) (lf 34636831121431)) (node (lf 1532077) (lf 7047274537) (lf 100066832859176) (lf 1532077))) (node (node (lf 11208417415) (lf 9076653869361651925142) (lf 2023655) (lf 11208417415)) (node (lf 17044108140551) (lf 12027736546106405347334) (lf 3227941) (lf 17044108140551)) (node (lf 88521223381137) (lf 14564270233) (lf 3506533) (lf 88521223381137)) (node (lf 4228259887) (lf 15638012073) (lf 2080894) (lf 4228259887))) (node (node (lf 92919001325701) (lf 12416524441) (lf 1007707) (lf 92919001325701)) (node (lf 100615985488019) (lf 8560262142083443753096) (lf 3506485) (lf 100615985488019)) (node (lf 30239724216359) (lf 122610177917086) (lf 3359091) (lf 30239724216359)) (node (lf 62125695639569) (lf 69826438291503) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 7674566190327676371080) (lf 103916399665309) (lf 141304358887615) (lf 7674566190327676371080)) (node (lf 6789122479188201341064) (lf 7449731143) (lf 3408201) (lf 6789122479188201341064)) (node (lf 819750800968704134) (lf 1603340847951675428) (lf 3408255) (lf 819750800968704134)) (node (lf 12148170899) (lf 141303419363505) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 11074117765) (lf 34638307680295) (lf 2056371) (lf 11074117765)) (node (lf 86321931657363) (lf 5167980613) (lf 3547567) (lf 86321931657363)) (node (lf 8191210140627843104910) (lf 114912724066449) (lf 3539287) (lf 8191210140627843104910)) (node (lf 4094042157) (lf 7584161865) (lf 1474612) (lf 4094042157))) (node (node (lf 1122313) (lf 1515577) (lf 16577781943) (lf 1122313)) (node (lf 3691192343) (lf 126457663250566) (lf 3408169) (lf 3691192343)) (node (lf 3557105701) (lf 1826911) (lf 3424615) (lf 3557105701)) (node (lf 7449600047) (lf 7584194637) (lf 139653412798566) (lf 7449600047))) (node (node (lf 110511187435657) (lf 8254890043) (lf 8255283261) (lf 110511187435657)) (node (lf 1253401) (lf 1794255) (lf 3424567) (lf 1253401)) (node (lf 56627600613383) (lf 193520355377184) (lf 3449251) (lf 56627600613383)) (node (lf 132503030833321) (lf 132507192058063) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 1543675923) (lf 1564735) (lf 9445881518900173848766) (lf 1543675923)) (node (lf 7969822190145161576584) (lf 16040714439) (lf 3195211) (lf 7969822190145161576584)) (node (lf 22542605918217) (lf 108203214782563847118798886) (lf 139647641436176) (lf 22542605918217)) (node (lf 1482805) (lf 8892402629997261095088) (lf 1482805) (lf 1482805))))) (node (node (node (node (lf 1106053) (lf 11363446580124630417428) (lf 1007715) (lf 1106053)) (node (lf 12013756563) (lf 11732696719070832476190) (lf 3187075) (lf 12013756563)) (node (lf 981886983818403986) (lf 5436465225) (lf 3375445) (lf 981886983818403986)) (node (lf 6789194545579406164104) (lf 9076870068535266394310) (lf 139648178307096) (lf 6789194545579406164104))) (node (node (lf 4764803079) (lf 93696104730989123407757334) (lf 8523800679) (lf 4764803079)) (node (lf 99516071190661) (lf 13691822212) (lf 3211543) (lf 99516071190661)) (node (lf 2214846481) (lf 22817570836) (lf 3473761) (lf 2214846481)) (node (lf 11879686309) (lf 132506789404873) (lf 109963377180726) (lf 11879686309))) (node (node (lf 79791760533807327459983364) (lf 101717107974313) (lf 1153056760913526968) (lf 79791760533807327459983364)) (node (lf 3691175943) (lf 12101532530700077006856) (lf 3260715) (lf 3691175943)) (node (lf 99517413531813) (lf 778271) (lf 3309935) (lf 99517413531813)) (node (lf 11745419407) (lf 15906472108) (lf 11745419407) (lf 11745419407))) (node (node (lf 95118293082253) (lf 1548349) (lf 25502253116) (lf 95118293082253)) (node (lf 10330428900450345598996) (lf 14027432133) (lf 3277119) (lf 10330428900450345598996)) (node (lf 96218610196615) (lf 7315677253) (lf 3416479) (lf 96218610196615)) (node (lf 3691421747) (lf 1974385) (lf 3691421747) (lf 3691421747)))) (node (node (node (lf 1409359877) (lf 9002857885867424759972) (lf 2023669) (lf 1409359877)) (node (lf 3556941843) (lf 105015642808479) (lf 3293443) (lf 3556941843)) (node (lf 6936696433977169445004) (lf 5436448785) (lf 3490133) (lf 6936696433977169445004)) (node (lf 8560118009301034107016) (lf 9076870068535266164902) (lf 1294366) (lf 8560118009301034107016))) (node (node (lf 10134560903) (lf 105015642742935) (lf 7986798647) (lf 10134560903)) (node (lf 17044108140563) (lf 4899528711) (lf 3490073) (lf 17044108140563)) (node (lf 88521357631641) (lf 188022797156374) (lf 3391845) (lf 88521357631641)) (node (lf 11611185293) (lf 16175145161) (lf 1638472) (lf 11611185293))) (node (node (lf 110512261111943) (lf 12416639129) (lf 1153055660596461752) (lf 110512261111943)) (node (lf 87421443301511) (lf 8560226109437932765320) (lf 3391797) (lf 87421443301511)) (node (lf 94569275629700) (lf 8523603999) (lf 3441009) (lf 94569275629700)) (node (lf 62125695688745) (lf 62129856897071) (lf 62125695688745) (lf 62125695688745))) (node (node (lf 113810124972175) (lf 4094074909) (lf 14093884496544365527102) (lf 113810124972175)) (node (lf 119307817394327) (lf 5436465223) (lf 3162439) (lf 119307817394327)) (node (lf 127004935774343) (lf 1603340847951921220) (lf 3539325) (lf 127004935774343)) (node (lf 3691405331) (lf 13577312605488242360368) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 10000343173) (lf 9002857885867424645268) (lf 2023651) (lf 10000343173)) (node (lf 3557007381) (lf 1144019321196232862) (lf 3449251) (lf 3557007381)) (node (lf 52231030448159) (lf 7583965201) (lf 3424599) (lf 52231030448159)) (node (lf 1532079) (lf 62129454243913) (lf 1376296) (lf 1532079))) (node (node (lf 13355901063) (lf 9076626847213796245654) (lf 2023607) (lf 13355901063)) (node (lf 30238650343447) (lf 127007486189767) (lf 3326245) (lf 30238650343447)) (node (lf 1351717) (lf 14564262040) (lf 3539301) (lf 1351717)) (node (lf 7449485359) (lf 1941613) (lf 131954818023496) (lf 7449485359))) (node (node (lf 110511187370117) (lf 1531963) (lf 1007675) (lf 110511187370117)) (node (lf 100615985488007) (lf 181425459019852) (lf 3522869) (lf 100615985488007)) (node (lf 56628003282983) (lf 6376005665) (lf 3391859) (lf 56628003282983)) (node (lf 97318524493969) (lf 13503521126143398363182) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 7674638256168252850316) (lf 103915996946589) (lf 9445881521099734106334) (lf 7674638256168252850316)) (node (lf 7969714099905612644488) (lf 14027448519) (lf 3424585) (lf 7969714099905612644488)) (node (lf 1035927981531652230) (lf 1892455) (lf 3441023) (lf 1035927981531652230)) (node (lf 12550856883) (lf 141303419117745) (lf 12550856883) (lf 12550856883)))) (node (node (node (lf 11074183301) (lf 93694038668630720082395158) (lf 1859763) (lf 11074183301)) (node (lf 99516071190675) (lf 598085) (lf 3383707) (lf 99516071190675)) (node (lf 8191210140627843072142) (lf 132505178579089) (lf 3318163) (lf 8191210140627843072142)) (node (lf 7315267629) (lf 7584161833) (lf 109963242962996) (lf 7315267629))) (node (node (lf 22541666164743) (lf 31339772813353) (lf 17248985305) (lf 22541666164743)) (node (lf 2080563219) (lf 1646665) (lf 3457321) (lf 2080563219)) (node (lf 2751766533) (lf 778331) (lf 3457383) (lf 2751766533)) (node (lf 11879702695) (lf 7584194605) (lf 139654083887216) (lf 11879702695))) (node (node (lf 110512261177481) (lf 12819341499) (lf 25502367852) (lf 110512261177481)) (node (lf 18143619768341) (lf 14631420108) (lf 3473719) (lf 18143619768341)) (node (lf 56628540203047) (lf 193520355377184) (lf 3187075) (lf 56628540203047)) (node (lf 132503030833297) (lf 140203773452495) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 10134659219) (lf 69823216705591) (lf 9408965512754617893054) (lf 10134659219)) (node (lf 7969822190145161560200) (lf 13893165199) (lf 3244363) (lf 7969822190145161560200)) (node (lf 89464347826477860678582308) (lf 108203214755541699262988326) (lf 1245208) (lf 89464347826477860678582308)) (node (lf 33538661834773) (lf 9445818464106941382832) (lf 33538661834773) (lf 33538661834773))))) (node (node (node (node (lf 1204357) (lf 11363464596172608667668) (lf 1007667) (lf 1204357)) (node (lf 14161240211) (lf 105015911309471) (lf 3195139) (lf 14161240211)) (node (lf 1286173) (lf 7583965263) (lf 3391829) (lf 1286173)) (node (lf 8560118009301034123428) (lf 9076870068535266394278) (lf 86871887822876) (lf 8560118009301034123428))) (node (node (lf 2617434119) (lf 93696104730988573316399126) (lf 1040503) (lf 2617434119)) (node (lf 99516339626117) (lf 1630279) (lf 3375385) (lf 99516339626117)) (node (lf 2214830105) (lf 22817570836) (lf 3514795) (lf 2214830105)) (node (lf 12685025453) (lf 15638257865) (lf 126456051843126) (lf 12685025453))) (node (node (lf 110510650499207) (lf 12416639157) (lf 1153056760913395896) (lf 110510650499207)) (node (lf 84022336846697872777953286) (lf 119311039013063) (lf 3309867) (lf 84022336846697872777953286)) (node (lf 95119098552453) (lf 6375989279) (lf 3342703) (lf 95119098552453)) (node (lf 16040583343) (lf 1957999) (lf 16040583343) (lf 16040583343))) (node (node (lf 112710479126669) (lf 4094124085) (lf 2089087) (lf 112710479126669)) (node (lf 10330428896601853558792) (lf 15906513101) (lf 3326271) (lf 10330428896601853558792)) (node (lf 127005338443943) (lf 7315677221) (lf 3441021) (lf 127005338443943)) (node (lf 3959857203) (lf 62129856946257) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 2483101701) (lf 9002857885867424759956) (lf 2056437) (lf 2483101701)) (node (lf 1946361877) (lf 140200551833775) (lf 3326211) (lf 1946361877)) (node (lf 8117414157133615939732) (lf 7583965257) (lf 3539285) (lf 8117414157133615939732)) (node (lf 163831125229612) (lf 7584161895) (lf 131951999451166) (lf 163831125229612))) (node (node (lf 11208302727) (lf 7010591510958326464662) (lf 974903) (lf 11208302727)) (node (lf 30238247673875) (lf 6912860231) (lf 3522841) (lf 30238247673875)) (node (lf 88521357631633) (lf 188024407965718) (lf 3424613) (lf 88521357631633)) (node (lf 1433647) (lf 16175145129) (lf 1884262) (lf 1433647))) (node (node (lf 84122371432581) (lf 12416622761) (lf 2056315) (lf 84122371432581)) (node (lf 100615985504407) (lf 8560262138234951729288) (lf 3424565) (lf 100615985504407)) (node (lf 98967590576260) (lf 140202699612319) (lf 3457393) (lf 98967590576260)) (node (lf 26941055115281) (lf 69826572574799) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 927837190414786694) (lf 4094009373) (lf 14093884494345342271550) (lf 927837190414786694)) (node (lf 119307280507017) (lf 7449747535) (lf 3227975) (lf 119307280507017)) (node (lf 127005875364007) (lf 1603340847951921188) (lf 3359103) (lf 127005875364007)) (node (lf 12282405043) (lf 13577312604388730732592) (lf 12282405043) (lf 12282405043)))) (node (node (node (lf 11074084997) (lf 1499191) (lf 2023603) (lf 11074084997)) (node (lf 3556941829) (lf 1613893) (lf 3482023) (lf 3556941829)) (node (lf 52231030431767) (lf 101553901283135817486237712) (lf 3473751) (lf 52231030431767)) (node (lf 12483674284) (lf 62129454243881) (lf 139649252048936) (lf 12483674284))) (node (node (lf 13356032135) (lf 9076653869361651826838) (lf 17114783975) (lf 13356032135)) (node (lf 2080579607) (lf 127007083520135) (lf 3227943) (lf 2080579607)) (node (lf 29140078370853) (lf 14967087323) (lf 3359079) (lf 29140078370853)) (node (lf 4228243495) (lf 925805) (lf 139651399532616) (lf 4228243495))) (node (node (lf 110512261111941) (lf 4228358203) (lf 17114816731) (lf 110512261111941)) (node (lf 711652314142883974) (lf 1695949) (lf 3359031) (lf 711652314142883974)) (node (lf 30239321546759) (lf 23623090256) (lf 3539315) (lf 30239321546759)) (node (lf 132503030849705) (lf 13503584177088541343790) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 7674638256168252850312) (lf 103916332548268) (lf 9445881521099734106302) (lf 7674638256168252850312)) (node (lf 7969822190145161576596) (lf 16040730831) (lf 3457353) (lf 7969822190145161576596)) (node (lf 1384489) (lf 61029808365639) (lf 3506559) (lf 1384489)) (node (lf 12282388627) (lf 9445818464107210014928) (lf 12282388627) (lf 12282388627)))) (node (node (node (lf 13221666949) (lf 93696104730989123407855654) (lf 9224480056518695862450) (lf 13221666949)) (node (lf 99516339626131) (lf 630853) (lf 3178761) (lf 99516339626131)) (node (lf 1318945) (lf 132505178546321) (lf 3375457) (lf 1318945)) (node (lf 4094009381) (lf 7047028777) (lf 131953475846196) (lf 4094009381))) (node (node (lf 22541666164741) (lf 31339772813337) (lf 17248985273) (lf 22541666164741)) (node (lf 3691175955) (lf 12101532530700077023300) (lf 3522857) (lf 3691175955)) (node (lf 3557138469) (lf 6376087583) (lf 3162479) (lf 3557138469)) (node (lf 12819243183) (lf 893005) (lf 12819243183) (lf 12819243183))) (node (node (lf 110512261243017) (lf 16845873339) (lf 208915397443644) (lf 110512261243017)) (node (lf 18143619751945) (lf 5436448837) (lf 3506487) (lf 18143619751945)) (node (lf 56628540137479) (lf 23622975520) (lf 3219847) (lf 56628540137479)) (node (lf 132503030800529) (lf 140203773452463) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 10403094675) (lf 34638307647519) (lf 17249067249) (lf 10403094675)) (node (lf 87421711769747) (lf 16040714383) (lf 3293515) (lf 87421711769747)) (node (lf 89464347826474012186542088) (lf 128108608413863) (lf 109961363914776) (lf 89464347826474012186542088)) (node (lf 33538930286613) (lf 1007735) (lf 33538930286613) (lf 33538930286613))))) (node (node (node (node (lf 9798992004) (lf 103915996881045) (lf 811059) (lf 9798992004)) (node (lf 1220629) (lf 140200551866551) (lf 3227907) (lf 1220629)) (node (lf 33537319477269) (lf 5436448841) (lf 3424597) (lf 33537319477269)) (node (lf 8560118005452542083208) (lf 8781695141208057757862) (lf 1277980) (lf 8560118005452542083208))) (node (node (lf 4764917767) (lf 105015777091751) (lf 8523800631) (lf 4764917767)) (node (lf 702645114753925252) (lf 5302198343) (lf 3408153) (lf 702645114753925252)) (node (lf 2214830097) (lf 22817570836) (lf 3539297) (lf 2214830097)) (node (lf 15906250925) (lf 15638257833) (lf 131953610063926) (lf 15906250925))) (node (node (lf 92919001325703) (lf 101717107875993) (lf 1108019664322756792) (lf 92919001325703)) (node (lf 87421443301523) (lf 119310502125705) (lf 3326251) (lf 87421443301523)) (node (lf 99517145063557) (lf 8523603999) (lf 3375473) (lf 99517145063557)) (node (lf 1450033) (lf 69826572574823) (lf 1450033) (lf 1450033))) (node (node (lf 87420906365063) (lf 4094124061) (lf 14093884496544902529118) (lf 87420906365063)) (node (lf 10330428900450345598984) (lf 13758931085) (lf 3350935) (lf 10330428900450345598984)) (node (lf 100616656707719) (lf 7315726405) (lf 3473789) (lf 100616656707719)) (node (lf 3557187603) (lf 13577312605488510992464) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 4630618117) (lf 9002839869819446395028) (lf 2007267) (lf 4630618117)) (node (lf 1677893637) (lf 140200551833759) (lf 3350935) (lf 1677893637)) (node (lf 1302559) (lf 5436416017) (lf 3359063) (lf 1302559)) (node (lf 1433773) (lf 7047274569) (lf 98967321215016) (lf 1433773))) (node (node (lf 13355786375) (lf 9076653869361651925158) (lf 2089207) (lf 13355786375)) (node (lf 1677910035) (lf 6912794631) (lf 3522845) (lf 1677910035)) (node (lf 88521357598865) (lf 188024407769110) (lf 3457381) (lf 88521357598865)) (node (lf 3288719399) (lf 132506789159081) (lf 1966192) (lf 3288719399))) (node (node (lf 110510650499205) (lf 12416622745) (lf 1040507) (lf 110510650499205)) (node (lf 100615582834823) (lf 8560262142083443769480) (lf 3473717) (lf 100615582834823)) (node (lf 1368103) (lf 140202699514015) (lf 3482023) (lf 1368103)) (node (lf 62125695672361) (lf 69826438291535) (lf 62125695672361) (lf 62125695672361))) (node (node (lf 6493974569610265067656) (lf 11658617006051033448476) (lf 141304358985919) (lf 6493974569610265067656)) (node (lf 119307280490633) (lf 6375989319) (lf 3342663) (lf 119307280490633)) (node (lf 127005875298439) (lf 1603338648525766692) (lf 3383707) (lf 127005875298439)) (node (lf 12550840499) (lf 141303419363537) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 13221568645) (lf 34638441930775) (lf 2056419) (lf 13221568645)) (node (lf 83417800140907063963435012) (lf 5167980613) (lf 3514795) (lf 83417800140907063963435012)) (node (lf 8191075032088930599054) (lf 114912858284177) (lf 3490135) (lf 8191075032088930599054)) (node (lf 1417261) (lf 57731273269289) (lf 100067638165556) (lf 1417261))) (node (node (lf 7305658333200028598407) (lf 9076653868811560468630) (lf 17114783927) (lf 7305658333200028598407)) (node (lf 1677910023) (lf 113263121064070) (lf 3375401) (lf 1677910023)) (node (lf 3020234789) (lf 14967070875) (lf 3408231) (lf 3020234789)) (node (lf 7449468967) (lf 7584194637) (lf 131956831289446) (lf 7449468967))) (node (node (lf 92919001391241) (lf 4094124083) (lf 17114816699) (lf 92919001391241)) (node (lf 819738705199775878) (lf 1794253) (lf 3408183) (lf 819738705199775878)) (node (lf 56628540153895) (lf 23623090208) (lf 3252619) (lf 56628540153895)) (node (lf 132503030849681) (lf 140203907735783) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 7674638256168252833928) (lf 103916332482716) (lf 9445881521099733975230) (lf 7674638256168252833928)) (node (lf 7969822186296669536392) (lf 14966972615) (lf 3162443) (lf 7969822186296669536392)) (node (lf 26940786663461) (lf 108203214782563847118798918) (lf 1179664) (lf 26940786663461)) (node (lf 837769598330101906) (lf 9445818464107210014896) (lf 837769598330101906) (lf 837769598330101906)))) (node (node (node (lf 1105927) (lf 93696104730989123407855638) (lf 2007221) (lf 1105927)) (node (lf 86321931657349) (lf 565253) (lf 3326221) (lf 86321931657349)) (node (lf 2214846493) (lf 2785348) (lf 3408225) (lf 2214846493)) (node (lf 3020201997) (lf 62129453998121) (lf 139650057355316) (lf 3020201997))) (node (node (lf 22541666230281) (lf 31339772715033) (lf 17248755897) (lf 22541666230281)) (node (lf 2080563207) (lf 12101532526851584983048) (lf 3162411) (lf 2080563207)) (node (lf 3557072901) (lf 778319) (lf 3211631) (lf 3557072901)) (node (lf 16040468655) (lf 892973) (lf 16040468655) (lf 16040468655))) (node (node (lf 9887797121270329483268) (lf 16845889723) (lf 25502367804) (lf 9887797121270329483268)) (node (lf 31338296188949) (lf 7315529805) (lf 3522871) (lf 31338296188949)) (node (lf 10846928735012546469894) (lf 843875) (lf 3375485) (lf 10846928735012546469894)) (node (lf 1080961229026328720) (lf 1080995317645164718) (lf 1080961229026328720) (lf 1080961229026328720))) (node (node (lf 14161191059) (lf 69823216672815) (lf 17249059056) (lf 14161191059)) (node (lf 102815008792731) (lf 8781650092566125265038) (lf 3342667) (lf 102815008792731)) (node (lf 89464347826477860678582280) (lf 127008828350631) (lf 126454038577176) (lf 89464347826477860678582280)) (node (lf 11363464596172608782372) (lf 974947) (lf 11363464596172608782372) (lf 11363464596172608782372))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca22dec2a90651 0x8d22dfc2ad067e 0x84a116c22d082a 0x9cc104c2090822) (w 0x8c20a4c0a50292 0x51c104423583da 0x113c23445c1814a 0x171621382810b87)) (q (w 0x14bc24a8509063d 0xa6c1cc8371092b 0xea416545c7876a 0x12402980068b93) (w 0x14ae2b1852a8b97 0x129424d850f0655 0xcaa2e6c34301ce 0x24410045cf8686))) (q (q (w 0x15bc28745d183c6 0x17562b784d48ba7 0x147c2ebc5630ac1 0x176e1ab845b0bb3) (w 0x177620a841b0709 0x12922efc0b901c5 0x87a2f0c32d0ba6 0x15cc26e8469080a)) (q (w 0x144c28b8493092e 0x1796200832c8bc7 0x179e06081e3043d 0x17a604d80a3000d) (w 0x157c2f5c56f0ad9 0x10941a5845f08d2 0x27408545ed889e 0x30419745ef81fa)))) (q (q (q (w 0x2d42e745f1885a 0x17ce12885928b9f 0x140a2fac35f06ed 0x17e628785f78ade) (w 0x112e225840b0891 0x15b42fdc56f0a39 0x126c2a884088bfb 0x13362ac84cc8bff)) (q (w 0x180629d854f0a29 0x168c301c3b10895 0xa3c11845918b22 0x158c2824605886e) (w 0x143a304c51f0c0f 0x18142d045fb8bf6 0x17cc2bd460b8b62 0x183e2ac85068c1b))) (q (q (w 0x161a308c55b09c1 0x312309c0f90256 0x50c0ca40c58946 0x166e198859a8947) (w 0x151a30ac4d50439 0x146c27e45478ade 0x13f60c682d3098a 0x111a30bc4330889)) (q (w 0x9e411846198762 0x63424784c68c37 0x187621b8230898f 0xb8e16682e3059d) (w 0x132a30fc1a30329 0x149426844cb8ac6 0x188619182030a16 0xc8c297854f0a11))))) (q (q (q (q (w 0xd72312c36f0c47 0x10e41c546278c12 0xa1c0ca462982d2 0x18b6292850a8c57) (w 0x14d2317c24d0885 0x13140c645358ade 0x151e2a3856c898b 0x61c14681a303bd)) (q (w 0x1a318c22d0312 0x1592319c0cf0192 0x15642b244cd899a 0x18de227845e8c6b) (w 0x1a31cc3fd08bd 0x3ea31dc09f0132 0x18cc2e5863d813e 0x2642e5463f8192))) (q (q (w 0x172e31f80f901ea 0x15cc31fc5590a25 0x1362321c3290c83 0x87426cc5730ab2) (w 0x155c243464588d2 0x8c2323c0010982 0x19260fa841d08de 0x83a325c5d908bd)) (q (w 0x78c0ff464d8946 0x19460f6820e8c9f 0x1094329c3410651 0x195e14d831e8cab) (w 0x1966287849b0a06 0x196e282856309e1 0x78c10e465d857a 0x19862fe84688cbf)))) (q (q (q (w 0xc7a246c48f0919 0x652247c4910a0a 0x83c10682850352 0x1a331c1ed046a) (w 0x149428b4665813a 0x652334c4dd0ccf 0x4e42e3466b83e6 0x19be04983208cdb)) (q (w 0x16622ecc5d906b9 0x19ce2218671849a 0x19cc33ac41f0b31 0x5c433bc37d0862) (w 0x16aa33cc0350382 0x18241ab467b8536 0x78c216821c8cfb 0x126c26a8279047a))) (q (q (w 0x24419085a10a06 0xca233cc14f0cf2 0x143c2d0867f885a 0xc8428186818936) (w 0x1d42bb46838122 0x14741ab811d0252 0x10b4194850f0936 0xed42d346858b42)) (q (w 0x70c0dd86848d0f 0xb14341867302e2 0x10342208333058e 0xa9419c867908ea) (w 0xe041be80350862 0x24419046738af6 0x159424985070cf3 0xbcc1e082da8d07)))))) (q (q (q (q (q (w 0x88a344c3fb07ee 0x2442cb842d0172 0x124c26a85070642 0x13562af85650936) (w 0x13542cbc3b508b5 0x9340c086890b5e 0x110c0b881950472 0x115422b82790382)) (q (w 0x11cc23c840d089a 0xd40a784310ce6 0x13562bd838106fa 0x124c28386790b31) (w 0xfd2339c5970aca 0x192c1ab43c18782 0x19cc1e085ae8c97 0x11040ca8333058a))) (q (q (w 0x113422a845705b6 0x11e423a82f7081a 0xfd21e0c227048a 0xd5a0d3c3fb034e) (w 0x4842e786738bf6 0xce4147858b0b9f 0x110c206847308ea 0xa9426a816d0782)) (q (w 0x15ec1c0837d0862 0x8f421685e68783 0xfd40d383c289ab 0x6ec0c081708bcf) (w 0x1a2622b81948303 0x1732345c6690441 0x126425645cd816a 0x166411e85a0895b)))) (q (q (q (w 0x8e4221841f0d1b 0x1a3e0b4837d0862 0x18ba348c30106b9 0x183c2b2462f883e) (w 0x125c28583208d27 0x15a234bc4d10d2b 0x1a6622f86958d2a 0x121e24484870001)) (q (w 0x134410183650811 0x142c24d84970aa2 0x78c21386790a06 0x113c341845b0122) (w 0x18521b2c1690b42 0xd942d844898936 0x16c21b2c68f0cee 0x17e432945518782))) (q (q (w 0xa9430ac4250642 0x15462bd80910aa2 0xf0a1fac30107e9 0xb961fb83fb05ca) (w 0x5f21e1c48f09e1 0x37c06e836706d2 0x157c18f835708b6 0x126c25b85030a3a)) (q (w 0xd0430a86530a1e 0x163c2cf844f084a 0xd9e0a782a5083e 0xb1c16283410d09) (w 0x70c22082a50666 0x166412281710376 0x10c42a883670886 0xd42bd83c106ca))))) (q (q (q (q (w 0x1014110436986fa 0x125c2af84dd08b6 0x143c28b83b50936 0xb9419785bb07ef) (w 0x63c0dd842d0172 0x167c12281710b52 0xd40a782a506d2 0xd9c22182390702)) (q (w 0x15ec1e083650aa2 0x39a172c37d0862 0x141c18f4365807e 0x15121b3c5650926) (w 0xa6c2d14369898e 0x5b433582308783 0x15460f6820a8a2f 0x12f212fc25f0839))) (q (q (w 0x126426f44bd8932 0x194e0f8800689bf 0x6522e0c20d0b82 0xe7c160467782ca) (w 0x126426942c1861a 0x1266323818c873f 0x802269c2450ca1 0x194620286478d2e)) (q (w 0x116a260c4c10319 0x1a161fe86838d2a 0x1a0a347c5030641 0x100c1b54695880a) (w 0x13ee27d82d28d2f 0x9c613982710329 0x194a2e0c24d0b82 0x84e109820d028e)))) (q (q (q (w 0x1932329c2710b0d 0x153212ec41904ba 0xfb4291854d8a9e 0x70423d452386ba) (w 0x13c2326c1710832 0x6c106469b8a56 0x1a7e0d4820c8d3b 0x13d2350c0910405)) (q (w 0x20c0fb44f58a9e 0x7de12285508107 0x161a351c2450469 0x101423446a5824a) (w 0x129e30384a68d4f 0x120624184810001 0x7dc106801b0cc9 0x120e0f6824504e2))) (q (q (w 0x12a425dc54f0975 0x199609283568953 0x78c354c68b065d 0x1a52355c42d0172) (w 0x11f435085af076a 0x164c04885b10272 0x125e285849709a2 0x166404883210c2a)) (q (w 0x1a560b4841f054a 0x1682350c39f0d41 0x1a542cc86ab8d56 0x1a560a782a5083e) (w 0x1c03f807b0c91 0x9140fb820d0036 0xd0c2e7464983da 0xca41fe85968b9f))))))) (q (q (q (q (q (q (w 0x126c248850f0ac2 0x1ab61ab851d0a3e 0x38a2b0c5610b2d 0x2a4357c321094e) (w 0xc82358c125011a 0x1ac42c344a7894e 0x120c12281ed0c16 0x8540b685990b16)) (q (w 0x2e41fb832e8d63 0x11f42d085af085a 0xd40a786b10b62 0xfde15285cf0d2a) (w 0xf4c13786110a79 0x9540dc82ed07ca 0x116c2e184670342 0x157c2b9835508be))) (q (q (w 0x144c24d84930a3a 0x185432a808d0a1e 0xfdc22784250682 0x125a1fbc373054a) (w 0x1aac30a832102d2 0x53c15283f70122 0x1244282832087ef 0x120e0b684828923)) (q (w 0xc7a24bc5c102e1 0xfdc2bd453d852a 0x37c33943f785ca 0x17061a086150caa) (w 0x21c04684970b0d 0x143c24d85030642 0x168421680b9065e 0x1a3420f8035054a)))) (q (q (q (w 0x8fc2c9449782ca 0x125c34ac5a10c23 0x159431c832e892f 0x141c24d84930a1e) (w 0x98c04683210a06 0x1a8c32485870152 0x1664147841f0906 0xa9412085b10b16)) (q (w 0x164c1bf80350862 0x173c2e0849702d2 0x15ec15282e507ee 0xfde09085cc85cb) (w 0x124e1a086730ca9 0x86e11184010435 0x88e208843d0461 0x125e100840508bd))) (q (q (w 0x126e19585fb06b5 0x164a2e0c28908f5 0x125a2e6c5a102d2 0x1c224bc56909a2) (w 0x10b4354404d809a 0x189e313866e8b9f 0x18e613580930c8d 0xf4a323c0930d31)) (q (w 0x19ec18f436986d2 0x191e13586468ce7 0x99417681b906d1 0x119c2e181a107ca) (w 0x15cc22d845f06aa 0x15bc2ac855f0a3a 0x109432a850f0a26 0xcc415b42ed889e))))) (q (q (q (q (w 0xbb61a082ec8a27 0x111a354c2a506e6 0x2a42e746ab8662 0x1aa635485b08d63) (w 0x17c4359c5fb06a9 0xe407845f18686 0xcac16080870152 0x141428784f30642)) (q (w 0x14842b1856f0ab2 0xc341aa851f0a3a 0x1642c985ab0583 0x10f421d80fb00ae) (w 0x173412582c08657 0xd0c18685f10b42 0x13ce0f185ce887b 0x8e412580a90b42))) (q (q (w 0xcc402c844701e6 0x18ec195843d0b56 0x48c08f85770b0e 0xd0c2d786ad023a) (w 0xd41528431029e 0x1aa423e82e506fa 0xcae12585ca81e7 0x115c0b8828708f5)) (q (w 0x115c2e0443d8326 0x170602880068a43 0x1b22e6c0f101fa 0x17407d406d8386) (w 0xcaa35ac33104a2 0x18ec086432b8662 0xd3419a83370b0a 0xc6416d845508f6)))) (q (q (q (w 0x70c0e0827500ea 0x1640c781930376 0xcac35a81708327 0x5c20e1c0350c76) (w 0xcc435a80fb0496 0x15941da846284eb 0xc8419ac5070ab2 0x1640c98275010e)) (q (w 0xe0401a84310566 0x70a13ac1f905ca 0x70c2c443378326 0xd421882750326) (w 0xacc0fc82e50702 0x3e4054832e8327 0x125c22f823907fa 0x156429285110aca))) (q (q (w 0x1414283850b0ac6 0xa940c9866f0126 0x64e17280590662 0x16342c283350cdd) (w 0xb940c9812f0262 0x9d635a86728327 0x158c31d812b0a0a 0xd74313851f0b0e)) (q (w 0x14161358586866b 0x16ac09781930386 0xcd4189830d0aee 0xd40e0828f02e2) (w 0xcd62d7858b05ca 0xb9c125818100ed 0x16416d844705a2 0x16ac09782b30662)))))) (q (q (q (q (q (w 0xc04189830d0aee 0x15842b1851f06ba 0x11ec206844d08aa 0xdf401a8431066a) (w 0x16bc2c582e50702 0x9ac19b858680b3 0xe0401a84310326 0x60615981f905ca)) (q (w 0x78c08d823b0d61 0x1ad42d081c10b26 0x161c31d832b0386 0x6042bb806d024e) (w 0xd4152814f0566 0x16408e858b05ca 0x2a411d84f280db 0x5b408d85930b42))) (q (q (w 0x64e0a781c102ca 0x158c2168511065d 0x2a406685610b42 0x46e23d811b089a) (w 0x10b41128669065d 0x89631d85cc8387 0x21407a843b0839 0x20c112810300fa)) (q (w 0x9440e180a9022e 0xa3c2d0817103c6 0x64c08d827908de 0x1b415b82d905f6) (w 0x53c2908059023a 0x7e41c08035054a 0x162c218837f05ca 0x1aa423e85af01e6)))) (q (q (q (w 0x1474195868080b3 0xc4c09383550b0e 0xadc08e81810aee 0x16419c82f70d5a) (w 0xd415280f30b5e 0x166354847d05ca 0x1b6127841f088d 0xb9403ec24f0b31)) (q (w 0x1642cc408380b2 0x15bc281867280b3 0xa942d886550a1e 0xdf402c806d0662) (w 0x9da042c2e50862 0x192421e80f38352 0x10c4241816909a6 0x107c1c0837f006a))) (q (q (w 0x83c09985c68207 0x6540e0847b0832 0x7c42e041178a42 0x6940b8820f0316) (w 0x17a408b818f0352 0x84c326820c822f 0x16842f8858b022e 0x16bc2d5830d0206)) (q (w 0xe04152808508fa 0xbdc20f85e90106 0x1640368331056e 0xd4172843106fa) (w 0x166417685b080b3 0xadc17b8473054a 0x110c224840d0662 0xdcc0b882510c5e))))) (q (q (q (q (w 0xe041be80350862 0xb02041c05905ca 0x166c2ce858f023a 0xdcc1a082ed0926) (w 0x19b42ca4085854a 0x2142cf85b50b76 0x151c1f440858662 0x179c042410388ce)) (q (w 0xb5417b82f308e6 0x103420f8331056e 0x5a412584430892 0xe041be80350862) (w 0x110208bc05905ca 0x11e420682f70a26 0xbb42cc411b88ea 0x2120b8c24f024f))) (q (q (w 0xfec0b88443083e 0xdcc19882b705e6 0x49a042c2a50862 0xa941b9808500da) (w 0x59401a81c10236 0x16408b80830376 0x10c41be838105ca 0x20c0e0811b0b62)) (q (w 0x10c41728059022e 0x1661c0837d006a 0x20e20f82450885 0x21614d836708c5) (w 0x111a08bc4bd02f5 0x15bc294411b8666 0x5c609586b4824f 0x80c0c0c40706d9)))) (q (q (q (w 0x6a603480748327 0xa4a0e1c3c708cd 0x3520c7c18f0322 0xb0a0c8c0050006) (w 0x18d429642258cb6 0xb661b8845d0583 0xb960f6869d03ed 0xb9e19685f90641)) (q (w 0xc8a070c4a701c1 0x182c2c5432b8cf6 0xcde300832e866b 0xcd605480b50669) (w 0xd9e01980350465 0xf821bec1330411 0x15642a5437f85f2 0xe061bc853907d2))) (q (q (w 0xaa419085f9065d 0xd2c2e2443d8852 0xc9434984608893 0x11862ac852c864b) (w 0x15b2237c2c106d9 0x153c29d44798bee 0x129e029863c8907 0xb6614d83b505b1)) (q (w 0x3ca279c54f0a5d 0x3ce107820d04b6 0x9820b6c16d045d 0x190419640ff81fe) (w 0x141e15485b284c3 0xcbc1b781270a1d 0x49e1af82a90536 0x1122285c1bd0c3d)))))))) (q (q (q (q (q (q (q (w 0x10b4060834b04c2 0x1126017838884c3 0xb0a287c41708e9 0x106c10742c38622) (w 0x12340004311881e 0x144e0b78232891b 0x18aa149c25b0525 0x7041194521851a)) (q (w 0xde20e0c1ed046a 0x10e40b6452d86be 0x8d40e082928a5f 0x14ee34f820e8527) (w 0x8d21bec26306f9 0xd7c1bd45478a42 0x198c149454b8552 0xa4e0f6820d0382))) (q (q (w 0x152a2a3c4370a8d 0x1ac17f454b8852 0xc6018822e80d7 0x16ba17fc5590a71) (w 0xb6229cc57703a2 0x33407a42d9889e 0x87c13c84768a9f 0x52a2acc405089a)) (q (w 0x7da0d5c0190356 0x10cc35141f7883e 0x134e20f84d28ac3 0x1742041c4330105) (w 0x914172456d847a 0x88e219822285cb 0x16f22a5c38f0a95 0x10a42df456f8852)))) (q (q (q (w 0x162621385e28b0b 0x97228bc4390a2d 0x2e419a425d881a 0xb661cc82d8866b) (w 0x15622c6c4270c89 0x10a4093455987fa 0x122e2458000824f 0x632000c4850001)) (q (w 0x130c0c64485897e 0x12fe27b82d2831b 0xb4a261c4f905a5 0x154c20442d389fe) (w 0x10262aa840889ef 0x12aa27bc56309ed 0x13a425744ab8a4a 0x13a62ad84ea895f))) (q (q (w 0x12fa242c55b0909 0x157400044bf8ab6 0x130e2ae84c28003 0x12d2258c5570961) (w 0x155c27644b58aae 0x6362a0818c89d7 0x1392245c51b0915 0x139c25944e589ce)) (q (w 0x127e273849e8967 0x8b2172c41f05c9 0x108c2e144e78a2e 0x49e1c7812689db) (w 0xdc20c9c1390325 0x540a544f98272 0x7fa27fc20f0a76 0x15941cf84610302))))) (q (q (q (q (w 0xe6c1da845d0ad6 0x10e41c441818272 0x3cc117445d82d2 0x77e0de81de8a2f) (w 0x146e0c381a30299 0x115c29d82770419 0x148430e42778832 0x66c17084fc8833)) (q (w 0x9da170c36d06de 0x16241964277881a 0x1496279836c88af 0x6040ff8403099e) (w 0x10141da81390736 0x175c23141818302 0xdb4201845a8a83 0x1a622a9c52b0bae))) (q (q (w 0x56424c45558ca2 0xc24169415382a6 0x55c2964159860a 0x3fe0f780fe8aaf) (w 0x87a2adc5fd06ad 0x38a056c0ad03d6 0x147a055c0890156 0xfaa2aec3570922)) (q (w 0x4b42c34563878a 0x55c1bd45898aee 0x554110458f86be 0x18402780768b2b) (w 0x1676184835c8b37 0x2c601d80b101cd 0x12142cfc4e104dd 0x154a12cc2590b67)))) (q (q (q (w 0x12fc2cf45bb876a 0xa0c0c684e2897f 0x96422d418d84aa 0x114c22f425988c6) (w 0x8760d8821c89c7 0xdea2cfc29d091d 0x6bc29645bd804e 0x23c07441b38366)) (q (w 0x942de45bf807a 0x17161af836a8b7b 0xfd22cdc59b0545 0x11aa1fac3c50766) (w 0x155a235c46d07fa 0xbc41bd446d8856 0x10ac1af83910aae 0x156c2e1455782ae))) (q (q (w 0x2ac2df84868ab7 0x113c32540ab8162 0xe121a3c3470163 0xf5c23985bf882e) (w 0xe0a2e6c3a108fa 0xf5c02c8473082e 0x11ce23e83a10b9a 0x39a244c489096d)) (q (w 0xd72254c17f0952 0x14ac1b5430b8616 0x8440d5810a8b9b 0xc6415082d08357) (w 0xa86228845a8423 0xb322e8c045059d 0x8422f1c2e30546 0x5c1644211809e)))))) (q (q (q (q (q (w 0x17f423345e9859e 0x119a2fbc3570be3 0xa2423a45fd889e 0x76c0eb8689032a) (w 0x187e06c83328c3b 0x1ce0eb806900e5 0xfea0b6c28b02d9 0xbd41f043fb8c3a)) (q (w 0xa641de836a8c3b 0x18ae24a836a8533 0xf5216ec2dd077a 0xd141ad453f8a7e) (w 0xd6e0b0822e868b 0x18d614f808f064d 0xe0e1c180590709 0xbdc15b463b885e))) (q (q (w 0x113c08142f78066 0x3ea081c423078e 0x144a029c0530146 0x100c19245138872) (w 0xc94311836a864b 0xb60168448864b 0xd5c224c5fb0659 0xcb410b84688bf7)) (q (w 0x188e21685d30bd6 0x140c22f81fd0641 0x7f622786230abe 0x17ea1f6c31307d9) (w 0xc4c29146238686 0x18f616084628a47 0x52a2ecc5d908c5 0x1da320c20f0a76)))) (q (q (q (w 0x10c4221464580c6 0x10c41d084428c93 0x193632c856e8c97 0xcb2328c4250b85) (w 0xc42b046598852 0xd5a018c1ed0866 0xccc225465b8cc2 0x198e30083768cc3)) (q (w 0x13ea0e1c4230385 0xdea258c1410962 0x109417346698c02 0x1a0634882ca8ce7) (w 0xcba348c29b0c49 0xa6c19346998ba6 0xd7c1c6836c864f 0x1a7e19d85fa8d3b))) (q (q (w 0x1862351c0b9065d 0x45c299461984a2 0x1aa61cf8532822f 0x3c2356c24f0419) (w 0x1ab2358c12f00ae 0xe8422046ad883e 0x113c0e144418862 0x186619886188d6f)) (q (w 0xb3a35cc4f709ad 0xe9c22342cf80ba 0x1af6232847e8d77 0x15ba27fc05d09fd) (w 0x19403b46bf8682 0x1734288431b8636 0x1b061a183568b9b 0x61a361c16b030d))))) (q (q (q (q (w 0x5a411946c582d2 0x5c00e80f68d8f 0x1b2602e80f8802f 0x177a27fc4ff01ed) (w 0xa2407f45df8122 0x3fe0ca868904e2 0xf82144c1db03ae 0x10e411741bf837e)) (q (w 0x19bc08f867c8d13 0xaa40bc82be823f 0x10d41c541798a96 0x113c2ed466f87ae) (w 0xdec0db815e8cfb 0xc5c035415f86ee 0xc5e22785f680d7 0x1b2e04580950919))) (q (q (w 0x2e421685e5043d 0x60a2f2c5d30baa 0x117a366c01b0026 0x117a367c44f04d6) (w 0xbac15846d184d2 0x1b5628e83548da7 0xdea366c1a50d99 0xed41b64337866e)) (q (w 0x3a601f80e88daf 0xeb436cc47d0885 0x113c1a084668db7 0xe1417c82b68dbb) (w 0x1b0609086c08dbf 0x188a370c3d70c75 0x92422346238152 0x103c31d46e38866)))) (q (q (q (w 0x11f41d083d70886 0x1b861d086e08dcb 0x1b92018c2450061 0x10d423946e5886a) (w 0xe0e218838288e7 0x1a8a0b6c43902d9 0x8f42ef46a3885a 0x7f61a081fc8bbf)) (q (w 0xe2a373c4250659 0x11b21c3c3870826 0x109436e438b8722 0xb3400e85e28827) (w 0x1e42de849888db 0x80c0ff81b104aa 0xe7c32f822102f6 0x10ac0f184df097a))) (q (q (w 0x6640ff46dd82ae 0x12f41cf86dd02f6 0x5ea0ccc15703c6 0xe440d981b90912) (w 0x12261c581570856 0x442de80790915 0x1754101836f0442 0x12e425b84cb0a56)) (q (w 0x4e4215835f03c6 0x80a36ec1570722 0x78c1cf81990016 0xb8422884088017) (w 0x5f40bd800b0a66 0xe442ab84c50dba 0x12241af842b02ae 0x10220ccc13903c6))))))) (q (q (q (q (q (q (w 0xdb40cd819908a6 0x5f40bd800b0a66 0xd7c21581570722 0x15141da83d28017) (w 0x95413f81a1098e 0x116c22f82a70552 0x15a4194865108ce 0x140c31685d30bd6)) (q (w 0x66e213829b063e 0x89614d8225063d 0xb8621982490885 0x13d4279817906dd) (w 0x195c28185090a6a 0x91430b417986be 0x119e057832e87a7 0x18ca244c5e101c5))) (q (q (w 0x2e421e44f58146 0xd7c15483768a8b 0x11c0b3818686ef 0x10a4154832e8aaf) (w 0xede1db836a8c2f 0x1b7605e81eb0441 0x25e24084a1012d 0x11ea250c3dd070d)) (q (w 0x18f434e46e987ba 0x112622483548c7b 0x1bae0d781b707d5 0xd2605a83490659) (w 0x1a9a376c4ef0561 0x10c42d244018802 0x16da353c6e3088e 0xeb41d383b10a0e)))) (q (q (q (w 0x1bbe2ee82328a0f 0x1bc61d8805d0315 0x127231bc5d70c6d 0x15c07c44818902) (w 0x10bc2d440578262 0x157224ec2e10886 0xd7c34846f38682 0x10bc21885b88deb)) (q (w 0x13dc0fd80968def 0x41c1b18079004e 0x116c194832d0022 0x18fc190831f08be) (w 0x15c42b986070bae 0xd0422783170826 0xa9c15e4011884a 0x4e410140978606))) (q (q (w 0x62400a818483f7 0x600080c4802b 0x13ea062c2430aa1 0x19aa0c2c33f0676) (w 0x10cc116823102c2 0x148423d42038492 0xa9e21c86c68487 0x10b411e80b9043d)) (q (w 0xbc15b436383c6 0x13ec27582b0805f 0x113c1a0819a8aa3 0x19ae0ab865e8337) (w 0x2ce0ab80b30435 0x662363c3bb09f9 0x19ac0ff827b0342 0x1754265842303c6))))) (q (q (q (q (w 0x14ac1b684b70a6a 0xe441af81390972 0x45e08b836c8333 0xcb2265c48d0dd9) (w 0x174c33f46ed817a 0x6740d0836c8cff 0x1be6208822e833b 0xcba021c4810085)) (q (w 0x13f2240c2af0186 0x6141aa46fb8796 0x5e61cb81788dfb 0xaf21cbc34106a9) (w 0x195a34dc36b0d36 0x1bfe22d86938d26 0x190e21186430385 0x1b5a380c13903fd))) (q (q (w 0x7fa36bc35f0272 0xa7c1b7470383ca 0x55424347058276 0x8c24347078982) (w 0x1c2e04a84868e13 0xae2386c0c30919 0xb2c03a82fb00ce 0xbee014817c80eb)) (q (w 0xe220bbc1770a59 0xe8c337470f82de 0xbac17883e68747 0x7260e484c085d7) (w 0x72201bc067006d 0x10c0be41c9839a 0x121c26081c9035e 0x7361328702835f)))) (q (q (q (w 0x6be0a981af02f5 0x116a1c5c3d50715 0x8c17d43d5880a 0x94010817c85f7) (w 0xde2010c2fb065e 0x960f381e502a6 0x17fa0a9c1570561 0x1e400041e583d2)) (q (w 0x79622981e48003 0x1a0f3c0d30459 0x17e430b42fb8136 0x57e2de815e8cdf) (w 0x1ba22dec2ab065d 0x16f2374c4350522 0x71c2b145bd8186 0x172400a83870602))) (q (q (w 0xdc200ac1690752 0xd7c34d41c7876a 0x14841ad43718552 0x10dc0f682730ca6) (w 0x7540ec819484e7 0x158e095858a83ab 0xa1614582850329 0xc8a2e4c05d0c25)) (q (w 0x254000465d8cba 0x1c0e18985768003 0xd361a6834f05b5 0x60a062c1430189) (w 0x7d415341838056 0xfae1e583ea8e23 0x1172389c1ed054d 0x1c561d482a70836)))))) (q (q (q (q (q (w 0x79a38bc1690d11 0x7540c441e782ce 0x224047848c8e33 0xb1c0f987188e37) (w 0xebc0b48715054e 0x22c04a8498875f 0x12d625a84fa8e2b 0xd6a28bc1ed0a2d)) (q (w 0x83429d8271050a 0xd6e0f68433083e 0x1b7e1d386df0711 0x17361af85cd0c2d) (w 0x2a419686370a21 0x107c106829304c6 0x20400346178866 0x162a040c361083a))) (q (q (w 0x344003435b86b6 0x15d4234441d81a6 0x8bc19682790cce 0xa4c0b0844f0152) (w 0x834212846504e2 0xd0430b446983da 0x1094232808703da 0x16ce0d085b28c2f)) (q (w 0x117c22d82550372 0x18de22785c30bfa 0x16c230bc6170b31 0x15ea139c10504e6) (w 0x161c2a3808d0c66 0x14ec0a382730b62 0x7b420f84d3041a 0x151e30b8599010e)))) (q (q (q (w 0xa2c14282710189 0x6f40c180d4818b 0x9c40b0822f018a 0x81c20f843303da) (w 0x34c00340c5813a 0x6241f9847e8307 0xa541d882cb093a 0xd7c37a86250b6a)) (q (w 0xe1c1f8847e837b 0x16e41d3849d0312 0xd9c0158521037a 0x60c06a803102ce) (w 0x3140fb81330286 0x107c21981ed042a 0x202062c0a5013a 0x2060b0816904ba))) (q (q (w 0x58611586cd0509 0x204219841f0a2d 0x7b420f820d0866 0x16d2040c4d3028e) (w 0xe9c1d885b90dea 0x96c290850b0312 0x20401881670056 0x134c106853b0266)) (q (w 0x29a015c41f03da 0x20603d8003019e 0xd6c139834b08d1 0x107c21981ed041a) (w 0xe1c27685ac8307 0xcac23583b1078a 0x144433386070aea 0x9e42c5834b065a))))) (q (q (q (q (w 0xc40b380d30066 0x31421280a9000e 0x286052809d0142 0x8cc062c167000d) (w 0x60c04e80a50142 0x2860f685470866 0x10742c5834b05cd 0x134c0158147084a)) (q (w 0x1a94340402b8152 0x147c1d8832f054a 0x140c30385ab0ba6 0x16b42148321087a) (w 0x740b0822f02d2 0x35405382e50026 0x13d403d80810af6 0x2a421981ed0056))) (q (q (w 0x1864360857a8027 0x182c154858b0b56 0x117c201844f06f6 0x18b429a851f0ad2) (w 0x98c19085030c0e 0x65200ec429083e 0x50c1b0807f04be 0x7417281f7000e)) (q (w 0x107c10a85ad01e6 0x53c0e085610e26 0x7b4219823302ce 0x4e2a380a10026) (w 0x62200ec3410ce5 0x6540ec83af005e 0x111c0e2837f05f2 0x8b41d385dd08ba)))) (q (q (q (w 0x10cc11981f30836 0xbe19886c88057 0x1922009c0130b31 0x924009407b874e) (w 0x117c08386368027 0x144433385d70aea 0xd04173832d0bf6 0x1444351407f889e)) (q (w 0xf742df4081854a 0x59421a83a90dd2 0x3041a1832c8143 0x35633486a2814f) (w 0x1b0a083c66f0cad 0x4742fd41618752 0x1a4c22f41678152 0x6f634b85968307))) (q (q (w 0x16aa0e0c0130b41 0xf7431d42078336 0x15a40de422b874e 0x6f6284862d09e6) (w 0x8ce0c58047000d 0x2400682bf0a0e 0x12cc0ca8141034a 0xdbc27e82d3035a)) (q (w 0x114c1da83bf077a 0x60c042840308a2 0x83c13181ef03e2 0x13cc20f81750412) (w 0x13c404b86570a12 0x8ca004c29b091e 0x1b0a042c3ad03aa 0x1c2db8047074e))))))))) (q (q (q (q (q (q (q (q (w 0x7bc2ff835f010a 0x165c131820b03c2 0x15a4281841f0306 0x15e2042c6570c5a) (w 0x16da0c1c6db03ba 0x61c0c1800702d6 0x1bdc03680ef0316 0xafc18782a90a0e)) (q (w 0x12cc0a0800d044a 0xdbc16983b5077e 0x100c228836b0532 0x2404d80a3010a) (w 0x1424279841f02ea 0x123c27880970cae 0x1b6c2d840098536 0xdbc1af86f70b5e))) (q (q (w 0x13cc00481330b8e 0x107c14d86570a12 0xb4c240848c8013 0x16aa006c42d0b0a) (w 0x70421682070012 0xc4411582708013 0x121c0c240858412 0x26e15182d0812f)) (q (w 0x6ec236803502e5 0xec43788187041e 0x10c420a833100ba 0x26a077c41f0c32) (w 0x26e2f182d505e6 0x18941af84930ded 0x11fc1f982d1052a 0x21c08e842f0662)))) (q (q (q (w 0xcc0c484ff01f2 0xa9404d82b9006a 0x3bc09981470bc6 0xcc420a84310896) (w 0x241d8861900ba 0x195a004c41f0026 0xdbc298809b8c5a 0xdba077c29b06be)) (q (w 0x182432b4141892a 0x60e05c807e82d7 0x169c2d2830d06e1 0x7562d183c10d0e) (w 0xaa418683b50d35 0x82e2bf858106be 0x16b2112c1070b6d 0x2e411283b50b9a))) (q (q (w 0x7542d5829b0416 0x111c1d683a70417 0x2420f80130666 0x16a435f86a6844b) (w 0x1bdc2a285828457 0x174c115842f0336 0x10bc14d83230a06 0x15f40c185b48457)) (q (w 0x82c1d6822b0b46 0x10c410780870666 0x89420a8421085e 0x60e004841f0026) (w 0xb4a077c0ef0afd 0x171c2db420b8e36 0x89607780b9024e 0x502115c0290995))))) (q (q (q (q (w 0x8ce38d82d3053a 0xa6c2d2835f0281 0x2e409385ac84b7 0x10c4099825b01de) (w 0xe9c11281d481df 0x4c0778447075a 0xccc0c18133083e 0x1aea077c5ab0012)) (q (w 0x242bd41278862 0x12e02581608013 0x83410481ef0945 0x109403f416184e2) (w 0x2400985a10172 0xb742e9800c8027 0xd7c23185d90abe 0xc14156849a801b))) (q (q (w 0x204250407f867e 0xed40b281330aa6 0x161c2d78161010a 0x1bdc2d685b10db6) (w 0x17ea040c41f0762 0x3f408c40858242 0x1940b1834d000e 0x1a4037818900c2)) (q (w 0x15dc148805b03a6 0x47409081290b16 0x7c099823280c3 0x3413182130412) (w 0x2041af83b500fe 0x1b6c2d7808f0112 0x584030869f085e 0x16c40468587010e)))) (q (q (q (w 0x2e421683b1083e 0x18600985b0801b 0xdb414e829f0961 0x118c201819d06d6) (w 0x1b6c2d783b50b2e 0x13cc2b48061085e 0xcfc19d85090c5a 0x107c0ba82e70642)) (q (w 0x70400680b9085a 0x2607780090026 0x361e5815b06f1 0x532009c3b90d8d) (w 0x6240d186df0006 0x186207840b030e 0xc7a037c51b0311 0x212040c3b5037a))) (q (q (w 0x242cc40858686 0x195c2fc85bc8013 0x100c2b4845a81df 0xa7418f862b0c5a) (w 0x934004415b877a 0xa6c31540098b32 0x6f619886028307 0xa9a0e0c1690055)) (q (w 0x1b7a0e0c1c10822 0xa1410141d582d2 0x884177822a8407 0x1772112c32f065a) (w 0x5a4153822d08e2 0x5660ac86fc8457 0x8aa116c367000d 0xaa432e422b874e)))))) (q (q (q (q (q (w 0x5ca119c29b061a 0xf0c16141738376 0x96e14d80808377 0x5620dac1b50319) (w 0xa7c2288487091a 0x566040815b0b2e 0xd4c13486eb0319 0xd8c2ef856d0442)) (q (w 0x474303827484bb 0xcb42fd80870a22 0x1b5212fc34105ce 0x19542d585d3061e) (w 0x161c013857702e2 0x21c04980010d62 0x43c054857b0682 0x1b3c19885c88003))) (q (q (w 0x18b415485690b56 0x15ec00083210c2a 0x4442f640018152 0x4441ab410f868e) (w 0x181c2f5851f0b86 0x122c04a83210a06 0x9a400883d1098a 0x2ec05f810f04ca)) (q (w 0x7042d680010b16 0x16c41a08009042a 0x605481750c1a 0x16ac2c38563005d) (w 0x7f4130819b0c72 0x2a400085a103c6 0x5d4306857b04be 0xfe2000c5b10012)))) (q (q (q (w 0x80c1e2830103b2 0x16842c5841306aa 0x2e405a85eb0a3e 0x140c30383b30152) (w 0x244190868305ce 0xeb422783410002 0x6004847f0b62 0x47418686b50b55)) (q (w 0xb9c2fd8449010e 0xbe33d80808023 0x21c049858702e2 0x16ba05dc58b0b5e) (w 0xa5404040bf84b6 0x16ac1d88331059a 0x174c19782a5017e 0x14405d83210a06))) (q (q (w 0x162c06580c7000e 0x16bc05480110686 0x19ec0dd40bb8af6 0x5c407885ab0072) (w 0x1ac42c385630aee 0x16bc00480870126 0x2fa01cc58b08fa 0x5c15140f188fa)) (q (w 0xcc402e82cd05c6 0xa9407885ab0762 0xc8428185d3065e 0x16bc00883430072) (w 0x1864017401188fa 0x16bc217828f0446 0x1acc2b7401788fa 0x264062402f861a))))) (q (q (q (q (w 0x3dc02b8631013e 0x16ac1d8833100ba 0xd0c08f8587005e 0x8ac2d680170b16) (w 0x189a00bc47d0b5e 0x474097802f8e06 0xcc402e80f90c26 0x3042c580f10b56)) (q (w 0x2ec00880170b42 0x240ba860d0af6 0x46000847d0b5e 0x11ec0d682f507bd) (w 0x9a41658015098e 0xa54169844d08a6 0x2040ad859708c6 0x16ac1d88055076a))) (q (q (w 0xa3c003825b002b 0x16bc21780d301a2 0x15a4284854d08fa 0x5e00483210c5a) (w 0x168434681e304b9 0x92400b403983f2 0xcfc19d82a50072 0x2a4196832f0672)) (q (w 0x423e85af08ca 0x14341cf84ad09be 0x14242a685030ba6 0x181c28f86c10b16) (w 0x4400480910642 0xcec1528014802f 0xcb4197843d0672 0x153423e85af085e)))) (q (q (q (w 0x161431685690a12 0x140c2e9822b0b5a 0x79c30281f5000e 0x147c360858b051e) (w 0x2404883210c0e 0x5c00082490022 0x2bc05b8158802b 0x423e85af002a)) (q (w 0x181c28f862d0ad2 0x4400480910642 0x2e401c832c802b 0x147c36080150b42) (w 0x12b41cf85d30a9a 0x140c284860709be 0x4404883210a1a 0x4232847d0b5e))) (q (q (w 0xf9434140018012 0x147c1aa844f0826 0xc8428186070bd6 0x5620186628023) (w 0xd72008c3410021 0x165a00bc1290626 0x1b1409983b508de 0x1a1201cc63300a2)) (q (w 0xe42bd8091076a 0x11f412485af0456 0xffc1fe85b10b42 0x10a421685ad074e) (w 0x60048001084a 0xe6190860906a9 0x143408984df09a9 0x24419082e70d5e))))))) (q (q (q (q (q (q (w 0x10cc0ea4055816a 0x15c016806080af 0x103c219824902d2 0xb612483a700f6) (w 0x53c32c86010a59 0x8bc0548339078a 0xa3c302847708ea 0x1862148411081a)) (q (w 0xcec0af82990969 0x193429a84f3067e 0x10a4083835f0552 0x195c2d685030a12) (w 0x15ec0de85ab005a 0x85400481f902ea 0x142a040c0010492 0xeb42d740af850e))) (q (q (w 0x2ee15d82330cc2 0x104c34183f506a9 0x162a062c44f0682 0xcd403082e70686) (w 0x18620884290b62 0x113c06285970b5d 0x16ac1d882e100c2 0x36421982490176)) (q (w 0x181c28f85030bd6 0x186190862d0ad2 0x1b140c480af0b61 0x8bc1e282c70826) (w 0x103c208838308ba 0x5a403d802d0896 0x17ac03085ad074e 0x20404883210a06)))) (q (q (q (w 0x240fc82490866 0x4fc243402d8002 0xa640a080bd030a 0xa6c1af81070c9a) (w 0x1424279842d01de 0x1b8405f40618cae 0xe0c1e284130b62 0x16b41d3807b081e)) (q (w 0x195c28185eb00c2 0x16ac01685a10012 0x15ec0ba860d037a 0x9a40da40018002) (w 0x137c24b83630442 0xb9c286862d0682 0x1a3405c80550642 0x10b40f180010122))) (q (q (w 0x240fc802d0b42 0x2621886de8003 0x5a422e82c70311 0x15612481c0805b) (w 0x18606380cb000d 0xaa432180150651 0x2a00ac425078e 0x1a2c196407b8a6a)) (q (w 0x55415585ce8103 0x192421985a4815f 0x5ac1aa40bb8886 0x14a425e807a817b) (w 0xd7c09c836d0a66 0x12417d407b83c6 0x14c03080f901ea 0x14e09483648093))))) (q (q (q (q (w 0x164a030c12901d1 0x13cc0c940bf8482 0x3162868509073e 0x32e06181550101) (w 0x2a074c3dd0709 0x4e426d84bb0906 0x19dc07440ef83c6 0xe8a074c435032a)) (q (w 0x3c60d38227058a 0x1bba083c1d70351 0x3bc335410f8872 0x47e11383868223) (w 0x153a09fc28509cd 0x144401041418496 0xec07340218972 0x5661e486fa829f))) (q (q (w 0x2ba0adc13503fd 0x91c2ab40af8186 0x5ae21686dc82bf 0x90a0b8c42906ed) (w 0x8fc0594185886e 0x64e1c686d68167 0x320d3c2490455 0x8ec0cc400d8856)) (q (w 0xb61d4802c8333 0x1ea077c23b01dd 0xe4c00a407b8722 0x2062168080802b) (w 0x2a065c42d0195 0xe3c0b8400b8272 0x5e614d817882e3 0x2a042c0b50109)))) (q (q (q (w 0x10b4112400b8476 0x6ee198844a8353 0xe6400041bd849e 0x10cc12584468003) (w 0x14d425d800a8383 0xf341e384ca8017 0xd3c1ed806a83ab 0x35420385ce80d7)) (q (w 0x11aa06ac0b9085a 0x106c1e2823704f2 0xa940548389070e 0x174c2f58655065a) (w 0x3a20ebc3410872 0x1484344841b03e6 0x11401b40e982d2 0xde0b782b501a6))) (q (q (w 0xaa0f3c3a705c1 0xae0b48249034e 0xe9c02b803308b9 0xa140a286c480af) (w 0x34c06880070452 0x2e42e986e6834f 0x8c26541f38682 0x2de05b814e83eb)) (q (w 0xae1d3802b05c1 0xcb4197833f03e9 0xb5416b8350829f 0x9fc0a8865e83eb) (w 0x91c064871083f3 0x63e0c781de8193 0x1652033c06700e1 0x2e402940718186)))))) (q (q (q (q (q (w 0x7fe11d859283bf 0x15ea020c04107ed 0xea41674203817e 0x8fc0ab80d48447) (w 0xa040608456844b 0x72c0e784fc844f 0x8ae376870c8453 0x8ce1e482ad0be9)) (q (w 0x152c26181b70a7d 0xd2c113417182e2 0x89e14d848e836f 0x8de09c839d0d21) (w 0x38e089811501c5 0x1c1a089c41f07a5 0xe6c1f4411582a2 0xd9c15b4243876a))) (q (q (w 0x93e1c2838907b2 0x171212dc40b0df1 0xabc06a425d8536 0x76c03b40d582ba) (w 0x5dc1b64077863a 0x15c42b9852b05fe 0xd7c35b83c70206 0x9a40ad4103876a)) (q (w 0x561a0801482b7 0x5de22984510025 0x76e12483a70d89 0x5a40c3815f0b81) (w 0x6ea0afc0c9048e 0x1c2a0ddc47d0756 0xe4408142478116 0x97e04883268207)))) (q (q (q (w 0x1492139c26308c5 0x2c26742758806 0x122a005c1e30992 0x42a140c089011e) (w 0x9d4284428780c6 0x60a13ac3210d06 0xa2e22d81838806 0x45a033c04500cd)) (q (w 0x154208bc15706be 0xd04058429985de 0x7ac35c816a8163 0x110420786e08547) (w 0xade06f85fa8557 0xae6217850f0705 0x6b4231817708bd 0x6b60f4811482ef))) (q (q (w 0x111a0c1c1830dfd 0xafe2188383081e 0x2e4161c42508ad 0xd0437342c58682) (w 0xb360d180e88597 0x19a167c1c507c1 0x11c03740678632 0x18bc20780090006)) (q (w 0xe9c19884310c92 0x10e415a870e8007 0x1be06785128013 0x7b429d84190525) (w 0x274052800685ab 0xb7612a85b285af 0x17f20efc23f03bd 0xaaa171c6510372))))) (q (q (q (q (w 0x8ec03d42ab88fa 0x7e611d81f880f7 0x8ca038c42d00e1 0x10940db42338852) (w 0x8ae216822a836f 0x442151c42d0545 0xe4408b41118856 0x75e21281d6822f)) (q (w 0x93a179c08d0d5d 0x18fc196424f8872 0x70c2fb857301b6 0x70e1a08425078e) (w 0x8060f1823d0401 0x5ea17ac44f0b2d 0x95410f421d843a 0x194033425784ae))) (q (q (w 0x4e4005864e80cf 0x1a8c14c832c85ff 0x49a14cc0b9085a 0x23c0724127849a) (w 0xd2427d403d807a 0x167c25586670156 0xda2055c4d709ba 0xee425f40e584aa)) (q (w 0x117c22d82570342 0x69c12487168343 0x16002819101ae 0x8dc28684070d41) (w 0x35e048813904be 0x69e31084070c49 0x8de0b4802d049d 0x148203bc06300ed)))) (q (q (q (w 0x9c2078c3d701e2 0x8ac196416d82da 0x1884264829f0ba6 0x32c21686cb03f6) (w 0x10a115c13903c6 0x10e0be817b03a2 0x5ee1fd81f50bcd 0x5f621883a50d55)) (q (w 0x10b415780c3066d 0x11f41eb82b88187 0x956122844683eb 0x2d604880b50911) (w 0x3fc16b81430095 0x4cc31e404b82c2 0xed4106820f04c6 0x5d405f80d682c3))) (q (q (w 0x35e1a082e2817f 0x165a107c2b50ba1 0xed415084fd08a6 0x97e216869884af) (w 0x97614582c104b9 0x94435a816701ed 0x1a3c152867e82cf 0xec40b3808708da)) (q (w 0x6c0a64167885a 0x1640c481870346 0x117a00dc3b108da 0x12f410e428b85ba) (w 0x6b210ec15109be 0xbec32041ad83d6 0x78c00581fa83d7 0x2d609080b4855f)))))))) (q (q (q (q (q (q (q (w 0x6d2160c0910aa9 0x74110832d01c6 0x2e4216836304d2 0x12b426f81e30402) (w 0x140c2e9850d073e 0x1b42071c0910642 0x6ba0dac15b099a 0x1634151809504f6)) (q (w 0xd7c1c882af0332 0x6660f1813902ae 0x63422c821d0811 0x88400580c10e02) (w 0x1ec0778111077e 0x4e40ab835f0722 0xe5a005c42d03c6 0xac436982f10be2))) (q (q (w 0x32c277819905da 0x78c0ff822b036a 0x3be1a08425089e 0x9940dc80270931) (w 0x22c04a865b04d2 0x113c05883170bf6 0xd0437984250926 0xd5c03c80968223)) (q (w 0x14c1858061016e 0x15c01540538252 0x6fc16681da8057 0xe1401682f9058e) (w 0x9241d3843108ba 0x11c423f402d82d2 0xb420d871705c2 0x1e612483a70dc6)))) (q (q (q (w 0x6240d180e908fd 0x1e431482c703b6 0x9241d386e305c2 0x11c4167407982d2) (w 0xe1401682f90c06 0x1e4207825b08ba 0x5a412483a70862 0x104402b82a6805b)) (q (w 0xaa03cc249081e 0x11c4015c22f0836 0xb840b482490862 0x10c40154097874e) (w 0x16aa015c1690492 0x1b8a000c5af0002 0xe9c01680790666 0x63c00c804c816f))) (q (q (w 0x3b40678189000e 0x57c06480cd01d6 0x117420d82a7016e 0xb3c1bf861d05fa) (w 0x5a41248097038a 0x1e401583a70dc6 0x11fc170404d805a 0x25e1d3802d00f2)) (q (w 0x1b8c00380c90665 0x2de01683a700f2 0x2dc0c8814502bd 0x105c04b8185051e) (w 0xe1408782f70066 0x1e4015804d0c52 0x10c41248169005a 0x594250402b874e))))) (q (q (q (q (w 0xed41cc8182805b 0x19f406d8682809b 0xac2d04079889e 0x114419d85da8057) (w 0x2de125857a812f 0x3262d582d90b61 0x14ba066c0bf0b55 0xe9419940cf851a)) (q (w 0x11fc222808301b7 0x3a6122841f0862 0xae204dc09b09a1 0xac2c940eb823e) (w 0xed4062832081db 0x16642d7839b0472 0x2442d080ed048a 0x2dc2d082450b32))) (q (q (w 0x89c2b840c58b42 0xcb401381d481db 0xd0421286550826 0x16bc33685aa804f) (w 0x22c04a8026821f 0x16ec13a85110ae2 0xaec09c839b076a 0x17a2013c5af021e)) (q (w 0xf9c02c86330602 0xf14238822f0462 0x5f422582bf0822 0x2442bd85b10662) (w 0x10c42dd82750a92 0x9c09c839b074a 0x16bc062810f076a 0x9e01585930b42)))) (q (q (q (w 0x98c26981330191 0x1bc0f582e50146 0x3a40f6841f02fa 0x21c13a40598b32) (w 0x107c0fb820d0266 0x8a4121406f83da 0xce419d847b078a 0xffc197832d05d6)) (q (w 0x654054836d04a6 0xb5407982770266 0x21c14e84d30a76 0x11842a68321063e) (w 0x15942b385d30c1e 0x98c13884630abe 0x107c1cd83b500de 0x7b4067843103da))) (q (q (w 0x9c2cc80590b26 0x16bc2d0802b018a 0xae066857a804f 0xd0405e40598b26) (w 0x76c002814c80df 0xa9c01982c703b2 0x10441c48237049e 0x79c2258003081e)) (q (w 0x20c218824902d2 0xe01383a10b42 0x16048801d0b61 0x16c419084790825) (w 0x16642bd80338122 0xf1437085a10106 0x9c1d0840f0706 0x16c40768412812b)))))) (q (q (q (q (q (w 0x112c04a83310b56 0x103c1c183c50dc2 0x2da04ac0270742 0x166404a80a38066) (w 0xf1437085a10106 0x9c1d0840f0706 0xe7409c81a6812b 0xa3c0fa40bd8536)) (q (w 0x25405b864a818b 0x1e2064c5a1004e 0x14019803907ea 0x1e61a084650122) (w 0x168404185990192 0x162a066c0270742 0x9c1d085b1018a 0x16aa062c0cd0b42))) (q (q (w 0x3ac07882a50082 0x16c42c983d703ea 0x8e422080030742 0x168401380950c96) (w 0x32403c80c50192 0x9c1d080830b32 0xac2cc40038b42 0xaec06c85a1048a)) (q (w 0x166420f811a8057 0xe84218802b00b2 0x5d415d80d9004e 0x15c20786e28057) (w 0x16841d080550666 0x164c013800308fa 0xae06c82bb0056 0x164c11c863500a5)))) (q (q (q (w 0x144c25285030a3a 0x75c2bb841b00aa 0x5bc01b800901a6 0x162c23e85a10742) (w 0xac2d58425010a 0x35a004c0270006 0xbc41b485030bd6 0xb04134802b84ca)) (q (w 0x166417680a30cf2 0xde2128239048a 0x107c1e280330b31 0xdcc01b8447057e) (w 0x16841d083e30862 0xde013800308fa 0x19e4019802b0581 0x109406c820305da))) (q (q (w 0x194423c83208057 0x8d416a8279010e 0x4fc0cb802b0b32 0x5b2015c34106e6) (w 0x166435282e503da 0x34400285fb000e 0x162c23e85a10152 0x160138003010a)) (q (w 0x10ec00280550055 0x162c0048037087e 0x16841f18431010a 0xc212834108fa) (w 0x14f41644005804e 0xbb42b882a50c0e 0xf141f785990826 0xdcc19882bf00da))))) (q (q (q (q (w 0x2dc2bd83a10862 0x9c00185a1000a 0xb8c072845e800b 0x17ac2b486510826) (w 0x195c1df85030c5a 0x109403783030dfe 0x262d5844f0682 0x9c1f18373000a)) (q (w 0xae20f8254800b 0xc23e80050b61 0x10140d44003804e 0x224177833b0342) (w 0xc84351832d011a 0x181c2eb85d3007a 0x147c28e84df095a 0x8fc05c842d0a4e))) (q (q (w 0x56c10e84c0800b 0x195c04d81cd0a1a 0x91c0f1839d0272 0x107c0934027815e) (w 0x7ec35481c6806f 0x8c14c40418272 0x174c28f86a30b3a 0xadc17340238c0e)) (q (w 0x384011868e80a7 0x161c352808d0642 0xce419d80a10096 0xaec042858b00a6) (w 0x8e405c842d06e6 0xccc2d7823d0b32 0x1b942cc841f006e 0x3640018239047a)))) (q (q (q (w 0x161c35282f28047 0x1444131854080ab 0xcb416b8213076a 0x2840168339056a) (w 0x2142c580550096 0x107c12686e50b5e 0xe9c30f80e30b32 0x8c00180b9085a)) (q (w 0x5c2bb402d8b62 0xdc07185988097 0x16c40118003005a 0x94437285ae8047) (w 0xbc2c3402d8af6 0x4742c58563025e 0x6c0b380fb0686 0x11fc016800100ba))) (q (q (w 0x112c01b85990006 0x16aa000c251074e 0x66c17682a50446 0x437283ef0b62) (w 0xdc15f844b0b32 0x9441d3800306e6 0x16c4026802c8003 0xcc400185ab0336)) (q (w 0x174c0d440018002 0x6e2b5855f09be 0x1c52000c0010af5 0x874038815b039a) (w 0x10429984df073e 0x4e40f183b509f2 0x6b410d402d885a 0x454021402f843e))))))) (q (q (q (q (q (w 0x12e4010829f0116 0xb413a826904ca 0xed409c81810b76 0x16bc2c9842d0736) (w 0xc00081ff0576 0x10c41d2806d0b32 0x16ac02685ae8043 0x16aa010c021005b)) (q (w 0x841988041809a 0x9c05e40218b5e 0x16c2013c42d03c6 0x16ac07783310556) (w 0x7fc0108593004e 0x16c2000c0030002 0x107c372817d0012 0xf8c1b9859900fa))) (q (q (w 0x29a000c0010042 0x42bd4009885a 0x86159806a8003 0x118a013c6ad0b31) (w 0xed42eb85bb06fa 0x116c332828a8087 0xb0c2af851d04fe 0x2e4227834103e6)) (q (w 0x15e20f81aa809b 0x15c13181770ca5 0x13c00381f101fa 0x83c18f829505a2) (w 0xc0418286070bae 0xb9c1aa8511010e 0x16242bb8037065a 0x15408285af002e)))) (q (q (q (w 0x111c2c582390172 0x40428431074a 0x15e001842d083e 0x16603482910231) (w 0x16407f8271050d 0x11b2034c09d01fa 0x42c16b82b5008a 0xe9402c80ff00c6)) (q (w 0x19c00340598b62 0x9c402c40638422 0xb6c22a81010dd2 0x15c19c806900c6) (w 0x4142bb85890042 0x1542c58005002e 0xdc1b985930b5e 0x16c415580b90576))) (q (q (w 0x10c42238239009a 0x107c0008085074a 0xb4001842d0b32 0x85434a804c8043) (w 0x11f42d880370002 0x166420f80210882 0xc740bd40218006 0xa431a84ca805b)) (q (w 0x97c30780ad0436 0x15ac2af856509be 0x2014c0b9085a 0xde01082bb0c3e) (w 0x8c1a080530099 0xc00080b9085a 0x77c016857680a7 0x9e419c85e5094a))))) (q (q (q (q (w 0x11f41eb81f508e6 0x1a542c9804d0b62 0x16bc2d583a100a6 0x400182150862) (w 0xeec1ea402d806e 0x90a017c21f005e 0x3fc0cb82570396 0x162c2cc83c507ba)) (q (w 0xd541828309010a 0xb41b98037000a 0x144428a854d0bae 0xc05c842d065a) (w 0xe6c02140538002 0x9e402982b9087e 0x144426f85d7005e 0xcb4043808f0a32))) (q (q (w 0x10b4016802105ce 0xc05c859900aa 0x13a4158402f8002 0x544270801f0b9e) (w 0x52412c826f000e 0x114c37480ff032e 0x165c1ea8463089a 0x4142cc8373076a)) (q (w 0x154082858900d2 0x1400b85770172 0x2142c58373006e 0xb4001842d0002) (w 0x65c25f40058b32 0x1ba426b80ff0b3e 0x118c22684530ab2 0x10c4002843f0b2e)))) (q (q (q (w 0x2142c580210b32 0x2e402a8105085a 0xb41da80010006 0x5fc0d88282800b) (w 0x6c0a7815503d2 0x15ac25e842d0996 0x139401e855f0ba6 0x22414e802905a6)) (q (w 0x183c3518321063e 0x157c2b284ad0ba6 0xcec1cd80050ad6 0x164c0178339067e) (w 0x184405c803706e6 0x10b400080850b62 0x36406d802d0006 0x184402680010042))) (w 0x2c0030002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1892376),(1,1892406),(2,15503523892),(4,22951682079),(5,4649043408126443167785),(6,108203030288100962167349295),(8,8523751444),(9,4169455102501000265774),(10,69826572509257),(11,193521629995025),(14,8523005972),(17,127004935438361),(18,487303957775044286251988530361776944259076),(19,846774596749393972),(21,1108013066178977973),(22,15503065140),(24,104465887043719),(25,139645359136793),(28,6308888596),(32,1638513),(33,15385413319320937570408),(36,65289410679069454651089049),(37,193523711090713),(42,85765665267734),(48,10330428905398147907601),(52,631416522096974570162698215569),(54,1108013066178961561),(57,72845455265533977341075596),(58,38552277347015212295478140490153599112),(59,72845197002109746018394248),(60,9445818460801358798873),(61,486445388296265769),(62,12416393268),(63,508963388043558934),(64,3468240117676453969942),(65,140753059111093),(66,7919099929),(75,7248502816),(85,770034370625129462167868006425),(88,8523317280),(89,93695551328666361425813529),(90,4353854970550309609497),(91,12416639000),(93,9445831971604066517046),(95,40135731519513),(97,3837386691972966957063),(101,3468240117676453994503),(106,3837386668883222667271),(107,210015244697647),(112,144128933447761928),(113,30790016999449),(127,9408654724793481027741),(129,4686004481607575781417),(131,72845455265533977341075592),(136,8523259936),(137,140751985369269),(139,32644797411105990808772644),(160,7969817686545936883860),(169,807160482324201356930176049158),(172,34156250045217882449068076),(176,73751264213560903794040935),(181,1396146674501730323),(184,886403153424184730402593275977),(185,1035927981732978822),(188,6912811049),(201,1603343596663513129),(206,1603338648525709357),(217,13208400238713585934383),(219,69822746910751),(221,1148550409621012633),(222,1153049061446033561),(224,1099005866924236953),(225,4686022496006084698133),(228,1783457341564592145),(239,1261038134985170961),(242,1860051523867205687),(251,103366375415972),(252,93696437024583479422476329),(253,11363446580124630458388),(254,69822814019637),(259,13422813239),(260,846777897163456660),(261,3320765255821773938694),(274,3837386676579804192793),(275,3416137),(278,74356280539203979342659716),(281,1612350795985772623),(291,218256615055366),(300,14020011913369404932124),(302,59380608065609),(304,8523276319),(312,103915996954781),(313,25502916716),(314,59380607516692),(320,222652782518278),(322,105015642783903),(324,77077913146324987896111249),(325,114852454359870754217377820),(329,628947897897719350262158770324),(336,25502253147),(343,3800281511003427250196),(352,32989107363865),(353,4685896367175817945110),(354,571991241295061017),(357,22952271894),(361,224306412503116),(371,64877494452244),(378,25502408817),(383,3800299525951826862121),(397,72845344589573134576918664),(402,486445938924552212),(410,828760196426965015),(418,1585311054601388063),(422,140202699489439),(448,2393604140929220610521119093817382),(453,7424248318089935559888497950441513),(463,3547445),(475,13134590744420275560516),(490,25502253107),(501,111225344837137533896097839),(502,13577312604388730470417),(509,5192928282312693481398185753829521),(512,1720444882952634419),(521,25636626542),(549,140753059381432),(560,3449189),(563,1540295948444573715),(566,8560262138234951344264),(577,3481959),(578,213858904293420),(579,218254266122244),(580,35666779918736591046230036),(584,3416084),(591,3350797),(595,65289410679057909577621637),(596,2109509262572796326225276819390472),(598,3547417),(599,3547421),(608,217707194990636),(610,222105241501740),(611,224854020571180),(617,100617461989524),(620,3137847),(625,25501859899),(629,3252551),(633,3481957),(635,1878068122742439986),(638,3320765255823988736044),(642,10469482549),(657,4169450606595940810769),(666,3383655),(668,131951059410985),(669,9002839869819446468756),(678,3481969),(681,229255423000612),(685,572022030170832928),(686,6308495380),(706,22952075343),(708,88521356574736),(711,108203214755541697383817257),(712,77379222277538501534072872),(717,515044718975996963971539378321),(718,193521630421024),(719,3416141),(741,65289410679070554162700441),(745,3383639),(746,3383607),(747,3416445),(752,154489303318550),(757,3383679),(759,56826191963905616159858828),(761,12416393256),(765,64877494534166),(767,1860053724232958002),(768,2941271),(774,12415467544),(778,8523399188),(781,9076626847213796114495),(785,83021047005215),(790,3514709),(791,1153056760107802793),(793,100615582834820),(802,62870636653085369849487496),(803,8187715613),(806,6912983113),(812,188023401332758),(824,12416524340),(825,69825296777236),(826,2007092),(828,22817447961),(833,8188166164),(839,3375124),(846,1603343596999467044),(847,64877293207574),(850,10469253145),(862,17248944255),(876,9408947497256798191800),(889,8523087892),(898,1603338648525545477),(900,1787968085936906244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2752536,get4 s2752536 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2752536 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xe9c31786bd0045 0x16640008431000a 0x38a002c02d07c6 0xc002801b847a) (w 0x70c00840018002 0x4942fd4003889e 0x1662002c3410172 0x7c42cc401182c2)) (q (w 0x862868320803f 0x8601084af0211 0x1662011c1430b31 0x9142cc4029841a) (w 0xbe1048598805b 0x166201bc5ef0b31 0x2742cc403d814a 0x14e0a38598809b))) (q (q (w 0x166202bc1ed0b31 0x7dc2cc405983de 0x19e138859880c7 0x1662035c4d30b31) (w 0x1b42cc406f8106 0x1c629d859880db 0x1662018c0310b31 0xa4c2cc40838512)) (q (w 0x22e07f85988113 0x1662024c0490b31 0x44c2cc4095837a 0xae01585988137) (w 0x1662021c0430b31 0x167c27e406980d2 0x28609a8204813b 0xed42eb82a10139)))) (q (q (q (w 0xe4c1da825c813b 0x2960e583ea8147 0xaa053c5d30595 0xc1c15e402b8866) (w 0x62c2c940ad852e 0x20c322808a815f 0x11c2c94083820e 0x1ee1da807a808f)) (q (w 0x164a045c26b08c5 0x13408640bd830e 0x109c0fc40c581fa 0x3361c682328193) (w 0x35a067c4230205 0x8ec15740d1884a 0x2961ca80a481a7 0x12061c15d0185))) (q (q (w 0x8ec0054005884a 0x35e2f9844a8017 0x164a06dc44f0c8d 0x8c2c940e3875a) (w 0x3961d885928047 0x164a074c2490b25 0x74c2c940eb83ba 0x16e02d859281db)) (q (w 0x164a02ec05d0b25 0x14c2c9405180a2 0x3be0b1859280a7 0x164a078c6710b25) (w 0x5d40a540f38312 0xcec056817081fb 0x19342788537067e 0x1b62056c38f044e))))) (q (q (q (q (w 0x42d640ff885e 0x40e18283448203 0x41e071847d01ad 0x19d407280f1088d) (w 0x2bc0b980bc8213 0xcbc177832c8217 0x3fe07180fe821b 0x43e1df813d06d9)) (q (w 0x11e0238051000d 0x42a028c29d076d 0x11a01ac0bd006a 0x138a063c0fb018e) (w 0x9a4050411384ca 0x99413484c08143 0x78430d8400822b 0x3d404c80468233))) (q (q (w 0xcf4009404781f2 0xfb408180a506b2 0xe5409181d10626 0x4c09885768027) (w 0x152408984630a0a 0x4e41ca85530a3e 0x64c2798567076a 0x34426c80c88027)) (q (w 0x16b400a85aa814b 0x35a064c5b10b5e 0x22a068c33101ca 0xc843168569076a) (w 0x22e2c385af0126 0x24e09580c7008d 0xfa2063c12b0281 0x1440ac84fd0366)))) (q (q (q (w 0xd7c1c682a1021e 0x15a42c28113076a 0x174c29a84f30a9a 0x19e428185090c5a) (w 0xbd2028c1010852 0xf1c20985710bae 0x162c08e862281af 0x10a404980fb01ee)) (q (w 0x4cc01a40938202 0x11b404f8275045a 0xe3404980870132 0xcc42238411076a) (w 0x394306857b00ba 0x16c4217808b0002 0x64a01ac10101ae 0x404190850909e6))) (q (q (w 0x1ee03d81008127 0x4c253863301e9 0x168405b80c70b16 0xcc4049808700f6) (w 0x14408080350af6 0x4e2d780410116 0xd0c23b828f0b15 0x104419a86590672)) (q (w 0x10cc07480ff081a 0x140c2d085b10ba6 0x38c190801b00f2 0x42d680910026) (w 0x10cc0748118806b 0x16841ba85eb0bfe 0xd0401985030152 0xc8400e86150036)))))) (q (q (q (q (q (w 0x16c42d6844f084a 0x4048803508fa 0x6c2d0401d8026 0xd605f801c8037) (w 0x99413484850a01 0xf3c16082df062a 0x1a0c01c812907a2 0x2440888033089e)) (q (w 0x7412080010b5a 0xf8c01a834108ca 0xd0c05a40338026 0x7ec38280248073) (w 0xfec1e2839106be 0x15dc18e80390b16 0x14d427980610142 0x140c28484ad073e))) (q (q (w 0x7412086790a1a 0xeac048801b0866 0xcc2d8847d0b56 0x4c01a85ad0852) (w 0xaa4056401b8002 0x40432683410202 0x168200ec01307c6 0x6c2bd4025816e)) (q (w 0x2a404386728067 0x161c08e804701f6 0x16c41a080db0222 0x4c2f9805d020e) (w 0xcc00e85ab0662 0xbfc1238114806b 0x78c05280cb01a6 0xe61a080350202)))) (q (q (q (w 0x10619880b70b95 0x1042d081fd0071 0x36c0888587023a 0x6c00e85ab0066) (w 0x2c01281ba8073 0x40401a80390b62 0x6c009801d0b56 0x4340a9400b8066)) (q (w 0x13ac243816b08ce 0x4b404140138172 0x98c013401b8016 0x4742ae80b1010e) (w 0xd040db858b0092 0x76005807d0662 0x9fc2af828b07a9 0xd0416280a70102))) (q (q (w 0x9600580b9089e 0x9e022804f000d 0xba014c00b0051 0x2c01b402f8016) (w 0x7e005801e8067 0x15a01ac00b0ce9 0x2c02c40378016 0x10600580628073)) (q (w 0x1aa022c00b00cd 0x2c03740478016 0x146005806c809f 0xc202bc00b00e1) (w 0x2c04440318016 0x126005804880b3 0x26a02ec00b0129 0x2c12c40618016))))) (q (q (q (q (w 0x46005801080c7 0x10a015c00b0055 0x2c02640438016 0xb6005802c809b) (w 0x1a2033c00b00f9 0x2c01e40698016 0x1ae00580f0807b 0x312029c00b00a5)) (q (w 0x2c011406d8016 0x2e00581088047 0x131201ec03d000d 0x162037c1cf0396) (w 0xf202cc0870152 0x99c263403d809a 0xc6c2cd407184da 0x142c3407580ea))) (q (q (w 0x17ec10b801c800b 0x47420a801d8ab6 0x162c1988049088e 0x10942bd8261040e) (w 0x38c03580350682 0xb0c10c802480f3 0x17ec28880df09ee 0x141968673020a)) (q (w 0x109405c85ad06be 0x16ba002c44f0682 0x96000800500f2 0x70432683310b55) (w 0xd042bd81010b42 0x1642fd4079806a 0xd0421284650de6 0xc7402d807480b3)))) (q (q (q (w 0x1a94094857701d6 0x164199858b023a 0x1684219802b010a 0x1094071807901b2) (w 0x16bc03580350002 0x47400e4025804a 0x1054130858b0092 0x19c198805100f2)) (q (w 0x761a084250af6 0x11407e801900e5 0xd4023802900ae 0xa1200cc02d006e) (w 0xf4013803100ee 0x15dc18e8019009a 0x16408e86a50252 0x16842c58433005a))) (q (q (w 0xeac00e8005010a 0x16bc2d6864d0b56 0x10940128001006a 0x542c840198682) (w 0x1ac00080610b4a 0x7607680f2802b 0x142bd80d1040d 0x641f1847f0002)) (q (w 0x394064400588ca 0x96000846500f2 0xccc07280030175 0x1400a802501b2) (w 0xf8c23f803500d6 0x16b2001c4650032 0xd040008003019e 0x178407340038032))))))) (q (q (q (q (q (w 0x122401d8280800b 0x167c28f4005800a 0xcc400540158b3a 0x1c077801c8017) (w 0x7c0118053032a 0x6940ca40078072 0x42c05e80af01de 0x4401c8007005e)) (q (w 0x39403580350002 0x1fc105400780b6 0x6605c838d01aa 0x7606686010219) (w 0x4cc2b482730081 0x21c19082750c5a 0xdc01a838d0022 0x67c34e4011876a))) (q (q (w 0x1594007846100be 0x1c42318021064a 0x1a3c29a835f001a 0x118a007c49f076a) (w 0x13cc2b48063033a 0x14d4284862d001a 0xe341af868f0642 0x147c025400d876a)) (q (w 0x340438043000e 0x16842d7838d020a 0x1ac07f80010b5a 0x10bc005857b006a) (w 0x3a003c0030b62 0x5428f82d3002e 0x1a9404684910d3e 0x2e400e80070b0e)))) (q (q (q (w 0xe34217800b0af6 0x1ac2d880ff0b5e 0x16b42d0842b006a 0x16aa003c0030002) (w 0x42d680070146 0x1ac2d880ff0b5e 0x16b40088003006a 0x16c407f85af0002)) (q (w 0x1e001803500d6 0x2e18e80270035 0x1b2007c39b000d 0x11200bc03305d2) (w 0x4b4032801700e6 0x21c02140178016 0x5fc384858e8037 0x135c25c853702d6))) (q (q (w 0x4dc09d809d0982 0xe041e583c9022e 0x3c1da835f02ae 0x7942af400f800e) (w 0x2cc15680aa803b 0x7e0038391044a 0xe2a008c02d0021 0x1413e84830a86)) (q (w 0xd0c090801f0a2a 0xab405c84290012 0x1c0018391044a 0x7240478012800b) (w 0x3842ea85d303ca 0xfc09484a50952 0x4e00380b903be 0x2c00b834d00d1))))) (q (q (q (w 0x4c2bb8589063a 0x15408280050b16 0x168405c80d502ae 0x110c027857b0472) (w 0xf8c23e83ab00ba 0xe442d8842f006a 0x5e42d5842906be 0xc00380010b5a)) (q (w 0x144400d82e68007 0x1600483430182 0x4bc29c85230aed 0x142c58049023a) (w 0x10a41c880670662 0x42d681790b56 0x1c00185af076a 0x5404b8018800b))) (q (q (w 0x26003823f076a 0x3c0bf81e5096d 0x55c214835f0722 0x74031400b800e) (w 0x2c0e781cb00de 0x34140800901ba 0x8fc05c8055020a 0xe4406180050af6)) (q (w 0x42d6842906be 0x1c00185af076a 0x1400885a0800b 0x42d680030b5e) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h32 h41 h42 h44 h46 h62 h64 h96 h107 h112 h114 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u43 := (R (R (R Z4069 u32 32) u96 96) u107 107)
  have u48 := (R (R (R Z4070 u32 32) u96 96) u112 112)
  have u50 := (R (R (R Z4071 u32 32) u96 96) u114 114)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s2752536 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1311 u58 58),(R u57 Z2922 57),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u65 Z447 65),Z1572,Z3317,(R u65 Z447 65)⟩,⟨Z648,Z2011,Z3689,Z648⟩,⟨Z1020,Z2639,Z3936,Z1020⟩⟩,⟨⟨(R u1 Z90 1),Z1365,Z2999,(R u1 Z90 1)⟩,⟨Z497,Z1751,Z3412,Z497⟩,⟨(R u48 Z784 48),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u46 46) u58 58),Z3760,(R u48 Z784 48)⟩,⟨(R u21 Z1085 21),(R u124 Z2678 124),(R (R Z4050 u32 32) u96 96),(R u21 Z1085 21)⟩⟩,⟨⟨Z161,Z1408,(R u124 Z3099 124),Z161⟩,⟨(R u43 Z531 43),(R Z1843 u44 44),Z3521,(R u43 Z531 43)⟩,⟨(R Z904 u17 17),(R u48 (R u43 Z2388 43) 48),Z3823,(R Z904 u17 17)⟩,⟨(R u85 Z1166 85),Z2795,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z284,Z1496,(R u62 (R (R Z3183 u46 46) u58 58) 62),Z284⟩,⟨(R Z587 u44 44),(R u37 Z1911 37),Z3598,(R Z587 u44 44)⟩,⟨Z967,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3874,Z967⟩,⟨Z1235,(R Z2856 u117 117),Z1235,Z1235⟩⟩⟩,⟨⟨⟨Z35,Z1335,(R (R u57 (R Z2929 u41 41) 57) u58 58),Z35⟩,⟨(R u42 Z463 42),Z1595,Z3322,(R u42 Z463 42)⟩,⟨(R Z697 u46 46),(R u48 Z2025 48),Z3712,(R Z697 u46 46)⟩,⟨Z1040,Z2644,Z3957,Z1040⟩⟩,⟨⟨(R u1 Z104 1),Z1373,(R u57 (R u43 Z3013 43) 57),(R u1 Z104 1)⟩,⟨Z512,(R u43 Z1773 43),Z3436,Z512⟩,⟨(R u48 Z795 48),(R (R u43 (R Z2191 u41 41) 43) u44 44),Z3775,(R u48 Z795 48)⟩,⟨(R u85 Z1107 85),Z2683,Z4064,(R u85 Z1107 85)⟩⟩,⟨⟨Z176,(R u124 Z1429 124),(R u124 Z3103 124),Z176⟩,⟨Z541,Z1865,Z3563,Z541⟩,⟨Z926,(R u43 Z2395 43),Z3827,Z926⟩,⟨Z1188,Z2812,Z1188,Z1188⟩⟩,⟨⟨Z334,(R u62 Z1518 62),(R Z3234 u64 64),Z334⟩,⟨(R Z591 u44 44),(R u101 Z1940 101),Z3620,(R Z591 u44 44)⟩,⟨Z971,(R u50 Z2560 50),Z3878,Z971⟩,⟨(R u57 Z1248 57),(R Z2881 u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1339,(R u121 Z2934 121),(R u1 Z44 1)⟩,⟨(R u42 Z475 42),Z1599,Z3331,(R u42 Z475 42)⟩,⟨Z730,Z2030,Z3718,Z730⟩,⟨(R u85 Z1062 85),(R u50 Z2651 50),Z4018,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1390,(R u124 (R u121 Z3027 121) 124),(R u65 Z128 65)⟩,⟨Z517,(R Z1788 u33 33),Z3491,Z517⟩,⟨Z814,(R u124 Z2269 124),Z3782,Z814⟩,⟨(R u21 Z1131 21),(R u124 Z2693 124),(R (R Z4078 u32 32) u96 96),(R u21 Z1131 21)⟩⟩,⟨⟨Z181,(R u124 Z1440 124),(R u62 (R u57 Z3111 57) 62),Z181⟩,⟨Z550,Z1870,Z3569,Z550⟩,⟨Z941,(R (R Z2430 u107 107) u112 112),Z3833,Z941⟩,⟨Z1201,Z2824,Z1201,Z1201⟩⟩,⟨⟨Z401,Z1532,Z3246,Z401⟩,⟨Z612,(R u37 Z1970 37),Z3653,Z612⟩,⟨(R Z983 u81 81),(R (R u50 Z2567 50) u58 58),Z3882,(R Z983 u81 81)⟩,⟨(R u121 Z1271 121),Z2894,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1352,(R u121 Z2941 121),(R u65 Z67 65)⟩,⟨Z486,(R u50 Z1724 50),Z3339,Z486⟩,⟨Z774,Z2050,Z3724,Z774⟩,⟨(R u21 Z1078 21),(R u50 Z2659 50),(R (R Z4035 u32 32) u96 96),(R u21 Z1078 21)⟩⟩,⟨⟨Z141,Z1394,(R u121 Z3040 121),Z141⟩,⟨(R u43 Z522 43),(R (R Z1817 u97 97) u107 107),Z3509,(R u43 Z522 43)⟩,⟨(R u50 Z898 50),Z2382,Z3787,(R u50 Z898 50)⟩,⟨(R u21 Z1144 21),(R u62 Z2767 62),Z4153,(R u21 Z1144 21)⟩⟩,⟨⟨Z185,(R u21 Z1456 21),(R u62 Z3167 62),Z185⟩,⟨Z565,(R u101 Z1895 101),Z3575,Z565⟩,⟨Z946,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3861,Z946⟩,⟨Z1221,Z2838,Z1221,Z1221⟩⟩,⟨⟨(R u1 Z408 1),Z1553,Z3262,(R u1 Z408 1)⟩,⟨Z616,(R u101 Z1996 101),Z3663,Z616⟩,⟨Z992,Z2616,Z3917,Z992⟩,⟨Z1288,Z2908,Z1288,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1312 u58 58),(R u57 Z2923 57),(R u65 Z19 65)⟩,⟨(R u65 Z449 65),(R Z1577 u32 32),Z3318,(R u65 Z449 65)⟩,⟨(R Z669 u69 69),(R u48 Z2016 48),Z3707,(R Z669 u69 69)⟩,⟨Z1036,Z2641,Z3939,Z1036⟩⟩,⟨⟨(R u1 Z92 1),Z1366,(R u57 Z3010 57),(R u1 Z92 1)⟩,⟨Z499,(R (R (R Z1763 u97 97) u106 106) u114 114),Z3424,Z499⟩,⟨(R u48 Z786 48),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3761,(R u48 Z786 48)⟩,⟨(R u85 Z1103 85),Z2679,Z4053,(R u85 Z1103 85)⟩⟩,⟨⟨Z163,Z1422,(R u124 Z3100 124),Z163⟩,⟨(R u43 Z532 43),(R Z1844 u44 44),Z3522,(R u43 Z532 43)⟩,⟨Z920,(R u48 (R u43 Z2389 43) 48),Z3824,Z920⟩,⟨(R u85 Z1167 85),(R (R (R Z2804 u114 114) u117 117) u126 126),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨Z287,Z1500,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),Z287⟩,⟨(R Z588 u44 44),(R u101 Z1932 101),Z3610,(R Z588 u44 44)⟩,⟨Z968,(R u50 Z2547 50),Z3875,Z968⟩,⟨(R u57 Z1239 57),Z2859,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1336,(R u121 Z2930 121),(R u1 Z37 1)⟩,⟨(R u42 Z469 42),Z1596,Z3325,(R u42 Z469 42)⟩,⟨Z718,(R u48 Z2026 48),Z3713,Z718⟩,⟨Z1041,Z2645,(R (R Z3966 u32 32) u96 96),Z1041⟩⟩,⟨⟨(R u65 Z116 65),Z1384,(R u57 Z3014 57),(R u65 Z116 65)⟩,⟨Z513,(R u43 Z1774 43),Z3437,Z513⟩,⟨Z804,(R (R u43 (R Z2192 u41 41) 43) u44 44),Z3776,Z804⟩,⟨(R u85 Z1108 85),(R u124 Z2690 124),(R (R Z4067 u32 32) u96 96),(R u85 Z1108 85)⟩⟩,⟨⟨Z177,(R u124 Z1430 124),(R u124 Z3104 124),Z177⟩,⟨Z543,Z1867,Z3564,Z543⟩,⟨(R (R Z932 u81 81) u114 114),(R u43 Z2401 43),Z3828,(R (R Z932 u81 81) u114 114)⟩,⟨Z1189,Z2813,Z1189,Z1189⟩⟩,⟨⟨Z335,(R u62 Z1519 62),(R Z3235 u64 64),Z335⟩,⟨Z598,(R u37 Z1959 37),Z3642,Z598⟩,⟨Z972,(R (R u50 Z2562 50) u58 58),Z3879,Z972⟩,⟨(R u57 Z1251 57),(R Z2884 u64 64),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1340,(R u121 Z2936 121),(R u65 Z63 65)⟩,⟨(R u42 Z478 42),(R Z1603 u96 96),Z3333,(R u42 Z478 42)⟩,⟨Z734,(R u48 Z2031 48),Z3719,Z734⟩,⟨(R u85 Z1066 85),Z2653,(R (R Z4019 u32 32) u96 96),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1391,(R u124 (R u121 Z3029 121) 124),(R u65 Z129 65)⟩,⟨Z518,Z1797,Z3496,Z518⟩,⟨Z883,(R (R (R Z2271 u106 106) u107 107) u112 112),Z3783,Z883⟩,⟨(R u21 Z1133 21),Z2753,Z4110,(R u21 Z1133 21)⟩⟩,⟨⟨Z182,Z1447,(R u62 (R u57 Z3112 57) 62),Z182⟩,⟨Z555,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3570,Z555⟩,⟨Z943,(R u48 Z2444 48),Z3835,Z943⟩,⟨Z1214,(R Z2829 u53 53),Z1214,Z1214⟩⟩,⟨⟨Z403,Z1543,Z3258,Z403⟩,⟨Z613,(R u101 Z1985 101),Z3654,Z613⟩,⟨(R Z988 u81 81),Z2594,Z3883,(R Z988 u81 81)⟩,⟨(R u121 Z1274 121),Z2905,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1362,(R u121 Z2943 121),(R u65 Z69 65)⟩,⟨Z488,(R u50 (R u42 Z1726 42) 50),Z3341,Z488⟩,⟨Z775,Z2053,Z3756,Z775⟩,⟨(R u21 Z1080 21),(R u50 Z2660 50),Z4038,(R u21 Z1080 21)⟩⟩,⟨⟨Z149,Z1396,(R u124 Z3090 124),Z149⟩,⟨(R u43 Z525 43),Z1818,Z3512,(R u43 Z525 43)⟩,⟨(R u50 Z899 50),(R u48 (R u43 Z2383 43) 48),Z3789,(R u50 Z899 50)⟩,⟨(R u85 Z1156 85),(R u62 Z2768 62),Z4164,(R u85 Z1156 85)⟩⟩,⟨⟨Z186,(R u85 Z1475 85),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),Z186⟩,⟨Z566,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3577,Z566⟩,⟨Z954,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3866,Z954⟩,⟨Z1224,Z2849,Z1224,Z1224⟩⟩,⟨⟨(R u65 Z434 65),Z1566,Z3263,(R u65 Z434 65)⟩,⟨Z617,(R u101 Z1997 101),Z3665,Z617⟩,⟨Z1011,Z2618,(R (R Z3925 u32 32) u96 96),Z1011⟩,⟨Z1294,Z2910,Z1294,Z1294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1314 u58 58),(R u57 Z2925 57),(R u65 Z21 65)⟩,⟨(R u65 Z450 65),Z1591,Z3319,(R u65 Z450 65)⟩,⟨Z671,(R u48 Z2019 48),Z3708,Z671⟩,⟨Z1037,Z2642,Z3940,Z1037⟩⟩,⟨⟨(R u1 Z102 1),Z1367,(R u57 (R u43 Z3011 43) 57),(R u1 Z102 1)⟩,⟨Z502,Z1765,Z3432,Z502⟩,⟨(R u48 Z790 48),(R (R (R u42 (R Z2142 u41 41) 42) u46 46) u58 58),Z3763,(R u48 Z790 48)⟩,⟨(R u85 Z1104 85),(R u124 Z2681 124),Z4058,(R u85 Z1104 85)⟩⟩,⟨⟨Z174,(R u124 Z1424 124),(R u124 Z3101 124),Z174⟩,⟨Z533,Z1849,Z3524,Z533⟩,⟨Z921,(R u48 Z2391 48),Z3825,Z921⟩,⟨(R u85 Z1170 85),Z2806,(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z288,(R u62 Z1507 62),Z3211,Z288⟩,⟨(R Z589 u44 44),(R u101 Z1934 101),Z3612,(R Z589 u44 44)⟩,⟨Z969,(R u50 Z2548 50),Z3876,Z969⟩,⟨(R u57 Z1242 57),Z2862,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1337,(R u121 Z2931 121),(R u1 Z38 1)⟩,⟨(R u42 Z472 42),Z1597,Z3327,(R u42 Z472 42)⟩,⟨Z720,(R u48 Z2028 48),Z3715,Z720⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u50 Z2648 50),Z3977,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z117 65),Z1388,(R u57 (R u43 Z3015 43) 57),(R u65 Z117 65)⟩,⟨Z515,(R u43 Z1782 43),Z3439,Z515⟩,⟨Z805,(R (R u43 (R Z2193 u41 41) 43) u44 44),Z3778,Z805⟩,⟨Z1129,(R u124 Z2691 124),(R (R Z4072 u32 32) u96 96),Z1129⟩⟩,⟨⟨Z178,(R u124 Z1435 124),Z3105,Z178⟩,⟨Z544,Z1868,Z3566,Z544⟩,⟨(R (R Z934 u81 81) u114 114),Z2424,Z3829,(R (R Z934 u81 81) u114 114)⟩,⟨Z1194,Z2814,Z1194,Z1194⟩⟩,⟨⟨(R Z349 u69 69),(R u62 Z1520 62),(R Z3236 u64 64),(R Z349 u69 69)⟩,⟨Z600,(R u37 Z1961 37),Z3645,Z600⟩,⟨Z980,(R (R u50 Z2563 50) u58 58),Z3880,Z980⟩,⟨(R u121 Z1265 121),(R Z2885 u64 64),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1341,(R u121 Z2938 121),(R u65 Z64 65)⟩,⟨(R u42 Z479 42),Z1712,Z3335,(R u42 Z479 42)⟩,⟨Z743,Z2034,Z3721,Z743⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2654,Z4033,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z130 65),Z1392,(R u121 Z3036 121),(R u65 Z130 65)⟩,⟨(R u43 Z519 43),Z1801,Z3501,(R u43 Z519 43)⟩,⟨Z894,(R u101 Z2304 101),Z3784,Z894⟩,⟨(R u21 Z1140 21),(R u62 (R u50 Z2764 50) 62),Z4113,(R u21 Z1140 21)⟩⟩,⟨⟨Z183,(R u21 Z1449 21),(R u121 Z3143 121),Z183⟩,⟨(R Z560 u107 107),(R u101 Z1889 101),Z3572,(R Z560 u107 107)⟩,⟨Z944,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3841,Z944⟩,⟨Z1215,(R Z2830 u53 53),Z1215,Z1215⟩⟩,⟨⟨Z404,(R (R Z1548 u96 96) u126 126),Z3259,Z404⟩,⟨Z614,(R u101 Z1987 101),Z3656,Z614⟩,⟨Z989,Z2606,Z3885,Z989⟩,⟨(R u121 Z1277 121),Z2906,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1363,(R u121 Z2945 121),(R u65 Z70 65)⟩,⟨Z491,(R u50 (R u42 Z1729 42) 50),Z3351,Z491⟩,⟨Z777,Z2056,Z3758,Z777⟩,⟨(R u21 Z1081 21),(R u50 Z2663 50),Z4046,(R u21 Z1081 21)⟩⟩,⟨⟨Z155,Z1397,(R u124 Z3091 124),Z155⟩,⟨(R u43 Z528 43),(R Z1839 u44 44),Z3515,(R u43 Z528 43)⟩,⟨(R u50 Z901 50),(R u48 Z2386 48),Z3818,(R u50 Z901 50)⟩,⟨(R u85 Z1157 85),(R u62 (R u50 Z2770 50) 62),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z187,(R u85 Z1482 85),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z187⟩,⟨Z576,(R u37 Z1906 37),Z3578,Z576⟩,⟨Z956,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3868,Z956⟩,⟨Z1227,Z2850,Z1227,Z1227⟩⟩,⟨⟨(R u65 Z437 65),Z1570,(R u124 Z3295 124),(R u65 Z437 65)⟩,⟨Z645,(R u101 Z2000 101),Z3668,Z645⟩,⟨Z1013,Z2630,Z3928,Z1013⟩,⟨Z1300,(R u57 Z2919 57),Z1300,Z1300⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1331,(R u57 Z2927 57),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z459,Z1592,Z3321,Z459⟩,⟨Z683,(R u48 Z2022 48),Z3710,Z683⟩,⟨Z1039,Z2643,(R (R Z3946 u32 32) u96 96),Z1039⟩⟩,⟨⟨(R u1 Z103 1),Z1372,(R u57 Z3012 57),(R u1 Z103 1)⟩,⟨(R Z507 u106 106),(R u43 Z1770 43),Z3433,(R Z507 u106 106)⟩,⟨(R u48 Z792 48),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3764,(R u48 Z792 48)⟩,⟨(R u85 Z1106 85),(R u124 Z2682 124),Z4061,(R u85 Z1106 85)⟩⟩,⟨⟨Z175,Z1428,(R u124 Z3102 124),Z175⟩,⟨Z539,Z1853,Z3525,Z539⟩,⟨Z923,(R u48 Z2392 48),Z3826,Z923⟩,⟨Z1182,Z2811,Z1182,Z1182⟩⟩,⟨⟨Z331,(R u62 Z1510 62),(R Z3232 u64 64),Z331⟩,⟨(R Z590 u44 44),(R u101 Z1938 101),Z3613,(R Z590 u44 44)⟩,⟨Z970,(R u50 Z2553 50),Z3877,Z970⟩,⟨(R u57 Z1245 57),(R Z2880 u64 64),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1338,(R u121 Z2932 121),(R u1 Z42 1)⟩,⟨(R u42 Z474 42),Z1598,Z3328,(R u42 Z474 42)⟩,⟨Z724,(R u48 Z2029 48),Z3716,Z724⟩,⟨(R u85 Z1060 85),(R u50 Z2650 50),Z4017,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1389,(R u124 (R u121 Z3026 121) 124),(R u65 Z118 65)⟩,⟨(R u43 Z516 43),(R u43 Z1785 43),Z3458,(R u43 Z516 43)⟩,⟨Z808,(R (R u43 (R Z2194 u41 41) 43) u44 44),Z3780,Z808⟩,⟨(R u21 Z1130 21),Z2692,(R (R Z4075 u32 32) u96 96),(R u21 Z1130 21)⟩⟩,⟨⟨Z180,(R u124 Z1436 124),(R u62 (R u57 Z3106 57) 62),Z180⟩,⟨Z546,Z1869,Z3568,Z546⟩,⟨Z936,Z2428,Z3830,Z936⟩,⟨Z1195,Z2823,Z1195,Z1195⟩⟩,⟨⟨Z400,(R Z1521 u32 32),Z3241,Z400⟩,⟨Z606,(R u37 Z1969 37),Z3651,Z606⟩,⟨Z982,(R (R u50 Z2565 50) u58 58),Z3881,Z982⟩,⟨(R u121 Z1268 121),Z2893,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1347,(R u121 Z2939 121),(R u65 Z65 65)⟩,⟨Z480,(R u42 Z1723 42),Z3337,Z480⟩,⟨Z772,Z2044,Z3722,Z772⟩,⟨Z1076,Z2657,Z4034,Z1076⟩⟩,⟨⟨Z139,Z1393,(R u121 Z3038 121),Z139⟩,⟨(R u43 Z521 43),(R (R Z1813 u97 97) u107 107),Z3508,(R u43 Z521 43)⟩,⟨(R u50 Z896 50),(R u101 Z2317 101),Z3786,(R u50 Z896 50)⟩,⟨(R u21 Z1142 21),(R u50 Z2765 50),Z4150,(R u21 Z1142 21)⟩⟩,⟨⟨Z184,(R u21 Z1452 21),(R u121 Z3144 121),Z184⟩,⟨(R Z562 u107 107),(R u101 Z1891 101),Z3574,(R Z562 u107 107)⟩,⟨Z945,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3854,Z945⟩,⟨Z1218,Z2837,Z1218,Z1218⟩⟩,⟨⟨Z405,(R (R Z1550 u96 96) u126 126),Z3260,Z405⟩,⟨Z615,(R u101 Z1995 101),Z3661,Z615⟩,⟨Z990,Z2615,(R (R Z3903 u32 32) u96 96),Z990⟩,⟨(R Z1282 u81 81),Z2907,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨Z88,Z1364,(R u124 (R u121 Z2976 121) 124),Z88⟩,⟨Z496,(R u50 (R u42 Z1732 42) 50),Z3380,Z496⟩,⟨(R u48 Z781 48),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u46 46) u58 58),Z3759,(R u48 Z781 48)⟩,⟨(R u21 Z1082 21),Z2666,Z4049,(R u21 Z1082 21)⟩⟩,⟨⟨Z158,Z1402,(R u124 Z3097 124),Z158⟩,⟨(R u43 Z530 43),(R Z1842 u44 44),Z3517,(R u43 Z530 43)⟩,⟨(R u50 Z903 50),(R u48 (R u43 Z2387 43) 48),Z3820,(R u50 Z903 50)⟩,⟨(R u85 Z1159 85),(R u62 (R u50 Z2771 50) 62),(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1488 85),(R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64),(R Z270 u5 5)⟩,⟨Z577,(R u37 Z1908 37),Z3579,Z577⟩,⟨(R Z957 u17 17),(R u57 (R u50 Z2490 50) 57),Z3873,(R Z957 u17 17)⟩,⟨(R Z1232 u96 96),(R Z2855 u117 117),(R Z1232 u96 96),(R Z1232 u96 96)⟩⟩,⟨⟨(R u65 Z441 65),Z1571,(R (R (R Z3314 u96 96) u112 112) u126 126),(R u65 Z441 65)⟩,⟨Z647,Z2009,Z3670,Z647⟩,⟨Z1014,Z2636,Z3933,Z1014⟩,⟨(R Z1310 u58 58),(R u57 Z2920 57),(R Z1310 u58 58),(R Z1310 u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
