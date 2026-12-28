import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2666762 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 114362699776136) (lf 9663963152) (lf 9518817198302440767492)) (node (lf 99516339626131) (lf 1135030266232520908) (lf 688163) (lf 99516339626131)) (node (lf 88521357598865) (lf 8389566517) (lf 1884360) (lf 88521357598865)) (node (lf 11437260579116744491030) (lf 3309867) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 1105927) (lf 7449747535) (lf 86871619387416) (lf 1105927)) (node (lf 10671546503) (lf 53332555800609) (lf 13087703092) (lf 10671546503)) (node (lf 3691307015) (lf 14020088513050675347548) (lf 138553498501216) (lf 3691307015)) (node (lf 35738221977629) (lf 3440961) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 110510650499205) (lf 132505178546321) (lf 86871887822876) (lf 110510650499205)) (node (lf 981886983952621714) (lf 909419) (lf 12214689846) (lf 981886983952621714)) (node (lf 7315365933) (lf 2089201) (lf 7315365933) (lf 7315365933)) (node (lf 69823350956063) (lf 3539285) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 12013756563) (lf 14899789974) (lf 13087522846) (lf 12013756563)) (node (lf 122608365592719) (lf 1007733) (lf 1638467) (lf 122608365592719)) (node (lf 3691421747) (lf 3547567) (lf 3691421747) (lf 3691421747)) (node (lf 1859779) (lf 3449251) (lf 1859779) (lf 1859779)))) (node (node (node (lf 1597573) (lf 1794253) (lf 9664200720) (lf 1597573)) (node (lf 17044108140563) (lf 69825498701903) (lf 1884195) (lf 17044108140563)) (node (lf 417827) (lf 8523800631) (lf 17047289982) (lf 417827)) (node (lf 12282290327) (lf 3424565) (lf 12282290327) (lf 12282290327))) (node (node (lf 11208302727) (lf 14966989007) (lf 100065759117336) (lf 11208302727)) (node (lf 1253401) (lf 12986944727638820388896) (lf 15436513332) (lf 1253401)) (node (lf 3288653861) (lf 14020088509751603462204) (lf 1966310) (lf 3288653861)) (node (lf 68723570810909) (lf 3162443) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 86321394720901) (lf 5704933395) (lf 13423050780) (lf 86321394720901)) (node (lf 51129237069845) (lf 1925347) (lf 139650191573046) (lf 51129237069845)) (node (lf 11879702695) (lf 1974497) (lf 11879702695) (lf 11879702695)) (node (lf 140200551866551) (lf 3408225) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 46730922074131) (lf 14832853203) (lf 16107421726) (lf 46730922074131)) (node (lf 1318945) (lf 974931) (lf 15033172035) (lf 1318945)) (node (lf 12550840499) (lf 3375385) (lf 12550840499) (lf 12550840499)) (node (lf 112713432342661) (lf 3391869) (lf 112713432342661) (lf 112713432342661)))) (node (node (node (lf 1335443) (lf 7315529805) (lf 123154966773776) (lf 1335443)) (node (lf 30238247673863) (lf 15101321423) (lf 1966243) (lf 30238247673863)) (node (lf 1859747) (lf 8389615675) (lf 1925204) (lf 1859747)) (node (lf 1482905) (lf 3408183) (lf 1482905) (lf 1482905))) (node (node (lf 1122313) (lf 123709085573321) (lf 13423018008) (lf 1122313)) (node (lf 10268893333) (lf 892997) (lf 139650057355316) (lf 10268893333)) (node (lf 401417) (lf 14093884496544902529086) (lf 1966315) (lf 401417)) (node (lf 139100905971869) (lf 3342667) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 9961593105863934074886) (lf 102762974726248130400632900) (lf 16107405340) (lf 9961593105863934074886)) (node (lf 85837127663781805736280076) (lf 1080994218401956012) (lf 688192) (lf 85837127663781805736280076)) (node (lf 16040452263) (lf 3252619) (lf 16040452263) (lf 16040452263)) (node (lf 1441187619047604256) (lf 3539297) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 29139004497941) (lf 53332555767885) (lf 12080930868) (lf 29139004497941)) (node (lf 53328528777241) (lf 679987) (lf 1966147) (lf 53328528777241)) (node (lf 1482805) (lf 3522841) (lf 1482805) (lf 1482805)) (node (lf 15503794375) (lf 3359103) (lf 15503794375) (lf 15503794375)))) (node (node (node (lf 11074117765) (lf 14832771277) (lf 16107307024) (lf 11074117765)) (node (lf 10268893319) (lf 17114587295) (lf 17046986878) (lf 10268893319)) (node (lf 3557138469) (lf 17114816731) (lf 15436873824) (lf 3557138469)) (node (lf 1548349) (lf 3522875) (lf 1548349) (lf 1548349))) (node (node (lf 84122371432583) (lf 123709085556937) (lf 10201423896) (lf 84122371432583)) (node (lf 10404369013426501148690) (lf 130857387704486) (lf 13423263798) (lf 10404369013426501148690)) (node (lf 1925295) (lf 115457101795695841518534718) (lf 16913399932) (lf 1925295)) (node (lf 35738356211743) (lf 3293521) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 1187857) (lf 14967005383) (lf 10940039198) (lf 1187857)) (node (lf 8117414157133615890572) (lf 9372026984762365821102) (lf 1925184) (lf 8117414157133615890572)) (node (lf 4362477585) (lf 3350935) (lf 4362477585) (lf 4362477585)) (node (lf 811075) (lf 3342703) (lf 811075) (lf 811075))) (node (node (lf 29139004465157) (lf 68725718556749) (lf 1335360) (lf 29139004465157)) (node (lf 53330676293657) (lf 1859795) (lf 17046683715) (lf 53330676293657)) (node (lf 11363716796102272647188) (lf 3522847) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15503777927) (lf 3506559) (lf 15503777927) (lf 15503777927))))) (node (node (node (node (lf 1106053) (lf 745549) (lf 10939924496) (lf 1106053)) (node (lf 86321931657349) (lf 1826911) (lf 1335380) (lf 86321931657349)) (node (lf 88521223381137) (lf 958549) (lf 1638507) (lf 88521223381137)) (node (lf 11437512784544503578662) (lf 3326251) (lf 11437512784544503578662) (lf 11437512784544503578662))) (node (node (lf 2617368583) (lf 5436465167) (lf 10200834072) (lf 2617368583)) (node (lf 12282224791) (lf 12986944728738600517664) (lf 13423247412) (lf 12282224791)) (node (lf 127005875298439) (lf 14020088513050675347516) (lf 139653010145376) (lf 127005875298439)) (node (lf 68723839311925) (lf 3506497) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 110511187370117) (lf 8855446076609906966672) (lf 98966515908636) (lf 110511187370117)) (node (lf 1286173) (lf 1007723) (lf 15772074038) (lf 1286173)) (node (lf 11611185293) (lf 2089185) (lf 11611185293) (lf 11611185293)) (node (lf 69823216672815) (lf 3293535) (lf 69823216672815) (lf 69823216672815))) (node (node (lf 7748434236364146507923) (lf 53332287332377) (lf 10603888670) (lf 7748434236364146507923)) (node (lf 7010483411371519295630) (lf 958547) (lf 1638595) (lf 7010483411371519295630)) (node (lf 3959857203) (lf 3383707) (lf 3959857203) (lf 3959857203)) (node (lf 1613893) (lf 3187075) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1204359) (lf 1794255) (lf 9664225296) (lf 1204359)) (node (lf 30238247673875) (lf 69825498701855) (lf 1884323) (lf 30238247673875)) (node (lf 811043) (lf 2056315) (lf 15033172052) (lf 811043)) (node (lf 855784546461073558) (lf 3506485) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 13355786375) (lf 16040730831) (lf 10201071640) (lf 13355786375)) (node (lf 10330573015638421454868) (lf 15101321425) (lf 12080472116) (lf 10330573015638421454868)) (node (lf 3288653833) (lf 1139548160517701820) (lf 16913318012) (lf 3288653833)) (node (lf 95509714816837451367415836) (lf 3195211) (lf 95509714816837451367415836) (lf 95509714816837451367415836))) (node (node (lf 95118293082253) (lf 1794259) (lf 10469670940) (lf 95118293082253)) (node (lf 51129505521685) (lf 1941613) (lf 548928) (lf 51129505521685)) (node (lf 16040468655) (lf 139654890127584) (lf 16040468655) (lf 16040468655)) (node (lf 105015642808479) (lf 3440993) (lf 105015642808479) (lf 105015642808479))) (node (node (lf 29139004465171) (lf 16846151899) (lf 138549069316126) (lf 29139004465171)) (node (lf 35736342749213) (lf 974899) (lf 15033983072) (lf 35736342749213)) (node (lf 12148170899) (lf 3408153) (lf 12148170899) (lf 12148170899)) (node (lf 112163408068740) (lf 3416479) (lf 112163408068740) (lf 112163408068740)))) (node (node (node (lf 1597587) (lf 5436448781) (lf 15436218384) (lf 1597587)) (node (lf 10256524826167014998022) (lf 15101321375) (lf 16912449571) (lf 10256524826167014998022)) (node (lf 3557138469) (lf 8523833435) (lf 1966164) (lf 3557138469)) (node (lf 12215287960) (lf 3424567) (lf 12215287960) (lf 12215287960))) (node (node (lf 1677795335) (lf 132505178595529) (lf 10201235480) (lf 1677795335)) (node (lf 10805780631) (lf 127008828350631) (lf 12214337590) (lf 10805780631)) (node (lf 10994736881380318609442) (lf 14093884496544902398014) (lf 16912449643) (lf 10994736881380318609442)) (node (lf 1135011022429913260) (lf 3178833) (lf 1135011022429913260) (lf 1135011022429913260))) (node (node (lf 87420906365063) (lf 102762089264516544363790356) (lf 138548935098396) (lf 87420906365063)) (node (lf 6936696433977169445004) (lf 1957999) (lf 15033172032) (lf 6936696433977169445004)) (node (lf 16040452239) (lf 3260675) (lf 16040452239) (lf 16040452239)) (node (lf 1441187618913386528) (lf 3211631) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 46731190542357) (lf 68725987057749) (lf 12214255651) (lf 46731190542357)) (node (lf 53330676293661) (lf 111830139851395718072385586) (lf 1966275) (lf 53330676293661)) (node (lf 11363464594523139899412) (lf 3293467) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 13490512007) (lf 3383707) (lf 13490512007) (lf 13490512007)))) (node (node (node (lf 13221601413) (lf 13758931085) (lf 138548129792016) (lf 13221601413)) (node (lf 12282175639) (lf 9371954918371161129118) (lf 100067638165556) (lf 12282175639)) (node (lf 94569074278532) (lf 17114816699) (lf 15033262176) (lf 94569074278532)) (node (lf 35738222026805) (lf 3277117) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 110510650499207) (lf 132505178579145) (lf 16107372568) (lf 110510650499207)) (node (lf 87421711769747) (lf 127008761233574) (lf 12214501430) (lf 87421711769747)) (node (lf 1053944579064430754) (lf 17114816735) (lf 17047617662) (lf 1053944579064430754)) (node (lf 69823350956087) (lf 3391829) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 7674566190327676371080) (lf 14899888326) (lf 98966650126366) (lf 7674566190327676371080)) (node (lf 52231030431771) (lf 16175194321) (lf 1966144) (lf 52231030431771)) (node (lf 132503030849681) (lf 3416479) (lf 132503030849681) (lf 132503030849681)) (node (lf 1614019) (lf 3359091) (lf 1614019) (lf 1614019))) (node (node (lf 46732801187861) (lf 68725718556701) (lf 1597603) (lf 46732801187861)) (node (lf 53330676293649) (lf 137454121795762) (lf 17047249022) (lf 53330676293649)) (node (lf 11363716799950764670996) (lf 3195179) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 114362699792580) (lf 3539327) (lf 114362699792580) (lf 114362699792580))))) (node (node (node (node (lf 1204357) (lf 12175328519692063703106) (lf 98965710602256) (lf 1204357)) (node (lf 99516339626117) (lf 69825498701915) (lf 15033172003) (lf 99516339626117)) (node (lf 303139) (lf 958517) (lf 1966280) (lf 303139)) (node (lf 11437512784544503578646) (lf 3375413) (lf 11437512784544503578646) (lf 11437512784544503578646))) (node (node (lf 2617434119) (lf 7449862223) (lf 10939990040) (lf 2617434119)) (node (lf 12282159239) (lf 12986944728738600452128) (lf 12080283700) (lf 12282159239)) (node (lf 819750800901554310) (lf 14020088513050675216444) (lf 1884267) (lf 819750800901554310)) (node (lf 68723839311917) (lf 3522881) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 110511187435657) (lf 1728595) (lf 100066027552796) (lf 110511187435657)) (node (lf 18143888236565) (lf 1941739) (lf 16107618358) (lf 18143888236565)) (node (lf 1433647) (lf 2072817) (lf 1433647) (lf 1433647)) (node (lf 69823216672799) (lf 3318163) (lf 69823216672799) (lf 69823216672799))) (node (node (lf 1220629) (lf 6376104027) (lf 123155906297886) (lf 1220629)) (node (lf 8191210140627843072142) (lf 958515) (lf 688195) (lf 8191210140627843072142)) (node (lf 3959873587) (lf 3293455) (lf 3959873587) (lf 3959873587)) (node (lf 5704884293) (lf 3219847) (lf 5704884293) (lf 5704884293)))) (node (node (node (lf 1335431) (lf 1053962173398220994) (lf 13087408144) (lf 1335431)) (node (lf 17044108140551) (lf 12913288357382577569822) (lf 1925283) (lf 17044108140551)) (node (lf 1351843) (lf 8523849851) (lf 1884244) (lf 1351843)) (node (lf 1499317) (lf 3522869) (lf 1499317) (lf 1499317))) (node (node (lf 11208417415) (lf 1712209) (lf 10201096216) (lf 11208417415)) (node (lf 10330573015638421454856) (lf 15101321377) (lf 16107601972) (lf 10330573015638421454856)) (node (lf 401447) (lf 2089087) (lf 17047535742) (lf 401447)) (node (lf 103916399665309) (lf 3244363) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 112710479126669) (lf 1728659) (lf 123155772080156) (lf 112710479126669)) (node (lf 51131384569877) (lf 8389501005) (lf 1597504) (lf 51131384569877)) (node (lf 12819226791) (lf 3195139) (lf 12819226791) (lf 12819226791)) (node (lf 1441187619047702576) (lf 3490145) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 46732801122323) (lf 9224371956933029675162) (lf 139648580960286) (lf 46732801122323)) (node (lf 53328528793625) (lf 1007699) (lf 1884227) (lf 53328528793625)) (node (lf 12282388627) (lf 3424537) (lf 12282388627) (lf 12282388627)) (node (lf 13893181639) (lf 3441021) (lf 13893181639) (lf 13893181639)))) (node (node (node (lf 873787397950718084) (lf 7315628109) (lf 9664552976) (lf 873787397950718084)) (node (lf 10268893331) (lf 14967070879) (lf 16912769148) (lf 10268893331)) (node (lf 3557072901) (lf 8523833403) (lf 16912449620) (lf 3557072901)) (node (lf 4228341787) (lf 3522871) (lf 4228341787) (lf 4228341787))) (node (node (lf 1677795333) (lf 114912858284177) (lf 123155503644696) (lf 1677795333)) (node (lf 10268893321) (lf 131407143297191) (lf 12214362166) (lf 10268893321)) (node (lf 1433773) (lf 14093884496544365527102) (lf 17046683755) (lf 1433773)) (node (lf 35738356244511) (lf 3211601) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 96217938927759) (lf 102762974726248130400632852) (lf 139648446742556) (lf 96217938927759)) (node (lf 8117414157133615939732) (lf 1648378493627121710) (lf 1884224) (lf 8117414157133615939732)) (node (lf 4362477615) (lf 3293443) (lf 4362477615) (lf 4362477615)) (node (lf 565315) (lf 3285391) (lf 565315) (lf 565315))) (node (node (lf 46730922074117) (lf 53332555767837) (lf 12215148598) (lf 46730922074117)) (node (lf 35736342700049) (lf 2056403) (lf 16912449603) (lf 35736342700049)) (node (lf 11363716799950764785700) (lf 3522845) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 127007083520135) (lf 3408255) (lf 127007083520135) (lf 127007083520135)))) (node (node (node (lf 13221666949) (lf 14832738445) (lf 139647641436176) (lf 13221666949)) (node (lf 10671546515) (lf 1843297) (lf 12080119860) (lf 10671546515)) (node (lf 1368103) (lf 9372081034554964132026) (lf 15772418144) (lf 1368103)) (node (lf 68723839311931) (lf 3375425) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 110511187370119) (lf 114912724066449) (lf 138548666662936) (lf 110511187370119)) (node (lf 120407194837147) (lf 130857387475110) (lf 123157516910646) (lf 120407194837147)) (node (lf 4094042157) (lf 1148555359906676926) (lf 139654889193596) (lf 4094042157)) (node (lf 35738356146207) (lf 3424597) (lf 35738356146207) (lf 35738356146207))) (node (node (lf 7674638256168252850316) (lf 14899888278) (lf 100066161770526) (lf 7674638256168252850316)) (node (lf 86441664369572614550765582) (lf 1085498367919390896) (lf 16912449600) (lf 86441664369572614550765582)) (node (lf 132503030833297) (lf 3449251) (lf 132503030833297) (lf 132503030833297)) (node (lf 1630403) (lf 3391859) (lf 1630403) (lf 1630403))) (node (node (lf 46732801122309) (lf 139103053766813) (lf 1638435) (lf 46732801122309)) (node (lf 88521357631641) (lf 1024117) (lf 1638484) (lf 88521357631641)) (node (lf 846776247694688404) (lf 3244331) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 110514207752328) (lf 83572547584016) (lf 110514207752328) (lf 110514207752328))))) (node (node (node (node (lf 1335429) (lf 1695949) (lf 100065222246416) (lf 1335429)) (node (lf 1237015) (lf 53332690034719) (lf 15033720928) (lf 1237015)) (node (lf 319523) (lf 7852433461) (lf 16913072252) (lf 319523)) (node (lf 11437512784544503480342) (lf 3391797) (lf 11437512784544503480342) (lf 11437512784544503480342))) (node (node (lf 10134560903) (lf 7449731087) (lf 98966247473176) (lf 10134560903)) (node (lf 6715326495144419672198) (lf 12986944728738332016672) (lf 123157382692916) (lf 6715326495144419672198)) (node (lf 1035923583015338118) (lf 14020088513050138345532) (lf 1925350) (lf 1035923583015338118)) (node (lf 68723839311901) (lf 3547567) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 684626317392527492) (lf 6107603027) (lf 10469507100) (lf 684626317392527492)) (node (lf 51129505521691) (lf 1958123) (lf 138550679928886) (lf 51129505521691)) (node (lf 7449468943) (lf 2072801) (lf 7449468943) (lf 7449468943)) (node (lf 105015911309471) (lf 3375457) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 15944596496403) (lf 14967087323) (lf 15436333086) (lf 15944596496403)) (node (lf 8191210140077751713934) (lf 1007735) (lf 1597524) (lf 8191210140077751713934)) (node (lf 3691405331) (lf 3277079) (lf 3691405331) (lf 3691405331)) (node (lf 5704818693) (lf 3375485) (lf 5704818693) (lf 5704818693)))) (node (node (node (lf 1597575) (lf 5436448837) (lf 9664364560) (lf 1597575)) (node (lf 30238650343447) (lf 15101321435) (lf 1966115) (lf 30238650343447)) (node (lf 1368227) (lf 8389615707) (lf 876628) (lf 1368227)) (node (lf 1499289) (lf 3359031) (lf 1499289) (lf 1499289))) (node (node (lf 13356032135) (lf 1513254010252525584) (lf 13087473688) (lf 13356032135)) (node (lf 10330573015638421438472) (lf 15101305041) (lf 138550545711156) (lf 10330573015638421438472)) (node (lf 319497) (lf 14093884496544902529118) (lf 1966187) (lf 319497)) (node (lf 103915996946589) (lf 3293515) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 112710479093893) (lf 46734814781461) (lf 15436316700) (lf 112710479093893)) (node (lf 85837127663781805736280084) (lf 8389500973) (lf 1638464) (lf 85837127663781805736280084)) (node (lf 11745419407) (lf 3227907) (lf 11745419407) (lf 11745419407)) (node (lf 1441187619047702560) (lf 3514795) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 15944596496389) (lf 53332555817045) (lf 12080021539) (lf 15944596496389)) (node (lf 53330676293663) (lf 1007667) (lf 1884355) (lf 53330676293663)) (node (lf 6863008549520194945170) (lf 3490073) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 127007486189767) (lf 3539325) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 13221568645) (lf 14027432133) (lf 15771762704) (lf 13221568645)) (node (lf 10671562903) (lf 14966972575) (lf 17046683683) (lf 10671562903)) (node (lf 434213) (lf 16980599003) (lf 17046683732) (lf 434213)) (node (lf 94905178124558541550665754) (lf 3359035) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 1677860873) (lf 132505178595473) (lf 15436283928) (lf 1677860873)) (node (lf 720660063086346376) (lf 130857387704518) (lf 13087719478) (lf 720660063086346376)) (node (lf 1532079) (lf 14093884494345342271550) (lf 17047576702) (lf 1532079)) (node (lf 69823350956091) (lf 3244369) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 113810124972175) (lf 102762974726248130400518164) (lf 10603487262) (lf 113810124972175)) (node (lf 8117414155484147122316) (lf 132507192058063) (lf 876608) (lf 8117414155484147122316)) (node (lf 4362477613) (lf 3326211) (lf 4362477613) (lf 4362477613)) (node (lf 680003) (lf 3309935) (lf 680003) (lf 680003))) (node (node (lf 46732801155093) (lf 68725987057693) (lf 524323) (lf 46732801155093)) (node (lf 53328528744465) (lf 2056371) (lf 16913031292) (lf 53328528744465)) (node (lf 11363716799950764785684) (lf 3359007) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 15503843527) (lf 3441023) (lf 15503843527) (lf 15503843527)))) (node (node (node (lf 13221798021) (lf 6376005711) (lf 85772107743256) (lf 13221798021)) (node (lf 12282159251) (lf 53332690051105) (lf 12080144436) (lf 12282159251)) (node (lf 3691372583) (lf 2072701) (lf 16107962464) (lf 3691372583)) (node (lf 35738221977645) (lf 3408193) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 84122371432581) (lf 132506252353737) (lf 139648178307096) (lf 84122371432581)) (node (lf 981886983818403986) (lf 893035) (lf 15436529718) (lf 981886983818403986)) (node (lf 7315267629) (lf 2089213) (lf 7315267629) (lf 7315267629)) (node (lf 69823350956079) (lf 3490133) (lf 69823350956079) (lf 69823350956079))) (node (node (lf 7674638256168252833928) (lf 14094483606) (lf 10603724830) (lf 7674638256168252833928)) (node (lf 122606352326811) (lf 974965) (lf 17046683712) (lf 122606352326811)) (node (lf 1466419) (lf 3514795) (lf 1466419) (lf 1466419)) (node (lf 1728707) (lf 3252619) (lf 1728707) (lf 1728707))) (node (node (lf 86321931657363) (lf 139103053652125) (lf 1638563) (lf 86321931657363)) (node (lf 88521357631633) (lf 8389566549) (lf 15034024032) (lf 88521357631633)) (node (lf 1499191) (lf 3260715) (lf 1499191) (lf 1499191)) (node (lf 114362699792520) (lf 86871082516496) (lf 114362699792520) (lf 114362699792520))))))
set_option maxRecDepth 65536 in
private def p2666762 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14fe07581b9039d 0x150601c803f0029 0x150e1b683e10795 0x7142a2c30d0665) (w 0xbb412845478612 0xbb419945498642 0xfcc1c7454b85d2 0x151a2a7c3690a9b)) (q (w 0xfac1f445518516 0xc842aac3c90aa7 0x47c0c145578546 0xd441be81330386) (w 0x70e1848001069e 0x35410e82670419 0x25c12e40d581a6 0x15661f983f0843b))) (q (q (w 0xfac1cf455b87ce 0xeae1f283aa8abb 0xfc42afc3f3078d 0xbca2b1c2a70ac3) (w 0xe221edc36307b6 0x15341c2456587c2 0x15a61f583ba8acf 0xf3c1e6456b8792)) (q (w 0x15be2ae83868adb 0xef22b8c1f104bd 0x7cc130457387c2 0x6ec19945758532) (w 0x15e61f9839c8aef 0x38a2bdc54d0739 0xb940b9457d81fa 0x15ec0e8417382f6)))) (q (q (q (w 0xe041e283ae82f7 0x95a172c133040a 0xe0a129c25305c6 0x87212bc13306b2) (w 0x15842a3421d8532 0x85c0ff42e3854a 0xfac1c3421783fa 0x15fe2b582a88707)) (q (w 0xfc22c0c1f304bd 0xa4c13045798af2 0xc4e18983328527 0x521c0c3810265) (w 0x522c1c099012a 0x73a22cc45908c2 0x15941f644618af6 0x15ee0f884fc8acb))) (q (q (w 0x11405b458584c6 0x9ac19d831c8b0f 0x1502135c139026e 0x15341f3431d8176) (w 0x16261a085128a83 0xd8c1f885510a2e 0x3bc0dc81cf073a 0x162e25181a308c6)) (q (w 0xa6410e82f50679 0x73c1508324843b 0xe3c1f9839d07ce 0xc340dd83090306) (w 0x68c2c5821d0a2e 0x64428384a30602 0x15040c142a18866 0xc340dd8309064a))))) (q (q (q (q (w 0x14241a085048a83 0x64425181a30a82 0x141c21882ff04e6 0x64421842a18542) (w 0x53415081610946 0x474087817f024a 0x63421442a1805e 0x64424d458b884e)) (q (w 0x12ea2c5c58b031e 0x12e22c6c433031e 0xa84218858f831e 0x16461a285048543) (w 0xbbc12e82830aed 0xfc40c38183010e 0x7441ce8363071e 0xa822c9c1bb0612))) (q (q (w 0x6ec0c142a18b22 0x20c03f80148b2b 0x7c415084ce8b2f 0x60a150c2b50b0a) (w 0x118618481bb08c2 0x73c2aec55d07d1 0x16660d185408b0b 0x166e0d080f308c1)) (q (w 0xb5410283ab07a5 0xfdc1f083928757 0x167e19981830b3b 0xdf41efc3df069d) (w 0xf7c1d645a18002 0xc921efc2050002 0x157c1c745558aaa 0x2f413e826c8abf)))) (q (q (q (w 0x168e0b0818284db 0xd641ab45a58612 0xfdc16a833086af 0x60c144839306ba) (w 0x10c21acc3090b3e 0x6ec2d245a783e2 0x16a60dd859e8b4b 0xc2414581c50b3d)) (q (w 0xf9c19245ab861a 0x16be17882508b5b 0x73a2d8c5850649 0x16d60bb85b38ade) (w 0x4922aac5550545 0xd841b845b78292 0x16e60f884b886e3 0x9522ddc0730885))) (q (q (w 0xfb41df832505da 0xe241c5835d06be 0xd441a7800085db 0xbb617f82ec869f) (w 0xbc41ae83bd04a9 0xbb4192817707da 0xdc056435185fe 0xef42d781828713)) (q (w 0xfb41b1835d071e 0x68c1a8438b87ce 0x9cc251835180ee 0x67412b83d8877f) (w 0x8b416582dc8b5f 0xfb4165c2a90642 0xef41ad835d0792 0xb7613982ff0776)))))) (q (q (q (q (q (w 0x11841ac81570b5d 0x11f425c81bb0b26 0x94412282f10a06 0x3e416e827305fe) (w 0x21c0554359861a 0xa0c1b1825d06d2 0x6ec0c1859f071e 0xba4178824f0b72)) (q (w 0xf9c165424f848a 0xba613982ff078e 0x41e983e50699 0x24414482c105aa) (w 0x61c2bb83310212 0x12e40dd83090306 0xba41b1838f07e2 0x93c12a806900ea))) (q (q (w 0x52416e835903aa 0xefc0c68125028a 0xad4017811d021e 0xbfc0f8830d0542) (w 0xd2c2d380f904e6 0x52614e832d063e 0xd7c1f483cd0595 0xbfc1cf83a306b6)) (q (w 0xd841ca424f84e6 0xb760f884ce8597 0x4ca174c3610719 0x52416e434d8b42) (w 0xbb617681768293 0xbfc1a881a305de 0xbfc176435180ee 0xd6e1be813286b3)))) (q (q (q (w 0x14221aec1f10a09 0x7c41ae835f8682 0xd861d6820486bb 0x4ea0a4c14906b9) (w 0x111c0d6c1af035a 0xd0429c41af89b2 0xd1429d435d867e 0xdaa1bec35d0a7a)) (q (w 0xe1e057838707d6 0xe36183807702f1 0x16521cac3090b29 0x5ee18481bb02f6) (w 0x5ba1d6c0770b75 0xbbc2bb406180c2 0xd8c1c783f10b2a 0xc2407c82a7078e))) (q (q (w 0xd8e2bf825282df 0x61a1ddc3a103a1 0x16421dec309011e 0x3c422343bf83e2) (w 0xbbc19943cd81f2 0x15fe2b4836a87e3 0xef22c9c1f10a0d 0xefc2c943bd838a)) (q (w 0x4241c641498292 0x244056438d820a 0xdb61f0836c8b27 0x16da2cac0ab0742) (w 0xbac0c045a1821e 0x5242bd4181830e 0x61e0ae805c8293 0x15ee25783450959))))) (q (q (q (q (w 0x5222d3c1490322 0xc242d445af831e 0xc7405b45a982c2 0x106c18ec09701c6) (w 0x16de07780fb08d6 0xcdc153822105a9 0xf4c18e846b0516 0x106c099837b07ca)) (q (w 0x11840ac81570336 0x43c2cb85b703a2 0x14cc249802f03ba 0xe740dd830902c2) (w 0xfdc1c783f3078e 0x4742d2839307c2 0xc760b0859a8337 0x40c0e881590835))) (q (q (w 0xc74229819b01d2 0x4940a2814f029a 0x16941c783f3073a 0x43c08e84dd0376) (w 0x5241be84c7005e 0x169c2d783bf0542 0x6a403d82ec828b 0x6e42d1419b8602)) (q (w 0xbb62d981748353 0xc7618081a301de 0x974125824d017d 0x53407280e701fa) (w 0x43c0928137029e 0x166422f40bf805e 0x2fc073c45d02c2 0x52408e82830b5e)))) (q (q (q (w 0xe3e0a282730602 0xe4e22e85a908bd 0x15f422285a9088d 0xbec0af80610336) (w 0xe4c05f825904d6 0x49409b814f029a 0xc7c017810f023a 0x16bc139830d02e2)) (q (w 0x52415082b3071e 0x16a426840bf828a 0xc342d7811d0976 0x11820afc0bf028a) (w 0x5340d180e501d2 0x4942688161029e 0xa0c231818f0b1a 0x43c08e80bf02be))) (q (q (w 0x5140a480a9005e 0x57e04b8462817f 0x63c04b830101cd 0x5240af8273023a) (w 0x16aa05fc0bf028a 0x93c0e740e782c2 0x68c0e080ef0976 0x1684073834b0966)) (q (w 0x47418680bf031e 0xa8414e82b5005e 0x2fe0a2831f0292 0x5840dc81170639) (w 0x9dc0cd851681cf 0xbea07ec0fd08aa 0x394030825904d6 0x43c09b809701c6))))))) (q (q (q (q (q (q (w 0x5340a781710566 0x584073846d01fa 0x63c264812509be 0x524150802f021e) (w 0x2fe05f8145063e 0xc6c09281c90679 0x74a071c10f026e 0x13c06940e782b2)) (q (w 0xe440c081b90882 0x160c1f480c107d6 0x83404380b3012a 0xc2c18c825d064a) (w 0x6cc10e833d05ea 0x49409a8139029a 0xc7c087811d01c6 0x5841ac819b00ca))) (q (q (w 0xc040b8818f098a 0x11a2060c2730346 0xc042aa82e70352 0x35422040e38346) (w 0x38a06ac0e901de 0x6cc06a82a30abe 0x4d409b813900c2 0x66c032812505f6)) (q (w 0x4740bf816106b2 0xd040b8831f021e 0xcec14182730346 0x30414c82590b1e) (w 0x136c1a0802f03ba 0xd040f881f70b12 0xa8415a82b3017e 0x128a017c1450292)))) (q (q (q (w 0xbc0a481f10322 0x1860878124805f 0x95205fc59503a5 0xa4412d40c184f6) (w 0x92c147825a81ab 0x27c126825e81c7 0xae01582ba81fb 0xe92092c3570001)) (q (w 0xc341924135874e 0x4e61d38378826f 0x51626381a70889 0x52622880c10a71) (w 0x43400c81430235 0x46e0ed81ea8033 0xb62093c10f024d 0xb141684143858e))) (q (q (w 0x57e16082d4829b 0x6ba0cdc0a10ae9 0xc242bb41a988f2 0x30617f80c0835f) (w 0x70a0d9c3090b3d 0xd540004105820a 0x61a980008387 0x4ca0e4c37b0265)) (q (w 0xe5c0cb413386fe 0x65e1cc819683d7 0x81210ec3a90409 0xec4102424f875e) (w 0x9661ee82f2840b 0x7aa135c3f306ed 0xfac12c41eb87e6 0x9ee1e7836e84b3))))) (q (q (q (q (w 0x65a147c3a706e9 0xf8c10e4197874e 0x7261f281c8843b 0x4ca000c3d50001) (w 0xf141b2413387aa 0xace1e283728543 0xf0a15ac3c50771 0xf140e142c5878a)) (q (w 0x93e1e2824e8387 0x520efc1df0029 0x77400a41db83b6 0x7860f0801483bb) (w 0x52168c4e30029 0x133400a42d589ce 0xbce27b801485b3 0x5217ac4fb0029))) (q (q (w 0x12dc00a42fb89e6 0xc6627780148617 0x5218dc42f0029 0x128400a431d89d6) (w 0x5620680148677 0x832009c0130419 0x24106433d88f6 0x3e007820c8013)) (q (w 0x782106c48d0679 0x11fc16841e18222 0xb5624182d485a3 0xbca16cc47905b1) (w 0x126417a42f3892a 0xbee24882fa85eb 0xc62185c4750615 0x109418d43198916)))) (q (q (q (w 0xc76243831c8637 0x5219dc4710675 0x68c22940158806 0x69c221433d8342) (w 0x91c1ef43538346 0x15fc12942498492 0x9d40398355815e 0xd66045834e86af)) (q (w 0xcaa189c2850625 0x1340be814d05ee 0x6606c80190096 0x9b2143c2870545) (w 0x9b618b82950496 0x5ac126809d00c5 0x492031c0810176 0x2b403a80690122))) (q (q (w 0x1a40554081815e 0xcc09240bb8116 0x20605d8081006a 0xa1418985610545) (w 0x59c0c240bb84de 0xa1415141258116 0x9bc143416784de 0x1a404480aa82d7)) (q (w 0x15642a582548113 0xa8c1e483c70ad2 0x6ac099839a850f 0x102407f84468267) (w 0xbde14c825a8357 0x19e04580670155 0x22e0e2828b066d 0x24007801305b1)))))) (q (q (q (q (q (w 0x2400782f48627 0x10402f43658a6e 0x234056436f8092 0x2441ac408d8066) (w 0x11240f8844e86b3 0xdd613982a886e7 0xafc16183230a65 0xb0e161832086ef)) (q (w 0xc921bcc0a10b01 0x75412843118622 0x8741d941d583ae 0xafc161421d845e) (w 0x4f609e8328857f 0x2ba161c19d0621 0x922188c03500ea 0x75412a825303ca))) (q (q (w 0xa9c110832e8493 0x6dc0e7437b8512 0xdfe11182a6836f 0x73a1c7c01f03b5) (w 0x164a1c9c19d036a 0x4fc09e43978066 0x436086838e827b 0x98209fc0a30315)) (q (w 0xc4a0c5c0870506 0xd3c1db431389b2 0xdc124822f00d2 0xcca0eac1d50066) (w 0x4c0ee438f8512 0x83c10885488733 0xe6e1ec815e841f 0xc4404680890699)))) (q (q (q (w 0x55409a83710726 0x87c17243a582ae 0xa8c0b582c3041e 0xf041e883ef0552) (w 0x9cc0ab8155074a 0x6f40d2834c82d7 0xe4c188808d0112 0x4d41b881d103a6)) (q (w 0x83e13982a307a2 0xc84154821105c9 0xc3413981a506f6 0x150c056421182ce) (w 0x97c14180870546 0x6740db434d84b6 0x5540ab8380836f 0x65414682c5074b))) (q (q (w 0xa3c0e780d101b6 0x84c19483ef026a 0x87c17e8203059a 0xb0c0e440d1834e) (w 0x8bc2b983b507da 0xbf401a803703aa 0xb0c2ae81b681b7 0x2e403780ce832b)) (q (w 0xe9418782b30386 0xe5c03382c3064a 0xdc414785530a7e 0x69c1e883c9026a) (w 0x7cc052825e80cf 0xcdc173833480df 0x33e0e885790173 0x6ba0e4c1c30749))))) (q (q (q (q (w 0x15342ac818505de 0xa841eb815e83ab 0x47c17780510672 0x3741de81850046) (w 0xda4135854d0ab2 0xc240e2808f015a 0x1460f881fe8047 0x57e1de859d0aa1)) (q (w 0xa2c101c16b041d 0x6ec2c28136841f 0x74409583bc8427 0x141a095c1350596) (w 0xac4190428d868a 0xbc42b4855304a2 0x4bc0e8817b073e 0xc340dd83030262))) (q (q (w 0x5ee1af813184e6 0x204147c54f0249 0x2061b08205069e 0x12e427e817b0519) (w 0x74409281c882f7 0xfec09a82cb036e 0x4960dd83090a8a 0x5ee267818d02f5)) (q (w 0x5ec0e4c26309f9 0xa860c684b882f7 0xd04263820f0991 0x130425a8473068a) (w 0x224188834e8563 0x69c2d84089811a 0xa14127408d84ee 0x153c0c0424f8512)))) (q (q (q (w 0xa141b042b3815a 0xa3c05642c58512 0x6ca147c359069e 0xb141ad831502ca) (w 0xc240f381e5051e 0x202147c2b30122 0x2020f3c1e703ca 0xe2c1908075059a)) (q (w 0xc0c139830d06aa 0x2ec159809103ce 0x140c23e828d0612 0x49409940bb89c2) (w 0x60c188835702ca 0xb2c1b8828f039e 0xfec0aa8157026a 0x5bc11080b9019e))) (q (q (w 0xacc04880bb0512 0x1384281847d02e2 0xd0428481bb0612 0xa1c03a81248123) (w 0xf2c1bf80dc8177 0x2b41b4836d04d6 0x5641dd40cf811e 0x33c056802306da)) (q (w 0x8441924023811e 0xe8c2ac85530ada 0x4b40e8839d073e 0x141c139830d032a) (w 0x6ec048811f068a 0x13841a085090612 0x246181847d0a06 0x33e29b801306c9)))))))) (q (q (q (q (q (q (q (w 0x5ec27e8091099d 0xc3404640918542 0x4b609681d0824b 0x4ce056836d0742) (w 0xc4a05dc2730175 0x2420b7c295052e 0x202048c5050392 0x2060b382a304e2)) (q (w 0x97a0b3c2730545 0x3e4267417b83f2 0x7cc1cc40918122 0xa6c12d419583da) (w 0x11641038209049a 0x7ec01d80410236 0x90423381f100a2 0x726234829d0682))) (q (q (w 0xbf418681bb0119 0x7260e483fe811b 0xdb40c0812f0159 0x7441ce83a10a9a) (w 0x145c097c26302d6 0x125c0dc82fd011e 0xdf426484f90a6a 0x5ae1a0818d09be)) (q (w 0x88c11782b50701 0xa940b282cd059e 0x61406e82bf0642 0xb2c09c85530ada) (w 0x47c1fd83f507f2 0xc340af8547020e 0x714047828b05fa 0xc0c10741658612)))) (q (q (q (w 0x12d4260847304c6 0x83e25984bb098e 0x9cc09a812d09a1 0x57c2a3816507f6) (w 0x14aa096c1c50516 0x98c011803100a2 0xa2c09684dd0a2a 0xc0c101412d838a)) (q (w 0x106c205841504c6 0x9042048401081e 0x5ac145820f025a 0x2440e4818d068a) (w 0x4c00782fa825b 0x4bc289415f8a62 0x6e4278852f091e 0xdf426d82fd011e))) (q (q (w 0x22a047c32d098a 0xfec04082a70442 0xd4019812b07a2 0x123c28982630046) (w 0x71414584f10a5e 0x14ec26284db0612 0x634096808f006b 0x752040c0910392)) (q (w 0x7a4100408b8612 0x14a2096c23d0257 0x8d4004412f83e2 0x96c0ff82170496) (w 0x18c17d8041025e 0xd0429884510832 0x204048819b0532 0x2bc2bf80c082cb))))) (q (q (q (q (w 0x34410e80db048e 0x19c15182a9043e 0xc0c131815502ae 0x522033c07304e6) (w 0xe7c12e8569048a 0x19c05f81d3010e 0x98c1818073034e 0x123c26d851306ba)) (q (w 0xd0419684f10a5e 0x13140b280c3067e 0x2040c683410532 0x7b414b825a80cf) (w 0x3060b4817c817f 0x56c086813b035a 0x2141b7820102ba 0x11d4261830b0082))) (q (q (w 0xec0ff40c38482 0x90406181f301a3 0x7b411a81fe8187 0x21400c827f0012) (w 0x7f200cc1b10082 0xec06dc2170236 0x6418581f3021b 0x18c061834b04da)) (q (w 0x922061c4c301fe 0x15cc18880af0066 0xfbc1f6828906e2 0x51418681370aaa) (w 0x98c23984c1098e 0x111403982750606 0xcc1a284c48067 0x132420384bb0186)))) (q (q (q (w 0x634048829d0966 0xbca019c0670102 0x73c0d382fb068a 0xbd40dd808b073a) (w 0xa0c043809d05b2 0xbca061c25b04be 0x51616c82f5011a 0x76c08782bb0915)) (q (w 0x540f0824103f6 0x5260208216802b 0x596288840f0012 0x85c12084170011) (w 0x6ec045416983fe 0x10741b484090117 0x5a40188041015a 0xa54043816504c6))) (q (q (w 0x2fc12d825f0506 0x90402081fe817f 0xadc0a8806082cb 0x59420981698576) (w 0x5600a80bf05f2 0x2f40ad81ad01a5 0x2405ec0ff06de 0x90400385110896)) (q (w 0x14dc05e8364817f 0x34e120800708aa 0x6ec09881330565 0x4c405e84528263) (w 0x2414a825d010e 0x740f480070a4e 0x90402082010036 0x6c05f80d304c6)))))) (q (q (q (q (q (w 0x10410081e9003a 0x4ea05ec4130482 0x57400f81a90182 0x16c02f820100aa) (w 0x90402080850092 0x136420484470356 0x149c004401f800e 0x10410081e90093)) (q (w 0x2f412584130482 0x7c40f68319003e 0xdcc12f405f802a 0x17c126809d00c6) (w 0x6202fc29d0696 0x102422381ab04da 0x104096408589b2 0x9b42988018817b))) (q (q (w 0xbec20c845101fe 0x6403184508033 0x660c6805f068a 0xd9402fc03b042d) (w 0x3a005c00b083a 0x17e288840f00be 0x2fe01d824103fd 0x10540dd83030175)) (q (w 0x1024200841b0816 0x98c0108345017e 0x36c01d84188177 0xa5c005805f0176) (w 0xde4130824b0506 0x2e00181f30142 0x1402fc24d0185 0x145a00ac00b002a)))) (q (q (q (w 0x2362688515011a 0x90411d84170025 0x94c01881e30402 0xf241b88569015e) (w 0xa0c14a82a307a2 0x98c126809d04ba 0x97412580488177 0x2ac15180870506)) (q (w 0xf042b483710792 0x2f410081e304a6 0x2ae13182410082 0x106c0dd83030249) (w 0x5140558409083a 0x23413a80730176 0xd1400a81f103da 0x17c17d40158016))) (q (q (w 0x9d4039836280bf 0x8b40f1851304c6 0x17c02081ff03fa 0x6400a8419025e) (w 0x20403380330016 0x1312005c18d0122 0xc0c15840158682 0x5425d803504c6)) (q (w 0x660c684b308ba 0xce0ff82170485 0xce019822903fd 0x7ea020c04701b5) (w 0x8cc02fc1ff002e 0x97c130824b0536 0x160208005014e 0x6e414582630045))))) (q (q (q (q (w 0xdc233852d0a1a 0x7ea011c1f109aa 0x81c11980678236 0x97c130824b0536) (w 0x1400180db004e 0xa7405483410046 0x23c234400580b2 0x8c01a84688047)) (q (w 0x6340488019000a 0xa406d40058016 0x12fc0b482bb0006 0x98c048834d05f2) (w 0x12fa00cc4bb04e6 0xd14263801903e2 0x2c26280370122 0xe740e84019831a))) (q (q (w 0xd32011c1bb0116 0x14f428b827304c6 0x97c14180870046 0x5a4024402384b6) (w 0x56401182f90496 0x92c12d4023806e 0x8ec011816f0626 0x2a4020805f0466)) (q (w 0x1514295402380b2 0x6ec0e8839d0ab2 0xd60ac852d0612 0xa414182bb09aa) (w 0xde406d826105f2 0x8e01180030142 0x122413981e704a1 0xc0c29584ed0a4a)))) (q (q (q (w 0x21c12e824504c6 0x15a41b680ad072e 0xa140e8839f0742 0x14b418481bb0512) (w 0xd4286828304c6 0x7c426a803702b2 0x8e1a283410046 0xf2c154827306b9)) (q (w 0x144c13180ad06da 0x164020805f045a 0xdc13080870152 0x1260ac84da806b) (w 0xa640cd812f0069 0x2b40c582a6806b 0xe841d1836d0ada 0x98c29d81bb03a2))) (q (q (w 0x10402f822d0a26 0xaec29440418152 0xde406d82f90052 0xdc02c80410006) (w 0xd426d812f0092 0x2c00280190046 0x952001c091031a 0x982002c2a30ad6)) (q (w 0xcba005c1f3014a 0x92c1894019861a 0x17c05e825b046a 0x66c16c84d503e2) (w 0xb62011c0630532 0xb6201ac165017e 0xd41a58085021a 0xd2a01ac0630812))))))) (q (q (q (q (q (q (w 0x7cc0ee801f010a 0x8c0318479006a 0xa741e6845f0812 0x3dc07680f901e2) (w 0x172001c0910006 0x152200fc15b00aa 0x15a417e82cd03ca 0x68c19140238aa6)) (q (w 0xae014802a806b 0xae201ec03d03bd 0x59a020c2b7005e 0x7c40fd404984c6) (w 0x69409e81d280ab 0x18e1a484f080b3 0x16b2039c1ef056d 0x75c0b081a307b6))) (q (q (w 0x7c40fe408183b2 0x19e02f8066810b 0x13a40c880030859 0x23608085868117) (w 0x742047c0ef0545 0x7c410b409182b2 0x2ae18681ae814f 0x984114824b001d)) (q (w 0xb40ff821704be 0x6ec0c240298052 0x30600181928177 0x7c40b480290575) (w 0x30e2b180b88053 0x202045c0630115 0x13d4184830d04e6 0xd041a284f90996)))) (q (q (q (w 0x13c403184e9096a 0x98c1a84063860e 0x22c031849e8103 0x7bc0ff406389ca) (w 0x34e125825c8117 0x18a076c2090535 0x4c16a40f1831e 0x406288800f0012)) (q (w 0x11842a0829f0365 0x50a086c1bb061a 0xc342ab411b8296 0x57a092c2ff04e6) (w 0x123a096c5310012 0xc242412f8692 0x4be0c88423025e 0x26c22b85ab08e5))) (q (q (w 0x26e0848107012e 0x91412c82ff0901 0xe440d9828304ba 0x11cc18483950376) (w 0x42c0848107031e 0x123a083c30d08ee 0x41e0838493068a 0x41c24b8341091d)) (q (w 0x121404d8496820f 0xd141a483410926 0x155204dc107091e 0x108a083c277034e) (w 0x4bc237838d0136 0xc341f783248137 0xba40d182730213 0x26c2498485092e))))) (q (q (q (q (w 0xc1c1a283490682 0x11dc240812f08de 0x3c4216409b891e 0x8e13c802281e3) (w 0x760fe801d01b5 0x42e13782710409 0x4be04c809505e9 0x5840d183010219)) (q (w 0x4c60d28324821b 0x6140c180250125 0x38e0f880e28127 0xd3a000c09b0001) (w 0x26c0e141338136 0x51604d8380827b 0xd6a0a5c09b04ad 0x26c17241598136))) (q (q (w 0x22604d808882b7 0xbb204dc2eb07e1 0x26c077815d822e 0xa2c19982e10137) (w 0x70404d415f8382 0x26e0af82df0516 0x26c1fd8135039d 0x5e204dc0ef0382)) (q (w 0x27c12e415f822e 0x37c06c4165849a 0x1c422540d781ae 0xb4030407180ee) (w 0x20c03f81dc80c3 0x73203fc103016e 0x3e40e840838ade 0x206139808081bf)))) (q (q (q (w 0xb2416380410a4d 0x14741a4853082cf 0xc140ba416782ce 0x7341cf8383022e) (w 0x564090813282d7 0x5e608e81808267 0x7342d1812902e9 0x4a609a82cb05d2)) (q (w 0x6049800106cd 0xc8a048c0fb0121 0x6840b94093859e 0x4640b9417d822e) (w 0x6940494119833e 0x60e11f81fa8127 0x412091c1230575 0x562082c1610226))) (q (q (w 0x73a0c2c1b5037a 0x4ea066c0cd0196 0x59c004413b82ce 0x3e0b3800e8013) (w 0x652009c1670025 0x59c014418b82ce 0x59e004833a8053 0x65600480130615)) (q (w 0xc620cdc01305e5 0x67e0048013001e 0x59e009800f02cd 0x66e004800f0335) (w 0xeb420f807b084d 0x12c026814c8353 0x4ea0a6c0d90656 0x65209dc1cb038e)))))) (q (q (q (q (q (w 0x58405d4195801e 0x6ae0cc80d88177 0xe22082c1150209 0xb4c02040f781ee) (w 0xb601682ba822b 0xaf2039c2d700e5 0x4ec072411d823a 0x416082817481cb)) (q (w 0x5840dd808302ed 0x2ee18480ba8107 0x2201ac3010069 0x57a0d6c2390462) (w 0x14c02d415f860a 0x16e0a5839a80a7 0x7fa07bc37101ed 0x5540e841af8466))) (q (q (w 0xfc01c833a8363 0xfe0df81b08073 0x22a0d8c06502e5 0x8ec004408b846a) (w 0x3cc17641b38466 0x63c26041a18342 0x6f61a4852e836b 0x6fe21c80030a35)) (q (w 0x20429983450a5d 0x6fc25584d70a1e 0x6d421c81bd0a36 0x11ac19e809a836b) (w 0x12b20dec4dd06fa 0xd0425641bf8692 0x12920e3c4b10387 0x71a0e4c19105fe)))) (q (q (q (w 0x3cc13b81c90426 0x2a424e858b034e 0x6fc25341a78322 0x64422184af034e) (w 0x4ce08f8132834f 0x71e226834908a1 0x58418080eb02b9 0x14841a4853881d7)) (q (w 0x7ac089813282bb 0x32c1ce82ed08c2 0x1ac0b080c9019a 0x65c082407980f2) (w 0x31409082cb05d2 0x4dc109854107de 0xc040b0806b00f2 0x7ac0ad406b861a))) (q (q (w 0x9941128215018e 0x2ac1988137006a 0x5540ab855907de 0x5dc041838505d2) (w 0xc34184806b0b6a 0xd24297853b00d7 0x1e618081610686 0x147c1a0806b0a45)) (q (w 0x57418080790a36 0xcf405480f1038e 0x147a035c1a702c2 0x14ea03cc3410686) (w 0x1e429180838692 0x1312035c06b0376 0x63c03584bd0692 0x26c00a84c880d7))))) (q (q (q (q (w 0x3aa00ac33d08ba 0x11a422880c58372 0x69c0c78015067a 0x1ec2da40c780d6) (w 0x145407981b9060e 0xcf4063845308d6 0x63c035801502c2 0x314236407b834e)) (q (w 0xc0407982770426 0x110404d8454818b 0x1ec1a081bd018a 0x69c19e818f002a) (w 0x7b412d401580d6 0x17c0ef406b8522 0x7b4035800b02ca 0x60a005c2910462))) (q (q (w 0x2409681db0316 0xca2007c00f0026 0x76a009c32705c2 0x62035c0a5013e) (w 0x68c04d4019822a 0x31607a80e680f7 0x7c408781110575 0x63c0148318818f)) (q (w 0x3400380110222 0x34003801105a2 0x1f400040c9884a 0xa4a000c16100da) (w 0x1d409e406d812e 0x5440a1406980d2 0x14a03ac2bb056e 0x154c009403b8076)))) (q (q (q (w 0x7bc0334013873e 0x32e07d80e680fb 0xbb2066c29501a5 0x5a2073c3010346) (w 0x7dc06a402d805a 0x3ae131808881ab 0x5640c2815501bd 0x154c1c9805901d6)) (q (w 0xf441e4813506e2 0xa0c14c804908b6 0x9cc07c84ab093e 0xfc127814480b3) (w 0x3ae04a825e81bf 0x2207ac26306e9 0x1f207dc18b03da 0xadc03a82070456))) (q (q (w 0x8a410c816680eb 0x156c09b410584ce 0xcea087c3530156 0x128a088c099012a) (w 0xa2c171411383e2 0x48615784a6822b 0x51c161813100b5 0x151405c82df044e)) (q (w 0x4e42a9855901ba 0xa941e883c9078e 0x2e6186828b0382 0x37610c820b0501) (w 0x96c096c1f10951 0x59c13484a30263 0xc7c090829d01ba 0x37608282190af6))))))))) (q (q (q (q (q (q (q (w 0x41614a829702cd 0x11c407d81af02cd 0x23604b808c8243 0x3b201ec0430079) (w 0xd4c24e40ed840e 0xa8c145845b01fe 0x6ec04840e981d2 0xee11e803a8267)) (q (w 0x48a079c0f3020d 0x934075410783f2 0x16e160805a81d7 0x1f2007c20d001d) (w 0x3bc05c407d840e 0x607880008173 0xbca01dc04d0075 0x12c204ac099012a))) (q (q (w 0x4d40db80998682 0x3c624e82c307de 0x694167801303a5 0x7d4068401382ae) (w 0x3d607c80f481a3 0x129c2bd82730949 0x14c19d4123837e 0x3b40268149047a)) (q (w 0x45411681fe80a7 0x14c082845b01de 0x109c0758103008a 0xbfc08784a304c6) (w 0x4cc2028123094a 0xa0c05583fb026a 0x6fc25381c30962 0x2da029c49d0af6)))) (q (q (q (w 0x91412a80650072 0x109c075809704be 0xa8c074845b01f2 0x4dc2028053011e) (w 0x15a42a9856d0266 0xfd41fc82ff026a 0x12c405584a507f6 0x15ec0df84a70386)) (q (w 0xe61418123093a 0x35c06e80550945 0x8419d804f0952 0x944032806903c6) (w 0x41412f8245000a 0x514044845b0146 0xdc42b4803f02b2 0x6741e883c9026a))) (q (q (w 0x155415181410332 0x63c21380f9024a 0x127c25580f30886 0x48c24e81bf094e) (w 0xe424d80fd0506 0x12c425282ff061a 0x63c21340058af6 0x129c252800504c6)) (q (w 0x1601c849b037e 0x12742bd82ff00b1 0x109c25281bf094e 0xe424d818f000a) (w 0x1408984a8800b 0xcec11d812a800b 0x93401e81f301f6 0x11c412e826101a6))))) (q (q (q (q (w 0x10c09681fc8043 0x1425680210222 0x48412581308073 0x444021803903d2) (w 0x8600284ad0042 0x5c0f481210959 0x984125819300d6 0x14238812d04b6)) (q (w 0x21c07b40178042 0x3d420280d307a2 0x8b411d824101f6 0x14238820103fa) (w 0x12b42528263002e 0x6fc253849d0af6 0x26200bc021084e 0xe8c1e8804901be))) (q (q (w 0xdac13d83710046 0x98c24f84ab015a 0x129409180f90026 0x6fc253849d0af6) (w 0x21c09682608027 0x3c400b80310026 0x15ec25684a505fe 0x109c07c80050246)) (q (w 0x12740df84a70042 0x12c0c340058946 0x5e0bd82fa8027 0x86052809f05f5) (w 0x7ea011c1f100bd 0x29404f806b03ba 0xf60c7843c8073 0x10ec29c80810a25)))) (q (q (q (w 0x1260c4825e8087 0x96c12f80b50065 0xce01481f105f2 0x984016c2f90059) (w 0x12e0fb829101aa 0x8e42b8805f0071 0x2c03a800f05f2 0x14140f880e30686)) (q (w 0x147a005c4c50922 0x8400b400f8006 0xb4c0e080c2802f 0xa0c15e8469045a) (w 0x96c0c480a300be 0x14ec17c825f002e 0x7c419f80fd00ea 0x144c02182630a0a))) (q (q (w 0x63c21d80f9000a 0x131428f818d09b6 0xe1c0af400b8016 0x860018004802f) (w 0xc7201cc2f90ae1 0x104405f824100be 0x5cc1c1839f018a 0x7c40ae80fd0346)) (q (w 0x45c03b84ff068a 0x10c0c784348087 0x134c25e800b0a16 0x10c0c680048087) (w 0xd240054043897a 0x14e2b28136809f 0x652021c04f0085 0x2e2027c2330476)))))) (q (q (q (q (q (w 0x15c422e822d010e 0x824125829500ce 0x12ec13981f10982 0x9c04e830a80b3) (w 0x934015830a80cb 0xa6c032825f05f2 0x13c028802300fa 0x12cc021829d00b2)) (q (w 0x12e41a084c903e2 0xb412d402b8016 0x12e40f8802b04c2 0xac1a284c68057) (w 0xbc024402b8016 0x42a016c02b0086 0x95401f837b0296 0x15641d183d10232))) (q (q (w 0x9ec1b883830ad2 0xbc40b1836b06d2 0x5c05782eb05de 0x5e18280f900ee) (w 0xb64017c1e900a9 0x41c039831305b6 0x10c17c824b0082 0xac0f880fd0016)) (q (w 0xb6c01682bc807f 0xfc03782d900be 0x2c01581f101fa 0x63c015402d899e) (w 0x1260408020807f 0xb4021803f0862 0xa34005404f89fa 0x634015404f809e)))) (q (q (q (w 0xa0c175801880b3 0x15c4130817505f2 0x28c08b82e90ab2 0xc9421083ef07ce) (w 0x1ec0d182730102 0x7c40158043061a 0xc1c016803f009e 0x144120841a8033)) (q (w 0x98c00b8031006e 0x10c00c84f5007a 0x13c0da800b068a 0xb402c80050056) (w 0xb6c01781de802f 0xa5c02081070202 0x15c4066826105f2 0x145403d84630146))) (q (q (w 0x7c406380fd002e 0x2c1a2802b0086 0x164002804f005a 0x10c024837c802f) (w 0x5c01f843f09be 0x5c28b800b0682 0x302005c00b0682 0x36200bc17f0152)) (q (w 0x115429e819904fa 0x68407382ed019e 0x6e407782290036 0x17c0428161022e) (w 0x2d4002846d01da 0x25c09780b10166 0x5c21f84df0322 0x15c412d80830a46))))) (q (q (q (q (w 0x5fc181802905f2 0x145c28481f10016 0x2ec0128000802f 0x26c09b83ef0596) (w 0xc1c18481bb021a 0xd2421a40018346 0x1b2012c43b0033 0x714269845f05ba)) (q (w 0xae00580170376 0xaa016c3410a3d 0x4a2015c02500f2 0x5540b5402f82c2) (w 0x99410a82250756 0xc8c018c0ab0662 0xbc1f783fb026e 0x64400281610602))) (q (q (w 0xac012817f00c6 0xc3400583090a36 0xde016801709a6 0x68c01ec1910009) (w 0xde2698025006e 0xdc0ae83450a3d 0xddc0188034806f 0xbc1f783fb026e)) (q (w 0x5fc0318309061a 0xc618081a302c2 0x5740188343002d 0xdc005802b068e) (w 0x136a012c025007a 0x9601b80250692 0x29c17c80b504bd 0x2c0bf802903e2)))) (q (q (q (w 0x47201ac4cf0057 0x117c02885ab05b6 0x96c12f816f016a 0x5fc01481f105f2) (w 0xd1426e8035004a 0x140b08341002e 0x133c00584db0322 0x6ec01840358856)) (q (w 0x58408b80e6806f 0x1061a08016807f 0x10e01a800b0376 0x7c417c82f70695) (w 0xa74005817f0052 0xda024c31f004a 0x1242824037863e 0x21c0bc404988d2))) (q (q (w 0x10ca027c25f057a 0xe4014405184e6 0xf201cc00b02fe 0x6e4077843b007e) (w 0xd4012800b0092 0x96c04e80ec807f 0x17c03382f90636 0x7c401c834101a2)) (q (w 0xff421882410052 0x2c14e817f0122 0x6440218035004a 0xe42184049807e) (w 0x16c08f8181010e 0xc34198838f0126 0x1534021800b0612 0x154c161839d0ab2))))))) (q (q (q (q (q (w 0x14401a82fd073e 0x104012803f0322 0xfa020c03f0092 0xc400b40498682) (w 0x2c02080050092 0xfc0218035063e 0xfe2c885070063 0x66c17682670355)) (q (w 0x8a40dc80ef0036 0x17c2358015010a 0x2c405a802b04b6 0xbe404a80970166) (w 0xe41818161022e 0x1454002802903e2 0x940bf843d0322 0xfc018800b006a))) (q (q (w 0x5d42b380ba802b 0x53405b8199010e 0xc5c0b08103008a 0xa74019401b84fa) (w 0x5fc0c98345004a 0x5401f81710016 0xac00480da8063 0xd14182801b03e2)) (q (w 0x114045833f002e 0xfc00a81930062 0x5c401a800b02fe 0x740fa807e8013) (w 0x2200dc0450162 0xc4064801b022e 0x5c4005817f0326 0x6842284009807e)))) (q (q (q (w 0x5c0dd8009022e 0xd40128345067e 0xc140058161002a 0x140c8843a8013) (w 0x2600a83450012 0x3e1a28347001e 0x8a00ac1ad00bd 0xa541a5831d0366)) (q (w 0x6e14c80a1013a 0xfec16d82cb009d 0xd2c07680ab00ce 0x6e40ae8283002e) (w 0xbe412d801b08ca 0xe40f8817f0052 0x5e016800b09a6 0x17200dc0030011))) (q (q (w 0x7608d814302a6 0x1842d0814f00b9 0x9c023801d057a 0x1540ff80670436) (w 0x12c15582ad002a 0x5c1a4834301c6 0xe417c825b0036 0x5fc007802903e2)) (q (w 0x1400480a90016 0x13fa00ac505001f 0x241a4800f0006 0x64a001c005002a) (w 0x5c4054800b02fe 0x6a2001c0090006 0xc286400582e2 0x402981768013))))) (q (q (q (q (w 0x613981610346 0x10ca005c003033d 0xea002c071000a 0xc18c400f81fe) (w 0x5e00184d4802b 0x4a00dc0030a31 0xba00ec13b01c2 0x3400a40238346)) (q (w 0x392003c011000e 0x8dc02b8013052e 0x3600380ff0146 0x14a2004c2730011) (w 0x14ac1a280118006 0x4fa004c0030012 0x540b2816d003a 0x2f4007801f024e))) (q (q (w 0x3407f800b009a 0x28c06680070482 0x2400d40078006 0xc1a485288013) (w 0xd2400d40098012 0x68c01181088017 0xc04006c1bb0612 0x4e0018500801f)) (q (w 0x16002817d083d 0x5628680810a55 0x5200dc34909a5 0x5c0058003068a) (w 0x1c002400b8022 0x421480cb07fa 0x4d403d84210866 0xc0419283ef05d2)))) (q (q (q (w 0x10f421f830d0346 0x2c00c842b068a 0xd0400880130012 0xdc29540018022) (w 0xc1a2852d0972 0x161a0818f099e 0x14ac180800d0a59 0x1e00b83450006)) (q (w 0x101c04681170361 0xfbc09a82e90196 0xc040d1832508ba 0x1324263830d00f6) (w 0xd140c78017000e 0xd242914005800a 0x6c1a2815d001e 0xd2425e4007800a))) (q (w 0xd04002818f000e 0x600480110002 0x401e40058042 0x400284368003) (w 0xd2400185190006 0x22 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2666762 : (runProg 5 (evenMask 217) (s2666762,get4 s2666762 0) p2666762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h50 h52 h64 h96 h106 h107 h108 h114 h122 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u52 (R u50 (R u20 Z2651 20) 50) 52)
  have u56 := (R u52 (R u50 (R u20 Z2660 20) 50) 52)
  have u36 := (R u52 (R u50 (R u20 Z2663 20) 50) 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u128 := (R u124 (R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123) 124)
  have u92 := (R u124 (R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2666762 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1870 u108 108) u116 116),Z3898,(R (R u1 Z18 1) u5 5)⟩,⟨Z491,(R Z2376 u106 106),(R Z3995 u106 106),Z491⟩,⟨Z808,(R u57 Z2953 57),(R (R Z4107 u36 36) u51 51),Z808⟩,⟨(R Z1362 u28 28),Z3524,(R Z1362 u28 28),(R Z1362 u28 28)⟩⟩,⟨⟨Z88,(R u37 Z1961 37),Z3919,Z88⟩,⟨(R u107 Z556 107),Z2448,Z4037,(R u107 Z556 107)⟩,⟨(R u20 Z944 20),(R Z3179 u64 64),Z4139,(R u20 Z944 20)⟩,⟨Z1512,Z3616,Z1512,Z1512⟩⟩,⟨⟨Z180,Z2056,Z3940,Z180⟩,⟨(R Z670 u69 69),(R u37 (R u21 Z2716 21) 37),Z4059,(R Z670 u69 69)⟩,⟨(R u21 Z1085 21),(R u128 (R u124 Z3295 124) 128),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1563,Z3715,Z1563,Z1563⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3968,(R u65 Z449 65)⟩,⟨Z770,(R u57 Z2915 57),(R Z4079 u36 36),Z770⟩,⟨(R u57 Z1239 57),Z3339,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3861,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u101 Z1891 101),(R Z3903 u96 96),(R u65 Z23 65)⟩,⟨Z513,Z2390,(R Z4003 u51 51),Z513⟩,⟨(R u21 (R u1 Z847 1) 21),(R u57 Z3012 57),(R Z4113 u36 36),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u92 Z1375 92),Z3566,(R u92 Z1375 92),(R u92 Z1375 92)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1986 101),Z3924,(R u65 Z117 65)⟩,⟨Z565,(R Z2461 u64 64),(R Z4043 u51 51),Z565⟩,⟨(R u20 Z990 20),(R Z3184 u64 64),(R (R Z4150 u51 51) u56 56),(R u20 Z990 20)⟩,⟨Z1519,Z3661,Z1519,Z1519⟩⟩,⟨⟨Z284,(R u57 Z2074 57),(R Z3949 u36 36),Z284⟩,⟨Z678,(R u101 (R u85 Z2745 85) 101),Z4064,Z678⟩,⟨(R u85 Z1156 85),(R u128 (R u124 Z3307 124) 128),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1592,Z3759,Z1592,Z1592⟩⟩,⟨⟨Z463,(R u101 Z2307 101),(R Z3977 u56 56),Z463⟩,⟨Z777,(R u57 Z2921 57),Z4085,Z777⟩,⟨(R u121 Z1268 121),Z3432,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1751,Z3874,Z1751,Z1751⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 Z1908 37),Z3909,(R u65 Z31 65)⟩,⟨Z520,(R u107 Z2413 107),(R Z4010 u56 56),Z520⟩,⟨(R u85 (R u65 Z875 65) 85),(R u57 Z3112 57),(R Z4119 u106 106),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u124 (R u92 Z1436 92) 124),Z3574,(R u124 (R u92 Z1436 92) 124),(R u124 (R u92 Z1436 92) 124)⟩⟩,⟨⟨Z141,Z2042,(R Z3928 u36 36),Z141⟩,⟨(R u92 Z594 92),(R u52 (R u50 Z2553 50) 52),Z4049,(R u92 Z594 92)⟩,⟨(R u52 (R u20 Z1008 20) 52),(R Z3233 u64 64),(R Z4155 u56 56),(R u52 (R u20 Z1008 20) 52)⟩,⟨Z1545,Z3670,Z1545,Z1545⟩⟩,⟨⟨(R Z323 u5 5),Z2138,(R Z3957 u56 56),(R Z323 u5 5)⟩,⟨Z695,(R Z2802 u114 114),(R (R Z4068 u96 96) u106 106),Z695⟩,⟨(R u85 Z1168 85),Z3322,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R (R Z1631 u28 28) u64 64),Z3764,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨Z471,Z2340,Z3984,Z471⟩,⟨Z790,(R u57 Z2928 57),(R Z4095 u56 56),Z790⟩,⟨Z1288,Z3439,Z1288,Z1288⟩,⟨(R u107 Z1799 107),Z3880,(R u107 Z1799 107),(R u107 Z1799 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u101 Z1933 101),(R Z3914 u56 56),(R u65 Z67 65)⟩,⟨(R u107 Z547 107),(R u107 Z2427 107),Z4016,(R u107 Z547 107)⟩,⟨(R u50 Z901 50),(R u121 Z3143 121),(R Z4134 u51 51),(R u50 Z901 50)⟩,⟨Z1500,Z3596,Z1500,Z1500⟩⟩,⟨⟨Z172,Z2048,Z3934,Z172⟩,⟨(R Z644 u5 5),(R (R Z2642 u116 116) u123 123),(R Z4053 u36 36),(R Z644 u5 5)⟩,⟨(R u85 Z1068 85),Z3237,(R Z4163 u56 56),(R u85 Z1068 85)⟩,⟨Z1559,Z3694,Z1559,Z1559⟩⟩,⟨⟨Z353,(R u107 Z2207 107),Z3962,Z353⟩,⟨Z723,Z2856,(R Z4074 u96 96),Z723⟩,⟨(R u20 Z1199 20),Z3328,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3825,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z476,Z2346,(R Z3988 u96 96),Z476⟩,⟨Z796,(R u121 Z2942 121),Z4101,Z796⟩,⟨(R Z1312 u28 28),Z3467,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u107 Z1811 107),Z3885,(R u107 Z1811 107),(R u107 Z1811 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u37 Z1875 37),Z3899,(R u65 Z19 65)⟩,⟨Z496,Z2382,(R Z3996 u106 106),Z496⟩,⟨Z814,(R u57 (R u50 Z2954 50) 57),(R Z4108 u36 36),Z814⟩,⟨(R Z1363 u28 28),Z3525,(R Z1363 u28 28),(R Z1363 u28 28)⟩⟩,⟨⟨(R u1 Z100 1),(R u37 Z1962 37),Z3920,(R u1 Z100 1)⟩,⟨(R u107 Z557 107),(R Z2458 u64 64),(R Z4038 u36 36),(R u107 Z557 107)⟩,⟨Z982,(R Z3180 u64 64),Z4140,Z982⟩,⟨Z1513,Z3618,Z1513,Z1513⟩⟩,⟨⟨Z182,Z2061,Z3944,Z182⟩,⟨Z671,(R u37 (R u21 Z2720 21) 37),Z4060,Z671⟩,⟨(R u85 Z1108 85),(R u128 (R u124 Z3296 124) 128),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1571,Z3755,Z1571,Z1571⟩⟩,⟨⟨Z455,Z2236,(R Z3970 u106 106),Z455⟩,⟨Z771,(R u57 Z2917 57),(R Z4080 u36 36),Z771⟩,⟨(R u57 Z1242 57),Z3341,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1712,Z3866,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u101 Z1895 101),Z3904,(R u65 Z25 65)⟩,⟨Z515,Z2392,(R Z4004 u51 51),Z515⟩,⟨(R u21 (R u1 Z849 1) 21),Z3105,(R Z4115 u106 106),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1393 u123 123),Z3569,(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1987 101),(R Z3925 u96 96),(R u65 Z118 65)⟩,⟨(R Z588 u28 28),(R u128 Z2469 128),Z4044,(R Z588 u28 28)⟩,⟨(R u20 Z995 20),(R Z3209 u122 122),(R Z4152 u51 51),(R u20 Z995 20)⟩,⟨Z1525,Z3663,Z1525,Z1525⟩⟩,⟨⟨Z287,(R u121 (R u107 Z2102 107) 121),(R Z3950 u106 106),Z287⟩,⟨Z684,Z2753,(R Z4065 u96 96),Z684⟩,⟨(R u85 Z1159 85),(R u128 (R Z3314 u96 96) 128),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1596,Z3760,Z1596,Z1596⟩⟩,⟨⟨Z465,(R u101 Z2316 101),Z3979,Z465⟩,⟨Z780,(R u57 Z2922 57),Z4086,Z780⟩,⟨(R u121 Z1271 121),Z3433,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z1763 u106 106) u114 114),Z3875,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 Z1909 37),(R Z3911 u51 51),(R u65 Z32 65)⟩,⟨(R Z534 u43 43),(R u107 Z2415 107),Z4013,(R Z534 u43 43)⟩,⟨(R u20 Z894 20),(R u57 Z3117 57),(R (R Z4120 u56 56) u106 106),(R u20 Z894 20)⟩,⟨(R (R u92 (R Z1441 u84 84) 92) u96 96),Z3575,(R (R u92 (R Z1441 u84 84) 92) u96 96),(R (R u92 (R Z1441 u84 84) 92) u96 96)⟩⟩,⟨⟨(R u20 Z149 20),Z2043,(R Z3929 u106 106),(R u20 Z149 20)⟩,⟨(R u92 Z597 92),Z2636,(R Z4050 u96 96),(R u92 Z597 92)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z3234 u64 64),Z4158,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1548 u96 96),Z3689,(R Z1548 u96 96),(R Z1548 u96 96)⟩⟩,⟨⟨Z331,Z2139,Z3959,Z331⟩,⟨Z718,Z2806,(R Z4070 u96 96),Z718⟩,⟨(R u85 Z1171 85),Z3323,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R (R Z1632 u28 28) u64 64),Z3820,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨Z472,Z2341,Z3985,Z472⟩,⟨Z793,(R u57 Z2929 57),(R Z4096 u56 56),Z793⟩,⟨(R Z1309 u28 28),Z3447,(R Z1309 u28 28),(R Z1309 u28 28)⟩,⟨(R u107 Z1800 107),Z3881,(R u107 Z1800 107),(R u107 Z1800 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1938 101),Z3916,(R u65 Z68 65)⟩,⟨(R u107 Z548 107),Z2432,Z4034,(R u107 Z548 107)⟩,⟨(R (R Z932 u84 84) u114 114),(R u121 Z3144 121),Z4135,(R (R Z932 u84 84) u114 114)⟩,⟨Z1501,Z3602,Z1501,Z1501⟩⟩,⟨⟨Z174,Z2049,(R Z3936 u56 56),Z174⟩,⟨Z645,(R (R Z2644 u116 116) u123 123),(R Z4054 u106 106),Z645⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u128 Z3240 128),(R Z4164 u56 56),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1560,Z3708,Z1560,Z1560⟩⟩,⟨⟨Z401,(R (R (R u107 Z2217 107) u108 108) u123 123),Z3964,Z401⟩,⟨Z740,(R u128 Z2893 128),(R (R Z4075 u56 56) u96 96),Z740⟩,⟨Z1218,Z3331,Z1218,Z1218⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3833,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z478,Z2348,Z3992,Z478⟩,⟨Z797,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4102,Z797⟩,⟨(R Z1314 u28 28),Z3519,(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R (R Z1865 u108 108) u116 116),Z3886,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u37 (R Z1888 u5 5) 37),Z3901,(R u65 Z21 65)⟩,⟨Z502,Z2385,Z3999,Z502⟩,⟨(R u21 (R u1 Z836 1) 21),(R u57 (R u50 Z2955 50) 57),(R (R Z4110 u36 36) u56 56),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1364 u28 28),Z3563,(R Z1364 u28 28),(R Z1364 u28 28)⟩⟩,⟨⟨(R u1 Z102 1),(R u37 Z1972 37),Z3921,(R u1 Z102 1)⟩,⟨(R u107 Z558 107),(R Z2459 u64 64),(R Z4039 u106 106),(R u107 Z558 107)⟩,⟨(R Z983 u84 84),(R Z3181 u64 64),(R Z4148 u51 51),(R Z983 u84 84)⟩,⟨Z1515,Z3619,Z1515,Z1515⟩⟩,⟨⟨Z185,Z2064,Z3945,Z185⟩,⟨Z672,(R u101 (R u85 Z2736 85) 101),(R Z4061 u56 56),Z672⟩,⟨Z1129,(R u128 (R u124 Z3301 124) 128),Z1129,Z1129⟩,⟨Z1572,Z3756,Z1572,Z1572⟩⟩,⟨⟨Z459,(R u37 Z2278 37),Z3972,Z459⟩,⟨Z775,(R u57 Z2918 57),(R Z4081 u106 106),Z775⟩,⟨(R u57 Z1248 57),Z3388,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u50 Z1729 50),Z3868,(R u50 Z1729 50),(R u50 Z1729 50)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 (R Z1904 u69 69) 101),Z3905,(R u65 Z26 65)⟩,⟨Z517,(R Z2408 u43 43),Z4008,Z517⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z3106 57),(R (R Z4117 u51 51) u106 106),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u124 (R u92 Z1424 92) 124),Z3570,(R u124 (R u92 Z1424 92) 124),(R u124 (R u92 Z1424 92) 124)⟩⟩,⟨⟨(R u65 Z128 65),Z2011,Z3926,(R u65 Z128 65)⟩,⟨(R Z590 u28 28),(R u128 Z2471 128),(R Z4046 u56 56),(R Z590 u28 28)⟩,⟨(R u52 (R u20 Z996 20) 52),Z3211,(R Z4153 u51 51),(R u52 (R u20 Z996 20) 52)⟩,⟨Z1532,Z3665,Z1532,Z1532⟩⟩,⟨⟨Z288,(R u121 (R u107 Z2106 107) 121),Z3952,Z288⟩,⟨Z690,(R u50 Z2770 50),(R Z4066 u96 96),Z690⟩,⟨(R u85 Z1166 85),Z3319,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R (R Z1628 u28 28) u64 64),Z3762,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨Z469,Z2325,Z3980,Z469⟩,⟨Z784,(R u57 Z2924 57),(R Z4089 u51 51),Z784⟩,⟨(R u121 Z1277 121),Z3434,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z1796 107),Z3876,(R u107 Z1796 107),(R u107 Z1796 107)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 Z1913 37),Z3912,(R (R u65 Z34 65) u69 69)⟩,⟨(R u107 Z542 107),(R u107 Z2421 107),Z4014,(R u107 Z542 107)⟩,⟨(R u20 Z897 20),(R u57 Z3118 57),(R Z4122 u106 106),(R u20 Z897 20)⟩,⟨(R u21 Z1461 21),Z3579,(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩,⟨⟨(R u20 Z155 20),Z2044,Z3931,(R u20 Z155 20)⟩,⟨(R u92 Z599 92),Z2639,Z4051,(R u92 Z599 92)⟩,⟨(R u85 Z1060 85),(R Z3235 u64 64),Z4160,(R u85 Z1060 85)⟩,⟨Z1556,Z3690,Z1556,Z1556⟩⟩,⟨⟨Z334,Z2140,Z3960,Z334⟩,⟨Z720,(R (R Z2829 u51 51) u56 56),(R (R Z4072 u51 51) u96 96),Z720⟩,⟨(R u20 Z1187 20),Z3325,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3823,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z474,Z2342,Z3986,Z474⟩,⟨Z794,(R u121 Z2940 121),Z4099,Z794⟩,⟨(R Z1310 u28 28),Z3458,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z1801,Z3882,Z1801,Z1801⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1940 101),Z3917,(R u65 Z70 65)⟩,⟨(R u107 Z551 107),Z2435,(R Z4035 u96 96),(R u107 Z551 107)⟩,⟨Z936,Z3155,Z4136,Z936⟩,⟨Z1504,Z3614,Z1504,Z1504⟩⟩,⟨⟨Z176,Z2050,Z3938,Z176⟩,⟨Z648,(R (R Z2645 u116 116) u123 123),Z4056,Z648⟩,⟨(R u21 Z1078 21),(R Z3263 u123 123),Z4167,(R u21 Z1078 21)⟩,⟨Z1561,Z3710,Z1561,Z1561⟩⟩,⟨⟨Z403,(R (R (R u107 Z2219 107) u108 108) u123 123),Z3965,Z403⟩,⟨Z749,(R Z2908 u116 116),(R Z4077 u96 96),Z749⟩,⟨Z1224,Z3333,Z1224,Z1224⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3835,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z479,Z2365,(R Z3993 u36 36),Z479⟩,⟨Z804,(R u57 (R u50 Z2951 50) 57),(R (R Z4103 u36 36) u106 106),Z804⟩,⟨(R Z1339 u122 122),Z3521,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R (R Z1868 u108 108) u116 116),Z3895,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u101 Z1889 101),Z3902,(R u65 Z22 65)⟩,⟨Z512,Z2386,Z4000,Z512⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2956 57),(R Z4112 u36 36),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1366 u28 28),Z3564,(R Z1366 u28 28),(R Z1366 u28 28)⟩⟩,⟨⟨(R u65 Z116 65),(R u37 Z1974 37),Z3923,(R u65 Z116 65)⟩,⟨Z559,(R Z2460 u64 64),Z4041,Z559⟩,⟨(R Z985 u84 84),(R Z3182 u64 64),(R Z4149 u51 51),(R Z985 u84 84)⟩,⟨Z1516,Z3620,Z1516,Z1516⟩⟩,⟨⟨(R Z188 u84 84),(R u57 Z2070 57),(R Z3946 u96 96),(R Z188 u84 84)⟩,⟨Z675,(R u101 (R u85 Z2742 85) 101),Z4063,Z675⟩,⟨(R u21 Z1145 21),(R u128 (R u124 Z3302 124) 128),(R u21 Z1145 21),(R u21 Z1145 21)⟩,⟨Z1591,Z3758,Z1591,Z1591⟩⟩,⟨⟨Z460,(R u101 Z2304 101),(R Z3974 u51 51),Z460⟩,⟨Z776,(R u57 Z2919 57),(R Z4082 u106 106),Z776⟩,⟨(R u57 Z1251 57),Z3427,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u50 Z1732 50),Z3873,(R u50 Z1732 50),(R u50 Z1732 50)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 Z1906 37),(R Z3907 u106 106),(R u65 Z27 65)⟩,⟨Z518,(R u107 Z2409 107),(R Z4009 u56 56),Z518⟩,⟨(R u85 (R u65 Z868 65) 85),(R u57 Z3111 57),(R Z4118 u106 106),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u124 (R u92 Z1430 92) 124),Z3572,(R u124 (R u92 Z1430 92) 124),(R u124 (R u92 Z1430 92) 124)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z2034 u36 36) u56 56),Z3927,(R u65 Z130 65)⟩,⟨(R Z591 u28 28),(R u128 Z2475 128),Z4048,(R Z591 u28 28)⟩,⟨(R u52 (R u20 Z999 20) 52),(R Z3232 u64 64),(R Z4154 u56 56),(R u52 (R u20 Z999 20) 52)⟩,⟨Z1543,Z3668,Z1543,Z1543⟩⟩,⟨⟨Z291,Z2126,(R Z3954 u51 51),Z291⟩,⟨Z694,(R u50 Z2771 50),(R (R Z4067 u36 36) u96 96),Z694⟩,⟨(R u85 Z1167 85),Z3321,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R (R Z1629 u28 28) u64 64),Z3763,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨Z470,Z2330,Z3983,Z470⟩,⟨Z787,(R u57 Z2925 57),(R Z4090 u51 51),Z787⟩,⟨Z1282,Z3437,Z1282,Z1282⟩,⟨Z1797,Z3879,Z1797,Z1797⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1932 101),Z3913,(R u65 Z65 65)⟩,⟨(R u107 Z545 107),(R u107 Z2426 107),Z4015,(R u107 Z545 107)⟩,⟨(R u50 (R u20 Z898 20) 50),(R u121 Z3137 121),(R Z4123 u106 106),(R u50 (R u20 Z898 20) 50)⟩,⟨Z1470,Z3589,Z1470,Z1470⟩⟩,⟨⟨(R u20 Z158 20),Z2047,(R Z3933 u51 51),(R u20 Z158 20)⟩,⟨(R Z613 u108 108),(R (R Z2641 u116 116) u123 123),Z4052,(R Z613 u108 108)⟩,⟨(R u85 Z1066 85),(R Z3236 u64 64),Z4161,(R u85 Z1066 85)⟩,⟨Z1557,Z3691,Z1557,Z1557⟩⟩,⟨⟨Z335,Z2143,Z3961,Z335⟩,⟨Z722,Z2838,(R Z4073 u96 96),Z722⟩,⟨(R u20 Z1193 20),Z3327,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3824,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z475,Z2345,(R Z3987 u96 96),Z475⟩,⟨Z795,(R u121 Z2941 121),Z4100,Z795⟩,⟨(R Z1311 u28 28),Z3460,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u107 Z1808 107),Z3883,(R u107 Z1808 107),(R u107 Z1808 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u37 Z1960 37),Z3918,(R u65 Z71 65)⟩,⟨(R u107 Z554 107),Z2439,Z4036,(R u107 Z554 107)⟩,⟨(R u20 Z941 20),Z3158,(R Z4137 u56 56),(R u20 Z941 20)⟩,⟨Z1511,Z3615,Z1511,Z1511⟩⟩,⟨⟨Z178,Z2054,Z3939,Z178⟩,⟨(R Z669 u69 69),(R u37 (R u21 Z2710 21) 37),(R Z4058 u51 51),(R Z669 u69 69)⟩,⟨(R u21 Z1080 21),(R u128 (R u124 Z3291 124) 128),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1562,Z3713,Z1562,Z1562⟩⟩,⟨⟨Z405,(R (R (R u107 Z2220 107) u108 108) u123 123),(R Z3966 u96 96),Z405⟩,⟨Z754,(R u57 Z2914 57),(R Z4078 u96 96),Z754⟩,⟨Z1235,Z3337,Z1235,Z1235⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3854,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z486,Z2375,(R Z3994 u36 36),Z486⟩,⟨Z805,(R u57 Z2952 57),(R Z4105 u36 36),Z805⟩,⟨Z1341,Z3522,Z1341,Z1341⟩,⟨(R (R Z1869 u108 108) u116 116),Z3897,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2666762 ok2666762)
