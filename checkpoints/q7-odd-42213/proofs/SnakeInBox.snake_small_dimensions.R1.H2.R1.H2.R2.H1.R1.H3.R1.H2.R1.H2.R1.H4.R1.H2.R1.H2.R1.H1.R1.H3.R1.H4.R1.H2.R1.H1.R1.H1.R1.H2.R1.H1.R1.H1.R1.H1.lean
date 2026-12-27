import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2680548 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 2031846) (lf 99517413499013) (lf 99517413499013)) (lf 1468216364241534982) (lf 1621357445551554600)) (node (node (lf 110510650499205) (lf 125354526933016) (lf 110510650499205) (lf 110510650499205)) (lf 12684992653) (lf 6375989319) (lf 62129856946225)) (node (node (lf 46732801122309) (lf 1925155) (lf 46732801122309) (lf 46732801122309)) (lf 169328817643556) (lf 14765695186) (lf 1157563658807279808)) (node (node (lf 999903581619609742) (lf 16644571200) (lf 999903581619609742) (lf 999903581619609742)) (lf 4362592287) (lf 6510338079) (lf 3326251))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 127004935774343) (lf 99135754527527676485877768) (lf 128108474212521)) (node (node (lf 112710479126669) (lf 116558702215196) (lf 112710479126669) (lf 112710479126669)) (lf 11745419407) (lf 62127843434569) (lf 9445818463007429755056)) (node (node (lf 1269787) (lf 14362673192) (lf 1269787) (lf 1269787)) (lf 4094124059) (lf 1558297154291458074) (lf 3547567)) (node (node (lf 35736342700049) (lf 16107724912) (lf 35736342700049) (lf 35736342700049)) (lf 1441187619047702560) (lf 12986944728738600517712) (lf 3440961))) (node (node (node (lf 1543626759) (lf 85771570872336) (lf 1543626759) (lf 1543626759)) (lf 128104447402121) (lf 1794253) (lf 62129722662989)) (node (node (lf 783713206245908614) (lf 116558836432926) (lf 783713206245908614) (lf 783713206245908614)) (lf 62126769446953) (lf 132506252353743) (lf 1135045110511911098)) (node (node (lf 51129237069845) (lf 123157382692916) (lf 51129237069845) (lf 51129237069845)) (lf 35738221912093) (lf 53332555767837) (lf 3277079)) (node (node (lf 106113677893777) (lf 123159530176596) (lf 106113677893777) (lf 106113677893777)) (lf 1153027620096835744) (lf 15504023779) (lf 3195211))) (node (node (node (lf 13745036271621) (lf 16644177936) (lf 13745036271621) (lf 13745036271621)) (lf 1532079) (lf 7315628109) (lf 139104127393965)) (node (node (lf 1543675923) (lf 12886237248) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 14698586323) (lf 1153060608667254972)) (node (node (lf 990895282651873420) (lf 1884342) (lf 990895282651873420) (lf 990895282651873420)) (lf 106115557073053) (lf 139103322218709) (lf 3522847)) (node (node (lf 1859747) (lf 125359358771296) (lf 1859747) (lf 1859747)) (lf 97926681115943859833552900) (lf 1044961022799544484) (lf 3211615)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855906) (lf 2031723) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 118210990497927) (lf 128108608659625)) (node (node (lf 92919001391241) (lf 131951596797976) (lf 92919001391241) (lf 92919001391241)) (lf 1433647) (lf 14027448519) (lf 13577312605488510992464)) (node (node (lf 17044108140551) (lf 16107462768) (lf 17044108140551) (lf 17044108140551)) (lf 1387141674136010772) (lf 122060220809414) (lf 3195139)) (node (node (lf 53328528793629) (lf 14228676692) (lf 53328528793629) (lf 53328528793629)) (lf 106115691405495) (lf 123710025195679) (lf 3375413))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (lf 8486285992611741450374) (lf 128106595147913) (lf 136904835670185)) (node (node (lf 112711552966797) (lf 15436316700) (lf 112711552966797) (lf 112711552966797)) (lf 16040452239) (lf 62127843418185) (lf 1859795)) (node (node (lf 10404369013426366930962) (lf 11275165736) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16845873339) (lf 16846151899) (lf 3244301)) (node (node (lf 88521357631641) (lf 16913031292) (lf 88521357631641) (lf 88521357631641)) (lf 106115691421873) (lf 12986944728738332016672) (lf 3547567))) (node (node (node (lf 9597689991) (lf 98965710602256) (lf 9597689991) (lf 9597689991)) (lf 1044931881915957412) (lf 1925327) (lf 68726792429613)) (node (node (lf 26939175837705) (lf 15436333086) (lf 26939175837705) (lf 26939175837705)) (lf 91882494582086001678942224) (lf 132505178579145) (lf 208915598770236)) (node (node (lf 85837127663781805736280084) (lf 15772057652) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810925) (lf 68725718556749) (lf 3408153)) (node (node (lf 123705863905425) (lf 15772319828) (lf 123705863905425) (lf 123705863905425)) (lf 1614019) (lf 59930430971941) (lf 3342667))) (node (node (node (lf 40133852274697) (lf 10200834072) (lf 40133852274697) (lf 40133852274697)) (lf 4094042157) (lf 15906513101) (lf 7584211023)) (node (node (lf 29138736029715) (lf 13422362659) (lf 29138736029715) (lf 29138736029715)) (lf 132503030800529) (lf 14698569875) (lf 141304224751841)) (node (node (lf 34636831121431) (lf 2031798) (lf 34636831121431) (lf 34636831121431)) (lf 139100905971885) (lf 139103322218653) (lf 3227943)) (node (node (lf 29139809902597) (lf 131956428636256) (lf 29139809902597) (lf 29139809902597)) (lf 125908377215173) (lf 128108608413863) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 16644964464) (lf 1368103) (lf 1368103)) (lf 127008023044231) (lf 136904835915977)) (node (node (lf 7379454313395251101828) (lf 10469269532) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449485359) (lf 16040714439) (lf 13577312604388730732592)) (node (node (lf 10330573011789929414664) (lf 16912769148) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 103366241173668) (lf 122060220809414) (lf 3293443)) (node (node (lf 35736342749201) (lf 15033983072) (lf 35736342749201) (lf 35736342749201)) (lf 106115691307167) (lf 122610245099679) (lf 3506485))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (lf 57727649128457) (lf 8560226109437932765320) (lf 893035)) (node (node (lf 9961593105863934074886) (lf 16644276252) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62125695688745) (lf 53331750363153) (lf 17181909224)) (node (node (lf 102814874558611) (lf 138549740404776) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 1810525) (lf 3244303)) (node (node (lf 88521357598865) (lf 125357748158536) (lf 88521357598865) (lf 88521357598865)) (lf 106115557105825) (lf 141302345474257) (lf 3227975))) (node (node (node (lf 13355835527) (lf 116557896908816) (lf 13355835527) (lf 13355835527)) (lf 1044931881915941000) (lf 1679437) (lf 139104396091621)) (node (node (lf 82209907429036952849072136) (lf 138549069316126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030849705) (lf 132505178579089) (lf 1711436585126035516)) (node (node (lf 103914386186381) (lf 12886392896) (lf 103914386186381) (lf 103914386186381)) (lf 106115557187741) (lf 105181121517887267174711324) (lf 3522841)) (node (node (lf 8264866511433774596240) (lf 15034138720) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1613893) (lf 1603338648727093284) (lf 3424597))) (node (node (node (lf 84122371432583) (lf 12215058456) (lf 84122371432583) (lf 84122371432583)) (lf 3020201997) (lf 13758931085) (lf 132507192058063)) (node (node (lf 15944596496389) (lf 1753123) (lf 15944596496389) (lf 15944596496389)) (lf 12282405043) (lf 51132995510293) (lf 141304224555201)) (node (node (lf 86441664369572614550798350) (lf 116561118134336) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 9298023808194401697964) (lf 139103053652125) (lf 3457321)) (node (node (lf 55528894275589) (lf 15301697636) (lf 55528894275589) (lf 55528894275589)) (lf 117111747289221) (lf 1071984270166769830) (lf 3539297)))) (node (node (node (node (lf 1089541) (lf 3506545) (lf 1089541) (lf 1089541)) (lf 96218610196615) (lf 57729796874249) (lf 132506789388489)) (node (node (lf 9887797121271134789636) (lf 12215091228) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12819243183) (lf 16040714383) (lf 141303419314385)) (node (node (lf 1310873) (lf 11274838056) (lf 1310873) (lf 1310873)) (lf 12752183474) (lf 53332287234073) (lf 3416479)) (node (node (lf 53328528777241) (lf 1884355) (lf 53328528777241) (lf 53328528777241)) (lf 1581121) (lf 53332690051161) (lf 3211583))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (lf 10920940892388331929608) (lf 745551) (lf 1925347)) (node (node (lf 96217938927759) (lf 98966650126366) (lf 96217938927759) (lf 96217938927759)) (lf 62125695672361) (lf 101553901350691461298487312) (lf 17181909224)) (node (node (lf 981886983818403986) (lf 13087703092) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860085) (lf 68725718605909) (lf 3522833)) (node (node (lf 123705863954577) (lf 131954818023496) (lf 123705863954577) (lf 123705863954577)) (lf 1153027620231151792) (lf 1153045214564941984) (lf 3457353))) (node (node (node (lf 13745036271623) (lf 15436218384) (lf 13745036271623) (lf 13745036271623)) (lf 876591) (lf 5436448781) (lf 139104396091565)) (node (node (lf 7674638256168252850316) (lf 12080930868) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766697) (lf 132506252353681) (lf 1153060609606910172)) (node (node (lf 846764701413228684) (lf 14228570196) (lf 846764701413228684) (lf 846764701413228684)) (lf 139100906021021) (lf 139103053766869) (lf 3440925)) (node (node (lf 319523) (lf 1925334) (lf 319523) (lf 319523)) (lf 46734143692805) (lf 130307766132933) (lf 3359067))) (node (node (node (lf 110511187370119) (lf 109961363914776) (lf 110511187370119) (lf 110511187370119)) (lf 15906250925) (lf 5436465223) (lf 1080995317913600174)) (node (node (lf 46730922074117) (lf 15301640227) (lf 46730922074117) (lf 46730922074117)) (lf 12282388627) (lf 1531272257522401300) (lf 141303419248833)) (node (node (lf 855771900802187406) (lf 15436611648) (lf 855771900802187406) (lf 855771900802187406)) (lf 35738356244511) (lf 6510338139) (lf 3195179)) (node (node (lf 125905692598437) (lf 138553766936676) (lf 125905692598437) (lf 125905692598437)) (lf 8412634141899923931268) (lf 62129454227497) (lf 3506533))))) (node (node (node (node (node (lf 155653) (lf 3244397) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 16913318012) (lf 125906229502117) (lf 125906229502117)) (lf 118211393167559) (lf 132506789404901)) (node (node (lf 92919001325701) (lf 15436283928) (lf 92919001325701) (lf 92919001325701)) (lf 15906349229) (lf 7449731143) (lf 62129856913489)) (node (node (lf 83418980732527781374738436) (lf 1335403) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 169328817643540) (lf 14295908548) (lf 1157561459784024256)) (node (node (lf 999903581552459918) (lf 138551351017536) (lf 999903581552459918) (lf 999903581552459918)) (lf 4228341791) (lf 6375989279) (lf 3178801))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (lf 127005875364007) (lf 99135754527527676485861384) (lf 136905372803273)) (node (node (lf 112711552868493) (lf 14362574876) (lf 112711552868493) (lf 112711552868493)) (lf 16040452263) (lf 62128917192783) (lf 2056419)) (node (node (lf 32437673631771) (lf 123156577386536) (lf 32437673631771) (lf 32437673631771)) (lf 4228341787) (lf 14967087323) (lf 3178761)) (node (node (lf 53328528744465) (lf 2031683) (lf 53328528744465) (lf 53328528744465)) (lf 11806208975238779502624) (lf 106389051217826615441096736) (lf 3473729))) (node (node (node (lf 2617434119) (lf 86871082516496) (lf 2617434119) (lf 2617434119)) (lf 97318121808009) (lf 1925325) (lf 68727060930637)) (node (node (lf 927837190414786694) (lf 14362591262) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695639569) (lf 123709085573265) (lf 2072701)) (node (node (lf 33537050976269) (lf 125356405981236) (lf 33537050976269) (lf 33537050976269)) (lf 68723839311917) (lf 68725987057741) (lf 3293463)) (node (node (lf 123705863938193) (lf 125358553464916) (lf 123705863938193) (lf 123705863938193)) (lf 1597507) (lf 8634112179769926238370) (lf 3244363))) (node (node (node (lf 22541666164741) (lf 138548129792016) (lf 22541666164741) (lf 22541666164741)) (lf 1053944579064430754) (lf 7315496973) (lf 9298240007368016167084)) (node (node (lf 1812127763) (lf 1597475) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 14295916691) (lf 7449862207)) (node (node (lf 990895282853224588) (lf 1491051) (lf 990895282853224588) (lf 990895282853224588)) (lf 139101174472877) (lf 123709890928797) (lf 3227941)) (node (node (lf 1351717) (lf 15436873824) (lf 1351717) (lf 1351717)) (lf 117111747322053) (lf 1062975421309026468) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 2031851) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 127007083520135) (lf 136905372803303)) (node (node (lf 110511187435657) (lf 16644243480) (lf 110511187435657) (lf 110511187435657)) (lf 3288719399) (lf 14966989007) (lf 13577312605488510992432)) (node (node (lf 1252017190627065862) (lf 2031651) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 103366241173668) (lf 14899929298) (lf 3227907)) (node (node (lf 18144022437905) (lf 1753155) (lf 18144022437905) (lf 18144022437905)) (lf 106115691405471) (lf 123710025162959) (lf 3391797))) (node (node (node (lf 9463472261) (lf 3441021) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 128107132035269) (lf 9150666052579048063176)) (node (node (lf 918828891648401540) (lf 10469859356) (lf 918828891648401540) (lf 918828891648401540)) (lf 8781505959783715618958) (lf 62128917192781) (lf 1859763)) (node (node (lf 87421711769747) (lf 15771959336) (lf 87421711769747) (lf 87421711769747)) (lf 12550824091) (lf 14967070875) (lf 3293453)) (node (node (lf 88521357631633) (lf 116561655005256) (lf 88521357631633) (lf 88521357631633)) (lf 106115691421857) (lf 12986944727638820388896) (lf 3178821))) (node (node (node (lf 11208302727) (lf 12214992912) (lf 11208302727) (lf 11208302727)) (lf 8560081976655523119240) (lf 1794243) (lf 110016382146554406048989228)) (node (node (lf 44533509398537) (lf 10604077086) (lf 44533509398537) (lf 44533509398537)) (lf 91882494649641645491191824) (lf 114912724066449) (lf 208915598639164)) (node (node (lf 85837127663781805736280076) (lf 131953475846196) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723570810909) (lf 68725718556701) (lf 3424537)) (node (node (lf 123708011454617) (lf 131955623329876) (lf 123708011454617) (lf 123708011454617)) (lf 1630403) (lf 59930162274341) (lf 3178833))) (node (node (node (lf 40134926016521) (lf 10939990040) (lf 40134926016521) (lf 40134926016521)) (lf 3288702989) (lf 14027432077) (lf 7584210991)) (node (node (lf 46730922074131) (lf 13423108168) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607889) (lf 1744981) (lf 141304224751809)) (node (node (lf 52229017165847) (lf 16912924796) (lf 52229017165847) (lf 52229017165847)) (lf 139100905971869) (lf 139103053717709) (lf 3326247)) (node (node (lf 55528894308389) (lf 16644833376) (lf 55528894308389) (lf 55528894308389)) (lf 117111478853765) (lf 1071984270166999238) (lf 3473761)))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (node (lf 25841275035655) (lf 138554572243056) (lf 25841275035655) (lf 25841275035655)) (lf 8486430125394151096454) (lf 136904835915945)) (node (node (lf 7379454317793297612932) (lf 10940022812) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4228243495) (lf 13893165199) (lf 141303419363565)) (node (node (lf 10330573015638421454856) (lf 98967321215016) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12617949348) (lf 53332287332425) (lf 3318163)) (node (node (lf 53330676293663) (lf 15301640259) (lf 53330676293663) (lf 53330676293663)) (lf 105015911309471) (lf 122609976598687) (lf 3522869))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (lf 10920688686960707141640) (lf 1044945627757707400) (lf 909419)) (node (node (lf 9961593105864873598982) (lf 138548935098396) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 35737416622097) (lf 62127843385361) (lf 17181909224)) (node (node (lf 120407060603027) (lf 12215287860) (lf 120407060603027) (lf 120407060603027)) (lf 35738222026805) (lf 53332555817045) (lf 3440913)) (node (node (lf 106113677910169) (lf 15436677192) (lf 106113677910169) (lf 106113677910169)) (lf 141300197728433) (lf 141302345474209) (lf 3342663))) (node (node (node (lf 13356032135) (lf 14362476560) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 5436448837) (lf 132507057823949)) (node (node (lf 82209907429036952849055752) (lf 11274616867) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751783057) (lf 132506252353737) (lf 141304224768237)) (node (node (lf 103914654638221) (lf 1491011) (lf 103914654638221) (lf 103914654638221)) (lf 139101174472891) (lf 123709890978005) (lf 3244315)) (node (node (lf 8265006124671624773784) (lf 15302574180) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 46734412161093) (lf 13134568226422339960868) (lf 3473749))) (node (node (node (lf 92918464454791) (lf 105563317338136) (lf 92918464454791) (lf 92918464454791)) (lf 4094009357) (lf 15906480269) (lf 132507192058031)) (node (node (lf 29139004497941) (lf 1753251) (lf 29139004497941) (lf 29139004497941)) (lf 12550840499) (lf 1531274456747122756) (lf 141303956250849)) (node (node (lf 122608365609119) (lf 14362869824) (lf 122608365609119) (lf 122608365609119)) (lf 9298023808194401632412) (lf 8265136760400524181660) (lf 3506473)) (node (node (lf 88255274378863047984037892) (lf 15772450916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125907840311429) (lf 1071983720075411622) (lf 3391845)))) (node (node (node (node (lf 872488965) (lf 3539313) (lf 872488965) (lf 872488965)) (lf 127005338443943) (lf 99135754527527676485877828) (lf 132506789388457)) (node (node (lf 86321394720901) (lf 105563585773596) (lf 86321394720901) (lf 86321394720901)) (lf 11879702671) (lf 8781650092566125265038) (lf 8892402629997261095088)) (node (node (lf 1253512) (lf 13087604776) (lf 1253512) (lf 1253512)) (lf 12282380454) (lf 1794139) (lf 3449251)) (node (node (lf 35736342732817) (lf 1925187) (lf 35736342732817) (lf 35736342732817)) (lf 35738356260913) (lf 53332690051153) (lf 3350935))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331913224) (lf 12175328519692063703106) (lf 2056427)) (node (node (lf 113810124972175) (lf 12215107614) (lf 113810124972175) (lf 113810124972175)) (lf 35737416605713) (lf 123709085573321) (lf 16980599003)) (node (node (lf 981886983952621714) (lf 109963242962996) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738221977645) (lf 68725718605853) (lf 3178773)) (node (node (lf 88521223381137) (lf 16644636744) (lf 88521223381137) (lf 88521223381137)) (lf 1153027620231151776) (lf 9445746397716005126304) (lf 3490121))) (node (node (node (lf 22541666164743) (lf 9664552976) (lf 22541666164743) (lf 22541666164743)) (lf 10994736881380318609442) (lf 6241755205) (lf 132507057627309)) (node (node (lf 7674638256168252850312) (lf 1490979) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318390276241) (lf 8855446076609906966728) (lf 1153060609606910140)) (node (node (lf 990879889489084556) (lf 1753270) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115557138605) (lf 121510733455517) (lf 3490077)) (node (node (lf 1351843) (lf 16107880560) (lf 1351843) (lf 1351843)) (lf 55530236715013) (lf 128108474179749) (lf 3178845))) (node (node (node (lf 110512261111943) (lf 116558433779736) (lf 110512261111943) (lf 110512261111943)) (lf 12684992677) (lf 6376005711) (lf 1076488969238724782)) (node (node (lf 46732801155093) (lf 15302156388) (lf 46732801155093) (lf 46732801155093)) (lf 12550824083) (lf 1531274456545656852) (lf 1157563659344281824)) (node (node (lf 999887088878043278) (lf 12885778496) (lf 999887088878043278) (lf 999887088878043278)) (lf 4362592315) (lf 53332690034719) (lf 3244331)) (node (node (lf 99517145063557) (lf 1884267) (lf 99517145063557) (lf 99517145063557)) (lf 8412670170696942895236) (lf 57731139051561) (lf 3539301))))) (node (node (node (node (node (lf 548869) (lf 3309933) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 16107044971) (lf 125905692565637) (lf 125905692565637)) (lf 127007486189767) (lf 136904835916005)) (node (node (lf 110511187370117) (lf 10201423896) (lf 110511187370117) (lf 110511187370117)) (lf 15906218125) (lf 5302181903) (lf 62129856716849)) (node (node (lf 83418980840616371454885892) (lf 1925283) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 169328347742228) (lf 120960574963908) (lf 3162371)) (node (node (lf 1318945) (lf 13422362691) (lf 1318945) (lf 1318945)) (lf 4228243487) (lf 12913153249393756454942) (lf 3211569))) (node (node (node (lf 2483134469) (lf 3375485) (lf 2483134469) (lf 2483134469)) (lf 127005875298439) (lf 114912455614661) (lf 136905372803241)) (node (node (lf 95118293049477) (lf 123155772080156) (lf 95118293049477) (lf 95118293049477)) (lf 12819226767) (lf 53331750412305) (lf 2056403)) (node (node (lf 50029859676187) (lf 125355600674856) (lf 50029859676187) (lf 50029859676187)) (lf 12819341499) (lf 14832853147) (lf 3293449)) (node (node (lf 53330676293657) (lf 2031811) (lf 53330676293657) (lf 53330676293657)) (lf 1441187619047604256) (lf 12986944728738600517664) (lf 3506497))) (node (node (node (lf 4764917767) (lf 9663963152) (lf 4764917767) (lf 4764917767)) (lf 128104447385737) (lf 1695939) (lf 68727060930605)) (node (node (lf 927837191354310790) (lf 123155906297886) (lf 927837191354310790) (lf 927837191354310790)) (lf 62126769446929) (lf 132505178595473) (lf 68726792364093)) (node (node (lf 51131384569877) (lf 15436513332) (lf 51131384569877) (lf 51131384569877)) (lf 68723839311901) (lf 53332555702301) (lf 3326231)) (node (node (lf 123708011454621) (lf 15436775508) (lf 123708011454621) (lf 123708011454621)) (lf 565315) (lf 1876069) (lf 3260747))) (node (node (node (lf 40133852209157) (lf 85772107743256) (lf 40133852209157) (lf 40133852209157)) (lf 1417261) (lf 14027432133) (lf 8855504637150434525356)) (node (node (lf 115460667555987) (lf 1335363) (lf 115460667555987) (lf 115460667555987)) (lf 106114751733905) (lf 14698602707) (lf 210014103650366)) (node (node (lf 1302559) (lf 1925302) (lf 1302559) (lf 1302559)) (lf 139101174472861) (lf 139103322218701) (lf 3309861)) (node (node (lf 29140078370853) (lf 15033262176) (lf 29140078370853) (lf 29140078370853)) (lf 125907840344261) (lf 1062977070777794724) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (node (lf 8412526037914533249156) (lf 16912449643) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 127008023109831) (lf 132506789404873)) (node (node (lf 110512261177481) (lf 138548666662936) (lf 110512261177481) (lf 110512261177481)) (lf 4228259887) (lf 16040730831) (lf 13577312605488510795824)) (node (node (lf 1253401) (lf 2031779) (lf 1253401) (lf 1253401)) (lf 12617949362) (lf 14430126278) (lf 3252619)) (node (node (lf 35736342749209) (lf 1753283) (lf 35736342749209) (lf 35736342749209)) (lf 106115691372719) (lf 123710025162911) (lf 3424565))) (node (node (node (lf 11074084997) (lf 3473789) (lf 11074084997) (lf 11074084997)) (lf 26940786647049) (lf 1044949476249747652) (lf 8855486620552901755048)) (node (node (lf 1171471) (lf 15771861020) (lf 1171471) (lf 1171471)) (lf 1450033) (lf 53331750395921) (lf 1728691)) (node (node (lf 102815008792731) (lf 131952670539816) (lf 102815008792731) (lf 102815008792731)) (lf 16845856923) (lf 16846119067) (lf 3326221)) (node (node (lf 106113677910173) (lf 14362935368) (lf 106113677910173) (lf 106113677910173)) (lf 141300197744829) (lf 123710025212065) (lf 3227973))) (node (node (node (lf 13355786375) (lf 105562780467216) (lf 13355786375) (lf 13355786375)) (lf 1044928033423917192) (lf 1925339) (lf 110016824881924623630434348)) (node (node (lf 82208726765350394861289480) (lf 131951999451166) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 106114751783081) (lf 132506252353741) (lf 1711436585126035516)) (node (node (lf 85837127663781805736230924) (lf 16644472884) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 95509714816837451367415836) (lf 68725718491165) (lf 3473689)) (node (node (lf 123708011454609) (lf 16644735060) (lf 123708011454609) (lf 123708011454609)) (lf 1728707) (lf 1603340847951945796) (lf 3375445))) (node (node (node (lf 40134926082057) (lf 92369177608216) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 14832738501) (lf 7449731119)) (node (node (lf 29139004465171) (lf 14227767331) (lf 29139004465171) (lf 29139004465171)) (lf 8855301943827497320616) (lf 51133264076821) (lf 141304224686305)) (node (node (lf 34636696870935) (lf 12885450816) (lf 34636696870935) (lf 34636696870935)) (lf 139100905906333) (lf 121510330736797) (lf 3408169)) (node (node (lf 55528088969221) (lf 138553498501216) (lf 55528088969221) (lf 55528088969221)) (lf 125907571875973) (lf 1071984270166999206) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 1324083581831888902) (lf 16913465468) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 1646665) (lf 128108608430249)) (node (node (lf 1155085) (lf 92369446043676) (lf 1155085) (lf 1155085)) (lf 7449468967) (lf 16040845519) (lf 132507057856721)) (node (node (lf 10330573015638421438472) (lf 12215189544) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 105015642841255) (lf 53332287332377) (lf 3326211)) (node (node (lf 18143888220177) (lf 15302418532) (lf 18143888220177) (lf 18143888220177)) (lf 105015642808479) (lf 1008928926708908190) (lf 3178813))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (lf 10920940892388331929636) (lf 1044949476249747592) (lf 1941739)) (node (node (lf 87420906365063) (lf 10603487262) (lf 87420906365063) (lf 87420906365063)) (lf 62126769446959) (lf 62128917192721) (lf 2097401)) (node (node (lf 102815008776339) (lf 105565196386356) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026781) (lf 68725987057755) (lf 3457297)) (node (node (lf 123705863954585) (lf 13422649416) (lf 123705863954585) (lf 123705863954585)) (lf 141300197728417) (lf 1153045214564942032) (lf 3408201))) (node (node (node (lf 891803995215036551) (lf 123154966773776) (lf 891803995215036551) (lf 891803995215036551)) (lf 483373) (lf 6241787981) (lf 132507057823917)) (node (node (lf 6493974569610265067656) (lf 11275624488) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607919) (lf 123709085524113) (lf 141304224653533)) (node (node (lf 121506840682637) (lf 1597622) (lf 121506840682637) (lf 121506840682637)) (lf 103916399665309) (lf 139103322218715) (lf 3293467)) (node (node (lf 1335331) (lf 1884374) (lf 1335331) (lf 1335331)) (lf 55530505183301) (lf 128108474425541) (lf 3490133))) (node (node (node (lf 110510650499207) (lf 10201096216) (lf 110510650499207) (lf 110510650499207)) (lf 7315365933) (lf 8707854109071898083468) (lf 131407143362735)) (node (node (lf 46731190542357) (lf 15033172003) (lf 46731190542357) (lf 46731190542357)) (lf 12148170899) (lf 12544200349672429617172) (lf 141303956250817)) (node (node (lf 105014032031887) (lf 123158187999296) (lf 105014032031887) (lf 105014032031887)) (lf 9298010295745849426076) (lf 9298167940976811278492) (lf 3522857)) (node (node (lf 99517413531813) (lf 131956697071716) (lf 99517413531813) (lf 99517413531813)) (lf 125908377182341) (lf 1908841) (lf 3424613)))) (node (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (lf 100616656707719) (lf 99135164195684672269221896) (lf 136904835899593)) (node (node (lf 95117487743109) (lf 10469531676) (lf 95117487743109) (lf 95117487743109)) (lf 16040468655) (lf 1712209) (lf 9445818464107209818288)) (node (node (lf 10738671752) (lf 109962437656616) (lf 10738671752) (lf 10738671752)) (lf 12752183462) (lf 6376104027) (lf 3482023)) (node (node (lf 53328528777233) (lf 1597547) (lf 53328528777233) (lf 53328528777233)) (lf 11806208975238779502624) (lf 53332690051105) (lf 3375425))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (lf 92919941079177) (lf 1695949) (lf 1941613)) (node (node (lf 96217938911367) (lf 105563719991326) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446957) (lf 132505178595529) (lf 16980598971)) (node (node (lf 1286173) (lf 116560312827956) (lf 1286173) (lf 1286173)) (lf 35738221977629) (lf 53332555767885) (lf 3277077)) (node (node (lf 106113677893785) (lf 138551887888456) (lf 106113677893785) (lf 106113677893785)) (lf 9445602264933595480224) (lf 1153045214564843680) (lf 3539273))) (node (node (node (lf 40133852209159) (lf 15771762704) (lf 40133852209159) (lf 40133852209159)) (lf 1433773) (lf 7315497029) (lf 139104127590605)) (node (node (lf 7674638256168252833928) (lf 1491107) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 8855378520966094717072) (lf 1153060609606779068)) (node (node (lf 990895282853224602) (lf 15033876576) (lf 990895282853224602) (lf 990895282853224602)) (lf 106115557138589) (lf 139103053766813) (lf 3522845)) (node (node (lf 1368227) (lf 2031830) (lf 1368227) (lf 1368227)) (lf 55531042086981) (lf 1062977070778040516) (lf 3277149))) (node (node (node (lf 84122371432581) (lf 14362542104) (lf 84122371432581) (lf 84122371432581)) (lf 11611185293) (lf 7449747535) (lf 1974385)) (node (node (lf 29139004465157) (lf 1884195) (lf 29139004465157) (lf 29139004465157)) (lf 1482805) (lf 12544200349672429617172) (lf 1157563659344281792)) (node (node (lf 999903581619609754) (lf 15772155968) (lf 999903581619609754) (lf 999903581619609754)) (lf 35738356146207) (lf 6510338127) (lf 3260715)) (node (node (lf 125906229469349) (lf 1925350) (lf 125906229469349) (lf 125906229469349)) (lf 8412670172895966150788) (lf 62129453998121) (lf 3228009))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 16108052592) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 127008023060679) (lf 128108608659657)) (node (node (lf 110512261111941) (lf 15771828248) (lf 110512261111941) (lf 110512261111941)) (lf 8707709976289488437388) (lf 7449731087) (lf 62129722499121)) (node (node (lf 17044108140563) (lf 16107044899) (lf 17044108140563) (lf 17044108140563)) (lf 1387141674136010772) (lf 14765695172) (lf 3187075)) (node (node (lf 35736342749213) (lf 14227767363) (lf 35736342749213) (lf 35736342749213)) (lf 11732417495893935505438) (lf 123710025195735) (lf 3244337))) (node (node (node (lf 4630618117) (lf 3391869) (lf 4630618117) (lf 4630618117)) (lf 6715398561535624495238) (lf 128106595147973) (lf 132506789159081)) (node (node (lf 112710479093893) (lf 125354795368476) (lf 112710479093893) (lf 112710479093893)) (lf 16040583343) (lf 53331750395977) (lf 2056371)) (node (node (lf 10404224882845128286226) (lf 15436415016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12685107355) (lf 14967070931) (lf 3178765)) (node (node (lf 53330676293649) (lf 16912449603) (lf 53330676293649) (lf 53330676293649)) (lf 1441187618913386528) (lf 12986944728738600452128) (lf 3522881))) (node (node (node (lf 4765048839) (lf 92368640737296) (lf 4765048839) (lf 4765048839)) (lf 792726454291169416) (lf 1794255) (lf 68726792429645)) (node (node (lf 1187857) (lf 125354929586206) (lf 1187857) (lf 1187857)) (lf 91880723694654925561987088) (lf 123709085556937) (lf 208915598770268)) (node (node (lf 85837127537679366701088780) (lf 12080472116) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 33538661785629) (lf 68725987057693) (lf 3375385)) (node (node (lf 106113677861009) (lf 14227955796) (lf 106113677861009) (lf 106113677861009)) (lf 581699) (lf 59930430971973) (lf 3293515))) (node (node (node (lf 22541666230281) (lf 86871619387416) (lf 22541666230281) (lf 22541666230281)) (lf 3288703013) (lf 14832771277) (lf 1957999)) (node (node (lf 15944596496403) (lf 1597603) (lf 15944596496403) (lf 15944596496403)) (lf 132504104607913) (lf 14430134419) (lf 141304224751857)) (node (node (lf 18144022454295) (lf 16107618416) (lf 18144022454295) (lf 18144022454295)) (lf 103915996946589) (lf 123709890863261) (lf 3211559)) (node (node (lf 55528357437477) (lf 15772418144) (lf 55528357437477) (lf 55528357437477)) (lf 112713432342661) (lf 128108608643239) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 16913358972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 118211393151111) (lf 132506789404841)) (node (node (lf 110512261243017) (lf 86871887822876) (lf 110512261243017) (lf 110512261243017)) (lf 3288719375) (lf 14966972615) (lf 13577312605488242360368)) (node (node (lf 10330573015638421454868) (lf 16912449571) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12148162724) (lf 14899929286) (lf 3260675)) (node (node (lf 53328528793625) (lf 15033172035) (lf 53328528793625) (lf 53328528793625)) (lf 106115691372703) (lf 123710025097375) (lf 3473717))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (lf 57727112224777) (lf 936859236700815496) (lf 9150666052578913616040)) (node (node (lf 25840603766799) (lf 131951865233436) (lf 25840603766799) (lf 25840603766799)) (lf 35737416622121) (lf 62128917192777) (lf 137454121795762)) (node (node (lf 120407194837147) (lf 16644374568) (lf 120407194837147) (lf 120407194837147)) (lf 9224227824150620029082) (lf 9224371956933029675162) (lf 3211535)) (node (node (lf 123705863954589) (lf 123158724870216) (lf 123705863954589) (lf 123705863954589)) (lf 141300197744801) (lf 141302345490593) (lf 3211591))) (node (node (node (lf 11208351879) (lf 109960827043856) (lf 11208351879) (lf 11208351879)) (lf 1044931881915957384) (lf 1053962173398220994) (lf 110016824868412175078228012)) (node (node (lf 82209907356971112272592904) (lf 16644292638) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 97318524493969) (lf 123709085556881) (lf 1711436585126035516)) (node (node (lf 121506840682651) (lf 138550545711156) (lf 121506840682651) (lf 121506840682651)) (lf 106115557187765) (lf 105181121531399715726917660) (lf 3490073)) (node (node (lf 7084274890716363292816) (lf 138552693194836) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1859779) (lf 1603340847951945764) (lf 3391829))) (node (node (node (lf 79791760605864921497911300) (lf 98966247473176) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094009381) (lf 15906480325) (lf 13503521126143666798638)) (node (node (lf 46732801122323) (lf 14228414548) (lf 46732801122323) (lf 46732801122323)) (lf 8855234388183685070992) (lf 48933972254741) (lf 141304224686273)) (node (node (lf 86441664369572614550798358) (lf 109964048269376) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7084401006900703232156) (lf 139103053717661) (lf 3424553)) (node (node (lf 55528894341157) (lf 15436906596) (lf 55528894341157) (lf 55528894341157)) (lf 125908377247941) (lf 1044962122311188646) (lf 3514795)))) (node (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059377319) (lf 44535120453701) (lf 136905372803301)) (node (node (lf 9887797121270329483268) (lf 98966515908636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702695) (lf 14966972559) (lf 141303419347121)) (node (node (lf 10738671752) (lf 105564391079976) (lf 10738671752) (lf 10738671752)) (lf 104465887019174) (lf 48933972287513) (lf 3350935)) (node (node (lf 35736342732825) (lf 1884227) (lf 35736342732825) (lf 35736342732825)) (lf 864796144299262110) (lf 1843297) (lf 3277117))) (node (node (node (lf 882795696314450053) (lf 3408255) (lf 882795696314450053) (lf 882795696314450053)) (lf 10920940888539839889416) (lf 647245) (lf 1958123)) (node (node (lf 113809185431687) (lf 92369580261406) (lf 113809185431687) (lf 113809185431687)) (lf 35737416605737) (lf 101553901283135817486237712) (lf 2040040)) (node (node (lf 981886983952629915) (lf 12080144436) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723839311931) (lf 53332555816989) (lf 3490065)) (node (node (lf 106113677910161) (lf 15772221512) (lf 106113677910161) (lf 106113677910161)) (lf 869299194305052832) (lf 1013431976714698912) (lf 3424585))) (node (node (node (lf 1122313) (lf 125353990062096) (lf 1122313) (lf 1122313)) (lf 483375) (lf 7315529805) (lf 139104396091597)) (node (node (lf 7674566190327676371080) (lf 12080021539) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849681) (lf 132505178546321) (lf 141304224653501)) (node (node (lf 121508719730829) (lf 13423263816) (lf 121508719730829) (lf 121508719730829)) (lf 139100906021045) (lf 123709890977949) (lf 3326235)) (node (node (lf 303139) (lf 1753195) (lf 303139) (lf 303139)) (lf 55531042054213) (lf 130307497681093) (lf 3539285))) (node (node (node (lf 92919001325703) (lf 13087473688) (lf 92919001325703) (lf 92919001325703)) (lf 11879686309) (lf 1695823) (lf 1080995317913796814)) (node (node (lf 29138736029701) (lf 15033720928) (lf 29138736029701) (lf 29138736029701)) (lf 12550856883) (lf 1531274456747122708) (lf 141303956119745)) (node (node (lf 122606218076303) (lf 125357211287616) (lf 122606218076303) (lf 122606218076303)) (lf 1564735) (lf 1826911) (lf 3162411)) (node (node (lf 95119098552453) (lf 16644866148) (lf 95119098552453) (lf 95119098552453)) (lf 7822338331541218279556) (lf 62129454227529) (lf 3457381)))) (node (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (lf 127005875314855) (lf 99135754527523827993837576) (lf 136904835899561)) (node (node (lf 95118293082253) (lf 109961632350236) (lf 95118293082253) (lf 95118293082253)) (lf 12819226791) (lf 53331750412361) (lf 9445818464106941382832)) (node (node (lf 10738671752) (lf 116559507521576) (lf 10738671752) (lf 10738671752)) (lf 104465887019174) (lf 6241869851) (lf 3514795)) (node (node (lf 53330676293661) (lf 16107044931) (lf 53330676293661) (lf 53330676293661)) (lf 1441187619047702576) (lf 53332689952801) (lf 3408193))) (node (node (node (lf 4764803079) (lf 83572547584016) (lf 4764803079) (lf 4764803079)) (lf 128104447402149) (lf 1679555) (lf 68727060930661)) (node (node (lf 113810124955783) (lf 109961766567966) (lf 113810124955783) (lf 113810124955783)) (lf 35737416572945) (lf 114912858284177) (lf 16846119099)) (node (node (lf 33537051025429) (lf 14362771508) (lf 33537051025429) (lf 33537051025429)) (lf 68723839311925) (lf 68725987057749) (lf 3227927)) (node (node (lf 123705863938201) (lf 14363033684) (lf 123705863938201) (lf 123705863938201)) (lf 1153027620231053472) (lf 1153045214430625952) (lf 3162443))) (node (node (node (lf 40134925950983) (lf 131951059927056) (lf 40134925950983) (lf 40134925950983)) (lf 1532077) (lf 5167947789) (lf 139104127590573)) (node (node (lf 1204243) (lf 12885426211) (lf 1204243) (lf 1204243)) (lf 106114751766673) (lf 14430150867) (lf 1139548160517701820)) (node (node (lf 8117414157133615939724) (lf 15302312036) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472885) (lf 123709890928845) (lf 3359007)) (node (node (lf 1466531) (lf 16913186940) (lf 1466531) (lf 1466531)) (lf 97926681079912863791333380) (lf 1062977070778040484) (lf 3293533))) (node (node (node (lf 92918464454789) (lf 123155503644696) (lf 92918464454789) (lf 92918464454789)) (lf 15906218149) (lf 5436465167) (lf 62129856946257)) (node (node (lf 46732801187861) (lf 1884323) (lf 46732801187861) (lf 46732801187861)) (lf 33538661720085) (lf 120960574963908) (lf 1157563659344150720)) (node (node (lf 8191210140627843104910) (lf 131954281152576) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4362592303) (lf 53332689936415) (lf 3309867)) (node (node (lf 125905424130181) (lf 16108011632) (lf 125905424130181) (lf 125905424130181)) (lf 1630279) (lf 1621357445551784008) (lf 3342697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2c50bc81f0fd1 0xc4a50dc5a51433 0xc62100c20106ce 0x7ec1894a1d85e2) (w 0x9ec13e815883f7 0x1c6c41586c6943f 0x17dc2e98a218fea 0x1fca511c63f07ae)) (q (w 0x3ec18147f39052 0x289e4148826944b 0x28ae3638a298fce 0xaa40614a2d8b4a) (w 0x28c635585ec945f 0x56c0b183270275 0x28d641a88329467 0x28de2c584030a1d))) (q (q (w 0x204251cc3eb0a05 0x3cc1814a3b944e 0x1bac3748974947b 0x27b437b8982947f) (w 0x6d408e4a3f947e 0xe2c1c882629483 0x29160d9811c9487 0x291e3c6881f0eb1)) (q (w 0x1f02524c8290f3d 0x10ec3978a4b9046 0x1600280010166 0x16a441988350fc9) (w 0x293640f878c8167 0x1f9c527c8290f9d 0x534523830694a3 0x294e10f85ee948f)))) (q (q (q (w 0x1fb252ac4070bdd 0x29663d28a578fde 0x29243c54a5b8b52 0x297e203850c94bb) (w 0x1f421d1c79f0745 0x1e441824a61903e 0x142a531c7d50e3e 0x1f9c2d54a658b1a)) (q (w 0x13fa533c7cf0e32 0x296c1d34a6987c6 0x29b6204850e94d7 0x1ae2537c8350f39) (w 0xb641314a718c46 0x29d61f1850694e7 0x1b7a53bc1a902f5 0xddc1d24a7988e6))) (q (q (w 0x14c431e86de94f7 0x29fe41a880e94fb 0x1b82540c6290d6d 0x1c4c3a14a838ca2) (w 0x1d0e35386da8e27 0x1f1a3adc71f0eb5 0x96c21d877f0fc6 0x2a1e10e831a950b)) (q (w 0x1e02544c409002d 0x13e23c0c25b0e2e 0x1402545c7190f9e 0xbe418c4a8d89be) (w 0x2a461b586dc951f 0x1cfa549c6bd04c5 0x15bc280473f903a 0x2a5e0d488b6952b))))) (q (q (q (q (w 0xe9254cc2f10619 0x16a43f6871f0f4a 0x10cc23284348e3f 0x1d1638b87448fdb) (w 0x1e2a54dc27704c5 0x269400b4a9d9052 0x195c37049a5921a 0x1e42550c571153f)) (q (w 0x2a963ea8aa38fde 0x1432531ca6309f1 0xdac1864aa78812 0x2aae10b831c9553) (w 0x20ca554c2f11551 0x29741d34a6f94de 0x13f653384fc955b 0x24d23eac7ef0fa9))) (q (q (w 0x2a22557c9410396 0x16bc36e4a898796 0x6fc0d488c49563 0x2ace31e86e0918b) (w 0xc6a55ac58d0a1d 0x15942da4ab78d5a 0x1dfe3bf825a9573 0x19ea419ca7f1065)) (q (w 0x4cc297467b8922 0xc6c46e4a7f89d2 0x20aa55dc1dd03be 0x2afe1818abd949a) (w 0x2b0e1a58ac18d96 0x1b2a562c81f1055 0x2b261848ac7957a 0x2ab41844acb83d6)))) (q (q (q (w 0x1ada556c1eb0582 0x151c3654acd8bd2 0x29d62b68a74959f 0x2b460c28057023d) (w 0x7ac569c5f90b9d 0x2b5e408869095ab 0x273a56cc3f50a05 0x24f256dc9bd0a26)) (q (w 0x256256ec93b0a26 0x21ea56fc9570a26 0xc02570c8790a26 0x1e36415871b0f1a) (w 0x18fc4e54ae38d96 0x14fc4b889c30dea 0xc02572c6cb0d92 0x1fd42e74ae783d6))) (q (q (w 0x1b1c574c82b0e36 0x247a575c63f0bf2 0x209a576c91d0a26 0x2bc61d08aef9492) (w 0x2bce3b7881f0f41 0x2b8e1a5854715c5 0x2bd60c983810749 0x1fa457bc81f0f6d)) (q (w 0x16a457dc42115f3 0x2bfe035883e95fb 0x1dec580c81d0e15 0xda41314b03800e) (w 0x2c1640f876e86d3 0xd5c1b44b079026 0x1c58087c286af 0x28ac2d043698876)))))) (q (q (q (q (q (w 0x1c6441386ca9603 0x2c2651486ca904f 0xbc41874b0b8b56 0x2c3e52884f2961b) (w 0x14be097855d0a5d 0x98a588c65d0bb9 0x1742589c35906da 0x1c5c38a4b1583d6)) (q (w 0x1c643e784f28e2b 0xe4c13d82628e2f 0xbc450e830f061a 0x2c660f58234962f) (w 0xbdc1314b1b8bf2 0x150407f84f6963b 0x1c6c3e884f2963f 0x17ec2e8471b9056))) (q (q (w 0xf5c38d47d183d6 0x2c8e1c483ba9643 0x2c964bb83d712dd 0x2c9e4af863f12cd) (w 0xe82578caf10d95 0x2cae1818b2994ba 0x1692596c4af0b55 0x2bbc3644b2f9612)) (q (w 0x1dcc3f787ba9663 0x1d4639087508f77 0xd845214b33822a 0x2cd60d683c1077e) (w 0x173a59bc4b50b51 0x13ca38ec71d0fee 0x3d444b4b3987ae 0x20bc3ea84f69677)))) (q (q (q (w 0x1c343858006967b 0xa7c14b83b88e17 0x2cfe3c583048e1b 0x107a50dca1b0229) (w 0x1c5c3da4b418bf6 0x5f25a2c41f1687 0x18fc4dc4b47825a 0x1b45a04b499362)) (q (w 0x24ec1eb89429683 0x2d3619f8ac09697 0xf5c4ab4b4f81f6 0x11743634b5192be) (w 0x2254036889e96a7 0x88c58e831896ab 0xbc41854b1d83ba 0x1dbe50b876e96af))) (q (q (w 0x1dd250bc2f11291 0x1f3c27b47758e42 0x17f421047cf8e32 0x2d6e0368b59895e) (w 0x57a59ecb3d0d8d 0x3ec27b4b5d825a 0x2d86096826296bf 0x96a390c7210f25)) (q (w 0x80c5ab4b039606 0x2d9657c85aa96c7 0x106a5b3c0fb167d 0x1dec12d4b69895e) (w 0x2dae2fd89f48ef7 0x98a3e1c7c30875 0xd541314b6d869e 0x2bbc368435586ce))))) (q (q (q (q (w 0x205640b881496df 0x16ac3488b718fd6 0x16ac57c841a96e7 0x2dd625783d70bee) (w 0x2dde1eb85f70835 0x1d225bcc0570229 0x1ed2414c78b1052 0xb0458d4b7b8fe6)) (q (w 0x2dfe38c8b3e96fb 0x1db25c0c1150e92 0x292459f4b838fe6 0x2cfe13d830c9493) (w 0x1ac25c2c0fb0609 0x205c3dc4b878dce 0x2cea5c4c74d0f73 0x2e2408a4b3b81f6))) (q (q (w 0x2e3657c85a89717 0x12d44274b8f96ee 0x26c0b14b91895e 0x1b403488469727) (w 0x1b45c58b58972b 0x45450c85aa9717 0x2e6632f85de972f 0x13e25cdcb7f0ed9)) (q (w 0x66444d4b9d87a2 0x293c3a44b9f834a 0x1c1c38280069743 0x1c1e0f58b808e0b) (w 0x1d343b8c8170ee1 0x2e8e3908b849703 0x2e125d2cba109ed 0x207c3a54ba783ae)))) (q (q (q (w 0x43c5d4c7a10e97 0x2eb617b832e9757 0x2d9a5d7c1e30465 0x2ec60f58b678e32) (w 0x2d662578b8d16b1 0x17825c6c4df0a15 0x1b40894bb387ea 0x2ede07b8114976b)) (q (w 0x2ee60f585fb046d 0x3625ddc12b02b9 0x1e2c1814bbd813e 0x2a8c18147198e32) (w 0x2e24089478b8e9e 0x2efe17180d89547 0x2f0645f806d116d 0x2ee25e1c1e30601))) (q (q (w 0x4ac0724bc580da 0x2f2659987f0978f 0x136a5e5c7910605 0x6ec06a80db0142) (w 0x296652c85aa979b 0x36c06a846b09b5 0x2f3e373869e88d7 0x4725e8c12f02b9)) (q (w 0x3fc5604bd38362 0x2ca41804bd58696 0xd2c0c48b2e97af 0x2f6e31f86c697b3) (w 0x2f764e48b8d13b1 0xcae196832b0d5d 0x2f7e32283490d91 0x1f8621d8a4b0fc1))))))) (q (q (q (q (q (q (w 0xe9a193c32706e1 0x2c3c2d24371857e 0x2db61ad8b6c9497 0x16da1b9c27b06e5) (w 0xf442834be18b1a 0x2f9624485b697c7 0xe9a5f3c4df0a05 0x2f525f4c345032e)) (q (w 0x1e4c1824bd58a96 0x4523c9c8310f52 0x1b42fe82391702 0x2fb6036823897d7) (w 0xb4c5b64bef8bfa 0x10825f8c3bf0776 0x4945424bf38966 0x20cc34741258246))) (q (q (w 0x2fd637b86b49067 0x182c5fbc6f30d65 0x97412f839697f3 0x18142e085ee97f7) (w 0x2b1656287f497fb 0x14225ffc5d30d92 0x161c2844c018b16 0x139c2864c0389ca)) (q (w 0x301e1eb84f8980b 0x30260368067109d 0x302e1a8836104c5 0xc6a606c61d0d6d) (w 0x78c1894c0f80a6 0x304e24886789823 0x17b260ac27d02c5 0x184435b4c178b82)))) (q (q (q (w 0x306e40f88129833 0xc6460ec29f0451 0x307260fc6ad156e 0x143418d8319181e) (w 0x30861a58306983b 0xe346054c2381fe 0x2c8a612c3bf0782 0xb8416a82631816)) (q (w 0x131c2df4b23984a 0x207c3fa4c278aca 0xf041708a428feb 0x16342de481f8776) (w 0x307655d8c1c9853 0x1304615c58b0b79 0x30be2b385be985b 0x30c62c385570b71))) (q (q (w 0x1b22619c085023d 0xffc2f94c358c7e 0x30e61088667186f 0x2ffe1eb863f17fd) (w 0x1b3e2e98ac50d9d 0xc6a611c78f1845 0xc6a61dc50d0bd2 0x205c3fb4c3d8422)) (q (w 0x30fe30286b68fef 0xdca620c60b0d71 0xdce187830d064a 0xefa3dbcc1b0f6d) (w 0xd6c5b68a43052e 0xf0416f8a429837 0x2e41554c438776 0x306c52182d30557))))) (q (q (q (q (w 0x306e621835b16da 0x98a622c3770631 0xf041c4838d05c2 0x88c18b4c478776) (w 0x312e1c482629893 0xc4a626c12d065d 0x194436d4c4f805a 0x2a6e14c8a9a98a3)) (q (w 0x2a6a629c04d0bdd 0xf04186831305e6 0x1b1c51d869098ab 0x316601785e098af) (w 0x16fa62dc4b30845 0x1c540034c5d88d2 0x317e2598c568e2b 0x108a630c2790bc5))) (q (q (w 0x31245b64c6380d6 0xefc1c68b6c98cb 0xb0c4294c678782 0x31ae05c818098d3) (w 0xe5a636c0b501b5 0xa7c18d4c6f864a 0x1082638c2f1143a 0x31c46374c738f6e)) (q (w 0x102c21a4c6f943a 0x2cfe59f830e98eb 0x304263bc5af0239 0xafc42f4c798662) (w 0x18fc5984c7b8582 0x1e9e3d487a698fb 0xe5418e82a10301 0x320614b831c98ff)))) (q (q (q (w 0x372641c4b30d21 0x2c5c6374c8589b2 0x321e178830d18e2 0x82a644c0bb0935) (w 0x322e187850307d2 0x323643182c31425 0x323e42882c31395 0x3246269860d0869)) (q (w 0x324e025804f01a9 0x140264ac4b3107d 0xd4c1314c978ac2 0x9841ba4c9986c6) (w 0x17042f54c9b84ba 0xe3464083be993b 0x1d863d487609903 0x2262648c40b1921))) (q (q (w 0x227a64fc96b068a 0x178a650c9bd068a 0x329636c8ca38d46 0x315435386350db5) (w 0x31561af83bb061a 0x329e4de83d713f1 0x32a6018827d0415 0x32a2517c499145d)) (q (w 0x18ec3604ca983b6 0x19de31b86768d83 0x170a209c3cb0825 0xf241fe43cf879e) (w 0xfde1e483f687fb 0xfea1fcc3c907f1 0x77411343fb8792 0x8a60ee8228844f)))))) (q (q (q (q (q (w 0x19922e1c6370cf1 0x18d433146658c6a 0x82e0ed820a8cc7 0x832103c1db040d) (w 0x76c107420d83b6 0x8260ed8208841f 0x2a6a33cc6370cf5 0x18dc609467b83b6)) (q (w 0x29c63798a709537 0x1932327c6310c9d 0x18c4325464d8c62 0x8560ec82148c97) (w 0xf7a1f0c3c507c1 0xf1c20043df878a 0x19be319866e8803 0x2d6a0f9c1d703e5))) (q (q (w 0x6dc6214b5b8a32 0x2ffe2fb8bfe9827 0x2f625bac51316e9 0x6dc60d4bd98a8e) (w 0x2c5e6388b169837 0x1a388c711000d 0x1c3c00347098e12 0x1c3e3bb825a800f)) (q (w 0x96a3bbc77904b5 0x1efc21d425b8efa 0x1df63e0843a8ef3 0x10ea3dfc7c50875) (w 0x1f2421d47c18f8e 0x14863ec85208877 0x14823afc8350ebd 0x205c39a4521906a)))) (q (q (q (w 0x1cde3f787368e6b 0x1d723a7c7ef0e9d 0x1ea439c475d8f52 0x1c3e410870e8e73) (w 0x1c223bcc8210ef1 0x208c3bb47099046 0x1df6411877c8eef 0x1da23b1c81d0ec5)) (q (w 0x20743d64769903a 0x1eb640e87b08f53 0x1a3d8c81d0ff9 0x202412d40079012) (w 0x1efe40487be84b7 0x1caa392c7e30e49 0x1f8c3aa472b8fc6 0x1f163f187de8eab))) (q (q (w 0x1f02388c7e30e21 0x1e6c3ab47c18fc6 0x1dae3cd876a8eaf 0x5a396c79b0e59) (w 0xf3400b4445888a 0xf261e48016879b 0x5a3cdc8e3002d 0xf0c00b47c7933a)) (q (w 0xf2e1e580168787 0x5a21fc43f002d 0x246c00b444b8896 0x1f664ca80168f93) (w 0x5a3efc989002d 0x268400b47e39352 0x1ff64c680168fdf 0x5a404c955002d))))) (q (q (q (q (w 0x21dc00b48179332 0x20864c88016903b 0x113a00bc939002d 0x239c2274015802a) (w 0x36006844e9047 0x208a008c011089d 0x7841e7444f920a 0xf3e0ea879a83c3)) (q (w 0xf0a3cdc9030f8d 0x23543e443c391ca 0x1f2647d87d88f8f 0x1f8a3ecc8ef0fbd) (w 0x24243f747df9222 0x1fbe47987fc8fc7 0x205a3fec8dd1011 0x21ac40e480991fe))) (q (q (w 0x207647b8820902f 0xc7200bc8d9002d 0x7ac1824821963a 0x20d60f585d29047) (w 0x22ca435c0791921 0x82a43bc33d067e 0x23561878b3f005a 0x2692471ca9d15cd)) (q (w 0x282c0068011002a 0x23de38c879e91cf 0x241607f833d074e 0x7ac31f878d0d91) (w 0x199414186dc8f1b 0x7f417a830e9237 0xb1431f8c829273 0xcfc1a2889692ab)))) (q (q (q (w 0x246e48d86d89313 0x1a424c6c4c10b69 0x12d411d8991960e 0x1e3a4cac2c300ce) (w 0xb7c625471d8e3a 0x26661e083bb05a6 0x2184198833f1302 0x282c31f89950f1a)) (q (w 0x169a4cec1eb0bf2 0xe3c29888cf0b02 0xc024d0c3bb0dc2 0x2a7452b89a10662) (w 0x8ec31e876d0ee6 0x68c25a82c3132a 0xe341df49a180ce 0x266464c82d31353))) (q (q (w 0x282c4d0886115cf 0x2c1e28a89cc9343 0x2e1436e856f1399 0x2c6c108831b0d4e) (w 0x1e7c3d08a9d160a 0xb040d28377074a 0x24bc50889f703d6 0x260419e88b10662)) (q (w 0x1db45b389cc963b 0x84436e82350ade 0x2c7418c831d0d4e 0x17e4198833d1162) (w 0x260416089f703d6 0x1e7a58ec92f1422 0x2c745b3c3a711c6 0x26844c081a50582)))))))) (q (q (q (q (q (q (q (w 0x7ac2fc899d142a 0x24bc4fb8a1112d2 0x8d24cec88b129a 0xddc10883a515e6) (w 0x2d5c0f18a1d0636 0x6944fb85f905e2 0x28444b4892f0582 0x2c7663889689343)) (q (w 0x694596c5191659 0x268458e83569887 0xe9a4d0c9eb1416 0xa9406a4b1d8662) (w 0x31544c04c4b8532 0x289c61a49a19342 0xb0463e83a698ab 0xc4c654816298fb))) (q (q (w 0x173a648c5311907 0x30445754cab8fe6 0xcc41a288b11922 0x27dc49781a518fa) (w 0x36404a814a95d7 0xb4c46782a5024a 0x199c4308c1b17e2 0x127425a84a30956)) (q (w 0x282448586910d16 0x25614489a31416 0x2541568c6712d1 0x1fd440a8ad303ce) (w 0x20c4415882d0eba 0x22c40cc85470da2 0x282c198835d16da 0x25a204ac63f0bf2)))) (q (q (q (w 0x1a4425a88611332 0xab4505882d102a 0x3244458414b8782 0x2540a586c70a8e) (w 0x285431f8aeb1302 0x27dc2fc89eb1342 0x27ac4ce892f1422 0x3d427a40959116)) (q (w 0x267625784228297 0x273c65389bd00da 0x2b4e07a84fc9343 0xf5c4ce4aeb8a82) (w 0x2d56450889f16aa 0x4545f8cba109e9 0x319e2a080f51837 0x2dca5b2cb650845))) (q (q (w 0x45263ec6410956 0x9e45494cad974a 0xc32657c6e10dba 0xc32658c6dd0d4e) (w 0xb4c13142f385e6 0x12ac21d4cb385be 0x1a9c36f4cb58946 0x32e6352850c996f)) (q (w 0x1a4265dc0f10229 0x169253ec5ab14fa 0x1b8c2d4457b8af6 0xb041d34cbd8d1e) (w 0x18c4319868a997f 0x7640eb82349983 0xbd435d832e9987 0x269447382630256))))) (q (q (q (q (w 0x27c05a80bb0172 0x37406d809b0142 0x14ba197ca0b121a 0x14be35d859109ca) (w 0x26ec25f84cb11cd 0xcbe02b806d065e 0xbd4662c4e701c9 0x2182664c12b198f)) (q (w 0x332e4868a0b1966 0x32f2666c2f31965 0x1d0265ec7f11036 0x10c3a0c10b000e) (w 0x8e407c80eb199f 0x330c3a881150226 0x3d427b4cd18eea 0x193a669c5150a82))) (q (q (w 0xc62327c7c1100a 0x335e1788cd5871e 0x63c66cc969119e 0x3ac084871499b7) (w 0x4540898cd101f2 0x2a644b44cdd8ea2 0x33862fc89f699bf 0x1692671c53309e5)) (q (w 0x339e2998ce58af2 0x43a2bdc5330af5 0x1f9a674c0eb020e 0x33b62d28ceb8f9e) (w 0x1c2a677c6670d1d 0x3374031805b19d2 0x14542bd87c3196a 0x337625584a30ea2)))) (q (q (q (w 0xbc4678c1e30621 0xf144c989530ba2 0x33d62038a0099e7 0x96e1a6825b0f2d) (w 0x8ea3cbc53d18f9 0x1cf263ecb0519e2 0x14dc6724007800e 0x39c0788cce8e7b)) (q (w 0x1d4408a81130472 0x137c54a4ccf8eea 0x29a62b58a6899cb 0x33de2c9859111cd) (w 0x33e626f8a690a16 0x26ec67dccf50a19 0x8ec2e5869099fb 0x33fe03684af0846))) (q (q (w 0x273467dc4df19f5 0x338467f89bb19a6 0x74c04a4d0193ee 0x27344dd870319f2) (w 0x205468085150a32 0x1e8c5278b0515ee 0x22c41d3879f0f42 0x2e7c48689dd1302)) (q (w 0x337c198835f06d6 0x19f41158597021a 0x1b41eb8422812b 0x26c04080dc83a7) (w 0x31b603a8c6c9a03 0x255a681c53109ed 0x335c4af4d0599ae 0xe3c1db4d0792ee)))))) (q (q (q (q (q (w 0x342e25585aa9a13 0x343602d81090225 0x173e0eb85cf11f1 0xb0466dccdb1301) (w 0x337e1af8cde9a1f 0x2a62688c2c11302 0x344404a4d1386be 0x2c9c29f86c6812b)) (q (w 0x1732593c95912d6 0xf144c989a70c7e 0x18c43648a0c9a23 0x345e37d83c09a2b) (w 0x269268cc5930a1d 0x345a68dcd0118da 0x345e458835d0382 0x1b1c4158a6119a6))) (q (q (w 0x2184156867d0b2e 0x14fc16089810586 0x28544fb863f142a 0x33644c04d1d812a) (w 0x14c45464d1f8582 0x26041568d169a43 0x348e5ed89f69a2f 0x32d2692c58119b1)) (q (w 0x1b941c187810a42 0x1a1468f8125146a 0x34942d384a30956 0x28244858d23104a) (w 0xae468b8d0f1346 0x260469085970562 0x285416188610582 0x27344ee867d012a)))) (q (q (q (w 0x27346908a2b1a3a 0x27dc31f89dd1a3a 0x336a092c095142a 0x2f6c50a4383834a) (w 0x209637183a48957 0x169466e8cd91302 0x1e9c40a8a570d16 0x12ac418882d105e)) (q (w 0x242c28a838316e6 0x285431f89a31412 0x28ae2b688e68957 0x33f428c84af16e5) (w 0x12ac4e684df0706 0x27dc31f89dd19c2 0x4960928095142a 0x14fc255ca8d1399))) (q (q (w 0x28540928b738a62 0x13ca04ac09513ba 0x10c11b4125878a 0x1dd43a8805b0226) (w 0x1de4400864c99b7 0x2006318826d08ae 0xb2e165870f0f05 0x1f2a387c0290ba5)) (q (w 0x12de25b87838ef2 0x1b1a155c3950555 0xf7438b47cb8c62 0x33f619b86ca99bb) (w 0x452003c0070209 0x5c2082c06301f2 0x1b411b4d0f8252 0x1c3e0f6870e9a2f))))) (q (q (q (q (w 0x343408981070e11 0x347e1af8b569a3b 0x1f7407580e70aa1 0x39e3e187bf0e16) (w 0x1412691c4070bd5 0xc840b84d2789be 0x1c2c3bd83790742 0x34a63a083219a1a)) (q (w 0x1b22695c06d0841 0xe82134c64904d2 0x3840034d2d86f6 0x34c601a83c89a5f) (w 0xe82699c06d0229 0x343a69ac33706f2 0x33c466d428f851e 0x33c607584f699b7))) (q (q (w 0x1f22687c5810b49 0x34de00680150022 0x8ea69cc3d11a4d 0x297a69dc1ed00c6) (w 0x10c6974d3d89be 0x330c11c8113022a 0x2e065c0823a9a7f 0x304411d4d41822a)) (q (w 0x350e0d6813a9823 0x34fa698c1db1a61 0x15dc2874d459a76 0x30463ba8c109a8f) (w 0x22fa6a3c3ff1a8d 0xdf41d24d059a0a 0x1dec39f810a9a93 0x1e9c1d28cfd0526)))) (q (q (q (w 0x8e402187cb1986 0x44c08a80e10eea 0x18c42e6473f8ea2 0x140c23685748f97) (w 0x2ec26280d89a97 0x19c4206849a9a9b 0x353e2c980bb098a 0x1b1a6a8c0150795)) (q (w 0x33a41b4445788ae 0xda6082857b1a1a 0x20163e088050c95 0x4146868ce91605) (w 0xabc3d387511a6a 0x11ec5424d53856e 0x16942bd8cfd08ae 0x354c3f888310b56))) (q (q (w 0x115e29f82b7055e 0x33a41be83431605 0xe9c69a81051a1a 0x1fc43d38751074a) (w 0x44a581c53f0b4a 0x1cf421d4d359432 0x354e0708d2f0e2a 0x1dfa696c3371a59)) (q (w 0x2a126aac2af056e 0x355e1d2834306fe 0x356633982230bd9 0x5400680110fdd) (w 0xe341dc47ef93b2 0x16a457c84229ab7 0x357e33786e49abb 0x27726b0c79d146a))))))) (q (q (q (q (q (q (w 0x6ac68d4d6396e6 0x233c6b3ccc91acb 0xb8c16b8b609ad3 0x135c0d58d1b02fa) (w 0x1cfc664806710c2 0x2774505890d119e 0xddc1a187e7144e 0xe9c1a288b1074a)) (q (w 0x2d826b5c7f10f4e 0x6ac68d817d05c6 0x44a5b0ca0b121a 0x34b45424d6d8e82) (w 0x1f9c3d38cdd1adf 0x1c6c3634d718fe2 0x16ac25b864708a6 0x242c5c689cd1ae2))) (q (q (w 0x35ba323c9a31412 0x2d943f883d50f4e 0xf562bc857d0b56 0x1c6e67e8aef1a59) (w 0x2a1403684a707a9 0xafc15782b70c8e 0x1c6c4d18a091216 0xf562bc857d0aee)) (q (w 0x2bce1d28af30471 0xd0c542837f0426 0x3ac07c86cb0e16 0x19c6688cad1062) (w 0x84e38d87c3096e 0xe941a1837f0c8d 0x12b466e879f074e 0x2e342d589cd0426)))) (q (q (q (w 0x282448589bb1ad6 0x15f42bb8a111346 0x27742c083d50af2 0x1dd46678d3e8427) (w 0x1fc41ed83d70ea2 0x191e03685ab16ca 0x289c63e83310d95 0xe9a66ec79f0f42)) (q (w 0x129c66e8cfd9aae 0xf54109806d0c8e 0xbf42be85790b02 0x27744d18a091216) (w 0x84e38d896905e2 0x120c26b8d2b1375 0x199c337869d08fa 0x21843c086e5101a))) (q (q (w 0xab415f82af0736 0xd0c5088a091216 0x35c0bb81588737 0x135c0d58cf70142) (w 0x19c4dd88611ad6 0x233c39f805700da 0x18f41cd83a50702 0x28d457b88b10d8e)) (q (w 0xd141a187a7144e 0x1f9c3f287e90662 0x84c2d28b2f0fe2 0x165c6b186ff0e36) (w 0x1b0c04a8a1113ba 0x209a0bbc98113ee 0x33f4189879f0662 0x1f042188d55005a))))) (q (q (q (q (w 0x269422884c907ce 0x17bc338822511ce 0x1aa427384e50bd6 0x1c6c2be85790a22) (w 0x268c504890b0aee 0x84e5b984071302 0xafc35084d710c1 0x11b40b1439b855a)) (q (w 0x2d840d5843119ee 0x19c43084d70136 0x89411989a500ae 0x332418f82110446) (w 0xe941bb8381119e 0x18f42e488b10736 0x1bfc3638331068a 0x1e9c3ba8a270d96))) (q (q (w 0x84c2d287f10fce 0x1b0c2cb896905e2 0x280420385f51302 0x27dc2fd89bb16e6) (w 0x25450889dd02ee 0xbd459f8c8a82ef 0x33ec4dd42139472 0xe6e28a8519139a)) (q (w 0xe820bbc9dd02ee 0xdec19a83d58f4e 0x15142108a850f7a 0x339428888b107fe) (w 0x268c504890b09be 0xdac0d58c828b93 0x17244e685411162 0xafc15782b710c2)))) (q (q (q (w 0x27dc2fd89810456 0x172629889bb00da 0x1a763d38b1d1821 0x273439fc4df0a21) (w 0x1ef421081d307fe 0x17ec2cd85c90d3a 0x15dc4dd806d13ee 0x233c2bc857d1302)) (q (w 0x2bec2d545c98b02 0x239c2068a00901b 0xf44693856b0ab2 0xe843d08af7083e) (w 0xdec67288b1066a 0xffc40684a7150a 0x282448584df0a22 0x1b44fb85fb1346))) (q (q (w 0x2d1251cc2b7055e 0x27341eb850f07fe 0xd043bf4afb9376 0xe941d3837b06fe) (w 0x8e40218d528683 0x1d2c5828113022a 0xf6c45883410f42 0x1fc43e0841f19ca)) (q (w 0x1a741ff84a70f7a 0x137c51c85110c8e 0x16042e48afb09d6 0xbf42bb857d0af2) (w 0x26044d18a091216 0x27dc2fd8177142a 0x17264ee89bb00da 0x154419a8d610741)))))) (q (q (q (q (q (w 0x2a1440387db06f6 0x8da19ac77d0ef2 0x339445846478422 0x127c19a85378a6e) (w 0x34e46ae433588aa 0x242c27583351473 0x17ec50a89a31412 0xabc15b853113ee)) (q (w 0xcd64c089bb00da 0x336c08a810501cd 0x1fec2e64afb8ea2 0xdac24f880115f6) (w 0x14cc1eb88b11aba 0xcd44e6853d0a82 0x28544d18a091216 0x26ec03689f70bf6))) (q (q (w 0x10c073433585e2 0x44c08a8d3b0472 0xd043d0874b160a 0x1de43e087db0aa2) (w 0x13ac29b806d0bf6 0x28544d18a091216 0x9d42e9453793ee 0xe9c1bd834d03ce)) (q (w 0x1e5463e87a1074a 0xf5c458877906d6 0x14dc4e685410a66 0x1fec2d48455093e) (w 0xbf419a869d0fe2 0x17ec50a89a31412 0xbc44dd806d13ee 0x121405843359302)))) (q (q (q (w 0x1143848d290e5e 0x17ec5b2880d07b6 0x45407087610f4e 0x16943f887510226) (w 0xdec6af434d80da 0x12163be8a85100e 0x32a40b081210a41 0x4861b5856f0622)) (q (w 0x336c1ab82231401 0xddc1c0831f0e82 0x268c505890b121a 0x3844b482f10bf6) (w 0x1b43a88113022a 0xe8409f85208a6f 0x4543d380f10a6e 0x2732078c06d0ea2))) (q (q (w 0x3c445881211672 0xd3424f84a7090a 0x28d415f82af056e 0x1f9c3f2869d149e) (w 0x172419a85a50fe2 0x242c115896905e2 0x2544ee89a31412 0x17ec0bb8a151302)) (q (w 0x3c64dd806d13ee 0xb5c5b0839304c5 0x135c0d58d1b05c6 0x262090ca0b121a) (w 0x3441bf8273000a 0x1ccc1d283a701a6 0x10c5d740058f42 0x45408280e70622))))) (q (q (q (q (w 0x4fe3a58b050226 0x218403382bf000a 0x1c9c1b58cc90242 0x14f42a087791162) (w 0x268c504890b0b36 0x15e42be857705e2 0x16044678cf9139a 0x33240904005942a)) (q (w 0x38c22c81468243 0x43c2d58741096e 0x293c3a8875d0fce 0x22c407a84f70fae) (w 0x16c03388610242 0x268c504890b00c6 0x25a420a8a1113ba 0xafc0684335919e))) (q (q (w 0x22c4020812110c2 0x41467880f50e82 0x1ce45278113022a 0x16ac3f887e70ea2) (w 0x25a44ee89a31216 0x319c458434d919e 0x218425b812107ba 0x105450889a31412)) (q (w 0x1d3c020811287bb 0x8ec1398773019a 0xdec1bf81e304b6 0xe941d383110e16) (w 0x1e8439980eb01f2 0xafc17e8c7d195a 0x29c2b884748a6f 0x239c4d2865707ce)))) (q (q (q (w 0x17ac2f78671044a 0x280420385110d52 0x332429785370bea 0x282448588b106d6) (w 0x33e44e682f11346 0x2ea408a4537942a 0x14dc07a83410b93 0xafc25687c30f82)) (q (w 0xcd41a6849d07ba 0x233c67c89cd000a 0x15dc2be85790b02 0x27744d18a091216) (w 0x164b48a151422 0x33a419084870dc9 0x1d843a887a70702 0xabc3f28a350fe2))) (q (q (w 0x242c1568d69056e 0xcd645889a31412 0xb5c1a0ca930dbd 0x33dc1978657069b) (w 0x48429781ab04ca 0xdec1bf88cf04b6 0xe941d383770702 0xbf43f887a7066a)) (q (w 0x282c504890b121a 0x135c0318cfb139a 0x22c41b5806710c2 0x1d8419043dd942a) (w 0x33a4372883d0f4e 0xe0415b82af00c6 0x1a7651a86e48a6f 0x35a41c085370e8e))))))))) (q (q (q (q (q (q (q (q (w 0x268c504890b055a 0x1b9229bc06710c2 0xd32399c3a514de 0x33dc197865705c6) (w 0x233c090852f0356 0x282c48683770702 0xcbe1b5806710c2 0x11f423f85370e65)) (q (w 0x218426b83dd0b52 0x1504458832f00ce 0x28542988cfb139a 0xabc15b8484869b) (w 0x1f943d38a35074a 0xd3425b85a90fe2 0x14f42a088b1065e 0x282448585310a66))) (q (q (w 0x105450a8a111346 0xd360338cfb139a 0x14de2b8855d11cd 0x22c450a847707ba) (w 0x6ac19088ce87bb 0xabc15b80dd0162 0x1cc44308a09055a 0x1cc648589a30e16)) (q (w 0x233c2b88cf70241 0x1cc41d28381065e 0xdac18883dd1952 0x33b407580f51162) (w 0x1fc43d387510ec2 0x218426b834d0b4a 0x15c031805b00ce 0x284400282f1142a)))) (q (q (q (w 0x2544c081770456 0x3c44b48cfb139a 0x412090c9f713ba 0x21843f883350ea2) (w 0x33a41904311857e 0x1e9c3a88761020a 0x233c1c086e5107a 0x16a423e847f1ace)) (q (w 0xadc43084d70622 0x242c15682bf055e 0xc4645889a31412 0x96c10881e70465) (w 0xddc1bd837f063e 0x1e9c3ba83a5074e 0xcbe35e86de84b7 0xb5c65786970681))) (q (q (w 0xe044678d6705c6 0x11f4252873310c2 0x96c3f885a9093a 0x1504458836b0622) (w 0x242c48682fd0a62 0xbc450a8a0b1412 0x96a19accfb139a 0x1d4408a80f50622)) (q (w 0xbf419a85a50fe2 0x27341788a091216 0x2cc242431199f6 0xafc15782b7096e) (w 0x9cc02080cc866b 0x45408283a701ce 0x1cdc3a787a30226 0x79c11987730ee2))))) (q (q (q (q (w 0xdfc18f87810422 0xe9421d837706f6 0x16a425b813f0f42 0xdac19a825b0fe2) (w 0x14cc29e85411162 0x268c504890b05fa 0x2c2066c2f1142a 0x343468e83210e5e)) (q (w 0x218426b8d67119e 0xab415f82af056e 0x33c407a88b104b6 0x1d845278115020a) (w 0x1fc43f387a70ea2 0x48418880cd0b4a 0xbc40028cfb139a 0x282448582fd12d2))) (q (q (w 0x28440bb89f71346 0x10544c089dd012a 0x33dc287400581e2 0x27741cd80048163) (w 0x3363a88112800b 0x17ca073ca570b55 0x2e0c11b40f1881a 0x4fe69280048243)) (q (w 0x22c40bbc35d1531 0x78c323425b8a8e 0xcc43ba83130636 0x96c2d28b2f0fe2) (w 0x4fc4b4825b85e2 0x27dc2fd8519000a 0x2852139c9bb00da 0x9ce002827319be)))) (q (q (q (w 0x292a188cac50b99 0xc863778a1516e6 0xff45b680350625 0x1a8434f846f0ce6) (w 0x101c21883d10642 0x2734505890d0c1a 0x33ec4e685151402 0x218426b82eb00ae)) (q (w 0x2852190ca1100ce 0x96e12d83359a26 0x289c36385c709e5 0x2dcc2d287e7149e) (w 0xc8412d83350a2a 0x25a467d89cd0a2a 0x1404a89dd13ee 0x33b2002c13f04e6))) (q (q (w 0x10d204ac54101ea 0x239a09fc60d080e 0x1212dc4bd0992 0x115c58140058706) (w 0x1ada190c58104e7 0x31bc54c43358c16 0x26dc4758c868683 0xbca1c1c06d069b)) (q (w 0x1abc29486c10652 0x1adc373860b03c2 0x1ad20f0c6b509be 0x11b41fc42f38dce) (w 0x2c1eec5010a06 0x11fe35e86da88af 0xe0e036838312ad 0x255c17881e11719)))))) (q (q (q (q (q (w 0xd344ab45299356 0xe8438b879e869b 0x171e29f830d0662 0x2c5a323c5c90749) (w 0x283c58b46979392 0xd5c32c86da8d3f 0x2aa4456472f84c6 0x303c28886a50e5e)) (q (w 0x1b9c359860b0452 0xf5c63385c70d3e 0xddc178831b18e2 0x2e3434b8a1d0726) (w 0x139c288472f8456 0x1e564f98b168e63 0x1cbe1a08abb0e5e 0x1fa42008af7083d))) (q (q (w 0x41468e83690f5e 0xab45e748019a1a 0x1e8437283a50cce 0x20043a3874b146a) (w 0x129c24f849d0c16 0x1c2a3a3c5811aba 0x20066868ce9020a 0x25ac3a3c74712c1)) (q (w 0x25645a883810642 0x254c46d88bb171a 0x1cbc4af85fb12c6 0x201e0028383069a) (w 0x79c1a186490d9d 0x49c29087e48c93 0x2a143aa857919ce 0x3ac24f84a70efe)))) (q (q (q (w 0x14fc60d8b650c92 0x2bea093cc670bf6 0x74c5b287bd0a7a 0x1f5c27946498bf6) (w 0x79c2e946cf99a2 0x1b8454287fb0c7a 0x1d56298853315f6 0x1fc43a88cdb1ad9)) (q (w 0x306c2d280eb01f2 0xabc36747558eaa 0x49e29f871b024e 0x254c46d86e712d6) (w 0x49a367c5fb12c6 0x15f432441278bf6 0x1212324c5fb1aba 0x1d5457d8255107a))) (q (q (w 0xa24324859b093e 0x1a9c35e865904c6 0x14cc29e8a910dc2 0xdac2fd867d0a62) (w 0x346a789608c93 0x1ff404d81630ae2 0x6ac29789650072 0x44c5d084f28e37)) (q (w 0x12c4425871b0e82 0x306c5b280eb01f2 0x49c4b5836b0c92 0x319c44c8cc90d9e) (w 0x5945c6895916a2 0x254c4b185fb100e 0x257c46d896511ba 0x141c1834d0e5e))))) (q (q (q (q (w 0x1d562c08b2e8e5f 0xbc429f830d0662 0x1ff455489828ffb 0x2c5c633889b117a) (w 0x2e344b887fd964a 0x201e470897d12a2 0x1aba397c3830e5e 0x137c0f0863b0c72)) (q (w 0x1a5c1a041e185e2 0x22b20f0c1e111de 0x1a7c54c835706d6 0x31c41eb85c718ce) (w 0x1e5450e837705e2 0x171e0f083411576 0x171c470897d0ff9 0x34c20f0c34d03c2))) (q (q (w 0x341fc45c78022 0x1a7e247850c8d2f 0x140429187958b2a 0x14023fec4df0b2e) (w 0x260e281869708da 0x1ff42c8859312ca 0xe043a347fd89be 0x236c2bb827312d6)) (q (w 0x9ce2fd896312a6 0x1fc438d87410199 0x306c2d280eb01f2 0x49c4b5864906d6) (w 0x3574258884b0d9e 0x226413988bb1992 0x1ff44ac8b5118ce 0x23744a989630bf6)))) (q (q (q (w 0x257c4a888db12ca 0xd34397857703c2 0xe82066c383000a 0x15e43e041279662) (w 0x15e43e141e18afa 0x1a743f242738afa 0x2d041ff850c869b 0x14644db85288707)) (q (w 0x33600280cd0a2a 0x2d540f1836716ad 0x2c1457b8cd3046a 0x98c3cf87a1149e) (w 0xddc1c98211074a 0x8ac50e8c710636 0x8d617882c10bf2 0x1e943a58a5706d1))) (q (q (w 0x1ccc1d286690f42 0x2f042c083678702 0x2e344d58797046a 0x26144ab85f90582) (w 0x23a44da88eb136e 0x1b44d8896f1372 0x2e344d543698456 0x19262fe8b6a8a53)) (q (w 0xddc34ecc3d15e5 0xb04367c2f1143a 0x2e3438dc9cb12b2 0x1b3a294c5290c92) (w 0x26e44ab82c10bf2 0xcc467946cf9362 0x1e9c66887f3074e 0x1cbe0e987bd0f6a))))))) (q (q (q (q (q (q (w 0x24244b38b171199 0x32f434e4747940e 0x264c4af8cd105e2 0x1d1c16084af0e5e) (w 0x2aa4457469d8c92 0xf5c1908c671426 0x267c502890712ce 0x12bc38f432193ea)) (q (w 0xc861c083210582 0x14a4367869d0b02 0xda440380cd06d2 0x30ec3164369819a) (w 0xbc426f85298d6e 0x1e5c1b38bc08e8f 0x17e43a389ab046a 0x26dc4c289570582))) (q (q (w 0x26e447489b511d6 0x8ac03689b112de 0xd9e367896e846b 0x1b3e5f383d11ab9) (w 0xbc42944797895e 0x1c6c26f879712ce 0x25c2294c6490456 0x1924294897f0f2e)) (q (w 0x1a72294c23506ce 0x12bc6ae43218642 0x14a4190897f164a 0x15dc11a83670c92) (w 0x8d6066800506d2 0x2c1457b881519fd 0x136a190c7a10f46 0x1d1c4ab43678912)))) (q (q (q (w 0x145428c89ab06d3 0x1411580cd046a 0x8d629f85a4819b 0x98a26dc6f50d69) (w 0xc2a294c2e105aa 0x33234ec1df03b6 0x144238dc00509b6 0xc3420f86ad07fe)) (q (w 0x1d1e1eb87170f6a 0x295c2d285811a09 0x2d2429f86c7105e 0x1e5e4d589bd0a2a) (w 0x1ff608a8a190b51 0x201e28886a90bdd 0x8043ec84110a1d 0x27244778cc91486))) (q (q (w 0x1f6654c89588403 0x2284417854701cd 0x1f64198835d15ca 0xe644e589cf095e) (w 0x39e28c80050dd6 0x1d1c54c853f12d5 0x2a644af47478a32 0x192403687470fb3)) (q (w 0xbc463247478f2e 0xd7444c8893115a 0x319c50e8b509127 0x224e03685191126) (w 0x14fc2d58a2915c9 0x23764fa89f9095e 0x39c3a383ad1125 0x143758b8d0f2e))))) (q (q (q (q (w 0x22a2073c71b019a 0x1b428c83d718ce 0x1d1c19888dd06ba 0x1e5c28c80e7138a) (w 0x3341cc86eb171a 0x1435a871b000a 0xeb6208850c81cf 0xe0a1b4c22b06d1)) (q (w 0x34842d287e915ee 0x2f9c25783d113ea 0xda428c806d0d9e 0x15dc26f86b70bea) (w 0xf5c29f8a4a86d3 0xe0e28c89cb1426 0x3840228145000d 0x44c08a8ae51602))) (q (q (w 0x273c3a88a270c7e 0xf6c3f887e711da 0x16a457e83c507ae 0xbf41c184af1aba) (w 0x1e28c86eb0732 0x14fc59783310fb1 0x192400389c313f2 0xda43cb851900da)) (q (w 0x39c35a85770dd6 0x1e00280cd0e36 0x2c5a066cb430845 0x22f44a8897d11c2) (w 0x1c5a070c18f034a 0x37442040e78a7e 0xd741d98033005e 0x11b418983f906ce)))) (q (q (q (w 0x10442818a8d1a62 0x143426f84570dea 0x1bd426f86b70c5a 0xd9e0c78d04828b) (w 0x63c4608cd712b1 0x335c5138b2686d3 0x284c4d088d10f6a 0x192428c83690a7e)) (q (w 0x63c0d1814506ce 0x165c11581850332 0x1c07086f50dd6 0x8044e24369800a) (w 0x23044288ccd076e 0x8061ae869d1392 0x12bc4668cd712cd 0xf5c38b87b503a6))) (q (q (w 0x231a1c1c519031e 0x8041c1c3831a0e 0x6941b3864906d2 0x6640c781a3028a) (w 0x1bd42cb822b030a 0x806002800701c2 0x2d541eb80e70f69 0x228445788a71166)) (q (w 0x18fc58043b38a32 0x272c4e189cf095e 0xda410085770706 0xd9c28c86490766) (w 0x38437a86eb028a 0x614002822b0b2e 0x68c0c781a50332 0x1e00286b5000e)))))) (q (q (q (q (q (w 0x38620184091aa1 0x281c00a80110fc5 0x19145b783a6828b 0x101c28742018686) (w 0x100c2c9850886cf 0xe0e03a843486d3 0x89a1d9c4df0a19 0x89e2f785eb0546)) (q (w 0xf6e21a802f0859 0x1cca34ec3fd0859 0x307a367c3810b02 0x2cfc105471b9576) (w 0x8a40048b0d0e8f 0x8ac1788c710636 0x1c00286b70c22 0x1e5c30889608f2f))) (q (q (w 0x1e00380050d6e 0x10ba3cbc4e70799 0x1f661e6804b07fa 0x58a1e5c3cb0a19) (w 0x2e406c47e38142 0xe54624485185ae 0x237635b80049127 0x1446e860b13a9)) (q (w 0x333c6a248e1800e 0x32f439787510eea 0xb0419083a50702 0x17ec47089db095e) (w 0xbf44d6851900da 0x6944e9898b11e2 0x2752190c00712e6 0xc8446e872f8c22)))) (q (q (q (w 0x1ada190c007000a 0x1c0435a48dd8bea 0x242605a80d491d7 0x214c1ae8ccd1a11) (w 0x63c0d188a31186 0x23cc4ec81850332 0x151c0bb88a291e7 0x2cb439789ac82ef)) (q (w 0x1adc363882f14ae 0x23844ed863f11e6 0x1c190817713a6 0x1bac35a4177800a) (w 0xc840bb89df0e5f 0x288a002c007000a 0x144ad41778a7e 0x12042d44005800e))) (q (q (w 0x3522003c49f0836 0x14644dd43218566 0x23ce092898691c3 0x26124d0c46f07f1) (w 0x288e1e383c50836 0x292e06d802b01b1 0x16a2537c2bb074d 0x85c18b4a918afe)) (q (w 0x2aa619f86c89527 0x188c562c6f50d71 0x68c25885a895cb 0x2c0e25d85bc95f7) (w 0x2ac258bc6e90d69 0x194436c45ad8b5a 0x326429489a89563 0x47a58ecc4706a6))))) (q (q (q (q (w 0x1f5427d4b2791aa 0x2d0e02684129663 0x2d16285850d0b16 0x17925aac04b18a5) (w 0x194c3504b618ca6 0x28a651485a696d7 0x2c725b7c58117b1 0x1f408f4b1d8dde)) (q (w 0x3fc2a08cec9707 0x2ebe55b850c9743 0xf325e0c4b50d21 0x123c2094bcf80f2) (w 0x139c286850b17b3 0x2f4e0388bd29823 0x30f63478b710b55 0x46a623c3d709f9))) (q (q (w 0x1c408e4c5380fa 0xd42ed820a98cb 0x1c143d583de8bb7 0x1d1e3a3830e87bf) (w 0x1b7a3d5c65f0dbd 0xb7c1db4c6784f2 0x17ac56685ec98df 0x322e2e085de98fb)) (q (w 0x1772664c6170d65 0x8d2666c6050b82 0x8945fe42358a2a 0x52e1eb814a97fb) (w 0x2cd61a88cb31669 0x333e30285c118f9 0x33460e08cb30781 0x304a669c4070859)))) (q (q (q (w 0x32cc1db4b35966a 0x1a462d4cd7836e 0x2d5c1c4867a99b7 0x2d5e26986a08cf7) (w 0x52a573c1cd15cd 0xf5c27a414b8a2e 0xcfc3c64cdd8a26 0x33ce37b85b899bf)) (q (w 0x49267ecbf1021d 0xbd46984cff8a7e 0x492682c313061a 0x134c2da41258a96) (w 0x34261f585069a0f 0x343637684d90b75 0x17aa68dc727012d 0x162c5f24d1d880a))) (q (q (w 0x28ce0538a3297cb 0x34962c584bb0b6d 0x34a600a800d0785 0x1b82696c0ff0605) (w 0x6cc08c4d3186ca 0x34fe047811a9a77 0xc4a6a2c3650db9 0xfa42814d4983fa)) (q (w 0x354e2b786de9aa3 0x195c34ec3db0d39 0xc0a5abcb5709a6 0xf1458a4d578e42) (w 0x288c257899e962b 0x264c30e8617130a 0x1f4c3dc87f7162a 0x288e2fa83c509e6)))))))) (q (q (q (q (q (q (q (w 0x357e0b1802b022d 0x1fea6b0c4c30b79 0x359e1828d638e42 0x1a8234fc69f0a15) (w 0x18443584d6989a2 0x140423685029ad7 0x352e6a585009adb 0x4626b7c8310d95)) (q (w 0x18143584d71837a 0x2c540f58d669ae7 0xf1c2898b68962b 0x103c2874b69878a) (w 0x122c2728010881f 0x10d43f6850d0a1e 0x19442ef44358096 0x35d60d785b89acf))) (q (q (w 0x35de1e280fb09f1 0x264c5b48b7b0fa1 0x184c302899f1232 0x35e61e285f50c16) (w 0x93a6bdc0690225 0x2b40c04d7d80ee 0x137c53440ad86ee 0x360624e85a09aff)) (q (w 0x354a6c1c18f0b49 0x31743704d858c7a 0x361e2b1850098bb 0xe826c4c4c70b6d) (w 0x138c2804d8b831a 0x34a60088d289b1b 0x34a223fc65108fd 0x161c2c58d299336)))) (q (q (q (w 0x3646042842e9b1f 0x16da6c9c4070be1 0x142a6cac567035e 0x184c35b4d9789ca) (w 0x366e160868e9b33 0x297a6cec33f0601 0x10d42f74d9f89ce 0x89e3088407044e)) (q (w 0x89a059c0b30dc9 0x28406e42278b82 0xe826d0c4d1086b 0xfa46934da3833e) (w 0x369e0b985949b4b 0x36a66948d8f1b2d 0x4626d5c0790239 0x30fc4cb4dad837e))) (q (q (w 0xc7a6d8c9a31b5f 0x148c2ca4a7b94f6 0x1b7c589889c9b67 0x14c42a089a70c7a) (w 0x1fcc4798cff0b9a 0xf144cd88e5149e 0x10a408d48f3930e 0x17a4029841319ff)) (q (w 0x1adc285850d091e 0x254c18e83190d5a 0x5cc24585949b6b 0x36ac5368409085e) (w 0x307411484e500f2 0xa7c18a86111502 0x14fc4d34c1d8d6e 0x24643168a2305e6))))) (q (q (q (q (w 0x46a511c9851af2 0x1adc60e8a230482 0x268c6da89530b2e 0x2c32120c98b1b62) (w 0x47211fc953047e 0x12c1a0850f02e6 0x18b411486f5181e 0x1ed2511c29f062a)) (q (w 0x267c3528b6911e6 0x8fc511860b1876 0x9042fa8985126e 0xa7c35a86b7183a) (w 0x36d44a98597062a 0x36c44c989a3130e 0x35e44cb423f9316 0x18444cb4241930a))) (q (q (w 0xbc435b89370482 0x254c4c3823f0636 0x2f9c4c5423f9346 0x23ce67f850c8483) (w 0x1ab455b8c1d0631 0x254c2cb86b711e6 0x144c4c2898b1346 0x8fe1208987047e)) (q (w 0xcfc120cc87126d 0x34443fb882d186a 0x1bdc2fa899f12da 0x239435a86b70de6) (w 0x269c6d889931336 0x254c11f898f162e 0x4640df889c847f 0x23ce3568318913b)))) (q (q (q (w 0xc6a511c56109fd 0x8fc4d14c1d843e 0x33fe017811a847f 0x35e6025804d175d) (w 0x1ada6dac4410b29 0x369a6dbcc05084e 0x2adc3ec8319087a 0x10ac35684df09ca)) (q (w 0x10245368dab0c3a 0x36dc1e186b7154e 0x8fc204c8e519fe 0x10ae4c589531346) (w 0x2a346b685231a51 0x137c285850d091e 0x2614289898b130e 0x363a215c98f0856))) (q (q (w 0x10ac26f850b1ada 0xfec61f8b448fb3 0x14342d78427023a 0x1adc35a8cff0a16) (w 0xf0c1128996884f 0x10ac21384e7156e 0x8fc4a989a319fe 0x262a1e1c98b0fb2)) (q (w 0x18fc3638531151a 0x17d468887f7105a 0x264c36189a30d6e 0x15c08d44279b62) (w 0x238c4c287b5083e 0x268c35b85f50c46 0x267c1e183c5078e 0x189435b43c7884e)))))) (q (q (q (q (q (w 0x267c1e389191346 0x266c4728241084e 0x136c4d1424192a6 0x109c4cf8241078f) (w 0xcfc54c89368483 0x25b2215c33112a6 0x267c120842b078e 0x185c35b4241884e)) (q (w 0x109c4cf89a3078f 0x34a2120c2411326 0x14046b6848f0ab2 0x269c26f850b0a1a) (w 0xfea120c98b0482 0x90411f8cff1b5e 0x8fc2048952884f 0x1f54092889c8813))) (q (q (w 0x36a41f28d110ff2 0x29c451b89a7133e 0xf0c11f8409162e 0x262c2138241130e) (w 0x852092c9a311ba 0x4cc072423f8ed2 0x11bc1fe413389d2 0x1e5a120c42d07b6)) (q (w 0xf0e287850b0822 0x28b21fec2cd14e5 0xd410344098a7e 0x177c2ee827b084f) (w 0x2a0c36c86a30857 0x294a274c6e70ca2 0x12fc64447978b82 0xd9437786e08fb3)))) (q (q (q (w 0x98c589832e913b 0x3bc0808714865f 0x4400a881691cb 0x98a40bc887001a) (w 0x340a2496d864a 0x5162b6855b140e 0x14424c3c34b159d 0x30e061840d092e)) (q (w 0x36723cbc6090f2d 0x287446d498b83ae 0x2b8c46b8119075e 0x23d44878d711122) (w 0x263e0eb86f70dd6 0x264e48081d5190d 0x235c19f8b291315 0x64c1c088db1326))) (q (q (w 0x2b8c448499b91be 0x4644c981a911ae 0x266c45a88db03ae 0x266e3dd84229327) (w 0xddc46d8a1d11ad 0x1e9c1d383a5067a 0x211404488d2933f 0x2bca4d3c2c50582)) (q (w 0x22445a88d30702 0x15c0c281d90362 0x1a3c37185a6916b 0x32f452b881b09da) (w 0x8cc57987730eea 0xf3a529c1d703b2 0x184c03b80831822 0x50c4484a71811e))))) (q (q (q (q (w 0x1e8c67280d3074e 0x1dcc3b888ed0e6e 0x29c4469823314a6 0x17d445a8845096a) (w 0x6140eb81d90d6e 0x46c4d380570232 0x243c373890711e2 0x34e4c788df1326)) (q (w 0x23f204cc4630131 0x20c461a88f9187e 0x6fc4488345133e 0x46c08c89a7030a) (w 0x1bcc3748907121e 0x263c46f80d311ea 0x31c41ab830c81a7 0xd5e17881d51202))) (q (q (w 0x2a4a231c4af1019 0xd541b94737871a 0xd5c48081d516da 0x75650e82f118e2) (w 0xd5e03382bf0c8d 0x75617881d50619 0x173a1b9c60b11f9 0x191e47c863f1442)) (q (w 0x20360eb81d91a2d 0x75c422c3d70ba1 0x264e0c383a0916b 0x4524cfc223182d) (w 0x35e408e49a780ce 0x294e1608cc29443 0x3542538c6ad061d 0x294c4694a7389be)))) (q (q (q (w 0x2a4e2e08d2294a7 0x84a567c4b10b55 0x18fc2e7421389c6 0x75446d4ae391f2) (w 0x173c31f890683ab 0x17d430f862511f2 0x7544c588d68b9f 0x1992594ca9d11b7)) (q (w 0x342a239c473050a 0x22d447c4b458a7a 0x34c43448b591d2 0x235c0eb8ba7060a) (w 0x122c2df40d383aa 0x154622a8550974f 0x35ba60bc2f71899 0x23d4390833f0a7e))) (q (q (w 0x1b9c37980d3121e 0x32260ea88d70d6a 0x1c844188d210d95 0x1b9c487833f1316) (w 0x235c4788c8911da 0xdcc358498b83aa 0x2b1446f498b9316 0x266a1b9c3731316)) (q (w 0x12bc036880d0a32 0x23a430e86469317 0x158c48788f51316 0x22441e885310ade) (w 0x235c07985030a02 0x137c1b9890703aa 0x191e18285f511e2 0x1ada47accbd0749))))))) (q (q (q (q (q (q (w 0x75446b81d70c8e 0xb0439788de8c8f 0x2b8a4c5c373120e 0x23a44c5890f181a) (w 0xdcc4838cc3101a 0x191c3c787f70ee2 0x184c47e464791ba 0x191c46986b7101b)) (q (w 0x1dc43c783008c8f 0x237c160833d1986 0x224440688d30e5e 0x75446b81d7152a) (w 0x23c426f8373120e 0x236c487480d8bea 0x173c5294891901a 0x1db4448878f0fee))) (q (q (w 0x17d41b989071652 0x23f22e7c80d121e 0x1e3c3fb8ae30c0a 0x20362fa8373120e) (w 0x173c46f898f0d69 0x173e35b864710d2 0x301421983ed079d 0x23f4203822717fa)) (q (w 0x17d42fe805711d2 0x2df4661823311f2 0x24040ec822b0582 0x23c40ea88d703ae) (w 0x1e3c3b88373120e 0x75e29f8ac083ab 0x22d20ecc63f1551 0x23b42fa861f0c52)))) (q (q (q (w 0x75446986b70b9e 0x243a0eac78f0fee 0x1adc35a86eb101a 0x23b20eac1d511be) (w 0x1ad40ea85cf01a6 0x75601a83f681a7 0x89e32b84cd0d41 0x16f21b9c56518b9)) (q (w 0x325a1e7c1c909b2 0xd9455043ed89be 0x16f61d7831c8867 0x21d2069c0d31215) (w 0x173e6bb8125824a 0x2552219c6ef0865 0x4c10946478bee 0x3e0078c108427))) (q (q (w 0xc82406c51915f5 0x17ec0e941918322 0xc86318864e83a7 0x2b9a327c1930d9d) (w 0x6841ab46cf8de2 0x21a60cc8aea86af 0x252100c2bd0401 0x1bb45ab40958332)) (q (w 0x115e271845690eb 0x13a20e9c51703a5 0x145443444e98c2e 0x25628a809490d3) (w 0x236497808d10c1 0x2246497807b1349 0x22d6299853d0875 0x21e22e3c0150b8d))))) (q (q (q (q (w 0x58a469cc0915fe 0x236e37088d788e6 0xf7a46fc1f10609 0x11bc37043df81a6) (w 0x23b623681d491d3 0x1742478c6250d65 0xf322e8c3051ac6 0x1ab401688d500ee)) (q (w 0x27cc69b48f983b6 0x2cb465587e691fb 0x6a409c49018c7e 0x46a09cc1810306) (w 0x15d428241838106 0x15d621f844b0792 0x91a47cc1db11f2 0x2a044b442198432))) (q (q (w 0x1ab46b6850307f2 0x241e6a4830d1532 0x23e2122c2450235 0xd7c0c1824f1afa) (w 0x47a47cc1fd06ba 0x115a121c3b10486 0x7f412788f9011e 0x8f408d42438486)) (q (w 0x60c48382450486 0xff410c8262847b 0x352c2ba844d00ee 0xc3c0ef86ad05ea) (w 0xd7c1a7835d047a 0x60e0c1890706b6 0x86625a84b11371 0x29ba11ecba70b71)))) (q (q (q (w 0xa044b642438342 0x29dc0ad815d054a 0x24e422b424582fa 0x115e026850e854b) (w 0x300a2bac8330dc9 0x6e40bd4833880e 0x133c261800c82f7 0x16a422a85a491f3)) (q (w 0x1c160698704920f 0x1c52384c0d30e11 0x34c385471581a6 0x1c4606987108e17) (w 0x1e023bfc0d30efd 0x34c3bd478181a6 0x1dde06987768ef7 0x12123a0c0d30e81))) (q (q (w 0x34c542448581a6 0x243e0698d549217 0x2002165c0d30595 0x34c697480181a6) (w 0x34e06988e49273 0x24bc472c60b170d 0xe046c54955924e 0x247c69e891c92db)) (q (w 0x1a142d485150a32 0x1f1a342c5810dca 0x1aec47c80150022 0x1b742df8373047a) (w 0x248c37485690386 0x24b416288470d0a 0x2484493892f12aa 0x22540c683811256)))))) (q (q (q (q (q (w 0xcc419f833d1262 0x1f9c41b896d074a 0x8f60c683810f3e 0x247c07d851519d9) (w 0x1b2a1b9c5310ade 0xdcc4988685867e 0x3cc28088950a62 0x8f45138581031a)) (q (w 0x145448f892109be 0x24c454a889486e7 0x247c26f833f067a 0xdcc18189210a2a) (w 0x1ada11ec23d153a 0x19a44ff43738c3e 0x262e37388f092ab 0x5bc0b880410e29))) (q (q (w 0x263e07e814101da 0x1060b7804102e1 0x154407780d30252 0x1de43ab87db131e) (w 0x16a4483847d0876 0x1e743af86330b4a 0x36ca094c7a514ae 0x137c2858501091e)) (q (w 0x2a4a3abc50d0aa3 0x1c443bf47db8c0e 0x137c3ca8b8c931f 0x12dc15d890a8f2b) (w 0x7ac6cc891e8577 0x2a344e28ccf1386 0x7ac6cc89209337 0x266c4ea8ccf13a6)))) (q (q (q (w 0x1e9452b85a50a62 0x199c0c98bd70742 0x266e2c083810dca 0x1694529c5310a01) (w 0x137c1d087a514ae 0x64c4cd89dd139a 0x2eba4cdc5810702 0x25a44e6821f0aa2)) (q (w 0x14022a8c9dd1402 0x275426f87950ab2 0x1adc31286130e02 0x28c418d47958d6a) (w 0x29de07d8b2a94df 0x2a166678c191361 0x2a144d98c0d13dd 0x1a0c257867f0b9a))) (q (q (w 0x4a412a8257090a 0x241c29f84f108fa 0x295c2bd85a50b52 0x2cac3cf87a50fe6) (w 0x1b9431986670742 0x16044cd8a77024a 0x2f5a12ac3810326 0x87c33fc92f03d6)) (q (w 0x297c4fb86a90be6 0x1a0e4ee84070fb6 0xffc50884af171d 0x1aac51885f30c1e) (w 0x25a433f821f0636 0x87c30485ec9463 0x95c2424a858b82 0x14fc23e84af0252))))) (q (w 0x15ec2d285a9120e 0x2f5c0f287a514ae 0x2a1449783a11656 0x1a0c4dd8a3113ee) (w 0x49412a8a0112d2 0x199c0c9899b14ee 0x16041c086e50c66 0x253)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227352682521),(3,7140220300586809573380627290947616),(6,1053962173398220933),(7,126458267238547),(8,1053962173398220935),(10,1053962173398220947),(11,810728206269186100),(32,86441664369572614550798343),(70,1117003217700716560),(74,436900846605934617),(76,9887945740058838016004),(86,999887088877297679),(88,1117010918779699359),(89,33249039131139350811099168),(97,69823399128548118870745222),(102,257519336712220040576608272392),(105,15089819494550180372486),(112,579421832775745762476176982148),(115,15385147560759407583300),(120,8781690634858913194150),(130,84628054382809525573066757),(144,13171443665532405186568),(146,548888),(147,4612172442925433061408),(148,115455994837899891200925727),(153,120408469905555),(156,549711270910478344306996428942),(159,8892371093253386739848),(162,8855432568010047725680),(165,102762421323924269040902169),(187,37783101282034714451451940),(189,8302034719708084838542),(193,8265100717857529208985),(200,1441187618040832017),(233,99135643833552435346219033),(234,954875284611965093),(235,4612122914324513988628),(236,14020088508101866037301),(240,14942340134597927993410),(249,10773348923201055662084),(253,103366241099909),(256,4612194975767178092576),(259,810742502202318980),(260,1026919682631073957),(261,1026915284316102788),(262,1026919682362613892),(263,1026919682631049348),(265,959377233696587923),(266,161631296610310),(268,1080973868241920017),(275,77380587593332632860598448),(276,1035923583082487942),(282,106390084249006641368006681),(286,415977172934826635359414378521),(287,218256145440774),(288,71637415128354257066598598),(289,11806208974138261053457),(290,4746633559128831132593560606687385),(301,1117025213370474697),(308,1711436584655921197),(313,14610298741271156064322),(327,3189390417520020448685580660267959151621275666),(338,959376683940782227),(341,71937838568131166416920721),(349,1248986025796747394734326425294449235749904430),(357,277330607695589446404865884176),(377,16980582641),(392,1715930838636208196),(400,307042076661112988414421516332),(403,9298023808193998979227),(405,124258908332187),(407,626468995135826796303411855517),(410,16712081639),(416,105565398671518),(422,194071185047614),(426,8633927506343123763357),(427,26598766387497142648471569),(435,127008492937417),(436,968389382498754719),(440,11806208974137992675345),(441,16711983273),(449,8560226109437932347527),(461,1117010911598157849),(465,15347983837391013412896),(470,127008023134343),(473,14430150854),(481,1040453574143000708),(483,16712081637),(484,887298196832829572),(485,7933045796687095840900),(486,950348591616016516),(487,9445818456959444263057),(490,1950094376940568608),(493,1044949476249747589),(494,1026937827123331204),(495,247610980104290664207699984388),(496,11953940565911115702276),(502,139103322169557),(507,954875284611965060),(508,1026932878649892996),(509,1026937276696404100),(510,8633945523490613698722),(512,179225630400518),(516,37782916796577929780437024),(519,122060220784775),(521,1035941177416278150),(531,887308094182588581),(533,71335183677961894706446504),(537,1139543210634780829),(538,62871706577752443885592712),(541,15053020595190753755202),(543,923326993851793540),(546,932334193106534532),(549,986377388634980484),(551,119860593524899),(555,122060220211335),(561,2292169806060655839924442538180616),(565,4868332964281059952614886513688712),(569,131957302001805),(575,9445872508951535780027),(597,136354207555668),(603,2271892346101135253292025345753104),(621,16712081601),(628,76473745654667421699965096),(638,240188176162224716727684694036),(656,1860038329325281306),(660,8892384591956164354210),(663,1139531116677685405),(667,1139547059999326365),(680,1117015864232886356),(698,34156213156235533949059120),(701,106389051204313617334009887),(726,9335178524913900683425),(734,1157531219388580001),(737,131957436039342),(739,8634058124478226407589),(740,11843206029682604670984),(743,1531272257522393141),(744,3837377668280903565332),(749,1049447026616762533),(803,111225787599526599590420497),(804,1080989261941514281),(805,13429734148748914294828),(806,13429788193594314162220),(807,495449289687171103),(817,1135039063399366828),(818,1080994217999302828),(823,1648379043718479918),(827,131957436235982),(828,131407076188334),(829,70729281750959153810415793),(831,614069038096507501729299210272),(833,41210895654807114581661339476283531296),(834,1711436584052072501),(843,70730573144651400432124101),(846,70126110207823587592184006),(847,14430126287),(864,138555311210682),(871,76473192180267822683013265),(898,1751936540138848260),(899,250090486259217874363265220616),(900,1769950938648330244),(901,1787965337157812228),(902,1153027620096827559),(903,107598382910851807147368453),(904,1823994134176776196),(905,3318039),(906,1842008532686258180),(907,1878051628054650948),(908,229252201357332),(909,1035943925054242950),(910,1391671665465532452),(911,240188780625111997797395464224),(912,3547445),(914,3318025),(917,3318029),(918,3350797),(919,16980582593),(920,122060220711059),(921,4058707070319363227680),(922,3481873),(923,869295345343258793),(924,3547409),(926,12986944727089064181789),(927,122060220833990),(928,2435105338364073656324),(929,1153060608666992819),(930,3350807),(931,1026920232789540996),(933,3449113),(935,3514649),(936,3547417),(938,37782510945687009619083295),(939,1008924528326885534),(941,3514653),(942,3547421),(943,3383583),(944,3547423),(945,3252517),(948,3252519),(949,3350823),(951,2892073),(952,3481897),(954,3547433),(955,1769972931565568044),(956,14352044320389790793794),(957,1783483730447679532),(958,14499618272979467206722),(959,1819512527466643500),(960,1842030525603495980),(961,12433582936723997425730),(965,154485410668564),(966,4612194980714644938793),(969,209460522156052),(970,9187487472134762340510),(971,1040457421293019305),(973,80273342496875),(979,3547457),(980,3252549),(981,9335178527112722612397),(982,3252551),(984,3252585),(987,3023177),(988,3481929),(989,2695465),(991,14794766178158820032578),(992,14942340130748496445506),(993,14610298737421724516418),(994,3318109),(995,756685010740740136),(996,1026900988382969956),(997,1603340298196131908),(999,1878051628054650900),(1000,13134536684180303421481),(1002,3514709),(1004,71939277553794800009076881),(1005,1071983720276877513),(1007,1134987379439861884),(1008,12950091770787864870978),(1009,8117490733720645378193),(1014,1044947826982305928),(1015,119861130412236),(1017,3416421),(1018,3449189),(1019,3481957),(1022,240188780625111979652970348552),(1024,8052809885671217246535492279984153),(1026,2271899778577775274351287710793772),(1027,8560329703775375245478),(1028,126453636186244),(1030,12986944728737324933137),(1034,3481969),(1035,981897982155882520),(1038,1008886589873487968),(1039,633898146528692006745246269599),(1040,1053969319149887660),(1041,1387164214124421140),(1042,11806416158963915948064),(1043,229256563753020),(1044,2531609),(1049,1040455223679312073),(1050,107598382910851808959569961),(1058,13134550210373489336356),(1064,72845455265533977341075596),(1076,3579051200253008257049),(1077,8892371098750474723463),(1082,5132046386948918436923737523142832),(1083,1134992872366907445),(1096,9150490364358582894632),(1097,1040432131183337631),(1102,9335137998564367016093),(1114,123314344747336099095494722),(1122,725165861937872926),(1129,900803498021822473),(1130,1026920232789541001),(1131,72544293960510362747142301),(1133,633901773527669423098173849757),(1134,2039913),(1135,1387164214124249093),(1136,1117002665260949529),(1137,1878056573977665577),(1138,139104932995303),(1139,136354073264332),(1140,9445872497405053149372),(1141,1135044011402985664),(1142,995412079304810661),(1144,140754200436905),(1145,14161526967),(1146,71784802423264510200211877912983765024),(1147,176475643224084),(1148,8634089656273022886021),(1150,1026940575633997924),(1152,20771479603946580280266979521916567577),(1154,3136239255646682480669),(1156,53198639737299335484866695),(1157,262470492037476332793191841836),(1159,14905446628855839596585),(1165,77380587633869427754893516),(1180,207993875794555024665588318212),(1194,131956831281231),(1206,1441187618913247257),(1217,70730573144655249125523656),(1219,1711436584387518493),(1220,810733703222796349),(1221,139104932995241),(1222,9445818456959444811983),(1223,262463237744553761983627837444),(1224,10957874945921974403120),(1225,11806208975238779363357),(1226,279807093712985176152765308945),(1228,633896029395852146353091379345),(1230,812122821762973238486863740936),(1231,8781695141208258961583),(1232,1067478469435760772),(1234,136349240836228),(1235,84628054184646193696636945),(1236,9445602261084499468448),(1291,129204898652212),(1292,2892057),(1293,240188780772721961039665725448),(1294,12752183477),(1295,779213455983091866),(1296,968374535937269895),(1297,1139534415078768836),(1298,1387155418501259289),(1299,3416445),(1300,14056855885013754445856),(1301,9150580475938649784477),(1302,37782916796577930048897056),(1303,131401304367238),(1305,544759511306622051278887469189),(1306,3383679),(1307,123709488226505),(1308,299484210213223333887750613654012057354248),(1309,3121521),(1310,1387141674135953433),(1311,1157562001754161216),(1312,123705729687688),(1313,8633945526239057166495),(1314,106113543643272),(1315,227799103071321209012989624332),(1316,176475173322772),(1317,7674638256168252850309),(1318,3449141),(1319,3416405),(1320,2892117),(1321,14295908445),(1322,8560329705974398525606),(1323,3514721),(1324,11843246595068828188704),(1325,11843246596168339816480),(1326,2629941),(1327,127008023134409),(1328,3449173),(1329,3247009800328159985684),(1330,123709488251039),(1331,12581116358017210253344),(1332,1139527817807634633),(1333,240188780625111997797261246496),(1334,122060220735623),(1335,1071984270166646950),(1336,14161453220),(1337,125908511531209),(1338,117111747322013),(1339,25692072022796618007052313),(1340,9335178522163913654413),(1341,96720817879233309171908640),(1342,4103816276144165773997616754870209056508084256),(1343,9224371956933029240979),(1344,16711753897),(1345,9445872508951536042172),(1346,1071983720276615337),(1347,100617260703879),(1348,7933005284632488460420),(1349,1878049428829929492),(1350,14765711573),(1351,12752183443),(1352,106389051190798420002734111),(1354,139102516822173),(1355,6198831174628346757150),(1356,12617965749),(1357,131957435981998),(1358,3416373),(1359,9445872508950931939516),(1360,9445872508949925167261),(1361,12138353934861957513224),(1362,2793781),(1363,118211594494087),(1364,1711436585125814325),(1365,104465886994601),(1366,279804976653788186213557207060),(1367,6641553030194527731764),(1368,9445872513900143747292),(1369,1153060607593250925),(1370,123709488152735),(1371,14161469606),(1372,9445872500154973159629),(1373,163),(1374,3121461),(1375,209460992057364),(1376,563000534983155732),(1377,563000534513197076),(1378,136905372795073),(1379,169882935853116),(1380,4612100382582011887636),(1381,37782658519624205663019028),(1382,136904701436071),(1383,106389051208817216156074001),(1384,10267926537),(1385,1967621539120944879433193013616665),(1386,13134590746619499946025),(1387,15348200035464847687728),(1388,125908377288837),(1389,9298113886230101631065),(1390,7822320306140880773172),(1391,954873084379930713),(1392,7822320290747717984280),(1394,136905372541121),(1396,1715930838636208164),(1398,7822320299543811006504),(1399,3121473),(1400,4612100385331395133472),(1401,257511175503540295367743766536),(1402,1441205211434975263),(1403,3449161),(1404,2892105),(1406,2109610787560398836092710112460808),(1408,37782916796577930048897104),(1409,9445746397715132653728),(1410,3449129),(1411,1117009262330716185),(1412,194072191664188),(1413,37782510945687010961489952),(1414,12282405028),(1415,1589821251902939204),(1416,9335097462319832735940),(1417,9335106447525364908189),(1418,3837377667731147792404),(1419,16980582625),(1420,89464348029142593159110694),(1421,89464680070535919931039782),(1422,76473450475217251263070368),(1423,12544222867670566346781),(1424,14056873898312483905609),(1425,633898146528692003996467200157),(1426,8412616123095850721344),(1427,8412530547011920068761),(1429,2398355985748044546068),(1430,106389641527147772021833753),(1431,37782510954696409776357408),(1432,1932094823381630996),(1433,15975276702193544232968),(1434,77379886400846562447302801),(1435,106389641527148872540094481),(1436,12544240884268300673097),(1437,810733700538114069),(1438,4612172457770585071636),(1439,12148162733),(1440,812119194395110487953636663321),(1441,1035941177416278153),(1442,106389641527145573804253216),(1443,8191210155471317229725),(1444,8855464086055177527368),(1445,8412616116498780954676),(1446,563000535318700052),(1447,4612100396326712680473),(1448,1026930678417760325),(1449,1711436584052170821),(1450,1044962122310688903),(1452,2292152473993263838381386768842760),(1453,99136086609449551411879961),(1454,66497856896837421320347788),(1455,12544200349672429494297),(1456,8892375604549394137252),(1457,1031427681043259565),(1458,2109610786955935926285395390889992),(1459,30527775292244086824968224),(1460,99136086640987943949901891),(1461,77380144830940816776732848),(1462,8633945525140149616802),(1463,4612122915973311488029),(1464,3023201),(1465,1117010913477271645),(1466,279804977834523939713378205728),(1467,812122821652252239999162458182),(1468,10330793722806957973524),(1469,2924873),(1470,89464680070542517336350758),(1471,229251731456020),(1472,10367538570177045364744),(1473,87971199066245),(1474,1387155418031357977),(1475,139104932995304),(1476,2695449),(1477,2292152472179321693110489315483668),(1478,14899929301),(1480,900799097895395409),(1481,8117414157133615865989),(1482,756683907134595081),(1483,240188176162202172338382995464),(1484,9335097462319832473764),(1485,163281033789460),(1486,1531332181107580948),(1487,864776896871931929),(1488,29319919509904114892144669),(1489,1950105371452669977),(1490,1265562078732263444),(1492,2629913),(1493,11843206029682604687380),(1494,9224227824150620070042),(1495,118210789040294),(1496,15385039467768931754009),(1497,8560320698775009263749),(1498,84628054328766330044620822),(1499,84628054238689389224984581),(1500,89464237222577360865640456),(1501,8117414157133750182035),(1502,62870636653085369849487502),(1503,72845455256526777146785932),(1504,111225344855152483302244369),(1505,169335864131637),(1506,89464237222577360865640473),(1507,945853788954271891),(1508,13023797650400015974408),(1509,235299515310100),(1510,39881383643390443131807643919503704200),(1511,63778253305456582278062212),(1512,8117553784115428581533),(1513,87421443252359),(1514,68725181423645),(1515,2398355985748044578848),(1516,1035950523265114246),(1517,1711436585461653596),(1518,15772401748),(1519,1711436585461260333),(1520,8302025743298779676831),(1521,14765695045),(1522,8302025743298712887456),(1523,14430150852),(1524,11806479192864883712025),(1525,2292130184724220264900957787332628),(1526,89464347903039054343880729),(1527,89464679944432381115809817),(1528,10367484548974702526484),(1529,812122821762932697843678453768),(1530,16711950529),(1531,136905372795105),(1532,136905372786913),(1533,105565935476894),(1535,37783101282028116576272420),(1536,1013428127752904902),(1538,14430027923),(1539,12544240882069075992596),(1541,8633945525139679756445),(1542,16711983305),(1543,109413689344135),(1545,77379886400860856299806865),(1546,8117414164280978440349),(1547,75564874335441879613825181),(1548,16711999689),(1549,227807566732794247322431291400),(1550,127005875388585),(1551,8486452634044358475910),(1552,11363757328497979400212),(1553,15643401971191922327581),(1554,633896029395829624506663829661),(1555,9445872500153832251552),(1556,9445746393866908729503),(1557,9445746393866909114528),(1558,9445818456958974943392),(1559,9445746390018416705693),(1560,9445746396066401747101),(1561,110511657263237),(1562,1711436585461653564),(1563,1071983720075149383),(1564,1040455766186188839),(1565,8597223188074167984306),(1566,2292184663456931934276724996833312),(1567,16711999717),(1568,140754200436967),(1569,106389641527147772022104089),(1570,12282380351),(1571,2048763558144980937535400400125972),(1572,1040435979809603759),(1573,7047444454062500708488),(1574,75564874335441879278280861),(1575,103366240837765),(1576,9445872513900143747260),(1577,10268844165),(1578,1878069771674361916),(1579,37783101313563760603562032),(1580,8560320698771720708229),(1581,812122821762932697843544236040),(1583,309519165960714326863910404113),(1584,8449626707038779580580),(1585,812120101089506725772176728081),(1586,87971199066247),(1587,9335178522162772713645),(1588,963849492678189097),(1589,8191210148874247463057),(1590,62871559003799854343397511),(1591,7121298999746791473297),(1592,12282405039),(1593,111527244178577625526616072),(1594,8560329696077853819015),(1595,1157548814258872456),(1596,12147204133),(1597,1080943079768596521),(1598,1121527164670107874),(1599,999899734335553695),(1600,1153027619761283232),(1601,68916889132202542184530077),(1602,72846082459336082153635976),(1603,1053947878203367586),(1605,1062977070912282788),(1606,9298239956233342033961),(1607,8855391997672062066729),(1608,68915708509049480019157085),(1609,6494006103054195196039),(1610,5608458778881888428056),(1612,9335106449725394895010),(1613,1135011022027219100),(1614,1071984270167023814),(1615,1135007172125007933),(1616,9298059818841827450941),(1617,1130533264211607716),(1618,77380587570812985120686244),(1619,9298185943824139460677),(1620,125355601207437),(1621,1878060425221546020),(1622,27808540860917006089748488),(1623,633901773306272447823716139170),(1624,1153060607593250997),(1625,8633945523490613641361),(1626,123314603042287727034376258),(1627,1139540462862303411),(1628,16846086342),(1629,84628054144112147782762501),(1630,8762280754662050493778749854973984),(1631,11806425149670160670752),(1632,1657386792460812336),(1634,118209446625427),(1635,118209647952019),(1636,140754200436965),(1637,1116998822943662096),(1638,1121526065091354820),(1639,136905171460325),(1640,633896029395852148002358796433),(1641,8560329699926614810820),(1642,106115154460831),(1643,579414276066963901515499298961),(1644,136352395337758),(1645,812122821762932697843544301585),(1646,102762421346446116274118676),(1647,4612194980714980483113),(1648,1117018059497611305),(1649,12544222869320035377220),(1650,139102651064477),(1651,12986944727089064615968),(1652,84628054382804577703632915),(1653,1589821251902939156),(1654,29319919527920164816551956),(1655,13577880060690558484528),(1656,12544200349672429264915),(1657,9187491980684071280800),(1658,136353871896775),(1659,1117015317564457119),(1660,9335169512216416821407),(1661,136353871995081),(1662,227807566732794247322431307796),(1663,13221699717),(1664,62871559003799854209179781),(1665,1531345375247114260),(1666,108314513285254),(1667,9445818456959444811977),(1668,120960574890117),(1670,76473450434700800018350225),(1671,12986944727638819995679),(1673,139101174423733),(1674,208924121587772),(1676,118211393142943),(1677,14315015698960621871108),(1678,8781695141208057831625),(1679,1139516820879220900),(1680,14430150749),(1681,8781695141208057897161),(1682,8302025743298712903840),(1683,120960709206212),(1685,812120101089506725772310945817),(1686,1387155418501259293),(1688,9445872506202152771741),(1689,84628054328766330044620820),(1690,13023797650400015990792),(1692,120960709206085),(1693,12953313433),(1694,127008023158985),(1695,13490266265),(1696,2109588490735310581555671108583432),(1697,65893578449967793822720146),(1698,9445872513898734166173),(1699,14429184071),(1701,9298167939327208341660),(1702,72845418376549429549342860),(1703,8892371093253319286929),(1704,125908377288905),(1705,9335178530960543547549),(1707,238048294379540),(1708,8892375605650314944687),(1709,9445602263833748308143),(1710,2109610787560398836092709978243080),(1711,8117414157133615931525),(1712,9445746397715132317841),(1714,614081131044552415654418989201),(1715,9335137996365948010660),(1716,77380144848956864352092305),(1717,140754200355017),(1718,14295908557),(1720,12953297049),(1721,140754200355045),(1722,9445746397716004724893),(1724,118209782030471),(1725,84628054328761381772509201),(1727,1139528917520589001),(1728,12987449133546267705432),(1729,106389051217826615440695321),(1730,9335178518314481852525),(1731,123709354033309),(1732,8302034753246612496544),(1734,14765695123),(1736,7674750867053080682629),(1737,8781695141207319584934),(1738,8302034746649542385821),(1739,14899962071),(1740,16711999657),(1741,111225344864159681416273961),(1743,127008023060627),(1744,72845344589573134576918664),(1745,11806353092076257116189),(1746,1031445275377049801),(1749,110511657263239),(1750,15100780697),(1753,1008928926910234782),(1754,1008928925903593630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2680548,get4 s2680548 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2680548 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x273412ac4df0ead 0x165c3ed89bb0a26 0x26ec289855084af 0x27dc33f85970d06) (w 0x2774500896904ae 0x144c54089b284af 0xe646cc8795138a 0x199c09482570b2e)) (q (w 0xe040c985810dca 0x2b644e2448582ca 0x35e42898809183e 0x303408d89b3001e) (w 0x29cc4d945519576 0x220c28a8519138a 0x27540f589ef0aa2 0x24822a8c92712c2))) (q (q (w 0x21b233fc9d303d6 0x14644d8423d847a 0x33fc11e81eb1102 0x140c6b68c1907f2) (w 0x26c211ecccf09be 0x2bb40f589c30a26 0x19fc667823d1832 0x12145eb8551199e)) (q (w 0x1b94333812904ae 0x64c2c0838102ca 0x26f425888628253 0x4a41ea883c847b) (w 0x1a6a094c1930702 0x1c8a12bc27f04ee 0xa3a1eac06f0e0a 0x1c44385877f0ea6)))) (q (q (q (w 0x1216257868e851f 0x5400680111039 0x1c5421d455193ce 0x15c42ae88168d07) (w 0x1d4e0e083bc8e47 0x23a23abc4e70a15 0x1a9c36c479588da 0x222464a88789013)) (q (w 0x247c28b891c903b 0x23a628b89cc90c7 0xa16142828302c5 0xdba483c2050bc9) (w 0x19ba4cdc25d04c2 0x2a74696466f8522 0x29ce19e8d2c9463 0x5da1e9c3d30d05))) (q (q (w 0x84461b417783d6 0x2a4e10885f28d07 0x144256cc1eb0475 0x3ec0884ae38822) (w 0x1916322890a95cf 0x31f428c8611136d 0x110c31b86f70aa2 0x282c31c844d0892)) (q (w 0x7ac50b83168887 0x112611c823b0422 0x11365078d531159 0x15462ef84270bb9) (w 0x45a31bcbf513cd 0xffc5bb48ad8376 0x288e26f8a22942f 0x2bae1c0818d0749))))) (q (q (q (q (w 0x1132576cab70a15 0x18ec198833d067e 0xcec3c0444d8c6a 0x6941d246358666) (w 0xddc18e896495f7 0x2ca655b851095ff 0x45a5abc06d0475 0x35a5c7c50d1686)) (q (w 0x14c2864ba78136 0x300e029841297fb 0x2d3a604c2ff074d 0x78c1844c118a7e) (w 0x30de0e38118983f 0x14c429f8a8d1391 0x30dc42e82c318ae 0x18fc35b85f513b2))) (q (q (w 0x26dc257872f141e 0x31761ff8b5a90bb 0x32ac2bb87b50a12 0x31f6257863f1602) (w 0x31f2644c3f909fd 0x5dc4e484df14a6 0x2764002894903d6 0x1ad442e88870886)) (q (w 0x182c49589b7140e 0x1adc2fa86130c22 0x27f42e2872f141e 0xcc45ff41778c6e) (w 0x18de30289fc8887 0x1adc0bb885d93e6 0x31f607d871882ef 0x2dee2e68b7b0835)))) (q (q (q (w 0x1adc495861313f9 0xcfc54c89489257 0x32560bb897d0662 0x1adc503860b13f9) (w 0x1adc30889fc940f 0x330e0f1823a992f 0x1dc43ba87a311e9 0x7ac002894891eb)) (q (w 0x146447a823b0b8a 0x1b42fa84af034a 0x1adc42e82c1136e 0x325c0bb897d1256) (w 0x2df44a4485d940e 0x259418e8a1d0422 0x24ac0bb897d06ee 0x285c2874d0b940e))) (q (q (w 0x1e844ec8af717ba 0x342c38f83a50aee 0x26dc25788f513e6 0x281c49582c1192e) (w 0x1adc2fa817712fa 0x1c7e35b89fd0c0a 0x7ac2268aff17ad 0xbc42868949159a)) (q (w 0x1adc4f9862d12ca 0x25f4495867d0456 0x137c3578a0702ee 0x27244ec86390c76) (w 0x325c4db871f0a26 0x221a226c6b70c6e 0x11340c2885d0232 0x18e62e483a6889b)))))) (q (q (q (q (q (w 0x1dd41cf83770891 0x325461a88310f4e 0x281c16086b70bea 0x27cc495817712fa) (w 0x26dc03689650893 0x24ac35b89fd0c22 0x11344f38b17141e 0x1c7e59086c68c77)) (q (w 0x18ee35b86370c75 0x112402b8a410681 0x337c4a4863b110e 0x281c22689e713e6) (w 0x5de0bb897d1256 0x2592224c1b50231 0x279c58b8a0f02ee 0x5de35b8637089a))) (q (q (w 0x32f2226cbc91659 0x14420946378f4e 0x21760f185e28c77 0x263a014c0291271) (w 0x14e4279426984d2 0x1c44487488787ae 0x79c15b823a91eb 0x12e63c184b883cf)) (q (w 0x138e27182f9178d 0x19402e87090f09 0x33c43a047838592 0x11ec334868e9257) (w 0x252603684229273 0xe7a4b2c4d50b6d 0xce4364497d8582 0x16aa4dbc90b131f)))) (q (q (q (w 0xdec3bf49c98a7a 0xbc28349d986fe 0x1bc42b48d3093cf 0x27f6252890a93e7) (w 0x1c2a503c72114e5 0x5dc5054a0f8202 0x1efc3ee854e82ef 0x8ec14582148f7f)) (q (w 0x19c11d47dd846e 0xd7c3788cb09417 0x29063448a04942f 0xc2257fc12d02f1) (w 0xc225e3c1eb067a 0x1f7a0f7c33b03de 0xd746414bc980f2 0x194430c86a097bb))) (q (q (w 0x8fe11f877a9907 0x17ba5eec1bd17b9 0x7741314c95844a 0xc6418d8389071a) (w 0x1d9c3ee4c9782ee 0x11e424186889963 0x79419d830888f3 0x342e33586e48907)) (q (w 0x1dea688c0b500a9 0x1f0a68bc2b90562 0xc02694c5490a72 0xdf43bd4d2d8672) (w 0x1dac10a437986f2 0x23442b4888e8ed7 0x34de0da888e9a5f 0x35260ef81dd062d))))) (q (q (q (q (w 0x17726aac6a30bb9 0x98a6b1c5c10c06 0x5dc521426382ee 0x20860bb88209487) (w 0xd52589c1771625 0x5dc5b6435582ee 0x302e0bb8c0a96db 0x207a612c1771849)) (q (w 0x5dc609481f82ee 0x32660bb8c989827 0x32643c177190d 0x5dc4cc400d82ee) (w 0x32be0bb8cae9333 0x42659c1771965 0x5dc00a401182ee 0x260e0bb8982802b))) (q (q (w 0x14a234bc1770d2d 0x5dc58e452982ee 0x2c8e0bb8b22963b 0x335a070c17701c1) (w 0x5dc59a4cd782ee 0x1b3e0bb86ce966b 0x334233dc1770cf5 0x5dc1fe4cd182ee)) (q (w 0xcbe0bb832e87fb 0x91247cc17711f1 0x5dc2e3424582ee 0x171e5b6831282ef) (w 0x1a426b7c00d002d 0x19cc1554d778582 0x1f7a155c22305ae 0x11ec20d4d7d802a)))) (q (q (q (w 0x446b74d8b8902 0x543e34d6f802a 0xe241fe47c7801a 0x26a26c7c3c10776) (w 0x363c1a98c9907fa 0xff607d887086a7 0x1b424d4c09b006d 0x446be46d1867e)) (q (w 0xcec3bf4d7d801a 0x76c1874d8f8666 0x3ec4404d9d83be 0x19926d4c9431b4f) (w 0x58c36f809f0142 0x231469b88a49b5f 0x6a40d88840918b 0x223c0dd88429083))) (q (q (w 0x22408f48419082 0x2a5e54b8894911f 0x98a69bc63f0ba5 0x58c0ae809f025a) (w 0xdf44854db19626 0x72c0df889a9b6f 0xe541c982629b73 0x1a9c0fe8dae8727)) (q (w 0x7f61b5830d0626 0x1f1a122c12b0489 0xe2413147c78022 0x36ee1788c1c9b5f) (w 0x7d405586a714f1 0xc4c0b1830d03fa 0x347c48840ab83f6 0xe346d741db83b6))))))) (q (q (q (q (q (q (w 0x7f61ec83d283f7 0xf4e07580f90e29 0x2aaa009c0130489 0x2a6c5424245872a) (w 0x1be459143d98f2e 0xe4c5a382628f2f 0x2a1664c83ba94f3 0xef2137c26f03e5)) (q (w 0x2a6c2f64b238a52 0x22c407a888a9537 0x36be5b8868e968f 0x321a6dec6131289) (w 0x36fe1788b3f192e 0x23c239bc73716d9 0xbc439b48f18de6 0x1ace30986b28e6f))) (q (q (w 0x30d25ccc1f91731 0x19cc2f64a3b9476 0x155e2ab88e68ce7 0x370626184cf11cd) (w 0x2b3a6e1c13104c5 0x163c4734acf834e 0x2ce42578a669b8b 0x371e59689ba94cf)) (q (w 0xeda6e4c65f04c5 0x2c843654dcb8382 0x20c03b87de9643 0x15040cf8a669b9b) (w 0x373e3d3881a94cf 0x1912528ca511671 0x373c1d246438c86 0x373e3dc84208c8b)))) (q (q (q (w 0x155a6bac5691ae9 0xf942f245578ace 0x355c3eb4dd18ca6 0x374e26388e69aaf) (w 0x242a6eac6691215 0x16aa6ebc5490a72 0xde26ecc1a3096a 0xb1431c43798e16)) (q (w 0x218431cc1a100d2 0x377626685be9bb7 0x56a6efc4c90d41 0xb141d24de1825e) (w 0x12d40d38a5b034e 0x15542b288e69bc7 0x2f061628bc09bcb 0x1aac17b867304c5))) (q (q (w 0x1b62339c393063e 0x355632e83e51aaa 0x2e126f3c1fb0771 0x2c5c4f14de983c6) (w 0x1a245b885a89bd7 0xa6614c8cae9bdb 0x37be44f8c191151 0x20d23b7c76f0475)) (q (w 0x29442d04df18c7a 0x3361e880cc9be7 0x318a6fac06b18b5 0x68c4d34c638962) (w 0x68c59b8a191bef 0x8ec3b48d16966f 0x2e040884df98fba 0x2a166a48a848223))))) (q (q (q (q (w 0x208a0fec3c503f9 0x35263eb8b818e42 0x98a6fdc61d0d61 0x2f41314dfd8cea) (w 0xfdc1b18794817b 0x17742ef8035084e 0x109e2e086510c06 0x128c3cac66b1215)) (q (w 0x38062fd89f69bff 0x380e4fb85f71421 0xf940bb84bd0d41 0x177c2ee86bb0a52) (w 0x1944628847f0d46 0x31463f385a082ef 0x267a702c5e513ed 0x2a6c2f74e07853a))) (q (q (w 0x5de30c81769537 0x2c8a641c4d31905 0x20a41844b239486 0x11fe23f85289053) (w 0x98a588c3e51621 0x2a44734e098cb2 0x382e0ae8163025e 0x98a68ec6711a39)) (q (w 0x157436f4c17982e 0xe4c0c0455d8d76 0x322e3018c8a9c1b 0xbb2707c4bf01ad) (w 0x384606e80d70536 0x3502709c3931041 0x375270ac0670342 0x1e7c1cf4dd58cd6)))) (q (q (q (w 0x372270cc8e31c2f 0xe4c60b4dc98d7a 0x1b6260bc6df0cbe 0x1ff270dc65d0ae2) (w 0x2e2a70ec1a500da 0x11a448d4e1f834a 0x1b746e486e09c43 0xc941b74dc99626)) (q (w 0x388671086d886df 0x363a711c63d1aed 0x1eec4ce4e25856a 0x389e2b48dc88f77) (w 0x15c426580a108e9 0x2ab2714c65d07ca 0x14ac09d4e2b832e 0x38be47b839e9c5b))) (q (q (w 0x89a30cc6191ba1 0x1bb464142278dda 0x34763068d1c9907 0xf7a1d4c3a90cf5) (w 0x7143cb43c5878a 0x19ee2fe8df487bf 0x321a321c6310c85 0x320c43a47979b3a)) (q (w 0x2ae1b580aa90eb 0x28c2480c5f71201 0x2c4c60b4a318696 0x320e2fe89fe982f) (w 0x1b7437086bd1c11 0x2e641314c879626 0x2e6660b86a30d7a 0x305e0d080690229)))))) (q (q (q (q (q (w 0x37126e8c6a7063d 0x31ac53c4dc58b12 0x84453d4c6b8726 0x131c25d800c94f7) (w 0x38260cb810e9beb 0x2192718c12f02f9 0x10c2719c19f034a 0x1eec11d4e3580ae)) (q (w 0x383e05d8e0e8f77 0x1cca71bc0ff1151 0xf5c5bd4e398cd6 0xaf415a878096f7) (w 0x109423283f69c77 0x38f63558318884b 0x208a71fc6a30db9 0x38e43bf4e41953a))) (q (q (w 0x3894199833b13b2 0xf601e82149c73 0xf210acb7d0476 0xcec14987770ece) (w 0x1aec48d403d8666 0x246e157890a8ecf 0x1f1e2ac856b0f8d 0x1d226d7cdaf0b51)) (q (w 0x28640874e439c82 0x34c62b78d309c8b 0x1ff2395c72b0efd 0x27da723c06d095e) (w 0x1c5465a4e499c82 0x77c0ee831a9c97 0x77e65980d883bb 0xe9240bc56b102d)))) (q (q (q (w 0x2764712c3a11c4a 0x384e0ee8e129c9b 0x163c727c0bb0301 0x394e24580da9ca3) (w 0xa661dd82990781 0x1a42598dcf0e99 0x1bac3594dcf982e 0xe9c15e89d88d67)) (q (w 0x94c6c74e558742 0x1c44129ce4d1caa 0x39561c08b2a9c9b 0xcec1848267074d) (w 0x34360e18d0c84cf 0xf2272bc2bf0475 0xfbc2278011002a 0xf342824e5987ea))) (q (q (w 0x440068697002a 0x276457d444f889e 0x396e0e282988d2f 0x396a658c7091961) (w 0x8ea72dc3650de2 0x17e44d84c099812 0x243a324c6491372 0x243e1d383a106f6)) (q (w 0x30263d387751811 0x39762ac856b1add 0x494382873b0205 0x1cee0d58db08207) (w 0x29ae25782c114d5 0x20826d8c0b501ad 0x19645914e5f83f6 0x2c8e36e86e10d7a))))) (q (q (q (q (w 0x1564270c4e109fd 0x9601281f29cc3 0x2c8a731c1b31639 0xc2a591c56f035a) (w 0x1a44dd430b83ea 0x2c4d04e6590c2 0x20a641481149343 0x3512733c33d01e6)) (q (w 0x2a8c2104d458ade 0x39a625d85b49547 0x392450bca171299 0x350e6a181609c93) (w 0x399e0cb81eb1ccd 0x234e63d88d30475 0x60263dcc831365 0xb5464c4c8380a2))) (q (q (w 0x2c8e1b28b2285ab 0x39ae45481991105 0x151625385450b55 0x395a157c2af0749) (w 0xdfc1574e5780d6 0xd8c1af8550855f 0x19445588a830d46 0xb5e16b82628aa3)) (q (w 0x2eda65dc0631975 0x18cc5204bb780c6 0x3a438a4a418c62 0x11942ee4e6d81ee) (w 0x7242db446588d2 0x39c601882069cdf 0x324c9c33d1325 0x259225ec4bd0992)))) (q (q (q (w 0xb0c50544c98386 0x282e1c48bac92cb 0x10aa5d6c46f0dbd 0x1bbc4c0442b8dae) (w 0x67c5eb46d78dce 0x1dbc2d446e7867a 0xaac39d476f80d6 0xafc258876e8557)) (q (w 0x172c11d476f834e 0x12bc160899d1aee 0x172e40a87b90ee2 0x67c739c33d16cd) (w 0x106c61c84849ceb 0x1db43da88111632 0xe046f14c39895e 0x6ec54b88471bc7))) (q (q (w 0x29ec5f74e77912a 0x1d343a787710f4a 0xf5c0734a7b8582 0x28142578a409cf3) (w 0x39ee19f81269483 0x174259ec53f1679 0x17460f585fb07ae 0x271a73ecc030639)) (q (w 0x14c429f8e7f951a 0xd2c6dc81189d03 0x142a554c6311552 0x18a44944db991e6) (w 0x330452082c1136a 0x27ea660c5f5140a 0x15dc3724e838c26 0x3a1618e8aed06ee)))))))) (q (q (q (q (q (q (q (w 0x15dc4fd85e90a1d 0x300a743c6330dca 0x27c42c98acd181a 0x1ab458d850b0a1a) (w 0x287418c88cb128e 0x84474383770702 0x3a0c49482c11d0a 0x206c4078775146a)) (q (w 0x1adc4bd8a051982 0x2c5c39782f313ca 0x17a44fd4b1b8c66 0x1ab435b850d1983) (w 0xf5c4e34e878632 0x27c44da84df0f96 0x27ec61f8c191876 0x1b9441b87f30bea))) (q (q (w 0xc541bb86b70c66 0x330435b43159d0e 0xc5618a85770a1e 0x1b1c5548e8113c9) (w 0x3a1441b8a271a2a 0xc5418d82f1128e 0x18cc3188b1b141a 0x282218ac9631412)) (q (w 0x1ba45044aa98d6a 0xf5c3e54aa99552 0x2c6e3388c9c8f97 0x275c4fd840d0a1d) (w 0x1fd446e87ca993b 0x26d420389fa9983 0x1b1c4158cc11d03 0x23c45024cc18c62)))) (q (q (q (w 0x2d043e589290bee 0xf5c28b8af70fea 0x2d060e28cf28f97 0xcc454c833f128d) (w 0x20ac3e58e8099e7 0x2d044bd8cf31a2a 0x3304298854b1156 0x49a3e5ca0d07fe)) (q (w 0x143a093c381031a 0x30fc60147cb8f96 0x27c42878c0d15da 0x28245c689c70f96) (w 0x258c4eb8315110a 0x39ea3e5caa9193a 0x25b25a0c18d0702 0x1b9441e87a719e6))) (q (q (w 0x18cc37b897b0702 0x22145548a0d0d6a 0x15dc2c688cb1412 0x258c4eb83150f96) (w 0x1f2e4818dbe8c67 0x293c274853109e9 0x28343a48a05082e 0x102408a8e470ffa)) (q (w 0x17444f8806d0c62 0x251c28c892901f6 0x283419881d6882f 0x2cd417b86eb19ae) (w 0x22ac4bd838f0632 0x6640d288cb10b6 0x240c20b818f0346 0x105e4a380fb1412))))) (q (q (q (q (w 0x2aa65278d0309d1 0x29ec5068749140a 0x25ec0d28c11022a 0x232c28886ad19aa) (w 0x27c420b85770b02 0xecc4e380fb0ba2 0x28244a3892900da 0x3a0c35b44178a32)) (q (w 0x105e5048417193b 0x15dc29f84af1601 0x1bd42888a0d140a 0x335459a86ad0dd6) (w 0x232c42d88ab12f6 0x63c0d18199034a 0x330628c89030c62 0x14c429f84e91419))) (q (q (w 0x1ee45ad8a0509ee 0x4543a4874d149e 0x3ec2e889f11982 0x24a403683b3138e) (w 0x28244a38417193a 0x18c459e44178a32 0x2aa43a44b3d81f6 0x1b42e8811513e2)) (q (w 0x3ec4da898b1252 0x27ea4c5c947138e 0x2d6c494824507b2 0x2dd43f489f115ee) (w 0x2e621ecca05165a 0x17dc5bd4aa98c3e 0x9145544b758c62 0x9145c58928848b)))) (q (q (q (w 0x15044558b7513e2 0x281425783d90a62 0x3ec59e8a0d1316 0x16044658b8d138e) (w 0x14644a389030aee 0x2812122c3ff136a 0x24a4274806d16b2 0x239450243d98a32)) (q (w 0x1fa44fd8af716b6 0x24a41ec85310b4a 0xf661ff851906e6 0x28b420485311cfd) (w 0x18c41ec8a0d0813 0x18c420443d98a32 0x16a45b88a408813 0x239450284af0bee))) (q (q (w 0x27c42048a0d13f6 0x26d428c824507b2 0x124c2448a4a848b 0x14c601879b1966) (w 0xc7417c82f7159a 0x216c4bd838f19aa 0x63c0d181a51196 0x26d420b8245030a)) (q (w 0x43a122ca091206 0x27ea1ecc51501f6 0x1f2c50482451832 0xc54442863313ca) (w 0x17aa18ac96313ae 0xd2c59744098c22 0x13a60cc84178a8e 0x1f0c694853b0205)))))) (q (q (q (q (q (w 0x284a29dc1250e16 0x1212319c9ed0de6 0x1174325479b8bfa 0x1f2e0d385a888bb) (w 0x142c28685930825 0x18fc2fc868a90b7 0x22ae2fc85d2910b 0x137626e8695170d)) (q (w 0x13742698dfb1c41 0x155436c8441088e 0x275226ec4d90d76 0xa0c26e86651ae6) (w 0x365c4ee86dd0db2 0x15542da86bb0882 0x1a56395809689bb 0x1bc426ec58709b9))) (q (q (w 0x1cae1b186e08d77 0x1aec4ee48cb8cb2 0x1e2c08a46bb962e 0x1c3418b478b832a) (w 0xee423f82ef0e1b 0xd7c378820303f6 0x76c3678d1f05e2 0x2c5c4ee41db8d86)) (q (w 0xbbe20185088407 0x11fe37886b51399 0x11fc58b83ed13b9 0x2ee4145823a88ff) (w 0x39c2367c1eb00da 0x11d43708ca506c6 0x1bc426383e50cba 0x24a62c58e689207)))) (q (q (q (w 0x26ea4c5cb171401 0x30744c549b591d2 0xeac5558c989317 0x271c2d6850a938f) (w 0xd4c4c586a70d5a 0x13ac4da43538de2 0x2c5c48683528b5b 0x277435989d486a7)) (q (w 0x1c74411435386a6 0x65469782988d67 0x1bc436181850316 0x62e1c68c99071e) (w 0x7147138c8711ad 0x3264378856913e6 0x1b8432f8e488533 0xe3464c81fb0de2))) (q (q (w 0x347c720894c8e3b 0x262e32f827f13ee 0xc12177c58b05dd 0x76c2f1894d03c6) (w 0xbbc4dd83d713ee 0x262c36d86a30d4a 0x14c46f28c1b07a2 0x4543a48a9d0e3a)) (q (w 0x62c35a8299168e 0x80c1a9847f0de2 0x19c1c68c9903f6 0x22c40ca8cac8317) (w 0x3ec03385310ad2 0x1a9c3868cae832b 0x1e2a14cc6dd0772 0xd7c4a6470d80ce))))) (q (q (q (q (w 0x2d1c14c83310e1a 0x11fc3788e5b1162 0x25320c5c18b162e 0x11fc0c581951a26) (w 0x17420c5cb1710c2 0x1bc42df419581f6 0x62c35d8dc1039a 0x379214ccb17121a)) (q (w 0x7346e082991856 0x243435d86f10316 0x37920c5c203162e 0x62c2d68299946e) (w 0x80c58b8353125e 0xeac18f470d88fe 0x284432b86e11012 0x1db411b89650422))) (q (q (w 0x240c4fb81eb1c82 0x218403382fd01f6 0x24a44738c27039a 0x16b437886bb0e1a) (w 0xd4c497818b08fe 0x1c3450b8203162e 0xec4370418b962e 0x101c2df824110ea)) (q (w 0x284450089bb04b6 0x1bc44fb8ce10bf6 0x24a447341cd8bea 0x28442fe89bb1aaa) (w 0x24bc37881cd0aa2 0xf6c1e641cd8bea 0x100c1778a6d0eae 0x109a120c58b0976)))) (q (q (q (w 0x17f450886f103b6 0x379412089bb1402 0x1aec23f84eb039a 0x222c0c5890d0bea) (w 0x80c58b8353125e 0x379412089bb1c02 0x222c0c585f5039a 0x13ac35d890d125e)) (q (w 0x80c58b835308fe 0x7362c58b028317 0x62c0edc1cb0231 0x142435485f28317) (w 0xd4e35485088407 0xeae24480110825 0x35820c5c18b12d1 0x32e436c43b18b16))) (q (q (w 0x14342938594884f 0x19a4372447f8a1e 0x8427a44898afa 0x1fc43a880f9022a) (w 0x1b82293c7e7149e 0xd8c52145518e06 0x1b662af84fe8d77 0xad425b46f19cb2)) (q (w 0xbe407244b78566 0x1ab4284470d89ce 0x1e2e5fa87968e3b 0x4a2477c8ef1b7d) (w 0x151c62b4903867a 0x35c40e388a1191e 0x270431f84af0232 0x1ad437586f7139e))))))) (q (q (q (q (q (q (w 0x182c4e585f512e2 0x18444d58613123e 0x22824c5c6051386 0xe9c460833d0352) (w 0x8ec3b887a315ea 0x46c08c8057030a 0x270416081eb0bea 0x262c66f89cf162e)) (q (w 0x184c48f86051386 0x182c4e588ef127a 0xcfc09446138d6e 0x262e2588afc91df) (w 0x27124dac33f073d 0x302c1dd46138c26 0xeec1d48c24938f 0xdc21d4c1c506ba))) (q (q (w 0x217418449d78342 0x1cdc18581fa90bb 0x322a185ca1d05e2 0x1f842c247378ca2) (w 0x2e345ec850c8b0b 0x159c6c447e189be 0x27c60778a0e93cb 0x104a4f9c4a71215)) (q (w 0x19142424a058852 0x28360f089d88c8b 0x12bc29f8e7918a1 0x6941608d40941f) (w 0x119e23385b8942f 0x16e2520c58b0a1d 0xe9a2dcc5870aa6 0x269a525c2c50342)))) (q (q (q (w 0x158c54649a78342 0x2aae1c7831e9553 0xf2a581c4d517c1 0x2c4a1e5cabb079a) (w 0x2cf640486e11126 0x1c42507c513141d 0x170a5acc0eb01f2 0x2dc62f785eb0546)) (q (w 0x1fba573c06d15cd 0x10fc222844b0796 0x9ec60a43cb9576 0x1b2221fc2850bc6) (w 0x289c60385d305fe 0x11161eb8a4f0fe6 0x18ba13bc27718c1 0x112e2f985eb043e))) (q (q (w 0x4522e9c5870a15 0x2eb2014c1130052 0x29ca317c6a308da 0x1d46d847ef953a) (w 0x2dd651386cc94e7 0x1b345bdcaef197d 0x1a725c5c345032e 0xdc2202c611080a)) (q (w 0x150c2d54371834e 0x103458d4b99894e 0x2f66302800e975b 0x302a60ac0350a0d) (w 0x16446cb4c2785a6 0x12c452c83709857 0x26d616089b486e3 0x296664b82f704c5))))) (q (q (q (q (w 0x8ec0c282ad0781 0xf063a88775022a 0x1434291848f1cb1 0x143a628c4df0786) (w 0x1682248c491092a 0x321e20d8c619a8e 0x323e02e80430225 0x32762b6855b0019)) (q (w 0x174a600c40d1801 0x290c1db45d389be 0x32b62af8ddc994b 0x4ea610c0f31841) (w 0x6a40094cc18a4a 0x56c19381628027 0x33ce2c38d96864f 0x340e26086f30b69))) (q (q (w 0x39625dac5191769 0x281c3f84d158b22 0x1b422f83c49a3f 0x53427a8cf100b6) (w 0x1d6c3ea8cbb022a 0x31da07ac0f50e9e 0x2ada1e2cb8d1af2 0x15c2808af30422)) (q (w 0x1ad408c811b0b66 0x24c416086b70bea 0x165c1c086b50c66 0x22cc22488d1030e) (w 0x2bce58b896b1b5a 0x2a044ef83c50fc1 0x25ac35a8af31b32 0x16cc08c43c5962e)))) (q (q (q (w 0x16cc2834af38a02 0x2cfc18781190bb6 0x1ad2187caf30d5a 0x165c1e285db947e) (w 0x21dc07f8e2e878b 0x100c00648779166 0x123420240e181c2 0x10162048b71087a)) (q (w 0x10262d48a191769 0x28ca579cb751021 0x2512519c4410ace 0x2c5c4a74b75987e) (w 0x21240e48b8298ef 0x23c64788913057e 0xb0465dcdbd1225 0x23c635b88f11296))) (q (q (w 0x47c03e8c5f1091 0x250c31f893b11e2 0x1adc2fa8c770a62 0x2bcc32348f196ea) (w 0x7240df88491312 0x2dd44a1863f11e2 0x23c649d853118ee 0x25124c4c38115e1)) (q (w 0x23c44a58af397f2 0x23c4557811891e3 0x18444a248f18b2e 0x23c635b88f1155f) (w 0x1a42557caaf0d6d 0xb0c25983311476 0x1f4015884902c6 0x2dd44a1811f0c7e)))))) (q (q (q (q (q (w 0x23c463b86b70bea 0xae0df8aaf1276 0x23c428084df127d 0x17d41888bda823f) (w 0x18fc5578b4b0d6e 0x24f42a58b751286 0xac44b8c77023e 0x2512015c6b71976)) (q (w 0xac4a5811f8c16 0x30ec502402b8d6e 0x5c2738c0505f2 0x16bc35a43119af2) (w 0x162c0158311023a 0xc4649986b7127e 0x25122d7c6691bad 0xc4449f88d90786))) (q (q (w 0x1aa4202402b8056 0x1644070850c8623 0x182e26f8d7f171a 0x2142478caaf1275) (w 0x36644a24a0589a2 0x1a7c72e8a8c9477 0x2abe49f894f09be 0x199c6678a671285)) (q (w 0x17f425782c1187a 0x15044a288e51296 0x67c557893d15ba 0x253c44b872f126a) (w 0x28ec48988f1082a 0x2abe59c8942912f 0x2abc62fcce51279 0x1f9c3338a4f199e)))) (q (q (q (w 0x24fc4a785ab187a 0x28ec48985fd112e 0x2abe478894b095e 0x12bc2fe8b0f190d) (w 0x2ce2587c4151696 0x31de3da8b39949e 0x199c6678943161e 0x23c451d8913127e)) (q (w 0x10ac36a8d5e961f 0x33342e086050786 0xf445a585771ae6 0x2bdc52b8c870b42) (w 0x2c3c6cd88131032 0x6944378ce5127a 0x253c46c8aaf030a 0x17f444b893f082a))) (q (q (w 0x252c16088f1095e 0xa2215ca3b1226 0x4545f684f1191e 0x21bc03681a51292) (w 0xb0425785fd126e 0x206c3ba87511226 0x22b2014c81315ee 0x19ec4ce884900ae)) (q (w 0x339461f893d1696 0x366c4098af70052 0x4f449f8415129e 0x23c425785fd112e) (w 0x1002014ca3b1226 0x17f45bb899d00be 0x4644374605895e 0x16a233dc185034a))))) (q (q (q (q (w 0x1ee43d387eb104a 0x1ebc30246d58f7a 0x14cc29e8b4b0efa 0x250c20a8947126e) (w 0x333c33d86d518be 0x10ac01486670cd2 0x12bc44b893f129e 0x244c4a582c111e2)) (q (w 0x339456e40299476 0x2394014442b882a 0x23c449f88970856 0x1cbc49a4029929e) (w 0xa64a2894f0052 0x7b60f680f91a81 0x253c0148b171281 0x10ae2a58b8a8053))) (q (q (w 0x24ea302c7b71aed 0xf44279467b9832 0x18f43f38ccd149e 0x283c58085a11286) (w 0x1b5625780290a7e 0x25123beca510b49 0x2c242d046d58daa 0x1bd462047b78a7e)) (q (w 0x20961c78db89033 0x225e2bb85811172 0x2f9a472c8f11299 0x165c12a48f187a2) (w 0x24f456e86d49293 0x5944728949082a 0x1b56499894d112e 0x1adc28685e91289)))) (q (q (q (w 0xe3c66a831d0d5a 0x253449986d51172 0x20644a246d5927e 0x1b564a686d51296) (w 0x20666128c271331 0x253436a8bf51281 0x1abc29686c08dab 0x12942d0432b8656)) (q (w 0x39617d80e48d5f 0x140a360c6f11add 0x140e26f850118a2 0x396444bc6531ac5) (w 0x239672285aa9173 0x137c6008cf30d81 0x140e00585028d83 0x24ce032805d0e15))) (q (q (w 0x1b724a4c1ad02f9 0x348c35286df0d26 0xe0437246938d52 0x3842164a0f8b02) (w 0x16a2528cd7f07d2 0x17ba557c581031e 0x101c2e086070546 0x10ba33bc6770b86)) (q (w 0x2145e74add80f2 0x124624887d89613 0x20823ecc43d1b69 0x29c23a482198de) (w 0xbac3a940a787ce 0x1d4e014894c87cf 0x36c2587c6031759 0xfc2004b8b80e2))))))))) (q (q (q (q (q (q (q (q (w 0x31aa5d6c41b0846 0x127c2d04bcf8356 0xbe418d4c278afa 0xffc2bb8afc9883) (w 0x2512628c50d0a16 0x161c4c14c5f866a 0x19ec20a84df1802 0x1ad436a87010d82)) (q (w 0x25145c680290d86 0x4d466246c198be 0x30062c08d82826b 0x3782360c6c11299) (w 0x68c6bd4c5f8ab6 0x31be60583b698d7 0x2d72643c0b501b1 0xb4e1698cb31816))) (q (q (w 0x16da5aec3f51a4d 0x127c5484cbb8386 0x1f9c5278b1e9523 0x170e15385c2998b) (w 0x28ce0df800b1465 0x3336019847107ed 0x2d0a667ca4f180d 0x10a634f850d0852)) (q (w 0x2bfa539c4cb14e5 0xe2e0d58cb30716 0x366c11c86671525 0x3cc4514a938582) (w 0xde257fc93f10fa 0x1c2a1bcc1070212 0x32525a1c1070212 0xa9c18f4d2f8816)))) (q (q (q (w 0xc6a4cfc223133e 0x104464a4d4185e2 0x29ee53d8114992b 0x2d8a6a3c4950b85) (w 0x2d8e63881fb16da 0x35563cb8abb143a 0x1caa53dc06d14f5 0x23b439b472b8cc2)) (q (w 0x1432476c6511ac6 0x2a1e5438c1d0826 0x5fa47cccf311f1 0x16345c6417f825a) (w 0x4d617d8134983b 0x39426afc1bb1725 0x15a46864d618372 0x2c6e3018b1a9a1b))) (q (q (w 0x5da581c1b91605 0x1bbc59141778dde 0x35be2898e789647 0x2522573c51715cd) (w 0x14646354949871e 0x35ce6ce8dbe98d7 0x387a169c1c105a5 0xafc70a4d7b8a32)) (q (w 0x96612c84b69aff 0x387225bc69f171d 0x14647234b8f8a32 0x102628c84089b07) (w 0x7b21b8c1a706e1 0x96415d406380c6 0x9662fd85ca83db 0x30e215dc0fb1515))))) (q (q (q (q (w 0x3ec4a745cb8bf2 0x13c4413494f911a 0xf9444b4827867e 0x4ce17c813287cb) (w 0x126a44bc3d11c69 0x341e54a8b8982 0x36263128ac49873 0x11d24e4c4a71391)) (q (w 0x28f232dc0a90cb6 0x30345ec4d978696 0x181c52a4bd98d6e 0x2845394a558b82) (w 0x302c04f815e94e7 0x26ca6dac3911486 0x36b46504db99b32 0x328637486f712de))) (q (q (w 0x1e9c1cf83771439 0x2d24364883112ae 0xb0465089b3187e 0x26f44dc8db9123a) (w 0x1bdc37486f312de 0x2fda374c6b51276 0x119c6144b498c2e 0x24cc3bd44678b1a)) (q (w 0x5ee095817a97ef 0x3286261858b0b6d 0x38c26dcc3811c5d 0x3ec6034dbd8352) (w 0x223e0e4888e9b7f 0x24c46eecd991405 0x2b662fd8ad89c03 0x462302c60503a5)))) (q (q (q (w 0x11244684e15830a 0x6fc43b4e1d8702 0x18cc1608e1d0232 0x38042cb86b5147e) (w 0x1e2e3c5802890ef 0x273a43bc96b10ee 0x1a721e2c877078a 0x35f234ec42d08da)) (q (w 0x1e2a36cce590db2 0x38044de896b032a 0x1e2e4fc83c5111a 0x21de5098bf91405) (w 0x8ec01481e31619 0x2bac3d08b0515b2 0x307446888770582 0x1e2c4e785db13be))) (q (q (w 0x25ac2cb89f90bf6 0x223470089bd00da 0x1a7c36c478b878a 0x1e2c4ef84df0ba6) (w 0x1b661cc87968ba7 0x1ab461f8c0f0e35 0x23442c68a650a1e 0x2234700822b031a)) (q (w 0x25ac3c585db078a 0x1ab418f4bf98b2e 0xe94468837714ca 0x8443a787a515d6) (w 0x253c5fc8beb022a 0x176c160806d0db2 0x145c700859712d6 0x22344de85d3139e)))))) (q (q (q (q (q (w 0x33221e2c9df078a 0x1e2c1e28a130c66 0x1aa428643c58b2e 0x1844203824116e2) (w 0x21dc33e83c51222 0x2f221e2c9df1406 0x1fdc42245d3810a 0x1f403887de8bb7)) (q (w 0x27b41e28a148c67 0x34fc10985d28db3 0x148c22b42138236 0x137c0178d4b0122) (w 0x6f44ef8a8d17ce 0x46436c8597038e 0x373408d45d38236 0x174c3cb42a5854a))) (q (q (w 0x84e10982a512d6 0x4da152c3311921 0x377450a45d38a56 0x29c401687de8db3) (w 0x115e285845709ce 0x14345388c8d1985 0x1fc41ff86170eea 0x35742d48afd194e)) (q (w 0x61436c8931047a 0x1adc2fa83c513da 0x115c2bb8057137a 0x84c4e789df0232) (w 0xbd45ec8746847b 0x277c11e863300fa 0x8f608d8a150db2 0x8f417acc191405)))) (q (q (q (w 0xbd456d423d942a 0x28541e289ed047a 0x1ed462d42138426 0x14e42a484b8847b) (w 0x1fdc4168c3485eb 0x14640368a1a88af 0x24f4360893e8973 0xe0e20583828c67)) (q (w 0x25040e9802b10dd 0x20444098d6f15ee 0x1d4c31f85f90d22 0xa246e1801683a7) (w 0x1e0401c809b013e 0xd0c385815d02c6 0x34a421d8331066e 0x1b2438780eb0a62))) (q (q (w 0x289c6678717110e 0x251c46c8a4f0fe6 0x1d4c31f85f9126e 0x375c27940178a2e) (w 0x1fe422b87d5066e 0x79c44282950b9a 0x17e43b6881117da 0x145c03682c10c7e)) (q (w 0x2cec0e1801681d7 0x21bc28b80eb199e 0x12cc4a088490056 0x74c25784a90942) (w 0x24dc4a3893b1696 0x5e16087530b8a 0x19ea015c61119a5 0x25343198017082a))))) (q (q (q (q (w 0x1b5449a4017928a 0xfc42834017802e 0x74e17182d682bb 0x244a0f3c1af185d) (w 0x2dd44a180171476 0x1c0200bcaf31296 0x1b0c35b86b5023e 0x5e01486d5002e)) (q (w 0x23aa014c08b1159 0x27c5df408b866a 0xb5e2068a40823f 0xf4a19bc02f120d) (w 0x24cc08a81130212 0x2a44674843b0f86 0xd0e0c7857b1392 0xf4e17584d718d9))) (q (q (w 0x25321a9c3531a45 0x124c31d4017802e 0x115e5b680168817 0x2d4a1afc35f002d) (w 0x15044e7445b88b6 0xd4e20383528b9b 0x23f2319c6ed1571 0x23f22c4c5890b1e)) (q (w 0x257a2c7c5930b22 0x156c5e8463b8726 0x1b062c789d28cf7 0x55c62646d58142) (w 0x1f2435f8a7f05f6 0x2e405a88fd04c6 0x28404f88fb0176 0x6ac0c086d50136)))) (q (q (q (w 0x23ec04f863b0daa 0xbee0f1828682af 0x274a1c8c3911815 0x18ee095895f0e1a) (w 0x36a235fc58d13a5 0xe2c27b80d500e2 0xcfc3f38977149e 0x144c25787b70b42)) (q (w 0x2d40ab88fb0a7e 0x29cc4d882fd0aee 0xa1433146d58356 0x27842b384cf08ea) (w 0x6ac53983fb0daa 0x13ac31d87c902ae 0xa16360867d0d86 0x6ac5c584d10d81))) (q (q (w 0x198e31d87c902ae 0xbac3f38d8101b1 0x145427b8977149e 0x198c4408da91822) (w 0x2d40ab81ab0a7e 0xbf42bb863b0f92 0x196c17583268cc7 0x29cc2b380d907f6)) (q (w 0x198c4f0858909b2 0x55c0d5828513ea 0x13ac31d87c9016a 0x36a2142c6c305fa) (w 0x25da2c4c1ab18ca 0x22040d2816306ca 0xa5c58986de8cb7 0x27ba14bc0551972))))))) (q (q (q (q (q (q (w 0x1c45e682970822 0x2d40ab88fb0cb6 0x29cc33e85710b26 0x18ec3e481ab0b1e) (w 0xc0a14bc58d13c2 0x1fc439081630662 0x55c23482970b52 0x12bc28985710aee)) (q (w 0x6ac2c78a731362 0x16244e9858d13c2 0x1f2417e828513f2 0x15c3fe42978c76) (w 0x2e2c6d888810cb6 0x55c2578589052e 0x144c2b882fd0aee 0x6ac2c78a731362))) (q (q (w 0x16344f0863b0f92 0xa5e14289f913a6 0x11d6268865708e9 0x15c41fd829713ea) (w 0x27e44e9858f14e6 0x1f240ab81ab050a 0x5fa0abc4eb0c76 0x5fe65982df1486)) (q (w 0x9d40a180230131 0x2661d683ca8047 0x14fc0a1ccc50b55 0x229c61f88a884eb) (w 0x16ac3f38d6f04ea 0x6f40c2853f095e 0x22bc5b788cc850b 0xa160de81b3050a)))) (q (q (q (w 0x27fa14bc4db1371 0xa5e14b8ae51832 0x75a1fdc53f09ed 0x1e4c36341d781f6) (w 0x163e2c08cec8b13 0xf2c68483691939 0x101c56e83ca86d3 0x1e41e5463b9b3e)) (q (w 0x2f9a32dcc33022e 0x15ec3e146639a0a 0x1b5614b8a108d83 0x1b66306840707b5) (w 0xeda025c04b0639 0x1c3e1c78e1305c2 0xcb428289a11a85 0x5860b086a50a5a))) (q (q (w 0x2282196c2131119 0xe1a296c53f0a8e 0x1e921c3c7770f32 0x2cb207accbf01ea) (w 0xccc512475399d6 0xabc6c7890e8f17 0x1ede309887a8f33 0x27b21f9c3f30019)) (q (w 0xd342d247c9878a 0x1f7e5d58afa869b 0xf2a231c5f708c5 0x1c7a3fccb931776) (w 0x212629f871f8c7e 0x1e7a437c1e104a5 0x13f429e886f199e 0x13f60d283d7095e))))) (q (q (q (q (w 0x21de2d48ccf0fcd 0x13f60d284af09fa 0x21ee0798a951131 0x2aa445d8c9f024d) (w 0x18fc361895b183a 0x26444b2412792be 0x7ac65548858586 0x37e40238b5a910f)) (q (w 0x17e43b687b51772 0x16fa46cc1eb00da 0x30243de48fb899e 0x23f603581a718c6) (w 0x18123c9c79317b5 0xa9436446058bf2 0x226451387170386 0x254c31f842b01d6))) (q (q (w 0x145c1eb895112c6 0x24544af8195002e 0x212c257895d0942 0x2c5c4b540eb8966) (w 0x30fc257895d01d6 0xa96002895c81d7 0x18fc302442b962e 0x5c075842b12d6)) (q (w 0x245461f895f032a 0x30644ab40eb92a2 0xa92075c0eb0857 0x257c0ca801717ea) (w 0x1bdc6b542a5922a 0x3ac152842a8c0b 0x3ae61f89671b32 0xa962a58dad1131)))) (q (q (q (w 0x1fd41cf8c791a6d 0x2f6c418882b0f4e 0x25441c082c1054a 0x257c48a85f917ea) (w 0x2542152cb1712d6 0xa9400b8cdf17ea 0x2c5c224896b1176 0x21c448a896712be)) (q (w 0x366460c8b5101d6 0x38542d442a5987e 0x462215c7b90fd6 0x160445d86c98352) (w 0x15c456884a9177 0x22ec215899d18c6 0x1cbc4a88a671132 0x2b7c257884912d6))) (q (q (w 0x255c5a882a512ba 0x13ac07588711832 0x259c6cc89150bf2 0xf72075cc3f12be) (w 0x33fc5f342a589be 0xa9660c8c3f054a 0xf764ad80eb12b2 0x15dc57b8c5d0e7d)) (q (w 0x12bc5ed8b011056 0x257c529863f0a32 0x256c26f8957122a 0x30644ae83dd10e2) (w 0x256461f8d9912ce 0x21ec08a442b81d6 0x1412c80170e9a 0x25ac3758951034a)))))) (q (q (q (q (q (w 0x1ad44ad84df0856 0x1b44b38c3f12be 0x21c428c8d99122a 0x256460c895707ba) (w 0x25421eec95d01d6 0x259c35a86f7024e 0x25641ee8b1712d6 0x21c2093cc3f01d6)) (q (w 0x337c00b8127061e 0x1adc4b586f712a2 0x25641ee8b170d6a 0x257c4b3891501d6) (w 0x2072075cd99187e 0x16c42d98c571c22 0x1d1c6548c150a62 0x18fc5868b3f11aa))) (q (q (w 0x17d45fa86b505e2 0xb0435a86b7061e 0x1ad435b830f10da 0x306435b830f10e6) (w 0x366461f86b517ea 0x36b444d412781d6 0x21cc3c6834b061f 0xf7635a86f7122e)) (q (w 0x191c42381c90231 0x247461a882d102a 0x337c19f886d1832 0x3664093801707ba) (w 0x72655f8c34824f 0x36b444a43dd867e 0x337c43683dd01fe 0x3ac09387b71b32)))) (q (q (q (w 0x10ae5ff86e887bb 0xcc42158bff10f1 0x1edc586830d03c6 0xf7460c801705e2) (w 0x308a1eec0eb024e 0x10ae0f588350fee 0xc3c2158341002d 0x17e42248c19164a)) (q (w 0x366461f891710e6 0xf7409387b70c7e 0x1ac56c412781d6 0x49e5fa8126861f) (w 0x229a1eec1871209 0x112446383dd1b5a 0xa944e943dd8582 0x6fc59345b1987e))) (q (q (w 0x1e9c622839e8b67 0x152c1a286cb1062 0x5c17885b3114e 0xb042d887b707ba) (w 0x22044928bf512ee 0x36640758c3f024e 0xd1637b83a8824f 0xcfc07d8abf03b1)) (q (w 0x30744b688b683b3 0xcfc41887a71242 0xe7e19f8c3519be 0x247a1d4c4d50705) (w 0x76666f81d9073e 0xe7e6c384df13a5 0xe0c1ed8c050795 0xe0e30884d5080e))))) (q (q (q (q (w 0xf0c0ab8db9118d 0x23e42db41579576 0x172465f43dd8b1a 0x55c1ee88c7031a) (w 0xe0c4d8806d0a2e 0xb0419f81c313a6 0x55e1cf89c301f6 0xc46203831114bd)) (q (w 0x145c4d889d30c22 0x292c3d0874b022a 0xf764e181a100ce 0x215c0ab8531169d) (w 0x270c07d833f07ba 0x55e0ec8925073e 0x7660ab8bf512ed 0x213c37b81c51031))) (q (q (w 0xe0c4b9439f92de 0x25941cf8605109a 0x7ac0ca8e410eda 0x3ec0758abb0bf2) (w 0x12cc6678ad68707 0x247443188470bee 0x30943028999055a 0xe0c48b86f7038a)) (q (w 0x18fc0ab8abb0662 0x30fc6cc80eb03b2 0xe0e09380fb09d6 0x31f41eb8b950479) (w 0x247443185f5108e 0x71430286b91032 0xe0c3c689170dee 0x3ac0ec81571576)))) (q (q (q (w 0x49c2758c3f1b32 0x25bc30883a8847b 0xf2c01c8df900da 0x1db44b2884d1726) (w 0x1e341988339110e 0x7640f585f90c7e 0x25c42b18d8d12f6 0x36640938157047a)) (q (w 0x2f8c41a4383987e 0x21344b2876d0fe6 0x25c42b183830386 0x17e411e863f02ae) (w 0x366409381d903d6 0x245a0eccbf5187e 0x30fc0ab81d917ea 0x1d1a0abc1271b32))) (q (q (w 0xbc45868563182a 0xc340f1844283b3 0x247449282f1161a 0x8f60ec891f1832) (w 0x25dc4b78bff12e1 0x234c0e18c4a8707 0xe0c4be87a1160a 0xcc41aa8c4906ee)) (q (w 0xc3446a81e31952 0x2aec1a282f1161a 0x8f460c864903b2 0x3ac61f8157002e) (w 0x55e093810d1b32 0x7220eccd7301d5 0x249444a80f30696 0xb0447b8be88393)))))))) (q (q (q (q (q (q (q (w 0x229c66f889a847b 0xd2c079823c868b 0x8f43c68976847b 0x7245fa83450696) (w 0x55c0938d99187e 0x35d2093c1d9002e 0x2c5c1e241578b1a 0x6544d64127824e)) (q (w 0x24844e9887d137e 0x25c40ca896e8393 0x36b445741d992ee 0xe04471879f1326) (w 0x2fd44bf423d867e 0x1124466892d047a 0x26e40ca8889047b 0x2c5c1e289f5002e))) (q (q (w 0xc444ed4345925a 0xc464e583450c22 0x22bc41887211841 0xcfc29885630d96) (w 0xe0e26f89da868b 0x7ac44483450a01 0x2fd44bf892d13ea 0xf14188823d0706)) (q (w 0x35cc4fa8017162e 0x224c1aa8a98847b 0x8f2188c2f11576 0x3ac6cc8c3f024e) (w 0x8f61c68c48824f 0x23aa1a2c5db0f1d 0x314c42f4355824e 0x8941e685770ede)))) (q (q (q (w 0x30145d7850d0a1e 0x222428981eb1576 0x6ec4574383832a 0x4643b786e710be) (w 0x2bb418e857706ee 0x222435b83830bd2 0x26e40f581950a26 0x2a5445743839832)) (q (w 0x222428c806d1cce 0xe0c4e584df054a 0xd5460c89b90c92 0x24b44f489f512fe) (w 0x3ac0938d73002e 0xd564ed8c3f1b32 0xe0e04c82f91875 0x15dc0a284e9115d))) (q (q (w 0x140426f8b8d0d3e 0xa9450988890a32 0x5c4f484df0e5e 0x276c07581271ae6) (w 0x4620a2c3550daa 0x22243978a13050a 0x5144e581950a26 0x5c4f483550daa)) (q (w 0x27d407581271ae6 0x5166cc892d187e 0xd564ef8cdf13a5 0x1a4419886a51b09) (w 0x206c2b78cbf0a0a 0x302457f87a307a2 0x1b450b82590f76 0x7244e984af0a32))))) (q (q (q (q (w 0x6941aa89ad0cfe 0x1fc20e4c0170582 0xf411d43559702 0x1db465f83a516fa) (w 0xb042fc81eb0f3e 0x219467287b6807b 0xe3607680ef0477 0x8ee07e81010475)) (q (w 0x2d9a081ce730205 0x19ac61e439f8582 0x13c443c802b093a 0x1cca015c4ef07ae) (w 0x19044ec866b04e6 0xf4401543a9824a 0xcec6c783a91156 0x1c443858103073e))) (q (q (w 0xb042fc81eb024a 0x337c446823b071a 0x184420384048057 0x1cec34f87228207) (w 0x8ee35586a91126 0xf21c6c5d110f1 0x297c48e439f9c82 0x1aa428a891909fa)) (q (w 0x40c27e891c8753 0x249448f85150752 0x1e8c57d41039232 0x1b46048259197a) (w 0xb040d284af0a32 0x65445343a98bf2 0x337c4de43dd913e 0x146462844059362)))) (q (q (q (w 0x337c4e7444380da 0x6544fc44d59386 0x76420284d51822 0x1016257844283b3) (w 0x145460c88491239 0x15dc5c644d5924a 0x14c4277cb0109d3 0x247425785190a02)) (q (w 0x135448f8c1909be 0x135649289310c7e 0x137c280869f0f8d 0xe1413682c689fb) (w 0x122423c8a0f090a 0x1e1c3d784010cd2 0x33a45bb89330e12 0x1d4451a8af7102a))) (q (q (w 0x1fac034806500ba 0x35743f887e50fd2 0x12bc2fb8581155e 0x24640c783d70a32) (w 0xe3c0d68a8484db 0x3ec08189170dd6 0x21a444a8311002e 0x9b445b8e1304ba)) (q (w 0x12bc27e891f07ae 0x249426a8c19123a 0x1ab4566850c8207 0xb1e18c826d863a) (w 0x245c5338a970231 0x144c42489310e5e 0x472188cc19123a 0x5c68f80571cee)))))) (q (q (q (q (q (w 0x16041a085a91aba 0x245c18881650326 0x144c42489310e5e 0x24741eb85f7095e) (w 0x21b41528c190f6e 0x366461f89250206 0x40e18a814501d6 0xc466028acd1881)) (q (w 0x2641e58225156d 0x25bc2898df2870b 0x1dd440a8a9312ee 0x15c2d387f10fd6) (w 0x5540dd80371722 0x199436f85310ae6 0x1c043ec83250412 0xebc1cb8bfb0682))) (q (q (w 0x13942bb86b50632 0x32e428785e70d5a 0x88c56686b70a1a 0x61467f8c190c92) (w 0xc9618883850232 0x25ba1a0c51315f9 0x2e4402b83410252 0x266c0a981bb006e)) (q (w 0x82433286df0662 0x1f642ca8bfb0a46 0x1ad41d783970e02 0xbdc1ff840d0aee) (w 0xc7457680170d4e 0xc946a0831b175e 0xe1408c8cff030a 0x366415287b70622)))) (q (q (q (w 0x5940a2812701d6 0x40c61f8c190c92 0x160452d8af4806f 0x21cc16081538326) (w 0x144c424888d0e5e 0x9543db84af1102 0x3ac61f803710f2 0x5940818145024e)) (q (w 0x17c01540379832 0x234428982848057 0x82639781b3117e 0x1eec3f7806b1081) (w 0xb0401e81eb07ae 0x144c0c288bd118e 0x2bb4566850e850b 0xc440b982c68623))) (q (q (w 0x5cc14288be82e7 0x1edc32481190412 0x40c18a82a51832 0x51401b8d73002e) (w 0x1eea0b9cc3f01d6 0x144c1eb838d0056 0xb0443c81eb0bf2 0x140434f88168057)) (q (w 0x1fcc01587b709be 0x21cc66f803d111a 0x35cc00b8103062a 0x51460c8c3f1102) (w 0x5cc43380eb1856 0xe3c136402b806e 0x139c1c1420999aa 0x2ce42e5426d870a))))) (q (q (q (q (w 0xf5c39d823b0a62 0x339441f87b715c2 0x22340158e33034e 0x82443982c119be) (w 0x35cc00b88811576 0x9740a28103187e 0x219c60c88791c26 0xae0b980eb006e)) (q (w 0x33a4557857b1c95 0x1e4402d874f14ae 0x645c28707162a 0x5c1e581eb01f6) (w 0xc7450e82f9044a 0x1b0201bc18f0632 0x295c2448801168a 0x1e243c88a350e9e))) (q (q (w 0x7ac07d8b85162a 0x5ce0c782f1002e 0x14fc66886eb1379 0x2cdc6768361109e) (w 0x97c07d819507ba 0x2cfc00b423b812a 0x63c55d85810476 0x192401b837702e6)) (q (w 0x5ce1788b3e806f 0x5cc5278da907f5 0x16040c782350fce 0x82408688c713f2) (w 0x397a0b9c5150e5e 0xde28a8abb006e 0xdc45f884911a1 0x397c60c851502e6)))) (q (q (q (w 0xde39782091576 0xd841d780a502bd 0x1ad418c83850276 0x139c27285310a5a) (w 0x18fc6288b010d5a 0x1464036818f0b02 0x26ac46089cf095e 0x1cbc12a80371386)) (q (w 0x2aec72f825f0412 0xc540a2812701d6 0x30fc60c86490056 0x2c4c53e40378206) (w 0x22843f582231036 0x7643528ab70eea 0x110c56c8e6704b2 0x12bc28c806d002e))) (q (q (w 0x25c44d580050582 0x2aec0b2818f04aa 0x230209dcc190c92 0xea408a417384aa) (w 0x69412c80170e9a 0x7660368971000a 0x137c6728b9f18a1 0x766257806d03b2)) (q (w 0x140434f856b0019 0x764104c9ab09be 0x306432486b704da 0x1464104826c83b3) (w 0x30ac47581d90d6e 0x4ee60c813b02e6 0x26c40d284df0809 0x192409d89771386))))))) (q (q (q (q (q (w 0x1ab453d413b9832 0x6942578da90886 0x4344bb89b1000a 0x1e5c00b41738a2a) (w 0x3ec1cf41d9832a 0x25bc00281a5002e 0x3ac09d817303b2 0xac18a8145024e)) (q (w 0x40c61f8c190c92 0x8f45b64005806e 0x2362015c2f11532 0x144e94037910e) (w 0xc5401b4103987e 0x5143c683390c7e 0x236c2398160806f 0xd942b78d451a62))) (q (q (w 0x26fc4ef8aff0dd6 0x4ee08682fd12e6 0x1a9c156818514f9 0xe3c66a83b90776) (w 0x1fc440d8aaf1186 0x397c37583630782 0x2aec09d897313be 0x146425781eb01d6)) (q (w 0x40c01b819500da 0xbf4002810d0392 0x30fc3248d99028a 0x2b6201bc005135a) (w 0xb043b6803d15a2 0x230c0d488a28207 0xb0465f8af5067a 0xdec70c413b830a)))) (q (q (q (w 0x2c1418741738666 0x4ec0d887a110a6 0xb0409488c30232 0x1fcc1e88df08277) (w 0x1a9408185071aa6 0xcf44518a950ade 0x21f44b9813b0662 0x192404587b7062a)) (q (w 0x30fc0938005135a 0x22e0758037028a 0x274a081c1bb0231 0x22e61f80050116) (w 0x214c07f88ad1145 0x1eec02b806b0ba2 0xf5c43e89730582 0x22c28989d303d6))) (q (q (w 0x1401b89ad0c92 0x1a42045cc3f028a 0x228c408810318d2 0x18fc3c6834b110e) (w 0x192443e872f13be 0xdc04589ad095e 0xde61f8145000a 0x274a045c19d082d)) (q (w 0x30640028c3f006e 0x160028d991242 0xae55d802b0f2d 0x160758005002e) (w 0xf5c2158d711149 0x337c4ba863f0bf2 0x26ba01bc9e11246 0xac00b80371832))))) (q (q (q (q (w 0x278431f8ad4806f 0x40c5d187fa8207 0x5c0f5803710fe 0xde49189e10056) (w 0x1ac3d08b0515b1 0x6ec1c08855074a 0x2d9c19e88a5118a 0x25d41608119030a)) (q (w 0x26bc0ca887f0e5e 0x278401b89ed1832 0xde01580171246 0xdc4e082a513a1) (w 0x30fc6cc80eb028a 0x562035c005024e 0x137c62085011982 0x7ec1c4809f13a2))) (q (q (w 0x8440e083b7071e 0x259411b82ad10aa 0x2aec443876d16ae 0x26bc03681eb0bf2) (w 0x337c4ba863f1832 0x1e341a588a50662 0x1ac43f80371382 0x3ac01580171246)) (q (w 0x144f081451b32 0x38aa081c127187e 0x229409dc33d01e6 0x274435a8ce5147e) (w 0x1ac43f810313da 0xac00b80371382 0x30fc4f0814501d6 0x366409380051246)))) (q (q (w 0x29741844005866a 0x1f42015c0fb13ae 0xde0f58c230fee 0x1ae1c0818d1655) (w 0x12e2075c33f1641 0x1e4441141038b02 0x19c420685f0824f 0x7ac1a28300828b)) (w 0x363 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2040039),(3,7140220300586809573380627290947616),(6,119860593524869),(7,126458267238547),(8,119860593524871),(9,8191345248066774179987),(10,119860593524883),(11,1474612),(17,1207024627612819469),(18,10773348923201055662093),(20,110511455936657),(21,210469453936931386624741416977),(27,309515538334565630801816657949),(30,1030000268751005144916731174944),(32,86441664369572614550798343),(37,104465886683271),(49,2109620689267213565115740473991173),(53,2398346974699022655508),(69,37782510954694208404037649),(70,1117003217700716560),(74,436900846605934617),(76,1040449725516628100),(83,71334740861516989435453573),(85,76473413518672111051473053),(86,999887088877297679),(88,1117010918779699359),(89,33249039131139350811099168),(94,6862963503626974257287),(97,69823399128548118870745222),(102,487779810944347081733176893448),(105,15089819494550180372486),(112,8043748802220925706402),(114,115461271535763),(115,15385147560759407583300),(117,309515538592887611175352148021),(120,8781690634858913194150),(122,153824247064411083608796539857914082598937),(129,240188175608624209742031691796),(130,84628054382809525573066757),(136,2109588490735310581551822616559624),(143,72845455256526777952116878),(144,13171443665532405186568),(146,548888),(147,1927596169408880660),(148,436884902009806879),(153,120408805449875),(154,118210050646163),(156,549711270910478344306996428942),(157,34155880939179279103795225),(159,8892371093253386739848),(161,240188176162224716726678061085),(162,8892375605649576943782),(165,102762421323924269040902169),(169,3579064711051689197599),(171,9445872500154502996125),(174,120960574922885),(176,341682879392931493082508766533165352460428),(185,3726535069304258691113),(187,76473450452703651844030626),(189,68010268423850280399020174),(191,4503172830366779974592985813885070),(193,8265100717857529208985),(197,139104865755329),(200,1441187618040832017),(202,3726625148993387438105),(216,31435797935129352399659049),(230,9445746393866841956512),(233,1085469776657268881),(234,954875284611965093),(235,4612122914324513988633),(237,15101075609),(238,1499299),(239,515041393876433066745964642444),(240,14942340134597927993410),(243,9445746390018416697501),(246,152464114477142015958780081212701322723377),(247,11363649248705133256724),(249,10773348923201055662084),(253,869299743725289634),(254,262470492295739760873408970758),(256,4612194975767178092576),(257,8781690632659889864870),(259,810742502202318980),(261,1026915284316102788),(262,1026919682362613892),(263,1026919682631049348),(265,138550613057660),(266,402943173855406043667550127828037798273060),(268,1080973868241920017),(275,9335137996365679403184),(276,1035923583082487942),(282,106390084249006641368006681),(287,3910970977696532979718),(288,8560302678328783478946),(289,11806208974138261053457),(290,64987142326173496997847065),(297,122113314206249757130006560),(299,8892402627796626940069),(301,1117025213370474697),(305,102266259734690),(307,96725429056282854917668884),(308,517249969057446105599272303691146228449284),(311,10773348932546904498180),(313,14610298741271156064322),(314,309514329519480530407497400349),(315,1031448572636569773),(327,1753254225954763819422961832527388271059811970501207703556),(331,136902150586440),(332,9335169517714511945929),(341,5132046386646391644936225917477009),(343,1441187618040913952),(349,15384980920974782668825),(357,277330607695589446404865884176),(361,544751954487240799467821211788),(362,9335137974922786513058),(363,127008694264015),(375,1013428127752904905),(377,16980582641),(378,20771459326487225480858085001590751248),(381,8707709976289488240677),(389,869295345544536226),(394,107),(400,307042076661112988414421516332),(403,623988277804270929959900651660),(405,1135031365005623451),(406,138550612819992),(407,76473265944715673285705885),(411,8707908163810150654085),(417,58491711151697928902122291996607635481),(422,33249039131141550371225632),(425,8781695141207789461705),(426,1589826197356093460),(427,26598766387497142648471569),(431,139101174472756),(435,127008492937417),(436,532378599941145819115001364614),(439,7084410015749225414812),(440,240188176162170665285282242577),(441,16711983273),(444,2150098845719631791801134525636612),(450,1040449723704688772),(451,32038895686787773401235486),(453,58337201673478512206553230),(456,7121303503895436451997),(457,860288145685758111),(461,1117010911598157849),(465,15347983837391013412896),(469,8486484173537817460935),(470,127008023134343),(472,9445746393866841620625),(473,14430150854),(481,1040453574143000708),(482,138555177050236),(483,16712081637),(484,887298196832829572),(485,9798992004),(486,950348591616016516),(487,9445818456959444263057),(489,72845197092181738700021895),(490,178283314408939000453610389508),(492,84628386424209449414762518),(493,1044949476249747589),(495,8892344059559316570269),(496,11953940565911115702276),(498,1085494519158907081),(499,77380144655278989489971345),(502,139103322169557),(505,1031444175261311109),(507,954875284611965060),(508,1026932878649892996),(510,819738700769828885),(512,179225630400518),(516,240188780329932554224498057238),(517,126457260597391),(519,122060220784775),(521,1035941177416278150),(523,37782510954694208404062237),(530,954878033323925636),(531,9445872506202152952006),(532,1049465171444646025),(537,1139543210634780829),(538,62871706577752443885592712),(541,15053020595190753755202),(543,69219342092158518741434525),(545,4361238031037259339522879969820697),(546,8458074322377402419128994452021301),(548,15100797081),(549,5030631864864080937448332884230327),(550,2292152473388800928553180386721800),(551,68916889267328125742186696),(555,869298643609600052),(557,208915598516293),(558,13429734148748914237484),(561,2292162378420420127642793143435272),(562,1044961022799651021),(563,9445746393866707402911),(565,4868332964281059952614886513688712),(569,131957302001805),(570,76473450412173454421926028),(572,13577312604388730724423),(575,1008924527857025182),(577,11363487112520941248532),(584,67103316020919251376529553),(597,136354207555668),(603,8486470663288422400153),(604,240188780772654411993527296020),(606,1085487370991116421),(612,8302034753246343700625),(621,16712081601),(622,1153060607929049303),(624,120960977641668),(625,959367336615452819),(628,14430150751),(631,532378596804780457729809121360),(641,8523427204580276191379),(656,1860038329325281306),(659,106691098178264085825789957),(660,1085473625552068770),(662,954848891298914397),(663,1139531116677685405),(667,1139547059999326365),(669,20771337599837721755763337266649415684),(674,106389051190796770332639261),(680,626472622134718654160500687036),(683,1117016417478754461),(686,1139540462795194525),(698,34156213156235533949059120),(701,106389051204313617334009887),(706,262472306053458110236139733022),(708,4612172457768235859988),(711,29319845722927818644643860),(726,1117002664724045849),(727,20771479621279251839931340023090495532),(732,9445746396066402181280),(734,1157531219388580001),(737,131957436039359),(739,869294245563105442),(742,9298113844446847803421),(743,1531272257522393141),(744,3726625148993387438100),(745,1004404982089482395),(773,9335020892328396341407),(777,1121512867729973332),(780,1085493418036633764),(791,1139535514053419196),(793,9335137992517187403981),(794,15089914069593136472110),(795,6510933288656715076720604962226208),(796,279801047940044865693445947409),(797,69823399119555766512722052),(801,309519165997544756919495245870),(802,2292184663456931848695686485114912),(805,13429734148748914294828),(806,13429788193594314162220),(807,495449289687171103),(813,110511657263250),(817,968391030490964102),(823,1648379043718479921),(825,596757225156310956348273868959),(827,8855513641600037798089),(828,131407076188334),(829,8080633274370245255325),(833,1071983720074371111),(834,1711436584052072501),(841,5132046386949029094871831582154940),(842,262466260059102798556430442500),(843,1000352269719303060980098236441),(846,70126110248358183530209478),(847,14430126287),(855,106389051217826615441088529),(857,32644834507255021478117396),(861,9334921801041160978591),(863,1026944425065177188),(868,10671595673),(871,732891939054826197901163962393),(872,14020088505352482988085),(874,131954348261448),(875,141304224686144),(876,8892371093253386739845),(888,69219305189672520399831245),(898,1751936540138848260),(899,250090486259217874363265220616),(902,118209782169747),(903,72846303896841556046643359),(904,1823994134176776196),(905,3318039),(906,1842008532686258180),(907,1878051628054650948),(908,229252201357332),(909,1035943925054242950),(910,122060220711091),(911,37783101282031965873807433),(912,3547445),(914,3318025),(917,9445872497405053116589),(918,3350797),(919,16980582593),(920,122060220711059),(921,4058707070319363227680),(922,3481873),(923,1139543212379906212),(924,3547409),(925,76472675441733133778788497),(926,12986944727089064181789),(927,122060220833990),(928,2435105338364073656324),(929,1153060608666992819),(930,3350807),(933,3449113),(935,3514649),(936,3547417),(937,2292152473388800982618916373340180),(938,37782510945687009619083295),(939,14899929235),(941,3514653),(942,3547421),(943,3383583),(944,3547423),(945,3252517),(947,77380587588826833874542796),(948,3252519),(949,224853215207430),(952,3481897),(954,3547433),(955,1769972931565568044),(956,14352044320389790793794),(957,1783483730447679532),(958,250093207855174735694439981088),(959,1819512527466643500),(960,1842030525603495980),(961,152458630924802334858062705820768063848457),(965,11363577191111498047513),(966,4612194980714644938793),(969,37783101282031963524595732),(970,2292187139941215097370564656316460),(972,122113314174702018944639008),(973,111225344864155832655675433),(979,3547457),(980,3252549),(981,9335178527112722612397),(982,3252551),(984,3252585),(988,3481929),(989,18777455051247683161416566340153802760),(991,2515281263158786803703400460992540),(992,14942340130748496445506),(993,14610298737421724516418),(994,3318109),(996,138555176222816),(997,106389051217824415880847377),(999,1878051628054650900),(1000,13134536684180303421481),(1002,3514709),(1004,123160269267102),(1005,1071983720276877513),(1006,89471357805394803795492870),(1007,1967611628648458439244505671712788),(1008,1035946126091026566),(1009,8117490733720645378193),(1014,1044947826982305928),(1015,1878047778220187677),(1017,3416421),(1018,3449189),(1019,3481957),(1020,66497856775239681491214470),(1022,240188780625111979652970348552),(1024,8052809885671217246535492279984153),(1026,2271899778577775274351287710793772),(1027,8560329703775375245478),(1028,1153060608667254963),(1030,12986944728737324933137),(1034,3481969),(1036,77378373722796522057474193),(1039,77380144655277888233537695),(1040,69822587381744582301843601),(1041,1387164214124421140),(1042,999917327729746079),(1043,126035128763687424691183637),(1044,217895582757038166813528195080),(1049,1040455223679312073),(1050,107598382910851808959569961),(1058,13134550210373489336356),(1060,37783101282034714652876873),(1064,72845455265533977341075596),(1069,8486470663288422391942),(1070,762642399272778219490095046676),(1077,8892371098750474723463),(1079,53171412006154455839760145351451254816),(1082,626470506219336877185846263984),(1083,2048763558749443847342714987479060),(1090,279807093712908614959100010513),(1095,123706400776337),(1096,9150490364358582894632),(1099,8560226109437931724809),(1102,9335137998564367016093),(1114,123314344747336099095494722),(1116,72846304058987637320040653),(1125,9445872508950931841197),(1131,72544293960510362747142301),(1133,633901773527669423098173849757),(1134,2039913),(1135,1387164214124249093),(1136,1117002665260949529),(1138,240188176162202172338383011860),(1139,136354073264332),(1140,1117009261793714201),(1141,1135044011402985664),(1142,76473450461726246140805320),(1143,563003284097769503),(1144,14430150725),(1145,14161526967),(1146,2150098845719447346883892655210500),(1147,176475643224084),(1149,9445746396615486472337),(1150,141573583313592097826942707075164353503249),(1152,2535581005434293326926520235851801),(1153,436884901539864605),(1154,3136239255646682480669),(1156,53198639737299335484866695),(1157,262470492037476332793191841836),(1165,17614096554156082120668583234478899241),(1172,9445746396616157946057),(1173,56494056020445599575089881925162156036),(1177,14647043593583743614985),(1180,13577312602189103489072),(1188,8191223664071108960410),(1194,131956831281231),(1206,1441187618913247257),(1217,8412697199442405212360),(1219,1711436584387518493),(1220,4612100385331260686367),(1221,2109610787560398804565860903165960),(1222,9445818456959444811983),(1223,1711436585125765173),(1225,11806208975238309601309),(1226,279807093712985176152765308945),(1231,8560329707621518295215),(1234,136349240836228),(1235,84628054292737532555853841),(1236,7231862353554427674757),(1242,96718677764131257546350633),(1243,517249969098023311461261407400700556984364),(1251,77378373754328316653076637),(1259,11806208974137992618001),(1260,1819512527936544812),(1266,8302034745000006516893),(1267,120960574365829),(1272,14647097636781151133702),(1273,17614238560735380225243086713983975468),(1278,17614238560735380151424580822902341649),(1282,72845344585069535083765900),(1283,1950105372258115613),(1285,9224241334949502181530),(1286,262472608284849956900842233900),(1287,1720435537305149471),(1291,18777455051247682866147057372718333960),(1292,2892057),(1294,12752183477),(1295,779213455983091866),(1296,968374535937269895),(1297,1139534415213011140),(1298,1387155418501259289),(1299,3416445),(1300,14056855885013754445856),(1301,9150580475938649784477),(1302,37782916796577930048897056),(1303,131401304367238),(1304,1878069769794920477),(1305,8301958157964865118341),(1306,3383679),(1307,123709488226505),(1308,299484210213223333887750613654012057354248),(1310,1387141674135953433),(1313,869299742987010207),(1314,106113543643272),(1315,227799103071321209012989624332),(1316,176475173322772),(1317,11806425149670160539665),(1318,3449141),(1319,3416405),(1320,5132024103121147955450897218740386),(1322,1040457422434017446),(1323,3514721),(1324,869295345074798754),(1327,127008023134409),(1328,3449173),(1329,3247009800328159985684),(1332,1139527817807634633),(1333,2292152473993263838378639264915488),(1334,122060220735623),(1335,1071984270166646950),(1337,61964864567030738534408327),(1338,117111747322013),(1339,25692072022796618007052313),(1340,549700692219197857197966221469),(1344,16711753897),(1345,9445872508951536042172),(1347,64987511364648762835615913),(1348,7933005284632488460420),(1349,72846562295392469364818062),(1350,14765711573),(1351,12752183443),(1352,106389051190797869844267039),(1354,139102516822173),(1357,8855482117502895767718),(1358,3416373),(1359,9445872508950931939516),(1360,9445872508949925167261),(1361,2109588500407897883215809248149512),(1362,2793781),(1363,118211594494087),(1365,869295345343185055),(1366,279804976653788186213557207060),(1367,12986944725439259861017),(1368,9445872513900143747292),(1369,1153060607593250925),(1370,123709488152735),(1371,14161469606),(1373,163),(1374,3121461),(1376,563000534983155732),(1377,563000534513197076),(1378,136905372795073),(1379,169882935853116),(1380,4612100382582011887636),(1381,37782658519624205663019028),(1383,106389051208817216156344337),(1385,1967621539120944879433193013616665),(1388,89464237222577361335427080),(1393,1040453574143393927),(1395,84627943648308485461057558),(1396,1715930838636208164),(1397,1441187618107940889),(1398,122060220588198),(1399,3121473),(1400,4612100385331395133472),(1402,1441205211434975263),(1403,3449161),(1404,2892105),(1405,11806353092076257017881),(1408,37782916796577930048897104),(1409,8302025743298309906577),(1410,3449129),(1411,1117009262330716185),(1412,7785431311701242953865),(1413,37782510945687010961489952),(1415,1085494519158989007),(1416,9335097462319832735945),(1417,1139514621251829917),(1419,16980582625),(1420,89464348029142593159110694),(1421,1085494519158923462),(1422,9335137974922383736992),(1423,12544222867670566346781),(1425,76473450380641657678979229),(1428,999917328065290406),(1429,2398355985748044546068),(1430,106389641527147772021833753),(1431,37782510954696409776357408),(1432,1932094823381630996),(1433,15975276702193544232968),(1434,9445602249538486378641),(1435,279803768798005822050959261713),(1436,15385039471619571621961),(1438,5192923327529852774867304614977693),(1440,4612172442924828844057),(1441,14647012049144898576388),(1442,106389641527145573804253216),(1443,1116978479696093205),(1444,136905372770529),(1446,563000535318700052),(1447,4612100396326712680473),(1450,1044962122310688903),(1451,89464347903039054343864345),(1452,14942245541958624911366),(1453,99136086609449551411879961),(1454,1031445275377049733),(1455,12544200349672429494297),(1456,8892375604549394137252),(1457,8449478085502700003490),(1458,2109610786955935926285395390889992),(1459,30527775292244086824968224),(1460,99136086640987943949901891),(1461,77380144830940816776732848),(1463,4612122915973311488029),(1465,1117010913477271645),(1468,10330793722806957973524),(1469,14056927926662725967904),(1470,89464680070542517336350758),(1471,229251731456020),(1473,87971199066245),(1474,1387155418031357977),(1475,139104932995304),(1476,2695449),(1478,14899929301),(1479,240188780329932567419241570324),(1480,900799097895395409),(1481,8117414157133615865989),(1483,240188176162202172338382995464),(1484,106390084249003342296588320),(1485,163281033789460),(1486,1531332181107580948),(1488,29319919509904114892144669),(1490,1265562078732263444),(1491,62870046285209169761992837),(1492,2629913),(1494,812187197062827180696059584580),(1496,15385039467768931754009),(1497,8560320698775009263749),(1498,84628386370159656816549910),(1499,84628054238694337497210885),(1500,89464237222577360865640456),(1501,8117414157133750182035),(1502,62870636653085369849487502),(1504,111225344855152483302383633),(1505,169335864131637),(1506,89464237222577360865640473),(1507,93091014645392451370721300),(1509,235299515310100),(1511,67102135271651103913255057),(1513,87421443252359),(1514,68725181423645),(1515,2398355985748044578848),(1517,1711436585461653596),(1518,68916889154720540321357977),(1519,1711436585461260333),(1520,8302025743298779676831),(1522,8302025743298712887456),(1523,14430150852),(1524,11806479192864883712025),(1525,2292130184724220264900957787332628),(1527,89464679944432381115809817),(1528,10367484548974702526484),(1529,812122821762932697843678453768),(1530,16711950529),(1531,2150116177182228783602249391816713),(1533,105565935476894),(1534,118211594215559),(1536,12986944727638819987481),(1537,1035941177416278183),(1538,14430027923),(1539,12544240882069075992596),(1540,8782540869556344792471200375939080),(1541,869298643609600157),(1542,16711983305),(1543,109413689344135),(1544,4612122914324849532953),(1545,9445602263832338882705),(1547,84628054328779523714351121),(1549,227807566732794247322431291400),(1550,123709488275615),(1551,1387199398966370324),(1555,12986944727638820380745),(1556,9445746393866908729503),(1557,14698602655),(1558,9445818456958974943392),(1560,9445746396066401747101),(1562,1711436585461653564),(1563,12953264273),(1564,981897982155833478),(1568,12282282131),(1569,106389641527147772022104089),(1571,2048763558144980937535400400125972),(1575,103366240837765),(1578,1878069771674361916),(1580,8560320698771720708229),(1583,8080633258977015341196),(1584,106393404662938809777389639),(1585,812120101421584147895967621137),(1587,9335178522162772713645),(1589,10330613570575056158737),(1591,58337681351883070110957725),(1592,12282405039),(1593,111527244178577625526616072),(1594,8560329696077853819015),(1595,12138412514646690537545),(1597,1080990367828746281),(1598,1878047777884643353),(1599,999899734335553695),(1600,1153027619761283232),(1601,8191250689517231005831),(1602,72846082459336082153635976),(1603,62870636594538024132509831),(1604,68916889244808478203641988),(1605,1085497268072390820),(1607,84628054328765230532993031),(1609,6494006103054195196039),(1610,8560329705974398378119),(1611,106115154460844),(1612,1139516821281816738),(1613,1135011022027219100),(1614,995412629462950021),(1616,8302025743298712567953),(1617,1130533264211607716),(1618,58337607564905675761123487),(1622,9445818456958840709280),(1623,77380587498732848208527522),(1624,6003850754157854623380473691291652),(1625,869296994543485073),(1626,123314603042287727034376258),(1627,1139540462862303411),(1629,8302034753246813462673),(1631,11806425149670160670752),(1634,13023838213587014688797),(1635,118209647952019),(1637,1116998822943662096),(1638,116561655931021),(1642,106115154460831),(1643,58337681405932862709162129),(1644,136352395337758),(1645,812122821762932697843544301585),(1646,102762421346446116274118676),(1647,4612194980714980483113),(1648,1117018059497611305),(1649,12544222869320035377220),(1650,139102651064477),(1651,12986944727089064615968),(1652,84628054382804577703632915),(1653,1589821251902939156),(1654,29319919527920164816551956),(1655,13577880060690558484528),(1656,12544200349672429264915),(1657,15101288663),(1658,136353871896775),(1659,1117015317564457119),(1660,9335169512216416821407),(1661,136353871995081),(1662,227807566732794247322431307796),(1663,13221699717),(1664,62871559003799854209179781),(1665,9187564039927511089359),(1666,108314513285254),(1667,9445818456959444811977),(1668,120960574890117),(1669,1720437186371239983),(1670,9335137992517186986129),(1671,12986944727638819995679),(1672,7305658338148032249991),(1673,139101174423733),(1674,69219231389185426411004063),(1675,14610330271413866733609),(1676,118211393142943),(1677,14315015698960621871108),(1678,1085494518957596873),(1680,14430150749),(1681,8781695141208057897161),(1682,8302025743298712903840),(1683,120960709206212),(1684,119688268305299409180672066),(1685,812120101089506725772310945817),(1686,1387177408666705956),(1687,8560329705973458854023),(1689,84628054328766330044620820),(1690,13023797650400015990792),(1691,107599010140684363212816420),(1692,120960709206085),(1693,12953313433),(1694,127008023158985),(1695,13490266265),(1696,12282405030),(1698,9445872513898264404125),(1699,131957436178623),(1700,1535783001827647508),(1702,72845418376549429549342860),(1703,8892371093253319286929),(1704,125908377288905),(1706,15369429173),(1707,187470759501844),(1708,8892375605650314944687),(1709,9445602263833748308143),(1711,8117414155484079988869),(1712,1013423728363823249),(1713,1085497268072390852),(1714,614081131044552415654418989201),(1715,9335137996365948010660),(1716,77380144848956864352092305),(1718,14295908557),(1720,12953297049),(1721,1499317),(1723,111225344855152482161532969),(1724,118209782030471),(1725,279803768023161519357078741012),(1727,257518126937652015980712460305),(1729,279803768797938268057018507284),(1731,123709354033309),(1732,136905372475561),(1733,99135754559057272326660164),(1735,14905446628856040955950),(1736,7674750867053080682629),(1737,8781695141207319584934),(1738,8302034746649542385821),(1739,1387177408263856153),(1741,111225344864159681416273961),(1742,1482915),(1743,127008023060627),(1744,72845344589573134576918664),(1745,11806353092076257116189),(1746,1031445275377049801),(1747,8412399899736201928725),(1749,110511657263239),(1750,15100780697),(1751,2292184663456931943283924251574304),(1752,62870046294216368882516103),(1753,1008928926910234782),(1754,4462608015390717002396293422858385),(1755,17614096554156082120668585983861948447),(1757,127005875413161),(1758,8191340761509711290521),(1759,102762421305909870531616793),(1760,1117016417277452433),(1762,1117016417612955807),(1763,871584748436930410112016973849),(1764,77380587539282836839481501),(1765,7121298999746992775313),(1767,2292169803339871688447531572953105),(1768,138001461469350),(1769,9150598490336890831049),(1770,279808000481105357465559973932),(1772,106389641527147773028409361),(1773,5030394142592329814526847285927956),(1775,77380144848956864352297136),(1776,8117553768722198667404),(1777,34155733495850321685241873),(1778,1139547060267884750),(1779,77378373745326066140283042),(1780,1387199400644091929),(1781,139104932905056),(1782,2292184664666116030829683314130976),(1783,136899667230748),(1786,1013429776953188485),(1787,84628386437713650757304337),(1789,140754200338633),(1790,8818584112559025389730),(1791,18777597050400550140588372530861391916),(1793,1117024664284897353),(1794,9150648037628500541540),(1795,8560329707621518287023),(1796,84628054292730935486103572),(1797,614084758006532751171349897373),(1798,67102135271651103980380302),(1799,62569327476838052316414088),(1801,127005875339423),(1802,1253409),(1803,1873533183275270192),(1805,9445872513899338244253),(1809,111229919670200760267186217),(1810,1000352269977598010409617891360),(1812,9335083938325132976273),(1814,1004404982089474194),(1819,1035913681906868245),(1820,1000289707808124493122297569312),(1821,15089945617330784911409),(1822,15235268791),(1823,1153060608063275196),(1824,1878056573507805204),(1825,1265567024185417748),(1830,53171412006145085557749886066492489732),(1831,8191286718314249969809),(1833,67405252188283597323616392),(1834,2398346974699089813524),(1835,89464347903048400192700433),(1836,1031444175731146949),(1839,1040437629076996258),(1840,139102919499972),(1841,76473450290564167573430425),(1842,1117002668414541833),(1843,250090486701993780275893706760),(1845,1035913686403522593),(1846,15089733919008555704326),(1847,8302034753246813429905),(1850,30528955906382802373124125),(1854,8486430125394151063735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2680548 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45c5c180710799 0x3464e815c80e3 0x5765ef89b6801b 0x11120e4c33b1ba9) (w 0x5a0ecc5f70c7e 0x144c42442098cc6 0x8ee63b8c62846f 0xf6a11ecb5518e9)) (q (w 0x4461c42559bea 0x70c47d4015802a 0x30c41d8801484b3 0x32ea136c1c304b2) (w 0x11e420d4285899e 0xa9640887b50942 0x217a163c6690165 0x19a432142198432))) (q (q (w 0xc3e3d38afa8603 0xa2e14582950c89 0xc4624f866d0165 0x52192c3331655) (w 0x5219ac5590ad6 0x28646ec4341898e 0x127444243459bee 0xe2600289b28707)) (q (w 0x231a1c6c00513fd 0x144b043978d7e 0xd2c5638d96873f 0x144bc43a98a96) (w 0xf0600289e28763 0xf3607085930921 0x249a12cc56704b1 0xd7400b43dd800a)))) (q (q (q (w 0xfee72c84fe86bb 0x349a202c4410ecd 0x110619a842b9cb2 0x11160e082eb0869) (w 0x1fe2186c30d002d 0x11e62b680a11926 0x364a242c4031a31 0xb541dd44898c1a)) (q (w 0xf7449742d5877e 0xf7641982548777 0x2d741f88c5f089d 0x6ac64e809b1a4e) (w 0x12462c58d02889f 0x1c6a263c4cd0c65 0x142c576850f00a6 0x135650e801680a7))) (q (q (w 0x232a038c071096d 0x3cc13344b78dde 0x214458944fd832e 0x5d46da44ff8142) (w 0x5d652182df177a 0x116e22d84a90845 0x5a0fac1f5002d 0xd6c00b434f869e)) (q (w 0xc4e189801686b7 0xdd2178c2f1002d 0xbf4103437585fa 0x83617e820c840f) (w 0x5a107c2fd041d 0x313c00b436b86d6 0x140663880168953 0x5a291c2fd1935))))) (q (q (q (q (w 0x344c00b455999b2 0x15ce68280168ad7 0x5a2d8ccc7002d 0x2f7400b41838306) (w 0x17266b980168b67 0x5a2e5cdbb002d 0x2ac00b45c78b8e 0xdbe17e836e8157)) (q (w 0x912185c30b002d 0x367400b424585fa 0xbf617e83268bb7 0x5a193cb63002d) (w 0x350400b45e79aaa 0x84e10980168bd3 0x13e200bc32d002d 0x144e240218042))) (q (q (w 0x271a2fbc9cd065b 0x9dc1db46059902 0x18462e08e5f06c2 0x8e611c86830841) (w 0x2752319c1e50611 0x1e9c4374641800a 0x191e47b8cbe8c87 0x4da1a0c4bb0681)) (q (w 0x374c2df41378a4a 0x7360e685571862 0x12ee4dd85ad1a65 0x14962038d910c75) (w 0x2b606880ad0749 0x261a068c35f1301 0x222a1afc5471452 0x25fa31dc8cf00d6)))) (q (q (q (w 0xbbc00a46498daa 0x2a342af855309be 0x15542b280e085df 0x1a7c6798e588aa7) (w 0x1f6a2aac4df1446 0x16cc45846638cee 0x1996298854b0b67 0xc2a2f3c5e712d1)) (q (w 0x172c500430b921a 0x19fe0fd83b68b97 0x172e4b485cb125d 0x17ec03681211089) (w 0x17a4108831303c6 0x179c4fb85cb06b6 0x4864b482f1192e 0x343a04ac5810129))) (q (q (w 0x76c4f5435b8312 0x1f9c6b888b106b6 0x15ac00b86650e2e 0x179c4fb83d70456) (w 0x5e4b481211116 0x5c49781f50b8d 0xbc44868501192e 0x76c445401792d2)) (q (w 0x48628988e913d6 0x77a00bc4eb002e 0x28e04884cf0146 0x239a090c4eb0241) (w 0x1a7c0628a870146 0x24340e58cf3023a 0x325c12f825d09ce 0x22c2051c9a505f2)))))) (q (q (q (q (q (w 0x4640c281bd1742 0x105405189eb0b02 0x168a051c1650242 0x15042588581198a) (w 0x71c43081850242 0x72c4f581bd1162 0x2802051c0a31442 0x2dbc50a40c59cbe)) (q (w 0xebc71e41df86c6 0x197c65186db0bc6 0x33741e889f7040a 0x28543f38a4f09ea) (w 0x6142c08b6f0b46 0x6f4458854101fe 0x27ac0e388610962 0x6f445881df0396))) (q (q (w 0x46406281cb13d6 0x2774090890d0146 0x37942df40a392d2 0x15ec48d40c5985a) (w 0x1ed43f383a5000e 0x1e0c985130f3e 0x207a090c64113b9 0x77e37782d50d76)) (q (w 0x14fc5a6882701cd 0x81626f812083eb 0x354216ac34b0e31 0xc843484205840a) (w 0xebe67d89dc85e3 0x1c522b5c7031b91 0x12c43e5403f807e 0xd940e08b928af7)))) (q (q (q (w 0x12bc05945a38ade 0x305a2e5c1a50b8f 0xdfc68545e381f6 0x3ec5ce85dc8bcf) (w 0xa7e14f85f28bd3 0x237a332c6ed1a0d 0x2cc45e546838202 0x1aee2678e6e8d73)) (q (w 0x239a2b2c565153d 0x16b444546bf8b0e 0xeec44788608d83 0x57a36ac2c1058a) (w 0x1c443cc447388e6 0x135c12b46db976e 0x7401f46e78c1a 0x22ca00ec4230836))) (q (q (w 0x1d0201fc52d0b9a 0x1b42264423808a 0x36bc321881a889b 0x107a296c2c11b36) (w 0x1ae220fc05f008e 0x15f435745cd81fe 0xd3c09b85b08c87 0x176c2b983c906ba)) (q (w 0x4de69d8be7151a 0xd3e08d804d0765 0xeea1aec4bd085d 0xf044f5425184a2) (w 0x13522b9c1db097b 0x11a42174327864e 0x2e4410c442f88de 0x8261a782088433))))) (q (q (q (q (w 0x2712237c3891375 0x165c0c189ef046e 0x144c38f4237800a 0x11bc11b89cd13ee) (w 0x15cc69f85970306 0xd6c69d88cc846f 0x35c407388af0fce 0x272c4fa851307ae)) (q (w 0x60c11b8a11052e 0x25a2073c5730b2e 0x39c1b982378616 0x84c397823681cf) (w 0x6f405540e781ce 0x1cbc4e685411162 0x2ae29885970306 0x39c0558d71007d))) (q (q (w 0xfe2b985970306 0x60c4e680170ab1 0x34fc6c489bb0b2e 0x4da01fc573007e) (w 0xc9c4b440ab869e 0x46a073c90d13ee 0x14044b44085810a 0x60e486813788ae)) (q (w 0x233c00b80851375 0x82425489cd148a 0x16ca00bc1210306 0x8ea042c5310a82) (w 0x60e2fd851307ae 0x16c469d85d30a15 0x1e40de89a509ce 0x46c0c189bb0232)))) (q (q (q (w 0xeec189820b04be 0x5c05589cd010a 0xfc07385c50242 0x243409b88610ae6) (w 0x1ab42144017986e 0x1adc002830d0236 0x5c08c86b5076a 0xdcc1dd40178242)) (q (w 0x1de03b83ba807f 0x86403cc58106bd 0x5c4d7889f117e 0x2162042c2970cfa) (w 0x22a44f1835f096a 0x5c54080530aee 0x71c0428297000a 0x6140e581bd0366))) (q (q (w 0x144b081210232 0x8ac31686b680a7 0x3e002800e810b 0x2322055c4db0719) (w 0x22a2073c0051a76 0x39c5b781379ae2 0x14c00280170a26 0x145fa89e280a7)) (q (w 0x280a029c05301cf 0x1402981838e5e 0x60e002818280a7 0xd7a029c0530bed) (w 0x12bc0c180171c2a 0x145fa89e31366 0x48209bc005026e 0x261a090c577171a))))))) (q (q (q (q (q (q (w 0x7ac6b888a915d2 0x18a44f783bb0c7e 0x278c0908137040a 0x1435b8bf50bea) (w 0x5e0c18053002e 0x2aa029c6f10029 0x9341dd4017802e 0xdec15b87808157)) (q (w 0xabc31a83a1074e 0x4de17082868243 0x222a0c1c5c71421 0x36c20c6c8cf031a) (w 0x2f3c0258dc50142 0x243405a811f0726 0x65c445404b89b2 0xb8c14341bd9162))) (q (q (w 0x1bb42b242098aa2 0x84e65186de8417 0x26941e4800511fd 0x8de7218df68433) (w 0x37aa11dc6270775 0x2aec0bb424d800a 0x97e0dd8b8282ef 0x29ca14bc1b707a5)) (q (w 0x10f445c42af8356 0xa162b38284856f 0x26a2170c4d10889 0x17ec367407d80fa) (w 0xc360e088188617 0x2962189c1b30e1d 0x2aec1e141dd83ba 0xd3e1778874864f)))) (q (q (q (w 0x29421afc0050895 0x18c440243739576 0xf0e0d587f8876b 0x178a0bfc1ad02fd) (w 0x19ac18043c98a2e 0xbd629f82f48603 0x11e2145c2930515 0x6943ef43d38356)) (q (w 0x10f62fe87ba8853 0x1732010c0f90041 0x14541a140f98696 0x5860b081628687) (w 0xeea222c2bf11f9 0xb641dd444b8c4a 0xb6e16d83ba85b3 0xeea16ec2dd0775))) (q (q (w 0xb341dd41f783ee 0xb9617283ba859b 0xeea173c2e70775 0x18a41dd44578c3e) (w 0x12a630d83ba88f3 0xeea26ac6090775 0x183c1dd44e78c42 0x156630a83ba8a03)) (q (w 0xeea174c2e90775 0xb3c1dd42d185a2 0x22604483ba859f 0xeea047c08f0775) (w 0x1fc1dd40838106 0x1ce03983ba80ff 0xeea03dc07b0775 0x86c1dd4217842e))))) (q (q (q (q (w 0x88611083ba8437 0xeea10fc21f0775 0x7fc1dd41f983f2 0x21e04383ba83ff) (w 0xeea10ec21d0775 0x91c1dd42498492 0x93e12783ba848f 0x8a2125c24b0775)) (q (w 0x8ac10342298456 0x836115820c840f 0x18b2176c22b05d9 0x8ac04843bb8456) (w 0x24e11580928123 0x10b2115c5170575 0x9fc10342bb8682 0x93a216c5e10bba))) (q (q (w 0x87c2f7456585ce 0x15ce0fd8c6e8acf 0x9a22d8c05f11e9 0xc2c56c8d2d0086) (w 0x10e03681eb178a 0xc741db82171815 0x3212134c38f1576 0x31041e545b38386)) (q (w 0x7dc0fd45c7805a 0x1522e6c0ab062e 0x1fc06e4055816e 0x13da04ec09d05b6) (w 0x12a434d40b796b2 0xcc4512836a8ba7 0x117c569436b8e42 0xcc429e814d08b2)))) (q (q (q (w 0x6c3a044598a2a 0x1d740a480e3029a 0xec45885410662 0xdac5a3810f022a) (w 0x176e28a8751021a 0x32464c839d1301 0xcc43bf80970512 0x32600d890d1412)) (q (w 0x9c41ce830901a1 0x48c22c80c904d6 0x1c4439385db02da 0x52400d80e30e0a) (w 0x43c01d8541029a 0xdac4588b47022a 0x1e9c3a887210eba 0x32628a8331021a))) (q (q (w 0x1d2408a803b0e81 0x34607180fb0f9e 0x6e00f801b148d 0x5243ac8a61163d) (w 0x1d2408a801b01a2 0x22d200dc0fb0f9e 0x7e2d585a90afa 0x340439882190859)) (q (w 0x19dc24684951a5e 0x101c2e087db0c0e 0x48e0f586b281a3 0x25e20b6cd4909ed) (w 0x8660028883002e 0x9ae16e82d104c5 0x1f42138c2c10879 0x8fa168c3d70fe6)))))) (q (q (q (q (q (w 0x2df43cd805f052a 0x1db40f582c104e2 0x8fe19d83331022 0xf5c0038a911b6d) (w 0x233c0c987e70bf6 0x1e504890d0556 0x17ec5dc85b11631 0x8fc0038a10852b)) (q (w 0x22c41eb85310a66 0x7ac72b886101fe 0x25a419f8a150bf6 0xccc19d876d1402) (w 0x1a155c5d11412 0x1f0c50884770a6e 0x3fc45883d7047e 0x17ec0f58e5710c2))) (q (q (w 0x28044b4833f142a 0x2824199833b0eda 0x193441a40078ba2 0x2eb43e984af0fee) (w 0xaac003843909e6 0xcfc3da85fb07ae 0x1ecc4f888030676 0x2eb2003c5d101a6)) (q (w 0x1ecc0038437094e 0x1ed42fd83d701a6 0xccc14a841f0ba2 0x3bc2fd83d71412) (w 0x1ed43b685d10202 0x1c2fd81b0800f 0xb44003c10d024a 0x1dec6c585e68203)))) (q (q (q (w 0x27c451a8af70f86 0x35dc02f880f1026 0x194450884af04e2 0x27c10382130c7a) (w 0x6ec6af8163199a 0x434092844510c2 0x22c45278ce31412 0x273429e85310fde)) (q (w 0x15442578e228363 0x8fe1cc89eb1422 0x46a138c6d71505 0xcfc31d4295811e) (w 0x162c35f42ab942a 0x424083828e85a3 0x2c1c3418ce707b2 0x295c57a8ce5139a))) (q (q (w 0x1e9c3a887610e42 0x268c504883d1076 0xccc4778a150702 0x240c45881290676) (w 0x137c1f88504851f 0x21847328bf28613 0xb4c643436b9376 0x37402480d885a7)) (q (w 0x138c16983ca8093 0xc6018820681b3 0x37410b809f0ae5 0x7ea1f8c2e5048e) (w 0x4c41e5441f813e 0x896111822504c6 0x39f2216c21d0639 0x10e626f83b30d3e))))) (q (q (q (q (w 0xf2a21ec0890239 0x19dc246823d07b6 0x101c3ed86070b82 0xc160748304847b) (w 0x3921edcc9d1a11 0xf5c01b40e58262 0x4c6041811a806f 0x2eca22cc2e904a1)) (q (w 0x123626a85c103fe 0x1ada1fac3f517cd 0x136c042447988f2 0x35e408d44db800a) (w 0x98c17b85cc89e7 0x2ac16c82cd041e 0x2ae2ac821f049e 0xc6c12782f704d5))) (q (q (w 0x15ce6cf823c841f 0x4ac09680bd0795 0x46a05ec17d0302 0x24608c81c70122) (w 0x71e10f8501049d 0xf82127c3390605 0x87c53743e18f52 0x17362258b868b63)) (q (w 0x11622edc0731211 0x8742b2445980fe 0x58203dc07b0476 0x8ec6ef40338066) (w 0x359c11381d482c3 0xca4351826b0bba 0x194455d8a831562 0x162c4c643298952)))) (q (q (q (w 0x80c15080c08bbb 0x2a2c1e7840f156a 0x98a060c58b081a 0x32b400a420385b2) (w 0xa1a1e7cc2d0b72 0x103e0fc809f05b6 0x16e632f81f90bbd 0x1de03b80830795)) (q (w 0x20e13c827f04a1 0x10ea13cc7111c49 0x13c400e45df9c76 0x1fc06b401d81de) (w 0x1941bc40d78136 0x2ec00a42bd857a 0xf540c8877a86f3 0x8467481091686))) (q (q (w 0x3ec133878b0b9e 0xf561a08be08323 0x372a207c65f081d 0x1dc08e45cf85ca) (w 0x8ae1eb822a8bc3 0x6ac04f82db01b9 0x8840398d1085b7 0x1d5c1e542218822)) (q (w 0x8a203ac08100ea 0x6ec3f140818542 0x178e1e885248543 0x7f2027c04f0101) (w 0xcfc70b408180be 0x1a43c141fd83ea 0x1cc03f83ca8bcf 0xf2c05085da8c13)))))))) (q (q (q (q (q (q (q (w 0x6ac2edc44f002a 0x185620581808c1f 0x10a30dc4770029 0x310404c461f860a) (w 0x188654783ca8133 0x7ea312c4a916d5 0xfc42e780dd04fa 0x9bc18243f185ca)) (q (w 0x9cc6df87631266 0xe3c216426f8042 0x83c620807684e7 0x36a107c501043e) (w 0xde60d58da106f2 0xf9e377836507cd 0x52313c2e906f1 0xba46d08379098a))) (q (q (w 0xc6417c85e08c53 0x18c617282688c5b 0xedc326c2171931 0xcec1814683863a) (w 0x2aec1c786828d5f 0x542c98bce8d07 0x1ace32e865f0a5e 0x1aca35ccbfd10b5)) (q (w 0xd9441046b39576 0x2aec59e46bf871e 0xedc3538c668d9f 0x2aec1c78e5f19aa) (w 0x54450280148dd3 0x2e45e781790b26 0x6ac589836d072a 0x38320a8cabb0a5e)))) (q (q (q (w 0x131405d811f0b26 0x22d2262cabb0356 0x1bbe2be859d0242 0x129c2cf81210875) (w 0xc410941218af2 0x58c3518ccd087e 0x20421040318dbe 0x2c4c0b140818836)) (q (w 0x180c6b18d59199a 0x58e55d86570b82 0x19440b181d51ac5 0xa820b1c8ed0e6e) (w 0x54429780150ae2 0x7560b188c7098a 0x1d2c109ca570685 0x172a1a1c7a10f4a))) (q (q (w 0x242a20dc57d0cd2 0x1e7c3358a9d0d5e 0x1f042ef82530c8a 0x694192841b087f) (w 0x19a46f6459f932e 0x276448581e10b97 0x98c36f82650c7a 0x1a9c17b82171626)) (q (w 0xdec1bb8319063a 0x167c357cabb06fe 0x12bc2898005132e 0x1e52378c1a501f6) (w 0x177c709864504ca 0x694192841b0b3e 0x1bc44d188cf0d5e 0x144c18a80fb034a))))) (q (q (q (q (w 0x15f4163441b895e 0x74192843e858f 0x1f0412987a115ee 0x14f429982c7116a) (w 0x216221fc4af0a26 0x69c0028883087a 0xc5421f843d830a 0x10f4357443f824a)) (q (w 0x14f42998531087e 0x4942578513062a 0x2c4c6e488da824b 0x1c0c0d4862d072a) (w 0x106c092888b119e 0x14cc2cb83990a62 0x2da2092cabb0a7a 0xccc3f485df15ee))) (q (q (w 0x54c0c985a9058e 0x4942c083810252 0xc5429e8533095e 0x198430d41258a26) (w 0x2c4c13286df1216 0x1a9c17b821704c6 0xdec1bf8319063a 0x2842163cabb06ee)) (q (w 0xf62092c125071a 0x1d443908a4f0322 0x1ff43f887e70f4e 0x69407d85150b52) (w 0x1ccc25185de8323 0xc9459581c90166 0x18f43678a008393 0x177c3d188150d22)))) (q (q (q (w 0x7242be859b10de 0x11e44d18703119e 0xe64298832508de 0xc5429e85330b2e) (w 0x69407d8515024a 0x22fc29782c6872b 0x172a163c315130a 0x94c37087c10c7a)) (q (w 0x16a43f887a70192 0x106e4d181a50a2a 0x33dc0f78e2913ed 0x9943cf8bcf153a) (w 0x1f04485886104a6 0x268c18a84a3096a 0x177c31b41ef9576 0x7bc20d857d10de))) (q (q (w 0x11e44d18703119e 0xe541bd837f058e 0x14cc2cb83990a62 0x145409283150a7a) (w 0x268a163c1a501f6 0xe040e4846f08f2 0x3ec0d282c70b02 0xc5429e85330a2a)) (q (w 0xa5444542c7824a 0xb1c237829588f2 0x11e450842c7824a 0x49609282c71372) (w 0x494163c39f12d1 0x1e9c3908266824b 0x15c0d58628872b 0xc462be8310887b)))))) (q (q (q (q (q (w 0x233c044852f0c51 0x6140d3819310c2 0x4942e68968887f 0x45421e886088df) (w 0x127c00f443d982e 0x1fc4133890b0f02 0x1d3c3a88a9d0f4a 0x233c297843d0e92)) (q (w 0x268c504837b0702 0x1e7a2cfc0fb0a26 0xb2418745cb98fa 0x1ff42d480690fe2) (w 0x1ddc0f0849f0f0a 0x29dc19d8d8f1216 0x282433e859f064a 0x1a607d85131346))) (q (q (w 0x293c3dc826f0841 0x1d243a683ff153a 0x166c467843d0a1e 0x282429e85770b02) (w 0x9be07d85131346 0x2a454e8de9050d 0x10f4339874905ba 0x87c0a288e701f6)) (q (w 0x84a187cabb0a02 0x1b9441e883b0ea2 0x84e1a183a50cde 0x239c32b830f119e) (w 0x2804280821f028a 0xa24589867d04de 0x11bc034837f14ee 0x268c3e0880b0a26)))) (q (q (q (w 0x14f409285cd1412 0x84a137cabb0a66 0x9bc29788cf0b02 0x282433e87c11016) (w 0x1734034837f1346 0xc44299853d024a 0x26ec289806906fe 0x14cc29e81250b9a)) (q (w 0x83e55d820e8427 0x1734237826f9402 0x103c197430f824a 0xc4655d89f70ca2) (w 0x1734109830f1115 0x10fc4454213824a 0xde4430430f834a 0x90c1568379811a))) (q (q (w 0x18d438c879f074e 0x14f429988b51216 0x96c07d89a31412 0x218416d86728487) (w 0x2804252821f011a 0x15f411d87f10b52 0x37c1e544219576 0x1c4c085843f843a)) (q (w 0x32dc4ec803b063e 0x3241ca811507b2 0x195c05384210ea2 0x96c121847711ce) (w 0xe041bf88cf0a5e 0x268c504837706f6 0x84c14a80fb0a2a 0x49429885cd061e))))) (q (q (q (q (w 0x18d4595459f88de 0x199c059462d916a 0xab4164869b094a 0x108432b87a7074a) (w 0x19f4297825b11ce 0x15f423b823b061e 0x1294164864e8843 0x1084467819108fa)) (q (w 0x2cac19d87770f0a 0x282433e862d0afa 0xc9428a84151346 0x84c14a80fb0b3e) (w 0x11bc09285cd061e 0xab415983788593 0x195c05342b384b6 0xf4421880e11512))) (q (q (w 0xec08580df09f2 0x293c3a5811500ae 0x2bec214879f0f42 0x594297825b0566) (w 0x3ec28a823b061e 0x199c24443799576 0x7b4500864f043e 0xde446785810322)) (q (w 0x14cc29888b50e8a 0x268c504867d0a7a 0x3ec1878325082a 0x14bc1594191852a) (w 0xc44147c28f119e 0x1b9439984a510c2 0x6442be866d0166 0x167c16482891626)))) (q (q (q (w 0xc3c10982950a2a 0x49429885cd08de 0x9bc44541259576 0x14f429980690427) (w 0x25a2034c969061e 0x1a8c2dc42138426 0x27dc32886df065e 0x2dfa137cabb1626)) (q (w 0x19643a480a905f6 0x19cc21e88e705ba 0x3ec10f81450a5e 0x106459940a99576) (w 0xa4450780b3107a 0x233c2c0834315d6 0x282410980fb0152 0xdfc289830f1346))) (q (q (w 0xa245008b1312d2 0x2aec09285f500d2 0x234313886080d3 0x10fc18f40a984b6) (w 0x3241ec8cb70e82 0x1fc402c80610ea2 0x2a425285a90ffa 0x15f44738657014e)) (q (w 0x14bc12d824308ee 0xddc1bd8381119e 0x1454298830f1346 0x26ec4b4829501f6) (w 0x18d43ff40c980d2 0x282406486011656 0x3ec092830f0cfa 0x32603489bb052a))))))) (q (q (q (q (q (q (w 0x19b4372828f0e65 0xdfc0c8826f0afa 0x25a414a80c90512 0x14c418780691376) (w 0x386a034c1250bea 0x14bc4b488e71ba2 0x60c2c080c9919e 0x165c1cc87030a26)) (q (w 0x5141c080c8828b 0x17b420686670b86 0x1c0c6e4821b0bde 0x17d42cb83990a62) (w 0x26ec5008e030b82 0x32655d8069024a 0x11aa0a2cabb0ad5 0xaa4430888b0112))) (q (q (w 0x69c0d2840d053a 0x3242f785ed030a 0x28042e081450436 0xe6429889bb1c06) (w 0x1a409285f50b2e 0x2c4c559868c8113 0x1e8c144866b102a 0x166c437862d0bbe)) (q (w 0x14c40e483250afa 0x32655d853d0a66 0x87c2b386ab063d 0x3241bb8a01080e) (w 0x25a414a851501f6 0x17d42cb83990e06 0x28444d18a09024a 0x222a034c08900d2)))) (q (q (q (w 0x69c0d288610052 0x49446e808900d2 0x18d447b82528053 0x14f429988b50f82) (w 0xba4262860e80d3 0x12c451c408989c6 0x23844dd88611cca 0x5bc0838710824b)) (q (w 0x17da0a2ce250082 0x12aa014cce50052 0xa429888b10a82 0x142a088a882df) (w 0x2a340b780290bee 0xbc69340298a62 0x60e69089cc82df 0x6460148b731429))) (q (q (w 0x23aa109c30911cd 0xa40c883990b2e 0x90e22586b68053 0xc62014c0290322) (w 0x2aec1c9826305ee 0x2c3c15b88e68323 0x2f145ae89f684df 0x1d0401c8c8f0796)) (q (w 0x2edc5da811501d2 0x1b44d18b050e96 0xa3e54685f68513 0x345214ac5310a7e) (w 0x30243f8429d8b26 0xace6728a148553 0x54a15bc8b1052a 0x1b6a164c2c1095e))))) (q (q (q (q (w 0x82216ec7a70ea2 0x826589832f041a 0x1cdc3d28cbf1421 0x4540f189f70e9e) (w 0x238403688291cce 0x3cc19e81a51376 0xa415b8a011a7a 0x17a2106c295142a)) (q (w 0xade2e086030ca2 0x17f465f8331047d 0x20543d282b71422 0x1d343a789f7149e) (w 0x26ec25d81950e92 0xade07d81a50b2e 0xdfc4b481ef119d 0x72420d837b0702))) (q (q (w 0x165c1cc85310e06 0xa5450a89a31412 0x14f42998b07034a 0x27342a088b101f6) (w 0x2c1c15b8a11041a 0xa5450a820d139a 0x7be0148a010a62 0x1c0c06486e30a59)) (q (w 0x268c50485970732 0x28442a088b10a7a 0x3ec0d281ef0b36 0x285410689cd160e) (w 0x15aa064c029052a 0x33843ed8a550546 0x165c1cc8a110192 0x280415b85411162)))) (q (q (q (w 0x285410689cd160e 0x2aec2988029052a 0x298c44b87068193 0x7be07d81a503d6) (w 0x2c6c328855d11cd 0x218426b81ef13ee 0xe043ec833106ae 0x3ec2cb81650252)) (q (w 0x1442151c60d080e 0x101c09483310d26 0x82217dc2b70c1a 0x195c05080a710a2) (w 0x21840d58d4f11ce 0xe642e281eb1afe 0x82655d852f04b6 0x27dc1f28b1b0029))) (q (q (w 0x826203852f0412 0x82446782a305f5 0x82615b80fb0b2e 0x29c0af812b0795) (w 0x239c32b80a1055e 0x29e26b852f0356 0x19441f2855d0029 0x135c0f789f71636)) (q (w 0xe04198835710c2 0x183420380fb0252 0x1ff41bf89fc83df 0x19c1ab81730676) (w 0x3ec0d282bf0056 0x13fc00a42a383d6 0x96c6a780a70356 0x1f0a157cabb0a5e)))))) (q (q (q (q (q (w 0x1ff42ff84a50f62 0xabc43080670546 0x268c50481ef119e 0x19f420a80fb034a) (w 0x7be5008209056e 0x1d2c15789a710c1 0x1bbc2c087a1119e 0x268c50480c903de)) (q (w 0x22c407d853d0a66 0x2c1c50082b70a82 0xa5450a820d139a 0x402064c5310052) (w 0x1f9a0f7c9bb0a26 0xcec19982ff0362 0x13ac53585a90662 0x26ec25785fd0a26))) (q (q (w 0x60c27881ef13ee 0x285401480c91116 0x97c1e541b1852a 0x2840ad812b17a6) (w 0x19d414f42098376 0x239c0098139081a 0x98405c820919ee 0x2aec2e0852f0e76)) (q (w 0x1ef402f8c088027 0x15fc45a801d01a6 0x4c46781930362 0x111443081ef13ee) (w 0x268c504853109e2 0x3244458295142a 0x144c16085411162 0x12bc01485fd0306)))) (q (q (q (w 0x8fa00eca111376 0x16a419887eb102a 0x12bc2fe859714d6 0x120c178405f9422) (w 0x1e7c3d18a9d102a 0xdf431a40d38582 0x22d40698cbf074a 0x14c40c9805f0afe)) (q (w 0x14f429989a31412 0x284425785fd0582 0x4e650a85130ba2 0x2824377857d01a5) (w 0x284429e85331346 0x69c009886081a7 0x4e446780d300be 0x12bc00e85d113ee))) (q (q (w 0x14c44dd85130bfa 0x222c14a8a150052 0x60c2a088b10192 0x20445e040139422) (w 0x20d40dd87f310c2 0x17e42e2863d11ae 0x2d9c19885511422 0x284416085970732)) (q (w 0x8f44fb401d8326 0x233c0d4865a80bf 0xa4278801d01a7 0x17c0c185411162) (w 0x4c064888b1b3e 0x762988295142a 0x282472081930079 0x28445008d9f00be))))) (q (q (q (q (w 0x54584842e8273 0x12143818a5f084e 0x7409c88cf0a5e 0x14c40098d9f080e) (w 0x285401485970732 0x22c4064888b052a 0x2aec50081830a82 0x7608089ba8027)) (q (w 0x218433382bf0c9d 0xcc4150846504ae 0xd409483f7040e 0x1cdc30186511ac6) (w 0x285400e89f70b82 0x1b24467401d89d6 0x297a00ec01d0203 0x183409483310d26))) (q (q (w 0x746cf80d30273 0x2854014853109da 0x22c4064888b052a 0x25a200ec1830a82) (w 0x218450781bb03aa 0x95c377857b0cce 0x1e7c3f3883708ca 0xd45bf83f7040e)) (q (w 0x180c3288d6303c6 0x17444fb85c10e6e 0x282401489bb0a26 0x222c14a8a151346) (w 0x150445884eb0192 0x4fa00ec01d0306 0x14bc12d8a5f1612 0x746cf8139119e)))) (q (q (q (w 0xa5450a85310026 0x150445880c91116 0x4e55d8a010306 0x3c42c81bb00e1) (w 0x3ec2788883088a 0x22a44d9851318f6 0x7655d80050a82 0xa2c023876b1169)) (q (w 0x35ec5f58b8f0902 0x144c25782c1034a 0x11e36488c8806b 0x7401a88830592) (w 0x17dc2a085131152 0x14c44d98c7b151a 0x27fc4cb89fb0052 0x22a200ec013000a))) (q (q (w 0x36944f78ce51cea 0xd600289ff0582 0x193c19d83331bfd 0x220c023812902a6) (w 0x265c4fd84ed01f6 0x14f429989ff0582 0x1c600285411152 0xcec19989550f29)) (q (w 0x265c4fd81290c9e 0x295c00f40c993fe 0xc1438a8127196a 0x18c50b8a9d00b6) (w 0xb040f585f9007a 0x186a00fc515034a 0xdfc42c80691c52 0x22a429e81c9166e))))))))) (q (q (q (q (q (q (q (q (w 0x27bc28a81a50a82 0x27ec4cb8533003e 0x3843548b1080c7 0x18c2bb850f0a16) (w 0x27ec00f89ef0c3a 0x22a42978533132e 0x7e55d80050a82 0x232400f86c91105)) (q (w 0x14f445480710192 0xd42fb85330a82 0x14c44ff82c1003a 0x1414a8a030052) (w 0xa5450182f30026 0x52009c013000a 0x2aec2978e29079a 0x7e009824c803b))) (q (q (w 0xcfc1cb806b1101 0x18e298828e8053 0x1cea034c36d081d 0x275a038cabb04ba) (w 0x34e1e480c99752 0xf02064c0c9134d 0x369c01441278026 0x219c01588428053)) (q (w 0xac1c08bd68057 0x61419f802903d6 0x9642da81e70b7e 0x1bcc6798015099a) (w 0xa62988b490922 0xd045f28c0315d9 0x16dc0028cf30a1e 0x133c00a402b8b1a)))) (q (q (q (w 0x145c06441398986 0x21c41fe89571096 0xac6068cf30272 0x4e62c685b7067e) (w 0x27ba0a9ccdf13fd 0x6bc0a980050272 0x3ec0354139800a 0x69e44188c902a7)) (q (w 0xa409c833f000a 0x4c00f87c90a62 0x49c6d6812700c6 0x6bc01589608053) (w 0xe0453b402b800a 0x1401581a68273 0x23c08e402b867e 0x47400785e0823b))) (q (q (w 0x49c014802b037e 0x14c4031801f0f92 0x2c5c3e4401f8026 0x152c45440298782) (w 0x4c298828f0052 0x273200fc01f000a 0x7c0c1402987da 0xafc2e5839c8057)) (q (w 0x2a8412c833110c2 0x233c0c688e70702 0x222c0ab84dd0bba 0x31f43a440638dda) (w 0x8ac3a483c8823b 0x18940b089f71376 0x9641ac886104d6 0x239c5508657099a))))) (q (q (q (q (w 0x2aec37684dd0bba 0x36840c68b78824f 0x70c174858d05a2 0x3ec1e488611a1a) (w 0x18c09341579116 0xc7c4b440639116 0x2fac1bb871d0422 0x373c0d0835707fe)) (q (w 0x26ec36088610bfa 0x14bc2db83411b82 0xb04445858d035e 0x3014411805e82c3) (w 0x1d2c25d8a01080e 0x2bac3cf87a1153a 0x17e0b088cf031a 0x2844160888b01f6))) (q (q (w 0x4c4f5802b00c6 0xc20b0c01f0a62 0x6bc709836d0cbe 0xe945d484ba8063) (w 0x28040188968834f 0x26ec0ca89f709d6 0xe040d340319116 0xc601888cf031a)) (q (w 0x1d3c39a87a50159 0xb141e480ad8e9a 0x26ec4308e650342 0x16dc24e83411b82) (w 0x6c62c681af0a5e 0x170465b899f1535 0x72610f865d09aa 0x7c43d387610289)))) (q (q (q (w 0xf5c6038a630fae 0x153c28f81c913ee 0x11441988e390f8a 0x14c42bb82d11656) (w 0x268c504801313d6 0xe0450886c301f6 0x51600f89691376 0x381c0ff8c590495)) (q (w 0x170464a8a9b0796 0x520e4c21f09aa 0x79e14281d599e6 0x7be1e48b8919b5) (w 0x21840e18ca103cd 0x27dc70183d703de 0x28040a287570392 0x4f44dd86c112d2))) (q (q (w 0x6c4467818d02c2 0x222c01580631422 0x7c298801313d6 0x21840e18434828b) (w 0xd0415682c5011a 0x15dc2c382d10e66 0x1154230868c83cf 0x14742c188150f7e)) (q (w 0xb1457587330f46 0x14c40f384c910c2 0x4f44d18a0913d6 0x2c4c317413d8702) (w 0xaec69182d10436 0x20cc2ac83530be2 0x4f43338a01080e 0x6c4467818d028a)))))) (q (q (q (q (q (w 0x18c50886c31116 0x14c400989eb0056 0x4f655d8161003e 0x35e06b817b0795) (w 0x35a0a2c01f1401 0x98a06bc1af0b1a 0x4ac096860905b6 0x2c4c00a80a102be)) (q (w 0x370406b80b90176 0x2aec29781af0442 0xf2425980ac81af 0x218473281a1058a) (w 0x28442c681af01ae 0x104c59440ad9376 0x2c0c02584c50452 0x12e0d7858d18fe))) (q (q (w 0x24a06bc4d317c1 0x2d42d98603066e 0xb8c04f804b0caa 0x25a426c8bcf023e) (w 0x65406989f710c2 0x16340d780d71376 0x222c00989eb0a62 0x4f450a833f0056)) (q (w 0x3ec31d8abb003e 0x2854015833f1116 0x3782025c01f027a 0x21846e0811f813e) (w 0x31fc4dd819101a6 0x16340d785bb039a 0x198a069ca15067e 0x6341c081a71252)))) (q (q (q (w 0x25a406988cf1402 0x1bf41608cdf13ee 0xe64298804b1422 0xac07d801313d6) (w 0x7c09e8a151116 0x218408e83c88097 0xbd2069c9bb067e 0x20dc20e86e508f6)) (q (w 0x47619f8c7d0f6a 0x4741e883d71c09 0xddc141869b0cce 0xbe4095831f02be) (w 0x171c02b83cb07fe 0xb6c04e809f100e 0x268c5048bcf043e 0x136406389bb0b1a))) (q (q (w 0x514110850105d2 0x6bc06b86c101a6 0x19f4298801313d6 0x222c015813d142a) (w 0x25a455d804b003e 0x222c07d863b003e 0x4f450a802b067e 0x47c5e7404b803e)) (q (w 0x18e443089691b82 0x7342dd89bb0d82 0x27ac298858d035e 0x222c01580fb0026) (w 0x1bf45088a15067e 0xe6400f813d0096 0x63409c404b9576 0x285419f804b119e))))) (q (q (q (q (w 0x7c445802b027a 0x43c15e81148057 0x1e7c3a483a1074e 0x27ac6d6802a8097) (w 0xdba015c01f0026 0x1ac46740c797f6 0x3cc19e858d00d7 0x2732069c8b11116)) (q (w 0x4c4f5854b183a 0x47600f802b1162 0x131c26e85dd0029 0x474155411f8dda) (w 0x222c079811f142a 0x27ac01580d31162 0x476298801f0026 0x37044dd85ad1bb5))) (q (q (w 0x26ea09cc5b707aa 0x1e843a583c919ea 0x4e40dc88611496 0x30744e6850f19e6) (w 0x22c444580f3067a 0xcf4035813981a6 0xac458888b01e6 0x2844298801313d6)) (q (w 0x233a035c01f023a 0xc644b4411d9caa 0x82c06386571012 0x47c376858d05a2) (w 0xcf4595413d8732 0x16344678381030e 0xa607f8028828b 0x5140b0cb8d1399)))) (q (q (q (w 0x4720bdc8b10052 0x370208ec33d0892 0x66c2db886119e6 0xa40a2811d030a) (w 0x1ac01588b10a62 0xa6009801f13d6 0x10437284870a75 0x1e743af8a3502e2)) (q (w 0x264c07680fd0282 0x233c0c383811656 0x4c4f585770b1a 0x1ac086833d1412) (w 0x22c40148a150a9a 0x27345c6801f0056 0x22c40148a150a96 0xe8a009c01f0056))) (q (q (w 0x14c4fb8c550daa 0x163446781870702 0x137c19e858b0b0e 0x289c021401f9422) (w 0x3dc07487750e42 0x1ff420487f10fce 0x280a014c4b1101a 0x17dc4f180050a7e)) (q (w 0x10639783b08057 0x6b430240438026 0x18ca029cabb071e 0x3484015406b8692) (w 0x356a015c0050086 0x87c6204043859a 0x3f650080ed8392 0x2f208ecb5d0795))))))) (q (q (q (q (q (q (w 0x25a20a0ca4319ee 0x5bc04140fd81fa 0x18ac64c8191196e 0xc74310821f042e) (w 0x2aec1c78cd504e6 0x239c10f80f08107 0x1a243958a010cce 0x10c35e863d04c6)) (q (w 0x101436e86e11c7e 0x2abc3f588151422 0x87c50040439576 0x5be01580fc81e3) (w 0x1af409684730dbd 0x50604f814082e3 0x9a40b88c7f0405 0x15dc2c088cf035a))) (q (q (w 0x21da0d0cabb06ca 0x28020d3c0fb095e 0x2c1c3fe80570156 0x6e655d89cd01f6) (w 0x218404681c107e1 0x26ec0dc849d096a 0x284458389cd034e 0x2182046cabb13ee)) (q (w 0x63c0d188cf0c62 0x25a40d0808d030a 0x150445883650a62 0x4c4c089eb139a) (w 0x31040438890811b 0x2ae55d821f0156 0x69e4dd81a19402 0x3484445816f0119)))) (q (q (q (w 0x98439d408d8056 0x5be55d836519ae 0x233c0d686e91401 0x22c41b285310b02) (w 0x25a44c089cd0a82 0xac00989eb1a42 0x1a4433483208373 0x794116822f1b5e)) (q (w 0x1fac3908815170a 0x3ec2d487fd0fe2 0x33dc72788e68393 0x7be0e0852f071e) (w 0x282c1128075174d 0x32bc24a84990da6 0x19d42f48cb305be 0x295430380d10cee))) (q (q (w 0x293c50087db0b82 0x7bc46788010e92 0x72424e84a30f86 0x28246c189bb1c52) (w 0x7041b286c31346 0x284407d8b3710c2 0x1ae203acabb0b8a 0x38a455586a50d7e)) (q (w 0x1acc0f78cb70dbe 0xd9403a818f119e 0x3ec59b88610382 0x222c5838a11139a) (w 0xd542d4407593d6 0x57c0958d6481a3 0x7bc0b880a11996 0x57e43081c106ca))))) (q (q (q (q (w 0x57c4678e431001 0x34424e84a30f86 0x282400989810a62 0x22c429e85331346) (w 0x26ec5088b370a82 0x34607d89f70ba2 0x233c0f784cb02bd 0x17444dd80d1031e)) (q (w 0x2cdc430807513ee 0x284404689690372 0x2c1c00989810a62 0x222c07d853d0a66) (w 0x34844e685411162 0x25a203ac02b13d6 0x12dc1b282e71bce 0x8dc430408d9576))) (q (q (w 0x25a40fd83e701a3 0x12dc13889f7011a 0x2c1c29880750dae 0x22c41b2888b01f6) (w 0x27ac69089cd0a82 0x2aec009802b1302 0x2eec1c8817c80eb 0x14c4b4408d8256)) (q (w 0x4c4c08581119e 0x4720afc5471162 0x5c626a85c1192a 0x2ac4dd8e030249) (w 0x280410f8c4102e2 0x14c18688cf031e 0x2604298815f12d2 0x22c429f89cd0026)))) (q (q (q (w 0x14e50a8abb0a8e 0x23655d81ad0119 0x285429f84e91399 0x49601589eb00ea) (w 0x2b8c0afc29d1a4d 0x137c298811d1402 0x27342a388b109c6 0x2d41c5411d8a7e)) (q (w 0xcc443083bd0786 0x18fc0f5878d132a 0xe3c08e89f719c2 0x4c4c08531035a) (w 0x2aec50885471162 0x17f42578a38823b 0x63c1d789bb00da 0x4944b4811d119e))) (q (q (w 0x285429f89cd0a62 0x1d437d80531422 0x14e01589eb1116 0x222c0298cfb11c1) (w 0x1d450a853f139a 0x25a2029c02b13d6 0x160446781ad04d2 0x151c45880131302)) (q (w 0x234544850e823b 0x9a2092cabb1a12 0x1342b24171835a 0xeac2e9417d843a) (w 0x4cc10f83ef0cf2 0x349c19582170bae 0xf2c17c8c410e1a 0x12a417384df02fa)))))) (q (q (q (q (q (w 0x7e40fd41b996ba 0x2aec10e842d0492 0x125424585d28393 0x349c19588e70bae) (w 0xf2c17c870d0266 0x6e428887d90392 0x137c1d784a916ba 0x262a0dcc2e702e2)) (q (w 0x7264dd88611cca 0x87c0e3802d0491 0x7c61738a010a02 0x9f40e481c101a9) (w 0x5f412381fb0bea 0x10b41ff8051009a 0x7c41e58511043a 0x5c4467818f09be))) (q (q (w 0x13655d82e712d2 0x1346848a890a11 0x3222026cabb09be 0x3564b484df03e2) (w 0x354684807b0795 0x25a40b8804d0fb2 0x3102026c2e713d6 0x25a40dc804d01e2)) (q (w 0x4cc473404d939a 0x141c1e583e30d3e 0x23846848969154e 0x14c4173811d009a) (w 0x151c45880131302 0x285429f89cd09be 0x2b8c30a404d93d6 0xf2c4b48511071e)))) (q (q (q (w 0x6b426f83af16ba 0x6430f40d5811a 0x1ef41e587750e42 0x6046958aa300a2) (w 0x14441c7882b07fe 0x1b42fd89690512 0x233c26f89a31412 0x4944dd405183d6)) (q (w 0x23406a89f700a2 0x16742c088cf035a 0x14c42bb85990b36 0x14fc4e680131302) (w 0x2b8a028c5471162 0x35626f826f0b22 0xb4a078cc830a21 0x2aec0d684d10142))) (q (q (w 0x35606a8a00823b 0x3541e5815f0119 0x124c10940d596ba 0x14444a48181025e) (w 0x6b426f8969071e 0x57e68489ba824b 0x4941e58ae31401 0x27342a388b109be)) (q (w 0x14c400989810a7e 0x16442c9800c824b 0x19c0d1802882fb 0xa455389ba8053) (w 0x5f41e5811d10c2 0x268c504812519ee 0x14406a89f709be 0x151c4588053009a))))) (q (q (q (q (w 0x1d450a853f139a 0x27ac00989811116 0x1412033c02b0a62 0x2340ad8cf708e2) (w 0x14c40d680670256 0x151c45880131302 0x285429f89cd09be 0x19e01589eb00ea)) (q (w 0x28544f5853f02c1 0x3252046c02b00ea 0x25a450086030b82 0x1254245869a81ab) (w 0x14a421585d50bae 0x3940998d270656 0x3541e582f90e1a 0x2aec4b484df16ba))) (q (q (w 0xd44716815a81ab 0x2c0e08b930136 0x2184014815e8017 0x2e4d18a090016) (w 0x10ec3b98a571521 0x3dc0748e6d1962 0x268c50480390e0e 0x17ec03681eb031e)) (q (w 0x165424b8e5281cb 0x3941e580930266 0xa443081c105d6 0x25a44d18a09082a) (w 0xa64f5888b119e 0x2a24072c13301c1 0x2c01489bb0a1a 0x2343ec80d513ee)))) (q (q (q (w 0x2604298806712d2 0x22c429a85430026 0x14fc4e684df0a8e 0x2854029804d00a2) (w 0xac4f5888b00ea 0xf8c072400b9576 0x2a9c283850d0796 0x2c4708d0912d2)) (q (w 0x151c458888b0a62 0x285429f89cd09be 0x2aec01589eb00ea 0x22c42a581608017) (w 0x4c4c0818b142a 0x162c21540298016 0x1c846cb402b8b0e 0x27dc61a804d9062))) (q (q (w 0x27341a585310056 0x26040c58a150a96 0x22c444580290026 0x262014ca110016) (w 0x344b48a01043e 0x137c5c6858b0b0e 0x10b420f8048801b 0x2eb2028cabb05ca)) (q (w 0x26c03f80dd093a 0x310402883ca80a7 0x28045d6821f093a 0x21843d682e500a6) (w 0x1ed41528cdb1a52 0x23a470183d703b2 0x27344b489f70c7e 0x260450489a31422)))))))) (q (q (q (q (q (q (w 0x3f44b481a70026 0x222c014800d038a 0x4c4c0818b142a 0x2fc70540518016) (w 0x31cc49c405386c2 0x242a033c5850902 0x1d240f28a9d049e 0x1b407d8ae70222)) (q (w 0x1dc43dc823880eb 0x23633585ae80ff 0xe1c3ba829317dd 0x23434785751036) (w 0x20b43c78bdf049e 0xb0c259806700fe 0x268c5048861145e 0x1b42a4853901f6))) (q (q (w 0xd8470540678bfa 0x240338bcf1ac2 0x62c50a85970a62 0x26040e2838f0302) (w 0x2aec46789690026 0x2f402983ca80cf 0x25240c0812b00ce 0x284429888cf071e)) (q (w 0x260401481c500a2 0x23a44b4800b0026 0x14e55d89cd1116 0x1a04513898f0119) (w 0x2b9c03a87490572 0x19ac3348d291686 0x19e2fe85490a72 0xbe55d802f0c21)))) (q (q (q (w 0x1da403acb9b0fb9 0x19c694800103d2 0x17f403680fb0cd2 0x19e36283028003) (w 0x2a74046c8150d12 0x17f407d87490e9a 0x20e4390808c8133 0x5ac0b486e5107a)) (q (w 0x3ec04c8ae70976 0x93a046c5fd082a 0x1a1c485815d157a 0x1a2a04cc2b10572) (w 0x1d3454e881500ce 0x19e2fe80fb0e92 0x4245a181e900e9 0x1da404c806715ce))) (q (q (w 0x404684a11a52 0x17f447480530003 0x1444d18a0900da 0x14e444580fb1422) (w 0x62c50a89cd0a92 0x14e00580131302 0x3494303867706a5 0x17045c680531376)) (q (w 0xa40e285311402 0x14e00580131302 0x1b42fe88e90001 0x14e407d89a31412) (w 0x1f6c5004001939a 0x44dd80678cee 0xb4401588cf08a2 0x14c4029858b0b1a))))) (q (q (q (q (w 0x285450880511116 0x2c00989810316 0x1d60ca816080a7 0x13242db838310c1) (w 0x71429880751376 0x26040c58a150c7e 0x1d60f58a110026 0x28442988a8d0001)) (q (w 0x4c4c0818b142a 0x273407d81228003 0x114400089bb05de 0x1d42c682d1119e) (w 0x14c4fb8ce10c7e 0x62c50a888b0052 0x284400580131302 0x152c255400180a2))) (q (q (w 0x62c50a85311162 0xa600989810016 0x25a4028cabb07bd 0x4c4c0800b0052) (w 0x2c5fa80018002 0x4002801312f2 0x2e05188ce8003 0x42a08d711161)) (q (w 0x60c4f580131302 0x142c29588e68053 0x76c00040538d3e 0x86401480131302) (w 0x60098001021a 0xc1c19885bd0085 0xb94304824703c6 0x238462080f303a2)))) (q (q (q (w 0x1fc43908e03095e 0x52c4e68083119e 0x87c4fb87e7149e 0x3b405589bb165a) (w 0x222c45881990002 0x4e4f589691422 0xc743558d4706bd 0xdac1ff85110636)) (q (w 0xa64dd8e031422 0x19fc13f8cb70635 0x91c0f183070662 0x4c01482e50c12) (w 0x2bdc0a589cd09be 0x1f9c3f48721149e 0x26ec4708b2d0fe2 0x407689f70156))) (q (q (w 0x3cc4f581991422 0x87c620888b1162 0x371a009cabb12d2 0x3b441780ab14ae) (w 0x28440cc8001130e 0x25a40098a150087 0x4e44588b113d6 0x280203ac08704a1)) (q (w 0x37f42f940138026 0x7ec18b86ab05ee 0x1541e540839576 0x1824123808303ee) (w 0x1fa457b802905ca 0x2ac4dd88e1165a 0x25a410f80ed1882 0x426f8335081a)))))) (q (q (q (q (w 0x311a014c1991422 0x27dc05589bb095e 0x2734583896901da 0x28440008a010052) (w 0x22c407989eb0332 0x25a2009c0131116 0x4c50a8a010086 0x4e4f5888b1162)) (q (w 0x5c416c82cd0321 0x3ec000858e8053 0x25a401488cf031e 0x222c67289cd160e) (w 0x28b2021c01313d6 0x3b42c089f70c7e 0x1560c780011422 0x154470823d0155))) (q (q (w 0x233c500821f1882 0x10c50a89690052 0x4e4f5888b0026 0xe3c18e864d0771) (w 0x346c0a640439576 0x1d7425384b10ef2 0x20c458585790afa 0x26ec1a58987082e)) (q (w 0x1564d18a090002 0x99402a823b00e9 0xf2c131801903ee 0xc7417c82f7042e) (w 0xb9c139838f19aa 0x10c4b440199576 0x4c1cc86d705ce 0x74403985c68087)))) (q (w 0x87c0e38b1d0492 0x25a455d850105ce 0x10e0098a010086 0x25a410f8c1f0491) (w 0xd2c4c388310e42 0x28042808043142a 0x27ac44588b101e6 0x21c01305ce))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429167669),(2,2040039),(3,566271067727769698161454721922625295523881),(5,74960521970972320187621429),(6,9150598488687891423272),(7,136903627702419),(8,119860593524871),(9,614090803299835219155284828200),(10,14631420108),(11,16711688345),(12,185597648167733862905657096751919708831838789660024852),(13,1081711380662994249595642880470312823399063575),(14,76473007667795485749649553),(15,337599989389538850298623656156044261236765),(16,12544182333620625678341),(17,1207024627612819469),(18,10773348923201055662093),(20,869295344068042792),(21,8449622218285445210325),(23,4685803653319209955498289431388293),(24,189339731877807785959134814166393764538033588570103828),(25,341682879392931493082508784550314452951173),(26,344407132413681594012787725322570766393385),(27,37782658488106155097006109),(30,1030000268751005144916731174944),(31,16711983144),(32,16980582464),(33,614085967264416267779046809640),(35,126454374539294),(36,7674638256168252833927),(37,4638708826538273854579366919042293930108592148),(38,1715940181061902361),(39,126455045546025),(40,1085491218207924381),(41,1117010919182401691),(47,12706374327609056843122086447082457481415769667653691624333332),(49,344406966280476911413578999939820088205365),(51,9150666050379017994441),(52,9335083920729994043432),(53,11363757328498583478292),(56,9335043388333482025105),(59,84122438541352),(60,37782510891624570758094877),(61,8892235973168259457064),(62,7231862353554964619397),(63,578519572984266187911566877975555760005128),(64,3657466509564386253091740805359641346506563602),(66,9187559539077065277481),(67,110510113595432),(68,40047415470692786307509481039243386920),(69,37782510954694208404037649),(71,110511187370024),(72,7379566908333536346153),(73,7379382251952721133609),(74,436895895179730969),(78,7674624745369370665000),(81,74960521948416937849954335),(83,344406966280464530501697028403637637062801),(84,614091105309866124841918464016),(85,614088083364251988436615340072),(86,1551071084913281855712251442531542907738888807661592444953),(88,1117010918779699359),(89,33249039131139350811099168),(91,1002834193910422539211580317702),(96,633898146676437116465285030041),(97,69823399128548118870745222),(98,633901773822875877823273894048),(99,7084410015747748888629),(100,26598766378489943393730577),(102,487779810944347081733176893448),(104,5030394138965884464623682599460884),(105,614086269791118155807495561269),(107,72846082657524706085961887),(108,2453371926978828033736139050865492362819371140),(112,8043748802220925706402),(114,532375879526001298867806773395),(115,16711688288),(117,309515538592887611175352148021),(118,8855477612803018645544),(120,67103316034424000394551431),(122,153824247064411083608796539857914082598937),(124,4612100396326914007069),(126,1117024664352907304),(128,136349979189278),(129,240188175608624209742031691796),(130,84628054382809525573066757),(142,596753597419666449476697071751),(143,9335137992517187502295),(144,435579043897374348013737594402126755700777),(147,2821381867769666858300039167205253991622836249),(148,436884902009806879),(152,10268745768),(154,118210050646163),(155,72846488364282292471103628),(156,41210631956251816601002274825959907381),(157,34155880939179279103795225),(158,5132063720829440823399707606261813),(159,8892371093253386739848),(160,337595835126047128337256192313140203069572),(161,240188176162224716726678061085),(162,614086269791118105773072424980),(165,102762421323924269040902169),(168,626470505591985433147398660241),(169,3136239259495308714009),(171,209543987488019011464481895888490217178371384211316776),(177,5132046386646723816954834214715549),(182,30528771542542449228718100),(183,76472675527316919861616785),(185,3726535069304258691113),(186,4462645154197428393775879282729105),(187,9335137994714801250492),(189,626472621581221718964516167733),(191,549703714644382320567417708686),(197,139104865755329),(198,1116979579207557153),(202,3726625148993387438105),(208,74961813436734260642226216),(216,2821381865111109442285863808843224362856652825),(222,1116978479695929377),(230,77380403053824954267336861),(233,1085469776657268881),(234,123709488218316),(235,4612122914324513988633),(237,15101075609),(238,106115154428076),(239,9335137974920974434463),(240,14942340134597927993410),(243,2765598695804617712436211469892192942686535712),(246,152464114477142015958780081212701322723377),(247,5132063712970648111038740246536337),(249,10773348923201055662084),(250,126035128817741066922369077),(251,95118829854760),(253,869299743725289634),(254,309514329519480522161764343856),(256,4612194975767178092576),(258,15369674953),(259,774709854475821097),(263,1085494516071473192),(266,402943173855406043667550127828037798273060),(267,100617059360808),(268,16710631448),(270,100616522227752),(271,127005875298344),(275,9335137996365679403184),(276,1035923583015108649),(282,106390084249006641368006681),(285,132506789158952),(286,8855477612803018793106),(288,8560302678328783478946),(289,16712081448),(290,64987142326133364151984153),(294,16980582496),(295,1387177408666705940),(297,122113314206249757130006560),(298,8560302679977648242821),(299,8892402627796626940069),(301,1117025213370474697),(305,102266259734690),(307,96725429056282854917668884),(310,9445746396616157536401),(312,9335137994716076277824),(313,869295344067862568),(314,309514329519480530407497400349),(315,1031448572636569773),(316,435580207154340540889419202633322809311236),(324,315052256658704064887450242586559794797793859684515865),(331,8892235973166648926343),(332,9335169517714511945929),(340,7159948101264211158555420273057800),(345,1117010919383343228),(355,182),(356,34155733468820477583892511),(357,277330607695589446404865884176),(358,106114751782952),(359,97318524297256),(362,1878069767647240212),(363,127008694264015),(364,106114751766568),(366,589386673563025041707413571293731941924870),(368,8892253987565024190600),(371,132504104607784),(372,132503030603816),(374,8855301943827497320489),(375,123709488275657),(377,16980582641),(382,623988277804234894565610455093),(384,37783101327077308130410554),(389,89464237222577361268318233),(393,72846303896841556046635161),(394,107),(403,127008492937348),(404,5192923329040936284947638702899240),(406,16711843924),(407,76473265944715673285705885),(410,139103053717710),(418,279803768724218845756121055249),(422,33249039131141550371225632),(423,626470506219336878835113705648),(429,12986944727638819987485),(430,72845824317529935047622789),(435,127008492937417),(436,532378599941145819115001364614),(440,240188176162170665285282242577),(441,626467786025530756280627101897),(442,9298010295745312423989),(450,1040449723704688772),(452,16711745608),(453,58337201673478512206553230),(454,16712073328),(458,15975173130948329078804),(461,1117010911598157849),(463,2039990),(468,562996686222499865),(469,8486484173537817460935),(470,127008023134343),(471,16644743369),(472,16711680064),(473,14430150854),(474,277331515718263861816842534956),(477,8855486620552901754921),(480,16711942240),(481,8117414156583860052102),(482,138555177050236),(483,16712081637),(484,84627943648315083336130577),(485,9798992004),(487,9445818456958974992544),(489,527424421120595743921331740817),(492,84628386424209449414762518),(493,959379983817744517),(494,70126220946838673094656133),(496,14647165200672710238212),(502,139103322169557),(505,1031444175261311109),(506,125908511531141),(508,1026932878649892996),(509,8449599697538059485390),(512,179225630400518),(517,126457260597391),(523,37782510954694208404062237),(529,2619734912536380850180),(530,954878033323925636),(534,104465886666792),(537,1139543210634780829),(540,8486470664937690087607),(544,9335083945472898539726),(545,4361238031037259339522879969820697),(548,15100797081),(549,136905372803112),(550,2292152473388800928558128658849812),(551,532378599793567362925697572997),(555,136904835899432),(556,8892375568811239186472),(557,7708127775836507266100854308544520),(558,13429734148748914237484),(561,2292162378420420127642793143435272),(563,9445746393866707402911),(570,76473450412173454421926028),(572,16711753768),(575,1008924527857025182),(582,1040457422299242536),(596,132506789388328),(597,136354207555668),(603,1139543211641413805),(604,240188780772654411993527296020),(605,693321382779709518946624544788),(606,1835104),(610,72845713664078841734471825),(621,1121521664964173865),(622,1153060607929049303),(624,120960977641668),(625,959367336615452819),(627,128108474212392),(628,14430150751),(631,532378596804780457729809121360),(633,118209782161543),(638,96725429056282854917644313),(640,132506789404712),(641,8523427204580276191379),(656,1860038329325281306),(657,1135011021691519029),(658,8523364150336397279385),(659,106691098178264085825789957),(660,1085473625552068770),(663,1139531116677685405),(667,1139547059999326365),(674,106389051190796770332639261),(681,76472860120872193237770402),(682,1139536614907371733),(683,1117016417478754461),(684,128108608430120),(686,1139540462795194525),(697,1080990919531618505),(708,4612172457768235859988),(711,29319845722927818644643860),(721,9335011874131072393349),(728,1071984270166646824),(740,1499188),(743,7121298999745717608488),(744,3726625148993387438100),(749,2431073904870263988886923507941674731149860904),(753,8523364150336396927045),(755,18610672720312785016853357644136726537),(773,9335020892328396341407),(777,1121512867729973332),(780,1085493418036633764),(788,596752991296396552040602468392),(796,279801047940044865693445947409),(800,2040022),(801,12986944727638820380689),(803,34154552751087973879250964),(804,131948912115776),(805,13429734148748914294828),(807,495449289687171103),(818,9335137992517187502281),(829,8080633274370245255325),(833,76471679358093246757855272),(834,1711436584052072501),(842,262466260059102798556430442500),(843,1000352269719303060980098236441),(846,70126110248358183530209478),(847,14430126287),(861,8302034753246612103313),(864,1117002668951937109),(872,14020088505352482988085),(875,141304224686144),(876,8892371093253386739845),(883,72846562322402519974977681),(902,118209782169747),(904,1823994134176776196),(905,3318039),(908,229252201357332),(911,37783101282031965873807433),(912,3547445),(914,3318025),(918,3350797),(919,16980582593),(923,1139543212379906212),(924,3547409),(926,12986944727089064181789),(927,122060220833990),(928,2435105338364073656324),(929,1153060608666992819),(935,3514649),(936,3547417),(937,2292152473388800982618916373340180),(938,37782510945687009619083295),(939,14899929235),(941,3514653),(942,3547421),(945,3252517),(948,3252519),(952,3481897),(954,3547433),(957,1783483730447679532),(958,250093207855174735694439981088),(965,11363577191111498047513),(969,37783101282031963524595732),(979,3547457),(981,9335178527112722612397),(996,138555176222816),(999,1878051628054650900),(1002,3514709),(1004,123160269267102),(1008,1035946126091026566),(1014,1044947826982305928),(1015,1878047778220187677),(1018,3449189),(1034,3481969),(1040,69822587381744582301843601),(1042,999917327729746079),(1049,1040455223679312073),(1064,72845455265533977341075596),(1070,762642399272778219490095046676),(1077,8892371098750474723463),(1102,9335137998564367016093),(1136,1117002665260949529),(1138,240188176162202172338383011860),(1139,136354073264332),(1140,1117009261793714201),(1142,76473450461726246140805320),(1143,563003284097769503),(1144,14430150725),(1145,14161526967),(1152,2535581005434293326926520235851801),(1153,436884901539864605),(1154,3136239255646682480669),(1157,262470492037476332793191841836),(1173,56494056020445599575089881925162156036),(1188,8191223664071108960410),(1206,1441187618913247257),(1217,8412697199442405212360),(1220,4612100385331260686367),(1234,136349240836228),(1242,96718677764131257546350633),(1266,8302034745000006516893),(1267,120960574365829),(1273,17614238560735380225243086713983975468),(1283,1950105372258115613),(1286,262472608284849956900842233900),(1295,779213455983091866),(1299,3416445),(1301,9150580475938649784477),(1302,37782916796577930048897056),(1304,1878069769794920477),(1305,8301958157964865118341),(1306,3383679),(1307,123709488226505),(1310,1387141674135953433),(1313,869299742987010207),(1316,176475173322772),(1317,11806425149670160539665),(1318,3449141),(1319,3416405),(1323,3514721),(1327,127008023134409),(1332,1139527817807634633),(1334,122060220735623),(1338,117111747322013),(1340,549700692219197857197966221469),(1350,14765711573),(1354,139102516822173),(1358,3416373),(1362,2793781),(1363,118211594494087),(1365,869295345343185055),(1366,279804976653788186213557207060),(1370,123709488152735),(1371,14161469606),(1373,163),(1376,563000534983155732),(1377,563000534513197076),(1378,136905372795073),(1380,4612100382582011887636),(1381,37782658519624205663019028),(1383,106389051208817216156344337),(1395,84627943648308485461057558),(1397,1441187618107940889),(1399,3121473),(1400,4612100385331395133472),(1402,1441205211434975263),(1403,3449161),(1404,2892105),(1408,37782916796577930048897104),(1410,3449129),(1411,1117009262330716185),(1412,7785431311701242953865),(1413,37782510945687010961489952),(1415,1085494519158989007),(1416,9335097462319832735945),(1417,1139514621251829917),(1422,9335137974922383736992),(1425,76473450380641657678979229),(1430,106389641527147772021833753),(1431,37782510954696409776357408),(1434,9445602249538486378641),(1436,15385039471619571621961),(1440,4612172442924828844057),(1441,14647012049144898576388),(1442,106389641527145573804253216),(1446,563000535318700052),(1447,4612100396326712680473),(1451,89464347903039054343864345),(1453,99136086609449551411879961),(1455,12544200349672429494297),(1456,8892375604549394137252),(1458,2109610786955935926285395390889992),(1469,14056927926662725967904),(1475,139104932995304),(1478,14899929301),(1483,240188176162202172338382995464),(1484,106390084249003342296588320),(1490,1265562078732263444),(1496,15385039467768931754009),(1498,84628386370159656816549910),(1502,62870636653085369849487502),(1505,169335864131637),(1507,93091014645392451370721300),(1509,235299515310100),(1511,67102135271651103913255057),(1514,68725181423645),(1517,1711436585461653596),(1524,11806479192864883712025),(1528,10367484548974702526484),(1530,16711950529),(1531,2150116177182228783602249391816713),(1536,12986944727638819987481),(1542,16711983305),(1543,109413689344135),(1544,4612122914324849532953),(1545,9445602263832338882705),(1549,227807566732794247322431291400),(1550,123709488275615),(1555,12986944727638820380745),(1556,9445746393866908729503),(1557,14698602655),(1568,12282282131),(1569,106389641527147772022104089),(1584,106393404662938809777389639),(1589,10330613570575056158737),(1597,1080990367828746281),(1598,1878047777884643353),(1604,68916889244808478203641988),(1605,1085497268072390820),(1609,6494006103054195196039),(1610,8560329705974398378119),(1618,58337607564905675761123487),(1623,77380587498732848208527522),(1626,123314603042287727034376258),(1627,1139540462862303411),(1631,11806425149670160670752),(1634,13023838213587014688797),(1637,1116998822943662096),(1642,106115154460831),(1643,58337681405932862709162129),(1647,4612194980714980483113),(1648,1117018059497611305),(1650,139102651064477),(1651,12986944727089064615968),(1652,84628054382804577703632915),(1653,1589821251902939156),(1654,29319919527920164816551956),(1655,13577880060690558484528),(1656,12544200349672429264915),(1657,15101288663),(1659,1117015317564457119),(1660,9335169512216416821407),(1662,227807566732794247322431307796),(1663,13221699717),(1664,62871559003799854209179781),(1675,14610330271413866733609),(1678,1085494518957596873),(1682,8302025743298712903840),(1683,120960709206212),(1690,13023797650400015990792),(1691,107599010140684363212816420),(1692,120960709206085),(1693,12953313433),(1694,127008023158985),(1698,9445872513898264404125),(1699,131957436178623),(1702,72845418376549429549342860),(1707,187470759501844),(1708,8892375605650314944687),(1713,1085497268072390852),(1714,614081131044552415654418989201),(1716,77380144848956864352092305),(1718,14295908557),(1720,12953297049),(1731,123709354033309),(1738,8302034746649542385821),(1743,127008023060627),(1745,11806353092076257116189),(1746,1031445275377049801),(1749,110511657263239),(1750,15100780697),(1753,1008928926910234782),(1758,8191340761509711290521),(1760,1117016417277452433),(1772,106389641527147773028409361),(1777,34155733495850321685241873),(1778,1139547060267884750),(1783,136899667230748),(1787,84628386437713650757304337),(1789,140754200338633),(1796,84628054292730935486103572),(1799,62569327476838052316414088),(1802,1253409),(1812,9335083938325132976273),(1819,1035913681906868245),(1822,15235268791),(1824,1878056573507805204),(1830,53171412006145085557749886066492489732),(1839,1040437629076996258),(1840,139102919499972),(1841,76473450290564167573430425),(1842,1117002668414541833),(1845,1035913686403522593),(1846,15089733919008555704326)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2680548 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x7dc1e5821d0635 0x53c3a182870e1a 0x7ec25b865902aa 0x1b5c4b48b1d0772) (w 0x4c173839906ca 0x2e5a02acabb0086 0x26ec4308e650962 0xce41a4877a80e7)) (q (w 0x2940fb828680eb 0x85c17c81dd0796 0x20e216831d0632 0x199c50085010b61) (w 0x20c1bb80b3011b 0x1d5458083310c7a 0x233c0c782e70b02 0x26ec43084b10052))) (q (q (w 0xddc046834c8107 0xa446785810b9e 0x81467689cc811b 0x160404680830342) (w 0x233c0c787550662 0x33a041c0010052 0x1ca403a8023015e 0x39942588c6b1686)) (q (w 0x63c4d18a091376 0x682011c0f710c2 0x3ec4e68023040a 0x1d4439c808d0106) (w 0x300451683310fe2 0x16040c780010eaa 0x142a011c029119e 0xd72041c4df0fb2)))) (q (q (q (w 0x21c1f584470806 0x14c386408787b6 0x137c04180870796 0x8c4708b0700f6) (w 0x15450a89690052 0x27ac44580130086 0xc8c0718bf68027 0xe9c4728115051a)) (q (w 0x3cc6d184fd0292 0x32ba011c1a5067a 0x164c2ed82cf1626 0x15bc2978071179e) (w 0x2852021cabb0356 0x41c46780430d0a 0x94c381871101be 0x1e9c0d289a31412))) (q (q (w 0x310c3f38a270fe2 0x26044f58a111376 0x45401d80650002 0x22c40d2807311ca) (w 0x1d44390875d0046 0x12bc62187f10f4e 0x27ac4c089bb1422 0x10e0008a091346)) (q (w 0x27dc500848d0795 0x114467846309c6 0xe402e81130212 0x10c07b80e91c9a) (w 0x8c4588969034a 0x1e9c3a887210eba 0x28442578c430fe2 0x268c4f589811376))))) (q (q (q (q (w 0x273201cc0011412 0x1f9c527803916be 0x284400089bb1886 0x169201cc9eb1302) (w 0x1fc41298b4503c2 0x10e3a787510f4a 0x1bc52787e71bb1 0x1c4c085800319e2)) (q (w 0x24aa001c03b0e4a 0x94c3cf8a4f0042 0x4541ec803b0006 0x163c07d81a50086) (w 0x24aa001c0fb034a 0x863f38527149e 0x10541d780031399 0x28240008a110072))) (q (q (w 0x222c00989811346 0x1514506400393d6 0x1fc427e8da30b4a 0x1d3c3a88a9d0f4a) (w 0xe619e81a50e92 0x5243ac8a4d0605 0xec032874101c6 0x240c01c8e09022a)) (q (w 0x4079833d034a 0x260445889a31412 0x26ec4f5888b0026 0x11629780888077) (w 0x45414881070bcd 0x1e9c3a883a5021e 0x300419d834d0fe2 0x69409483810b02)))) (q (q (q (w 0x15e42be89f280ab 0x2c2c1bf837b072a 0x1b2c5788831165e 0x233c0228a15067e) (w 0x2824000807300aa 0x26ec33e81a51346 0x31ac211841c80df 0x1fc43f4875115ee)) (q (w 0x21847328acf0962 0x26ec4d18165008a 0x2d0c089404592d2 0x2bac14885e70ef6) (w 0xd343f887a70ea2 0x1604600833b0666 0x1c60d281290702 0x1162b78d390089))) (q (q (w 0x2a34430855b0111 0x285419f8b0b0962 0x3a403888cf008a 0x2824000806f01ee) (w 0x27ac4c081a51346 0x1164b489bb0cfa 0x28460d83d108e9 0x18a429b88e700ae)) (q (w 0x233c61581ab098a 0x30440398a1500aa 0x402289cd01f6 0x27ac4c081a51346) (w 0xec4b489bb0cfa 0xee44580130006 0x2e3450a8577082d 0x69448188cf19f2)))))) (q (q (q (q (q (w 0x355c27b40459302 0xcf40008045139a 0x392022c0f31302 0x2a9c1e5850d14ea) (w 0x22c426f808712d2 0x1a5a02acabb008a 0x190c22981e103da 0x13d42d285ab19ce)) (q (w 0x1e943f882670f16 0x1d3c3a88a9d149e 0x1be07d81a50e92 0x1e9c1ca81e10d2d) (w 0x16ac3eb84ad0196 0x1d040108cf10b4a 0xf6408a805900c2 0x59429780a900de))) (q (q (w 0x6944d18a090002 0x285407d84150cfa 0x163c46740219822 0x273407d802100b3) (w 0x26040d2800100aa 0xc01d80451162 0xe6c00989eb1116 0x1132001c88b13d6)) (q (w 0xebc009c9bb11c2 0x4458819901e6 0x284400189eb1116 0x238469c8b648043) (w 0x26ec2fe84af00da 0x3642348cb68077 0x7bc1e980a11556 0xf0c05a838b12d2)))) (q (q (q (w 0x68c46788610b46 0x15bc01d8185031e 0x27ac445800106ca 0x345a01dcabb0006) (w 0x24045ab845b07c2 0xbfc3ba8a2715ee 0x1fc43f387e90672 0x2cb45b28b0b01ee)) (q (w 0x1b44708a090026 0x1564dd85fd095e 0x68c4678b3510c1 0x285437d8055031e) (w 0x284400180010076 0x222c4f5802109d6 0xf62010c3af1576 0x3ec3e7801b0e92))) (q (q (w 0x2c1c3e7401b8332 0x51a01dc9cd01f6 0x38c3eb80970eba 0x32d43a084f70e5a) (w 0x2d1439e85ab00b6 0x1f9c08283d9022a 0x6c1a3803b0e92 0x2c1c0cc80fb068a)) (q (w 0x450489a3139a 0xec662835a8077 0x284458389cd0002 0x2ef4652403b93d6) (w 0x33dc05d84bf02fe 0x14bc1b281c111ce 0x5d40b740559576 0x70402a85710996))))) (q (q (q (q (w 0x16402acabb10c2 0x273407d83450026 0x27ac5088001160e 0x2604010803b1162) (w 0x2d6a02dc88b0006 0x12bc3da87e718c2 0x233c02a89bb0f9e 0x3ec1a2805b031e)) (q (w 0x28440008b07139a 0x8401d88b113d6 0x15644580031302 0x2cd202dc16d13ed) (w 0x63c2c740619576 0x15437d8061119e 0x273407d834510c2 0x27ac5088001160e))) (q (q (w 0x2604010803b1162 0xaa2010c88b0006 0x4c0368c430bfa 0x4e16081a51376) (w 0xc5088021075e 0xee000888b13d6 0x15619e813b01e9 0x36c04f82a705d9)) (q (w 0x12fc24d8e0f0302 0x239c67b80e10176 0x16a030cabb0356 0x14bc030406f9c52) (w 0x45402b806f00b2 0xe644d18a090086 0x21846088a150026 0x15445880fb068a)))) (q (q (q (w 0x450889eb034a 0xec4e68003160e 0x4e4f580211116 0x233c4c081b703bd) (w 0x1fc450a8c010072 0x4543a4875105aa 0x26ec470807300da 0xc4d18a090002)) (q (w 0x3cc4f581990026 0x22c41d78abb1116 0x233c0c781028043 0xed201ccabb1646) (w 0x1b1c5cc890b0616 0x1dc43f8806b049e 0x1d343a88a9d144e 0x4542bc857d0e92))) (q (q (w 0x304a01dc06d0972 0x15b408e40439576 0x113c1e580f119ee 0x137c27184c5071e) (w 0x21844b48061835a 0x282401d806b8346 0x2854470867d1346 0x4c01089bb0072)) (q (w 0x444589eb0006 0x233c0c7803a80df 0x238401c8a1500de 0x268c50480011376) (w 0x19f400189eb1116 0xda201cc0210026 0x25a426f84e3154e 0xf6c38683ca8077))))))) (q (q (q (q (q (q (w 0x2a9c041869f00a6 0x14e01d896909be 0xe601089810072 0x1be2d5849f0241) (w 0x1d3c3a887a50fe2 0x1b425c811500e3 0x282400089bb11c2 0xaca039c1a51346)) (q (w 0xec467807b91de 0x27ac445803900e6 0x144201cc0210006 0x33dc00a81810926) (w 0xcc4144867b0ada 0x42d58b0b0fd2 0x59447089bb09be 0x2182039c96909c6))) (q (q (w 0xe3c03984b100c2 0x28540d689bb12d2 0x1ac55d89811646 0xcc1fc40619302) (w 0x9c444e8d271a8a 0x10cc2b786d706ca 0x129c200841c8067 0xc2c22e864b086e)) (q (w 0x39b440180750f66 0x2bdc5da81091686 0x1fa41a487510eea 0x30043aa8a2d0fe2) (w 0x63c03680f70b02 0x1844678033142a 0x282400089bb11c2 0xce4c0867d1346)))) (q (q (q (w 0x1860c78d351801 0xce4f580530065 0x1e843f4806f0b49 0x15bc4b484e30512) (w 0x6944d18a090002 0x14e0b288e11376 0x20c424f87a70241 0xcfc3658b0b165e)) (q (w 0x40298a1500d7 0x26ec0d289a31412 0x42416e405391c2 0x69460080610fe2) (w 0x23840368053119e 0x268c50480011376 0xec47788ce80a7 0xcc0298a95142a))) (q (q (w 0x137c010803901d2 0x4c00189eb1116 0xce5d284ba8043 0xee0cc803981f6) (w 0x5dc02180d113ed 0x268c0b2801b0662 0x2604000803b01f6 0x2c1c5ea8a150dae)) (q (w 0x2734001888b13d6 0x233a00dc0130042 0x222c4f5801b012a 0x11200dc021139a) (w 0x401d801b0732 0x27344f58b070006 0x10a00dc88b0042 0xee4c086d706ca))))) (q (q (q (q (w 0xb4096813704c5 0x124428809302b2 0xb8426880a10ca6 0x52016cabb05d6) (w 0x290c04f8d4d1856 0x75c198802d076e 0x2184175803b142a 0x6140c781a3119e)) (q (w 0x26ec0ca89f70072 0x2c1c00980030002 0x222c01089cd13d6 0x2aec4c0801b1162) (w 0x2aec0d681de805b 0x114c2be83b48073 0x1b1c11a85ab19ce 0x293c51387f109ea))) (q (q (w 0x50201dc7490ea2 0xbac17080dd1a02 0x454430805709ae 0x2aec0d680fb1bee) (w 0x1d24720803a8087 0x19f44d180010086 0xee0eb834901f6 0x1b92021c0fb0f9d)) (q (w 0x8cc33382cb051a 0x15c0f182070dce 0xb8430c82110452 0x15dc67b8aab0172) (w 0xe3c4a482f902f2 0x10c3b6883712d2 0x222c504800113ee 0x6b468082970cfa)))) (q (q (q (w 0x26041758d650256 0x1b92022c86109ae 0x8cc165828d0522 0x2aac170821100ae) (w 0x252417c857719ee 0x39043b6883712d2 0x3594095804503d6 0x68c43084d705d6)) (q (w 0x75c19c83490076 0xc5048039142a 0x27ac58380130cfa 0x222c01089cd01f6) (w 0xb44c0801b1162 0x300402187e6805b 0x2c1c000802d119e 0x222c01089cd13d6))) (q (q (w 0x12ec03884b8805b 0x3ec4d18a091376 0x14dc0534039834a 0x21840a884c50077) (w 0x1f3a021c0c912d2 0x25a2022c0fb0002 0x37dc430803b098a 0xe402183310e92)) (q (w 0x3ec6088a150002 0xb40d28059008a 0x2c1c07d801b1162 0x40098021139a) (w 0xe00189eb1116 0x222c1a5804d0d99 0x62c50a8a110c7e 0x3f44fb80010006)))))) (q (q (q (q (q (w 0xac5c640139162 0x4c00680028037 0x1c7c07e89f6801b 0xc0c58a150002) (w 0x27344dd88e91422 0x364458981001a 0x1e4a009c0011585 0x6c010c9f703d6)) (q (w 0x400988b10ac6 0x2844001818b142a 0x3cc6c388b08027 0xc26f888b0026) (w 0x407d8ba48027 0x1ab4027831e805b 0x30a01cc40b0a22 0x9da01dc18101e2))) (q (q (w 0x332c53c84b3019a 0x4b41c781810536 0x10e55d85c11292 0x1f4c40a8cef00fd) (w 0x17f416184b309ee 0xf2c01780dc808b 0x2f3c04f80b51b82 0x1704021804510c2)) (q (w 0x604095812f0072 0x17f42c6838f1292 0xbe55d81c51376 0x1b9436385210601) (w 0x1f343ea8a35105e 0x5ac0b4816709ee 0x12ec573802f119e 0x1b44d18969005a)))) (q (q (q (w 0x2f544588a1100b6 0x26ec4748ac10672 0x2734000888b01f6 0xc0c58a150026) (w 0x239a006c981001a 0x2aa009ca3719e6 0x344b48a0101da 0x1634412402d9302)) (q (w 0x10e51b81d4805f 0x382022cabb0a51 0x2aec66b40499576 0x13e55d832e809b) (w 0x398a029cabb179d 0x2aec72f40579576 0x16e55d824080b3 0x2c22030cabb0a05))) (q (q (w 0x2aec0e9406f9576 0x1ce55d860a80e3 0x280203acabb0aa5 0x3ec0108757047a) (w 0x284444582ef139a 0xc000818b142a 0x1fc2c5806680ff 0x62c50a80010042)) (q (w 0xbbc4e680fb1422 0x34016888b0006 0x28f4445400d9302 0x436588310e42) (w 0x62c50a80218696 0x14445880031302 0xc4c0800d12d2 0xc0c55280b6801b))))) (q (q (q (q (w 0x1743e7879f04a6 0x1f3c3a48115005b 0x42aa89cd11d2 0x26ec00189a31412) (w 0x222c07981bd1422 0x14600688b1067a 0x1dec3b180251591 0x2fa41d082b50646)) (q (w 0x1d6c3cf8149029a 0x28545e587190402 0x282400085c500a2 0x222c07981bd1422) (w 0x9600688b1067a 0x273426f80d30a15 0x306a028c00d0006 0x14436083d7005a))) (q (q (w 0x26ec4d18a090002 0xcf444580f3037a 0x944fb800d1162 0x6c4e640259422) (w 0x14a016c0030ad2 0x218446780690b1a 0x43e786390096 0x3400189a31412)) (q (w 0x2802025c88b01f6 0x942b4888b015a 0x2922033c00d0006 0x1c443b2825303e6) (w 0x454674805d00ca 0x233c5d2833b01f6 0x44b4804b00ce 0x284400689a31412)))) (q (q (q (w 0x1b0444580fb0b8a 0x6344dd8025005a 0x94006802d00ce 0x1761f680028097) (w 0x424083806504f1 0xe0467e8c1b0f4e 0x13d4467818d0fae 0x23a407d83d700ce)) (q (w 0x2824000805d139a 0x26ec445800d1346 0x12e02589f71422 0x6a032cb4f1399) (w 0x9b200dc0030ac6 0x1e9c52588610dfa 0x27dc31f86d11062 0xcfc03285630036))) (q (q (w 0x2844012804b142a 0x341cc80030002 0xac08f40259116 0xba4430404b8ac2) (w 0x1d2426083c90d42 0x27341948c7d1bca 0xc37686510096 0x12a44dd888b001a)) (q (w 0x3074467404b804a 0xc000898900cf 0x34458833d037a 0x12c50a806500d3) (w 0x22c419e888b0002 0x281c3eb404b801a 0x1fe44589bb0296 0x142034c0691429)))))))) (q (q (q (q (q (q (q (w 0x22c402589f700fe 0xca2025c00d0002 0x1462b483ed0dda 0x14450a801b00c9) (w 0x222c00680030002 0x55a00dc04b004a 0x23a407d83d717e2 0x222c00083ed139a)) (q (w 0x19a028c00d0006 0x1b2c41887a712da 0xcfc44580030002 0x19650a8065001a) (w 0x12c00d89f700a2 0x222c0068001004a 0x23a4019401b9376 0x1a2012c9bb139a))) (q (q (w 0x6f4079802500ba 0x6c00680011162 0x3ec01840259116 0x942b4888b005a) (w 0x3450882c10006 0x1744e6402d8036 0x222c01689f7032a 0x273200dc01b1376)) (q (w 0x15a400d83ed00c6 0x194012800d0006 0x6e445800d0002 0x34c58886a90a15) (w 0xc00d800d0086 0x4e2012c01b09ce 0x222c0a988cf0532 0xc00d82ef139a)))) (q (q (q (w 0x284400688b1067a 0x89c024834e805b 0x1a72018c6ed09ba 0x73c2c6866500ea) (w 0x314012803105d2 0xb437684d30476 0x6c177800d0732 0x117c34a40258006)) (q (w 0x5240a68323004e 0xad43cf875b0742 0x3e45188bcb058a 0x28245088201120a) (w 0x2852013ca15067a 0x273445880250752 0x6c445800305de 0x6c2ac8a00804b))) (q (q (w 0x280420383dc805b 0xc653687570796 0x2804203821f0be1 0xb401881e70cce) (w 0x233c0c6838112d2 0x222c00685690362 0xc00d82ef139a 0x732016ca11004a)) (q (w 0x21840e180318dfa 0xcfc38c879f1496 0xe64508802d142a 0xbbc4e680fb001a) (w 0x9444580030036 0x222c2b48126805b 0x6c17789cd001a 0xce01680250006))))) (q (q (q (q (w 0x155c46781af01ad 0x20c43d3805b12da 0xcc50a833f0d96 0x4012802d0476) (w 0x222c001801b001a 0x32fc3f7879e804b 0x6f4508833d004a 0x6c17789cd1162)) (q (w 0x2802016c00d0006 0x34c33240338c1a 0x6c019805b1bca 0xb6016800d0006) (w 0xb450a80211161 0x191c0c280308043 0x341cc8a15067e 0x6c17789cd01f6))) (q (q (w 0x84012888b0006 0x15a402f402d9422 0x3450882c1005a 0x6c17789cd01f6) (w 0x84012888b0006 0x342b48062804b 0x8401282ef139a 0x4a016c0030036)) (q (w 0x25b4467858d1b2a 0xcfc36588310f4e 0x94269802d142a 0xc006801b0042) (w 0x1a7a001c0011116 0x2734255833509be 0xb6416681dc801b 0x28c46781b30d06)))) (q (q (q (w 0x344b4801b8006 0xfea010c9bb1302 0x137c34f8c2b066a 0xb603083ca804b) (w 0xec13b846d19ed 0xd8c3d58821076e 0xe3c71e80590446 0x602018ccd50d4e)) (q (w 0xc450040338072 0x6cc1c788f3063a 0xc4b480a3119e 0x17444fb40319376) (w 0x26ec00680ff0062 0x364c088b10042 0x1e2010cd3b0005 0x8446740318312))) (q (q (w 0x26ec2578a150062 0x284400688b113d6 0x122c292400d9302 0xe141b3847f19fe) (w 0x34ec4b48d9f080e 0xc0068a011302 0x862898142801b 0xc620881310795)) (q (w 0xc42888d470be5 0xc7418d8ab70d56 0xc4b4821f1882 0x13a42d340319402) (w 0x843d289cd14ae 0x12bc01882c1074e 0x67c50880011376 0x27ac00688b1067a)))))) (q (q (q (q (q (w 0x240c05888ce8063 0xc04785590fda 0x12742f14039880e 0x15dc07f85a709f6) (w 0x295c69e8367139a 0x32fc3cf87a5149e 0xcf40188a010072 0x44f5800d033e)) (q (w 0x3650888b10006 0xc600181db1301 0x310401cc0770235 0xc5008969043e) (w 0x7c1f68a148077 0x217200fc003171a 0x27dc54e865d07e6 0x66c1d38aad0f3e))) (q (q (w 0xc9c35d86a910c2 0xcf40a28de50a16 0xb5c00a8a110582 0x273407f800319e6) (w 0x119c4674043803e 0x1bf40138185030e 0x7c4e680ff0086 0xb5c00a83990002)) (q (w 0xc401d8a0119e6 0x260a006c00d1162 0xfd4016401f89be 0x1f82013c4df075a) (w 0x1a6422c402d89e6 0xdd443081f7013a 0xedc1df819d0796 0x6c50a82730032)))) (q (q (q (w 0x22c407f800d05ce 0xbe41c781b30a26 0x28c4678cd505ee 0xa0464940198006) (w 0x148c1ba88610452 0x28542bb83b70116 0x6402b8033008a 0xe3c66a831d05ee)) (q (w 0x144c05188cf0366 0x34458802d139a 0x279a00cc0031376 0x24469d811b1b66) (w 0x2e3426f869f09e6 0x64006820f0006 0x27da00dc00313d6 0xa0c13d8c8b1596))) (q (q (w 0x15c1898a150662 0x273407f80a3119e 0x6410780590036 0xc00089eb12d2) (w 0x26044dd800d1162 0xc017800a8033 0x1be41e789cd12d2 0xc4c080190396)) (q (w 0x5ea005c9bb001a 0x1e7c090401989d6 0x1f3c01085a5184e 0x144c07f819f198a) (w 0xb610789688037 0xbe500800d0006 0xecc615848f003d 0x233c4e68b8d004e))))) (q (q (q (q (w 0x268c00081290036 0x2c19e89bb1412 0xbc50089eb1162 0x28540c389888037) (w 0x460e8019119e 0x2c00d88b1067a 0x379433880c08033 0x2c00686ed027a)) (q (w 0x7e50080030036 0xf440f1860316c1 0xdc07c8ac913ee 0x33cc4e688e701fe) (w 0x34000801905ae 0x6c458833d1376 0x2854500800b005e 0x1bc09f400b803e))) (q (q (w 0x367c6158a5f04b6 0x11fc3548d1c8033 0x6600c840714be 0xc006800b1402) (w 0x21ac36c89a48037 0x6c2698a011b3e 0x2e001800d0016 0x239a006c0031ae2)) (q (w 0x40200dccf71b7a 0xc6728a1511de 0x344c0401f8016 0xbe0d48116804f) (w 0xc64fb86510ab9 0x6fc2c689e50025 0x21842c08de28027 0x4640d481bb119e)))) (q (q (q (w 0xc00f89cd0a26 0x9c50889bb0016 0xc016801f93d6 0x1ec4e6402d9402) (w 0x1a7c51540338a26 0xde61584df151a 0x28044fb816312d1 0x2c67281a9003e)) (q (w 0x2ce400340438006 0x144c01680030002 0x10c003c9eb1376 0x26040058ce5139a) (w 0x8c420e4043801a 0xffc1e8849d0102 0x287c28885e50d42 0x146c272812f0caa))) (q (q (w 0x282467b88e700a6 0x194c6b44045855a 0x1f2022c2ad008a 0xbf44d2846d1786) (w 0x1a8403882e3026a 0x6c32984d10142 0x1c8402281fd06ee 0x1b2c61386ff1062)) (q (w 0x1ed458780ef0352 0x25a464a81f50fce 0x2d3419f837110c2 0x44f589810a26) (w 0xc0058037139a 0x280430185c1142a 0xdc4e6800713ee 0x2c00689810086))))))) (q (q (q (q (q (q (w 0x6e00f802d1376 0x233c4f5807b0015 0x95a016c0270036 0x358c02783f3084a) (w 0x194401885eb1ab2 0x199c4b488ed0e6e 0x4a41a68a150662 0x64c2c0838111de)) (q (w 0x2c3c4fb85c10c06 0xb44e6800713ee 0x27ac500800b0002 0x9c00d88cf003e) (w 0x6c46780270066 0x36b44dd800b13d6 0x26d2003c00b0006 0xcfc1c086cb15de))) (q (q (w 0xbc0378a5e8037 0x1da410a401f9b3e 0x19ac3d0877b160a 0x4a43278af50676) (w 0x7ac0b9801f119e 0x28242b989f719c2 0x280400380030016 0x260401d8a110582)) (q (w 0x269200fc9eb001a 0x34944738a331b56 0x4c6cf86fd0ad2 0x20cc00581bf039a) (w 0x1c0018a01003e 0x280400c800b801a 0x2692006c003000e 0x34419886b04aa)))) (q (q (q (w 0x367c203800b0c1a 0xe0018a01000e 0x6942578ceb0b55 0x9d4501400781f6) (w 0x142578e6b1152 0xc00289b30006 0x3607d87528017 0x63c464802912c1)) (q (w 0x360028979001a 0xe3c66a82f70099 0x216456089610662 0x144bc8a031192) (w 0x18fc277401381f6 0x271450189ef095e 0x6628c800513fe 0x2a00fc03f0e5e))) (q (q (w 0xe6400289ff001a 0xc00f85190e5e 0xc00288830002 0x8c67288a88017) (w 0x12bc3a889970f4e 0x310c3f887210eba 0x144fd851913fe 0x6422b86b0801b)) (q (w 0x1c4e2800d0e02 0x165c002897913fe 0x2c00180010a32 0x1e00180051106) (w 0x63c00280251191 0x31ec26f84af0886 0x694020400b800a 0x12bc0368519172e))))) (q (q (q (q (w 0x2c006c32d01f6 0x110c0d289788017 0x34257800509be 0x2c1dd86b10dd6) (w 0x144ff800518f6 0x2d6c57c85a08017 0xecc5c683ff0aee 0x4a006c4af0a32)) (q (w 0xd145cb818f034a 0x1b428c832d01f6 0x27fc00684af0016 0x40038883000a) (w 0xa003c003000a 0x1b2a003c0070712 0x2e0d2833f16f6 0x3600180070499))) (q (q (w 0x18fc60e8b411191 0x39c4bc89e313de 0x220c3e48005007e 0x25b44664013800a) (w 0x1b2c4188c1d0f4e 0x27a45fa897f067e 0x43e480131112 0x4e00680070006)) (q (w 0x27bc4e285170e3d 0x271200cc005007e 0x7e0028979169e 0x444180190f91) (w 0xc003800d000a 0xc00289ff0026 0x52009c0030712 0x562c5802b0abe)))) (q (q (q (w 0x664bc801b1191 0xf0467980151719 0x4c0428003000e 0x152009c003000a) (w 0x2fd400f4015832e 0x41e0800d0f92 0x220c0098003000e 0xe2003c003000a)) (q (w 0x360018007001e 0xec2007c61312b1 0x176436f4013802e 0xcd435380c709c2) (w 0x303c54a80250882 0xecc34f83bb0e02 0x1f8435b86b50872 0x5c00284df073e))) (q (q (w 0x7e0cf80208037 0x1416480471151 0x6c0078513003e 0x144f184af0026) (w 0x30a423383aa801f 0x6200dc1b5156a 0x1412683c50892 0x340078597002e)) (q (w 0xe340008003000e 0x1e00183890006 0xdcc024848b0e7d 0xfa46d28e61066a) (w 0xa006c4df14d2 0x2712007c00708f2 0x1fd407d8d3711e2 0x2f6c31f882b0b12)))))) (q (q (q (q (q (w 0x30344f781eb0bf2 0x8644bc872f1406 0x420a8649000a 0x5e00780070006) (w 0x22a400e858f1191 0x14541a2801510b2 0x220c4e281a501f6 0x1874380800d000a)) (q (w 0x361cc85971bf6 0x271200ac56f0069 0x280c45480151762 0x2c0d2813b007a) (w 0xc54002888313de 0x1400089ff001a 0x5c0018007001e 0x36001824d0017))) (q (q (w 0x343e48cdf13dd 0x1c0078005181a 0xe3400b800b0006 0x3034003400b8006) (w 0x38dc5e3400d8006 0x1cc0d486131bde 0x169a007c415000a 0x6ec52b8859096a)) (q (w 0x160457a88a90f4a 0x2a7400788c91206 0x93408c8185007a 0xb0466f8a0312c2) (w 0x144fd89ff13de 0x1c00584790026 0x1e00680010006 0x112c0028ac512f1)))) (q (q (q (w 0x2712005c003000e 0xa006c9ef032a 0xc30b800b09b6 0x1c37a86b1000e) (w 0xc00289790006 0x265c0358a028017 0xc1798006801f 0xe7c122800e802b)) (q (w 0x69400280010a32 0x1400a89b30006 0x2c00180070486 0x561f684bc801f) (w 0x25b44f18c1d1191 0xcfc36588310f4e 0x1400080150f92 0x2e007800b0006))) (q (q (w 0x90c1e380050019 0x1c00580051366 0xc00288830006 0x3631186b68017) (w 0x2e00180070016 0x243ec8db31911 0x137c3f08b8d0d3e 0x35b40084009800a)) (q (w 0x1426f87e10d3e 0x144c075400f9856 0x464d98a0313de 0xf1c1798613000a) (w 0x3e009800f073e 0x3c2cb83c70011 0x16040c9877c8013 0x271446489ef0a26))))) (q (q (w 0x145c386171366 0x3e004800f0026 0x25841e380110c25 0x3c0048013000a) (w 0x14379801a8013 0x2400289e31856 0x232470a8988801f 0xbcc3e4833f000a)) (q (w 0x34004800f0026 0x400180070016 0x1902001c9dd0003 0xb1c2e480030002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h59 h63 h64 h74 h75 h92 h108 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u63 (R u59 (R u57 Z3000 57) 59) 63)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2680548 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,(R (R Z4151 u51 51) u60 60),Z926,Z926⟩,(R (R Z1791 u43 43) u51 51),(R (R Z2672 u51 51) u60 60)⟩,⟨⟨Z180,Z3932,Z180,Z180⟩,(R u85 Z1110 85),(R u37 Z1969 37),Z2863⟩,⟨⟨Z479,Z4006,Z479,Z479⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z2166 u74 74) u108 108) u122 122),(R Z3314 u127 127)⟩,⟨⟨(R Z775 u75 75),(R Z4076 u60 60),(R Z775 u75 75),(R Z775 u75 75)⟩,(R u63 Z1563 63),(R u63 Z2392 63),Z3525⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,Z972,Z1843,Z2689⟩,⟨⟨Z288,Z3950,Z288,Z288⟩,(R u85 Z1167 85),Z2017,Z2911⟩,⟨⟨Z618,(R Z4024 u43 43),Z618,Z618⟩,(R u21 Z1455 21),(R (R Z2299 u41 41) u61 61),Z3339⟩,⟨⟨Z794,Z4096,Z794,Z794⟩,(R (R Z1629 u28 28) u64 64),(R Z2456 u64 64),Z3616⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3896,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1025,(R u101 Z1891 101),Z2765⟩,⟨⟨(R Z347 u69 69),Z3970,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1200,Z2045,(R Z3155 u127 127)⟩,⟨⟨Z678,Z4041,Z678,Z678⟩,Z1514,Z2342,Z3427⟩,⟨⟨Z817,Z4115,Z817,Z817⟩,(R Z1658 u92 92),(R u121 Z2516 121),Z3663⟩⟩,⟨⟨⟨Z152,(R Z3915 u60 60),Z152,Z152⟩,(R u85 Z1066 85),(R u37 Z1913 37),Z2799⟩,⟨⟨(R u1 Z408 1),Z3988,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1223,(R u121 Z2096 121),(R Z3210 u122 122)⟩,⟨⟨(R Z722 u74 74),(R (R Z4058 u27 27) u51 51),(R Z722 u74 74),(R Z722 u74 74)⟩,Z1540,Z2367,Z3467⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4133,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1737,(R Z2591 u122 122),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z931,(R Z4156 u60 60),Z931,Z931⟩,Z1800,Z2677⟩,⟨⟨Z184,Z3936,Z184,Z184⟩,Z1129,(R u101 Z1985 101),(R Z2880 u64 64)⟩,⟨⟨Z517,Z4010,Z517,Z517⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2217 u108 108) u123 123),Z3319⟩,⟨⟨Z781,Z4082,Z781,Z781⟩,Z1580,Z2412,Z3563⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,Z985,Z1854,Z2693⟩,⟨⟨Z293,(R Z3954 u51 51),Z293,Z293⟩,(R u85 Z1171 85),Z2023,(R u121 Z2942 121)⟩,⟨⟨(R Z643 u5 5),Z4028,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1482 85),(R u101 Z2316 101),Z3375⟩,⟨⟨Z804,Z4100,Z804,Z804⟩,Z1634,(R Z2460 u64 64),Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3901,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1037 u92 92),(R u101 Z1896 101),Z2771⟩,⟨⟨Z365,(R Z3974 u51 51),Z365,Z365⟩,Z1205,Z2049,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z694,Z4045,Z694,Z694⟩,Z1518,Z2346,Z3433⟩,⟨⟨Z821,Z4119,Z821,Z821⟩,(R u101 (R u65 Z1692 65) 101),Z2554,Z3670⟩⟩,⟨⟨⟨Z159,Z3920,Z159,Z159⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R u63 Z2814 63)⟩,⟨⟨Z462,Z3993,Z462,Z462⟩,Z1227,(R u121 Z2109 121),Z3302⟩,⟨⟨Z730,(R (R Z4062 u27 27) u60 60),Z730,Z730⟩,Z1544,Z2371,Z3501⟩,⟨⟨Z897,Z4137,Z897,Z897⟩,Z1752,Z2630,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,(R Z4162 u60 60),Z936,Z936⟩,Z1811,Z2681⟩,⟨⟨Z190,Z3941,Z190,Z190⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R Z2885 u64 64)⟩,⟨⟨(R Z589 u28 28),Z4014,(R Z589 u28 28),(R Z589 u28 28)⟩,(R (R Z1339 u74 74) u122 122),(R (R Z2222 u75 75) u123 123),Z3325⟩,⟨⟨Z785,Z4086,Z785,Z785⟩,Z1587,Z2421,Z3569⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1008,Z1867,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z323 u5 5),(R Z3958 u60 60),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1189,Z2029,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z650,Z4032,Z650,Z650⟩,Z1500,Z2329,Z3385⟩,⟨⟨Z808,Z4106,Z808,Z808⟩,Z1646,Z2475,Z3645⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3907,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1041 u92 92),Z1905,Z2790⟩,⟨⟨Z378,Z3979,Z378,Z378⟩,Z1215,Z2053,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z705,(R Z4050 u27 27),Z705,Z705⟩,Z1529,Z2354,Z3439⟩,⟨⟨Z825,(R Z4124 u43 43),Z825,Z825⟩,Z1712,(R (R Z2565 u49 49) u58 58),Z3710⟩⟩,⟨⟨⟨Z172,(R Z3924 u27 27),Z172,Z172⟩,(R u21 Z1082 21),(R u101 Z1938 101),Z2838⟩,⟨⟨Z470,(R Z3997 u43 43),Z470,Z470⟩,(R u121 Z1265 121),Z2135,Z3306⟩,⟨⟨Z748,Z4068,Z748,Z748⟩,Z1548,Z2375,Z3512⟩,⟨⟨Z903,Z4142,Z903,Z903⟩,Z1756,(R Z2645 u123 123),Z3764⟩⟩⟩,⟨⟨⟨⟨Z35,Z3831,Z35,Z35⟩,Z968,Z1837,Z2685⟩,⟨⟨(R Z272 u5 5),(R Z3945 u27 27),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1157 85),(R u101 Z2000 101),Z2902⟩,⟨⟨(R (R (R (R Z614 u74 74) u75 75) u92 92) u108 108),Z4020,(R (R (R (R Z614 u74 74) u75 75) u92 92) u108 108),(R (R (R (R Z614 u74 74) u75 75) u92 92) u108 108)⟩,(R (R (R Z1390 u75 75) u92 92) u123 123),Z2241,Z3331⟩,⟨⟨Z790,(R Z4090 u51 51),Z790,Z790⟩,Z1606,Z2436,Z3608⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,(R Z1014 u28 28),(R u37 Z1879 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z334,Z3964,Z334,Z334⟩,Z1195,Z2035,(R (R (R Z3103 u92 92) u108 108) u123 123)⟩,⟨⟨(R Z669 u69 69),Z4037,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1507,Z2335,Z3399⟩,⟨⟨Z812,Z4110,Z812,Z812⟩,(R Z1654 u92 92),(R Z2484 u108 108),Z3656⟩⟩,⟨⟨⟨Z146,(R Z3911 u51 51),Z146,Z146⟩,(R u21 Z1052 21),(R u37 Z1909 37),Z2794⟩,⟨⟨Z403,Z3984,Z403,Z403⟩,Z1219,Z2057,(R Z3205 u122 122)⟩,⟨⟨(R Z718 u74 74),(R Z4054 u27 27),(R Z718 u74 74),(R Z718 u74 74)⟩,Z1536,Z2361,Z3454⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4128 u43 43),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1727,Z2579,Z3733⟩⟩,⟨⟨⟨Z176,Z3928,Z176,Z176⟩,(R u85 Z1106 85),(R u37 Z1959 37),(R Z2856 u127 127)⟩,⟨⟨Z474,Z4001,Z474,Z474⟩,(R u121 Z1277 121),(R (R Z2141 u41 41) u58 58),Z3310⟩,⟨⟨(R Z771 u75 75),(R Z4072 u51 51),(R Z771 u75 75),(R Z771 u75 75)⟩,Z1556,(R u63 Z2385 63),Z3519⟩,⟨⟨Z922,Z4146,Z922,Z922⟩,Z1761,Z2660,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3813,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z927,(R Z4152 u51 51),Z927,Z927⟩,Z1796,Z2674⟩,⟨⟨Z181,(R Z3933 u51 51),Z181,Z181⟩,(R u85 Z1111 85),(R u37 Z1970 37),Z2865⟩,⟨⟨Z481,Z4007,Z481,Z481⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z2167 u74 74) u108 108) u122 122),(R Z3315 u127 127)⟩,⟨⟨(R Z776 u75 75),Z4077,(R Z776 u75 75),(R Z776 u75 75)⟩,(R u63 Z1569 63),(R u63 Z2402 63),Z3545⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,Z980,Z1844,Z2690⟩,⟨⟨Z289,(R Z3951 u43 43),Z289,Z289⟩,(R u85 Z1168 85),Z2019,(R u121 Z2939 121)⟩,⟨⟨Z621,Z4025,Z621,Z621⟩,(R u21 Z1461 21),(R u101 Z2304 101),Z3351⟩,⟨⟨Z795,(R Z4097 u60 60),Z795,Z795⟩,(R Z1630 u64 64),Z2457,Z3617⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3897,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1027,(R u101 Z1892 101),Z2767⟩,⟨⟨(R Z349 u69 69),(R Z3971 u43 43),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1201,Z2046,Z3158⟩,⟨⟨Z688,Z4042,Z688,Z688⟩,Z1515,Z2343,Z3428⟩,⟨⟨Z818,Z4116,Z818,Z818⟩,Z1659,Z2537,Z3665⟩⟩,⟨⟨⟨Z155,Z3916,Z155,Z155⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1915 37),Z2801⟩,⟨⟨(R u1 Z417 1),Z3990,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1224,(R u121 Z2100 121),(R u63 Z3231 63)⟩,⟨⟨(R Z723 u74 74),(R Z4059 u27 27),(R Z723 u74 74),(R Z723 u74 74)⟩,Z1541,Z2368,Z3491⟩,⟨⟨Z883,(R Z4134 u51 51),Z883,Z883⟩,Z1749,(R Z2592 u122 122),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,(R Z4157 u60 60),Z932,Z932⟩,Z1801,Z2678⟩,⟨⟨Z185,(R Z3937 u60 60),Z185,Z185⟩,(R u21 Z1130 21),(R u101 Z1986 101),(R Z2881 u64 64)⟩,⟨⟨(R (R Z538 u27 27) u43 43),(R Z4011 u60 60),(R (R Z538 u27 27) u43 43),(R (R Z538 u27 27) u43 43)⟩,(R (R Z1336 u92 92) u122 122),(R (R (R Z2219 u75 75) u108 108) u123 123),Z3321⟩,⟨⟨Z782,(R Z4083 u43 43),Z782,Z782⟩,Z1582,Z2413,Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3876,(R u65 Z62 65),(R u65 Z62 65)⟩,Z989,Z1856,Z2694⟩,⟨⟨(R Z296 u69 69),Z3955,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1180,Z2025,(R u121 Z2943 121)⟩,⟨⟨Z645,Z4029,Z645,Z645⟩,(R u85 Z1490 85),(R u101 Z2317 101),Z3378⟩,⟨⟨Z805,Z4103,Z805,Z805⟩,Z1635,(R Z2461 u64 64),Z3632⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3902 u27 27),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1038,(R u101 Z1898 101),Z2776⟩,⟨⟨Z372,Z3975,Z372,Z372⟩,Z1206,Z2050,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z695,Z4046,Z695,Z695⟩,Z1519,Z2348,Z3434⟩,⟨⟨Z822,Z4120,Z822,Z822⟩,(R u101 (R u65 Z1698 65) 101),Z2560,Z3689⟩⟩,⟨⟨⟨Z160,Z3921,Z160,Z160⟩,(R u21 Z1079 21),(R u101 Z1935 101),(R u63 Z2815 63)⟩,⟨⟨Z463,Z3994,Z463,Z463⟩,Z1228,Z2117,Z3303⟩,⟨⟨Z731,(R Z4063 u27 27),Z731,Z731⟩,Z1545,Z2372,Z3506⟩,⟨⟨Z898,(R Z4138 u60 60),Z898,Z898⟩,Z1753,(R Z2641 u123 123),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z4163,Z942,Z942⟩,Z1814,Z2682⟩,⟨⟨Z191,Z3942,Z191,Z191⟩,(R u21 Z1140 21),(R u101 Z1997 101),Z2887⟩,⟨⟨(R Z590 u28 28),Z4017,(R Z590 u28 28),(R Z590 u28 28)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2234,Z3326⟩,⟨⟨Z787,Z4087,Z787,Z787⟩,Z1591,Z2426,Z3570⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1010 u28 28),(R Z1868 u108 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z326 u5 5),Z3959,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1190,Z2030,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z651,(R Z4034 u27 27),Z651,Z651⟩,Z1501,Z2330,Z3394⟩,⟨⟨Z809,(R Z4107 u51 51),Z809,Z809⟩,Z1647,Z2477,Z3651⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3908 u43 43),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),(R u37 Z1906 37),Z2791⟩,⟨⟨Z379,Z3981,Z379,Z379⟩,Z1216,Z2054,Z3186⟩,⟨⟨Z711,(R Z4051 u27 27),Z711,Z711⟩,Z1530,Z2356,Z3445⟩,⟨⟨Z826,(R Z4125 u43 43),Z826,Z826⟩,Z1723,(R Z2567 u58 58),Z3712⟩⟩,⟨⟨⟨Z173,Z3925,Z173,Z173⟩,(R u21 Z1084 21),(R u101 Z1941 101),Z2839⟩,⟨⟨Z471,(R Z3998 u43 43),Z471,Z471⟩,(R u121 Z1268 121),(R (R Z2138 u41 41) u58 58),Z3307⟩,⟨⟨Z760,(R Z4069 u43 43),Z760,Z760⟩,Z1550,Z2377,Z3514⟩,⟨⟨Z906,Z4143,Z906,Z906⟩,Z1757,(R Z2646 u123 123),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3832,(R u1 Z36 1),(R u1 Z36 1)⟩,Z969,Z1839,Z2686⟩,⟨⟨Z284,Z3946,Z284,Z284⟩,(R u85 Z1158 85),Z2009,Z2908⟩,⟨⟨(R (R (R (R Z615 u74 74) u75 75) u92 92) u108 108),Z4021,(R (R (R (R Z615 u74 74) u75 75) u92 92) u108 108),(R (R (R (R Z615 u74 74) u75 75) u92 92) u108 108)⟩,(R (R (R Z1391 u75 75) u92 92) u123 123),Z2276,Z3333⟩,⟨⟨Z791,Z4092,Z791,Z791⟩,Z1608,Z2437,Z3613⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1015 u28 28),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z335,(R Z3965 u27 27),Z335,Z335⟩,Z1196,Z2042,(R u121 Z3137 121)⟩,⟨⟨(R Z670 u69 69),Z4038,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1511,Z2339,Z3412⟩,⟨⟨Z814,(R Z4111 u60 60),Z814,Z814⟩,(R Z1655 u92 92),Z2485,Z3658⟩⟩,⟨⟨⟨Z149,Z3912,Z149,Z149⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1910 37),Z2795⟩,⟨⟨Z404,(R Z3985 u27 27),Z404,Z404⟩,Z1220,Z2058,(R Z3206 u122 122)⟩,⟨⟨(R Z719 u74 74),(R (R Z4055 u27 27) u43 43),(R Z719 u74 74),(R Z719 u74 74)⟩,Z1537,Z2362,Z3456⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4129 u43 43),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1728,Z2583,Z3742⟩⟩,⟨⟨⟨Z177,Z3929,Z177,Z177⟩,(R u85 Z1107 85),(R u37 Z1960 37),(R Z2858 u127 127)⟩,⟨⟨Z475,Z4002,Z475,Z475⟩,(R u121 Z1280 121),(R (R Z2142 u41 41) u58 58),(R Z3311 u127 127)⟩,⟨⟨(R Z772 u75 75),Z4073,(R Z772 u75 75),(R Z772 u75 75)⟩,(R u63 Z1557 63),Z2386,Z3521⟩,⟨⟨Z923,(R Z4148 u51 51),Z923,Z923⟩,Z1762,Z2663,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3816,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z928,Z4154,Z928,Z928⟩,Z1797,Z2675⟩,⟨⟨Z182,Z3934,Z182,Z182⟩,(R u85 Z1112 85),(R u37 Z1971 37),Z2869⟩,⟨⟨Z484,Z4008,Z484,Z484⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z2168 u74 74) u122 122),Z3317⟩,⟨⟨Z777,Z4079,Z777,Z777⟩,(R u63 Z1573 63),(R Z2404 u43 43),Z3546⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R u1 Z41 1),(R u1 Z41 1)⟩,Z982,Z1845,Z2691⟩,⟨⟨Z290,Z3952,Z290,Z290⟩,(R u85 Z1169 85),Z2020,(R u121 Z2940 121)⟩,⟨⟨Z622,Z4026,Z622,Z622⟩,(R u85 Z1475 85),(R u101 Z2311 101),Z3357⟩,⟨⟨Z796,(R Z4098 u60 60),Z796,Z796⟩,(R (R Z1631 u28 28) u64 64),(R Z2458 u64 64),Z3618⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3898,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1031,(R u101 Z1894 101),Z2768⟩,⟨⟨(R Z352 u69 69),Z3972,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1202,Z2047,Z3178⟩,⟨⟨Z690,(R Z4043 u51 51),Z690,Z690⟩,Z1516,Z2344,Z3430⟩,⟨⟨Z819,(R Z4117 u51 51),Z819,Z819⟩,(R u37 (R u1 Z1666 1) 37),Z2541,Z3666⟩⟩,⟨⟨⟨Z156,Z3918,Z156,Z156⟩,Z1076,(R u101 Z1932 101),Z2802⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z3991,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,Z1225,(R u121 Z2102 121),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z724,(R Z4060 u27 27),Z724,Z724⟩,Z1542,Z2369,Z3495⟩,⟨⟨Z894,Z4135,Z894,Z894⟩,Z1750,(R Z2593 u122 122),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z4158,Z933,Z933⟩,Z1808,Z2679⟩,⟨⟨Z186,Z3938,Z186,Z186⟩,(R u21 Z1131 21),(R u101 Z1987 101),(R Z2883 u64 64)⟩,⟨⟨Z565,(R Z4012 u60 60),Z565,Z565⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R (R Z2220 u75 75) u108 108) u123 123),Z3322⟩,⟨⟨Z783,(R Z4084 u43 43),Z783,Z783⟩,Z1584,Z2415,Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3877,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1001,(R Z1865 u108 108),Z2696⟩,⟨⟨Z300,Z3956,Z300,Z300⟩,Z1182,Z2026,(R u121 Z2944 121)⟩,⟨⟨Z647,Z4030,Z647,Z647⟩,(R u85 Z1493 85),(R u101 Z2322 101),Z3380⟩,⟨⟨Z806,(R Z4104 u43 43),Z806,Z806⟩,Z1636,Z2465,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3903,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1039 u92 92),(R u101 Z1901 101),Z2777⟩,⟨⟨Z374,Z3977,Z374,Z374⟩,Z1213,Z2051,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z697,(R Z4047 u60 60),Z697,Z697⟩,Z1525,Z2349,Z3436⟩,⟨⟨Z823,(R Z4121 u60 60),Z823,Z823⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2562 u49 49) u58 58),Z3707⟩⟩,⟨⟨⟨Z161,Z3922,Z161,Z161⟩,(R u21 Z1080 21),(R u101 Z1936 101),(R u63 Z2826 63)⟩,⟨⟨Z465,Z3995,Z465,Z465⟩,Z1230,Z2130,Z3304⟩,⟨⟨Z736,Z4065,Z736,Z736⟩,Z1546,Z2373,Z3509⟩,⟨⟨Z899,Z4139,Z899,Z899⟩,Z1754,(R Z2642 u123 123),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z962 u27 27) u51 51),(R Z4165 u60 60),(R (R Z962 u27 27) u51 51),(R (R Z962 u27 27) u51 51)⟩,Z1818,Z2683⟩,⟨⟨Z247,Z3943,Z247,Z247⟩,(R u21 Z1142 21),(R u101 Z1998 101),Z2897⟩,⟨⟨(R Z591 u28 28),(R Z4018 u27 27),(R Z591 u28 28),(R Z591 u28 28)⟩,Z1378,Z2236,Z3327⟩,⟨⟨Z788,Z4088,Z788,Z788⟩,Z1596,(R Z2432 u127 127),Z3598⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1011 u28 28),(R Z1869 u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z331,Z3961,Z331,Z331⟩,Z1191,Z2031,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z656,Z4035,Z656,Z656⟩,Z1503,Z2332,Z3395⟩,⟨⟨Z810,Z4108,Z810,Z810⟩,Z1648,(R Z2482 u108 108),Z3653⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3909,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u21 Z1046 21),(R u37 Z1907 37),Z2792⟩,⟨⟨Z400,Z3982,Z400,Z400⟩,Z1217,Z2055,Z3198⟩,⟨⟨Z712,(R Z4052 u27 27),Z712,Z712⟩,Z1532,Z2358,Z3447⟩,⟨⟨Z830,(R (R Z4126 u43 43) u51 51),Z830,Z830⟩,Z1724,Z2570,Z3713⟩⟩,⟨⟨⟨Z174,Z3926,Z174,Z174⟩,(R u21 Z1085 21),Z1957,Z2851⟩,⟨⟨Z472,Z3999,Z472,Z472⟩,(R u121 Z1271 121),(R Z2139 u41 41),Z3308⟩,⟨⟨Z764,Z4070,Z764,Z764⟩,Z1551,Z2379,Z3515⟩,⟨⟨Z920,Z4144,Z920,Z920⟩,Z1758,Z2647,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,Z970,Z1840,Z2687⟩,⟨⟨Z285,Z3947,Z285,Z285⟩,(R u85 Z1159 85),Z2011,Z2909⟩,⟨⟨(R (R (R Z616 u75 75) u92 92) u108 108),Z4022,(R (R (R Z616 u75 75) u92 92) u108 108),(R (R (R Z616 u75 75) u92 92) u108 108)⟩,(R (R (R Z1392 u75 75) u92 92) u123 123),(R u37 Z2278 37),Z3335⟩,⟨⟨Z792,Z4093,Z792,Z792⟩,(R Z1627 u28 28),Z2439,Z3614⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1018,(R u101 Z1889 101),Z2753⟩,⟨⟨Z343,Z3966,Z343,Z343⟩,Z1197,Z2043,(R u121 Z3138 121)⟩,⟨⟨Z671,Z4039,Z671,Z671⟩,Z1512,Z2340,Z3417⟩,⟨⟨Z815,Z4112,Z815,Z815⟩,Z1656,(R Z2486 u108 108),Z3660⟩⟩,⟨⟨⟨Z150,Z3913,Z150,Z150⟩,(R u85 Z1060 85),(R u37 Z1911 37),Z2796⟩,⟨⟨Z405,(R Z3986 u27 27),Z405,Z405⟩,Z1221,Z2060,(R Z3207 u122 122)⟩,⟨⟨(R Z720 u74 74),(R Z4056 u27 27),(R Z720 u74 74),(R Z720 u74 74)⟩,Z1538,Z2365,Z3458⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4130 u43 43) u60 60),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1729,(R Z2588 u122 122),Z3746⟩⟩,⟨⟨⟨Z178,(R Z3930 u43 43),Z178,Z178⟩,(R u85 Z1108 85),(R u37 Z1961 37),Z2859⟩,⟨⟨Z476,(R Z4003 u51 51),Z476,Z476⟩,Z1288,(R Z2143 u58 58),(R Z3312 u127 127)⟩,⟨⟨(R Z773 u75 75),Z4074,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1561,(R u63 Z2390 63),Z3522⟩,⟨⟨Z924,(R Z4149 u51 51),Z924,Z924⟩,Z1763,Z2666,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z930,Z4155,Z930,Z930⟩,Z1799,Z2676⟩,⟨⟨Z183,Z3935,Z183,Z183⟩,Z1128,(R u37 Z1974 37),Z2875⟩,⟨⟨Z513,Z4009,Z513,Z513⟩,(R (R Z1313 u25 25) u58 58),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3318⟩,⟨⟨Z780,Z4081,Z780,Z780⟩,(R Z1574 u27 27),Z2409,Z3547⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R u1 Z42 1),(R u1 Z42 1)⟩,Z983,Z1847,Z2692⟩,⟨⟨Z291,Z3953,Z291,Z291⟩,(R u85 Z1170 85),Z2022,(R u121 Z2941 121)⟩,⟨⟨(R Z639 u5 5),(R Z4027 u51 51),(R Z639 u5 5),(R Z639 u5 5)⟩,(R u85 Z1481 85),(R u101 Z2313 101),Z3372⟩,⟨⟨Z797,Z4099,Z797,Z797⟩,(R (R Z1632 u28 28) u64 64),(R Z2459 u64 64),Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3900,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1036 u92 92),(R u101 Z1895 101),Z2770⟩,⟨⟨Z353,Z3973,Z353,Z353⟩,Z1203,Z2048,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z693,Z4044,Z693,Z693⟩,Z1517,Z2345,Z3432⟩,⟨⟨Z820,Z4118,Z820,Z820⟩,(R u37 (R u1 Z1672 1) 37),Z2553,Z3668⟩⟩,⟨⟨⟨Z158,Z3919,Z158,Z158⟩,(R u21 Z1077 21),(R u101 Z1933 101),Z2806⟩,⟨⟨Z460,Z3992,Z460,Z460⟩,Z1226,(R u121 Z2106 121),Z3301⟩,⟨⟨Z725,(R Z4061 u27 27),Z725,Z725⟩,Z1543,Z2370,Z3500⟩,⟨⟨Z896,Z4136,Z896,Z896⟩,Z1751,Z2624,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,Z4159,Z934,Z934⟩,Z1809,Z2680⟩,⟨⟨Z187,Z3940,Z187,Z187⟩,(R u21 Z1132 21),(R u101 Z1995 101),(R Z2884 u64 64)⟩,⟨⟨(R Z588 u28 28),Z4013,(R Z588 u28 28),(R Z588 u28 28)⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R (R Z2221 u75 75) u108 108) u123 123),Z3323⟩,⟨⟨Z784,Z4085,Z784,Z784⟩,Z1585,Z2417,Z3568⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1005,(R Z1866 u108 108),Z2699⟩,⟨⟨Z308,Z3957,Z308,Z308⟩,Z1187,Z2028,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z648,(R Z4031 u60 60),Z648,Z648⟩,Z1496,Z2325,Z3384⟩,⟨⟨Z807,Z4105,Z807,Z807⟩,Z1642,Z2471,Z3644⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3906,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1040 u92 92),(R u101 (R Z1904 u69 69) 101),Z2778⟩,⟨⟨Z375,(R Z3978 u60 60),Z375,Z375⟩,Z1214,Z2052,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z701,Z4048,Z701,Z701⟩,Z1527,Z2353,Z3437⟩,⟨⟨Z824,Z4122,Z824,Z824⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2563 u49 49) u58 58),Z3708⟩⟩,⟨⟨⟨Z164,Z3923,Z164,Z164⟩,(R u21 Z1081 21),(R u101 Z1937 101),(R Z2829 u51 51)⟩,⟨⟨Z469,Z3996,Z469,Z469⟩,Z1231,Z2132,Z3305⟩,⟨⟨Z747,Z4067,Z747,Z747⟩,Z1547,Z2374,Z3510⟩,⟨⟨Z901,(R Z4141 u51 51),Z901,Z901⟩,Z1755,(R Z2644 u123 123),Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3830,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z967,Z1819,Z2684⟩,⟨⟨(R Z270 u5 5),Z3944,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1156 85),(R u101 Z1999 101),Z2900⟩,⟨⟨(R (R (R Z613 u74 74) u75 75) u108 108),Z4019,(R (R (R Z613 u74 74) u75 75) u108 108),(R (R (R Z613 u74 74) u75 75) u108 108)⟩,(R (R Z1389 u92 92) u123 123),Z2238,Z3328⟩,⟨⟨Z789,(R Z4089 u51 51),Z789,Z789⟩,(R Z1603 u127 127),Z2435,Z3602⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3882,(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z1013 u28 28),(R u37 Z1873 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z333,Z3963,Z333,Z333⟩,Z1193,Z2034,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R Z668 u69 69),Z4036,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1504,Z2333,Z3397⟩,⟨⟨Z811,Z4109,Z811,Z811⟩,(R Z1653 u92 92),(R Z2483 u108 108),Z3654⟩⟩,⟨⟨⟨Z141,Z3910,Z141,Z141⟩,(R u21 Z1050 21),(R u37 Z1908 37),Z2793⟩,⟨⟨Z401,Z3983,Z401,Z401⟩,Z1218,Z2056,Z3199⟩,⟨⟨Z717,(R Z4053 u27 27),Z717,Z717⟩,Z1533,Z2359,Z3449⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4127 u43 43),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1726,Z2573,Z3715⟩⟩,⟨⟨⟨Z175,Z3927,Z175,Z175⟩,(R u85 Z1103 85),Z1958,(R Z2853 u127 127)⟩,⟨⟨Z473,Z4000,Z473,Z473⟩,(R u121 Z1274 121),(R (R Z2140 u41 41) u58 58),Z3309⟩,⟨⟨Z765,Z4071,Z765,Z765⟩,Z1553,Z2382,Z3517⟩,⟨⟨Z921,(R Z4145 u60 60),Z921,Z921⟩,Z1760,Z2659,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,Z971,Z1842,Z2688⟩,⟨⟨Z287,Z3949,Z287,Z287⟩,(R u85 Z1166 85),Z2016,Z2910⟩,⟨⟨(R (R (R Z617 u74 74) u92 92) u108 108),Z4023,(R (R (R Z617 u74 74) u92 92) u108 108),(R (R (R Z617 u74 74) u92 92) u108 108)⟩,(R (R Z1393 u75 75) u123 123),(R u37 Z2285 37),Z3337⟩,⟨⟨Z793,Z4095,Z793,Z793⟩,(R (R Z1628 u28 28) u64 64),Z2444,Z3615⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3895,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1019,(R u101 Z1890 101),Z2764⟩,⟨⟨Z344,Z3969,Z344,Z344⟩,Z1199,Z2044,(R u121 Z3150 121)⟩,⟨⟨Z677,(R Z4040 u43 43),Z677,Z677⟩,Z1513,Z2341,Z3425⟩,⟨⟨Z816,(R Z4114 u43 43),Z816,Z816⟩,(R Z1657 u92 92),(R Z2487 u108 108),Z3661⟩⟩,⟨⟨⟨Z151,Z3914,Z151,Z151⟩,(R u85 Z1062 85),(R u37 Z1912 37),Z2797⟩,⟨⟨Z406,Z3987,Z406,Z406⟩,Z1222,(R u121 Z2093 121),(R Z3209 u122 122)⟩,⟨⟨Z721,(R Z4057 u27 27),Z721,Z721⟩,Z1539,Z2366,Z3460⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4131 u43 43),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1735,(R Z2589 u122 122),Z3747⟩⟩,⟨⟨⟨Z179,Z3931,Z179,Z179⟩,(R u85 Z1109 85),(R u37 Z1962 37),Z2862⟩,⟨⟨Z478,(R Z4004 u51 51),Z478,Z478⟩,Z1305,(R (R Z2164 u108 108) u122 122),(R Z3313 u127 127)⟩,⟨⟨Z774,Z4075,Z774,Z774⟩,(R u63 Z1562 63),Z2391,Z3524⟩,⟨⟨Z925,(R Z4150 u51 51),Z925,Z925⟩,Z1765,(R (R Z2668 u51 51) u60 60),Z3800⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
